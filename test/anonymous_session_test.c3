module auth;

import std::encoding::base64;

// anonymous_session_test.c3 — the anonymous-session issuer suite.
//
// Ported from the C twin's suite (the munit harness traded for the C3
// @test runners; the suite structure mirrors token_test.c3).
//
// Covers the ISSUER only (the module validates nothing — gateless by
// design, the gate stays above this module): the token shape (two
// dot-parts, base64url characters only, no padding), the response body
// {"token":…,"expires_in":300} in the frozen declaration order, the
// payload decoded back to its three declaration-order fields
// (anonymous_id / issued_at / expires_at with expires-issued = 300, the
// uuid v4 bits set), and the signature checked against an INDEPENDENT std
// HMAC path — same key verifies, a different key refuses.
//
// C3 reshapes pinned here: the C nil-buffer arm of
// writeTheAnonymousSessionBodyToTheBuffer has no twin (a zero-initialized
// DString lazily initializes and appends — the C3 buffer is never nil), and
// the decoded payload compares as a slice (buffers read as text in the C).
// The signing keys ride token_test.c3's TEST_SIGNING_KEY_TEXT and
// OTHER_SIGNING_KEY_TEXT (one declaration per module).

/* --- helpers ------------------------------------------------------------------ */

/* The independent signature path of the C suite: raw std HMAC-SHA-256 over
   the payload, unpadded base64url through the std encoder — nothing from the
   issuer's plumbing, so a plumbing bug cannot verify itself. */
fn String computeTheIndependentSignatureText(String keyText, String payloadText)
{
    char[32] signatureBytes = hmacSha256(keyText, payloadText);
    return base64::tencode(signatureBytes[..], base64::NO_PAD, &base64::URL);
}

/* The strspn twin: every byte rides the unpadded base64url alphabet — no
   '+', no '/', no '=' padding. */
fn bool checkIfTheTextIsAllBase64Url(String text)
{
    foreach (char character : text)
    {
        bool isAlphabetCharacter = (character >= 'A' && character <= 'Z') || (character >= 'a' && character <= 'z') || (character >= '0' && character <= '9') || character == '-' || character == '_';
        if (!isAlphabetCharacter)
        {
            return false;
        }
    }
    return true;
}

/* --- the token shape ------------------------------------------------------------- */

fn void theTokenShapeIsTwoBase64UrlParts() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        IssuedAnonymousSession issuedSession;
        assert(createTheAnonymousSession(tokenKeys, &issuedSession), "the mint succeeds");

        /* Exactly two dot-parts: one dot, both sides present. */
        assert(countTheDotsInTheText(issuedSession.tokenText) == 1, "one dot");
        sz? firstDotIndex = issuedSession.tokenText.index_of_char('.');
        assert(@ok(firstDotIndex), "the dot exists");
        String payloadPartText = issuedSession.tokenText[:firstDotIndex!!];
        String signaturePartText = issuedSession.tokenText[firstDotIndex!! + 1..];
        assert(payloadPartText.len > 0, "the payload part is present");
        assert(signaturePartText.len == 43, "the base64url of the 32 HMAC bytes, no padding");

        /* Base64url characters only — no '+', no '/', no '=' padding. */
        assert(checkIfTheTextIsAllBase64Url(payloadPartText), "the payload part is base64url");
        assert(checkIfTheTextIsAllBase64Url(signaturePartText), "the signature part is base64url");

        /* Two mints never share the identifier (fresh randomness per mint). */
        IssuedAnonymousSession secondIssuedSession;
        assert(createTheAnonymousSession(tokenKeys, &secondIssuedSession), "the second mint succeeds");
        assert(secondIssuedSession.anonymousIdText != issuedSession.anonymousIdText, "fresh identifier per mint");
        assert(secondIssuedSession.tokenText != issuedSession.tokenText, "fresh token per mint");

        /* Fail-closed doors: a nil keys or destination refuses. */
        IssuedAnonymousSession refusedSession;
        assert(!createTheAnonymousSession(null, &refusedSession), "the nil keys refuse");
        assert(!createTheAnonymousSession(tokenKeys, null), "the nil destination refuses");

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- the response body ---------------------------------------------------------------- */

fn void theBodyCarriesTokenThenExpiresIn() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        IssuedAnonymousSession issuedSession;
        assert(createTheAnonymousSession(tokenKeys, &issuedSession), "the mint succeeds");

        /* The body shape prints the fields in DECLARATION order — token
           FIRST, expires_in second. */
        DString bodyBuffer;
        bodyBuffer.tinit();
        writeTheAnonymousSessionBodyToTheBuffer(&issuedSession, &bodyBuffer);
        assert(bodyBuffer.str_view() == string::tformat("{\"token\":\"%s\",\"expires_in\":300}", issuedSession.tokenText), "the body is byte-exact");
        assert(ANONYMOUS_SESSION_LIFETIME_SECONDS == 300, "the frozen lifetime");

        /* A nil session writes nothing. */
        DString emptyBuffer;
        emptyBuffer.tinit();
        writeTheAnonymousSessionBodyToTheBuffer(null, &emptyBuffer);
        assert(emptyBuffer.str_view().len == 0, "nothing written");

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- the payload --------------------------------------------------------------------- */

fn void thePayloadCarriesTheThreeFields() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        IssuedAnonymousSession issuedSession;
        assert(createTheAnonymousSession(tokenKeys, &issuedSession), "the mint succeeds");

        /* Decode the first dot-part back to the payload bytes. */
        sz? firstDotIndex = issuedSession.tokenText.index_of_char('.');
        assert(@ok(firstDotIndex), "the dot exists");
        String payloadPartText = issuedSession.tokenText[:firstDotIndex!!];
        char[] decodedPayloadBytes = base64::tdecode(payloadPartText, base64::NO_PAD, &base64::URL)!!;
        String decodedPayloadText = (String)decodedPayloadBytes;

        /* The decoded bytes spell the payload in the declaration order,
           member for member, against the struct's own values. */
        String expectedPayloadText = string::tformat("{\"anonymous_id\":\"%s\",\"issued_at\":%d,\"expires_at\":%d}", issuedSession.anonymousIdText, issuedSession.issuedAtSeconds, issuedSession.expiresAtSeconds);
        assert(decodedPayloadText == expectedPayloadText, "the payload spells the three declaration-order fields");

        /* The independent parse: the three names, in order, out of the
           decoded bytes alone. The value spans ride the LENGTH slice form
           (a[i:n] is start + n elements): valueEnd - valueStart each. */
        sz identifierValueStart = decodedPayloadText.index_of("anonymous_id\":\"")!! + 15;
        sz identifierValueEnd = decodedPayloadText.index_of_char_from('"', identifierValueStart)!!;
        String parsedIdentifierText = decodedPayloadText[identifierValueStart:identifierValueEnd - identifierValueStart];

        sz issuedAtValueStart = decodedPayloadText.index_of("issued_at\":")!! + 11;
        sz issuedAtValueEnd = decodedPayloadText.index_of_char_from(',', issuedAtValueStart)!!;
        long parsedIssuedAtSeconds = 0;
        assert(readTheWholeNumberFromTheSpan(decodedPayloadText[issuedAtValueStart:issuedAtValueEnd - issuedAtValueStart], &parsedIssuedAtSeconds), "the issued_at parses");

        sz expiresAtValueStart = decodedPayloadText.index_of("expires_at\":")!! + 12;
        sz expiresAtValueEnd = decodedPayloadText.index_of_char_from('}', expiresAtValueStart)!!;
        long parsedExpiresAtSeconds = 0;
        assert(readTheWholeNumberFromTheSpan(decodedPayloadText[expiresAtValueStart:expiresAtValueEnd - expiresAtValueStart], &parsedExpiresAtSeconds), "the expires_at parses");

        assert(parsedIdentifierText == issuedSession.anonymousIdText, "the identifier comes back out");
        assert(parsedIssuedAtSeconds == issuedSession.issuedAtSeconds, "the issued_at comes back out");
        assert(parsedExpiresAtSeconds == issuedSession.expiresAtSeconds, "the expires_at comes back out");

        /* The lifetime: expires - issued = 300, issued at (about) now. */
        assert(parsedExpiresAtSeconds - parsedIssuedAtSeconds == 300, "the lifetime rides the payload");
        assert(parsedIssuedAtSeconds >= getTheCurrentTime() - 2 && parsedIssuedAtSeconds <= getTheCurrentTime() + 2, "the mint is issued at now");

        /* The identifier is a dashed lowercase-hex UUID v4: 36 bytes, the
           version nibble '4' at the third group's head, the variant in
           8/9/a/b at the fourth group's head. */
        assert(parsedIdentifierText.len == 36, "the identifier is 36 bytes");
        assert(parsedIdentifierText[8] == '-' && parsedIdentifierText[13] == '-' && parsedIdentifierText[18] == '-' && parsedIdentifierText[23] == '-', "the four dashes");
        assert(parsedIdentifierText[14] == '4', "the version nibble");
        assert(parsedIdentifierText[19] == '8' || parsedIdentifierText[19] == '9' || parsedIdentifierText[19] == 'a' || parsedIdentifierText[19] == 'b', "the variant bits");
        foreach (char character : parsedIdentifierText)
        {
            if (character == '-')
            {
                continue;
            }
            assert((character >= '0' && character <= '9') || (character >= 'a' && character <= 'f'), "lowercase hex");
        }

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- the signature ---------------------------------------------------------------------- */

fn void theSignatureVerifiesWithTheSameKeyAndFailsWithAnother() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        IssuedAnonymousSession issuedSession;
        assert(createTheAnonymousSession(tokenKeys, &issuedSession), "the mint succeeds");

        sz? firstDotIndex = issuedSession.tokenText.index_of_char('.');
        assert(@ok(firstDotIndex), "the dot exists");
        String payloadPartText = issuedSession.tokenText[:firstDotIndex!!];
        String signaturePartText = issuedSession.tokenText[firstDotIndex!! + 1..];

        /* The first part is the payload BASE64URL-ENCODED (the
           base64_url_without_padding of the payload bytes); the signature
           signs the RAW payload string — so the independent HMAC path
           decodes the first part back to the raw JSON before signing. */
        char[] decodedPayloadBytes = base64::tdecode(payloadPartText, base64::NO_PAD, &base64::URL)!!;
        String payloadText = (String)decodedPayloadBytes;

        /* The same key: the independent HMAC path reproduces the second part. */
        assert(computeTheIndependentSignatureText(TEST_SIGNING_KEY_TEXT, payloadText) == signaturePartText, "the same key reproduces the signature");

        /* A different key: the signatures disagree (the token would refuse). */
        assert(computeTheIndependentSignatureText(OTHER_SIGNING_KEY_TEXT, payloadText) != signaturePartText, "another key disagrees");

        disposeTheTokenKeys(tokenKeys);
    };
}
