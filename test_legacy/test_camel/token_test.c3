module auth;

import std::encoding::base64;
import std::encoding::hex;

// token_test.c3 — the ONE session-token suite.
//
// Ported from the C twin's suite (the munit harness traded for the C3
// @test runners, the C arenas traded for the request pool).
//
// Covers: createTheSessionToken -> checkTheSessionToken round trips (the
// client id and epoch come back out), a tampered signature or payload is
// refused, an expired token (and an exactly-now expiry) is refused, the
// legacy 4-part shape rides at epoch 0, a wrong key is refused, malformed
// shapes fail closed, and the cookie strings are byte-exact:
//   auth=<token>; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800[; Secure]
// plus the logout variant with Max-Age=0, the cookie-options reshaping
// (name/path/attributes/flags as parameters), and the cookie reader under
// a configured name.
//
// The crafted tokens (tamper, expiry, legacy) are signed here with the std
// HMAC-SHA-256 door DIRECTLY over the same payload text (hmacSha256 +
// std::encoding::base64, nothing from the module's plumbing — an independent
// path, so a plumbing bug cannot verify itself).
//
// The C nil-token/nil-out arms ride as the empty text and the null out
// pointer; the createTheTokenKeys nil arm has no twin (an empty key text is
// a valid empty HMAC key, like the C "" twin).

const String TEST_SIGNING_KEY_TEXT = "unit-test-signing-key-0123456789abcdef";
const String OTHER_SIGNING_KEY_TEXT = "another-unit-test-signing-key-97531";

/* --- helpers ------------------------------------------------------------------ */

/* The independent signing path of the C suite: raw std HMAC-SHA-256 over the
   payload, unpadded base64url through the std encoder — nothing from the
   module's plumbing. */
fn String buildTheSignedTokenText(String keyText, String payloadText)
{
    char[32] signatureBytes = hmacSha256(keyText, payloadText);
    String signatureText = base64::tencode(signatureBytes[..], base64::NO_PAD, &base64::URL);
    return string::tformat("%s.%s", payloadText, signatureText);
}

fn int countTheDotsInTheText(String text)
{
    int dotCount = 0;
    foreach (char character : text)
    {
        if (character == '.')
        {
            dotCount++;
        }
    }
    return dotCount;
}

/* The development twin of the default options — the byte-exact wire shape
   without the Secure flag. */
fn SessionCookieOptions createTheDevelopmentalSessionCookieOptions()
{
    SessionCookieOptions cookieOptions = createTheDefaultSessionCookieOptions();
    cookieOptions.isSecure = false;
    return cookieOptions;
}

/* --- the round trip -------------------------------------------------------------- */

fn void createAndCheckRoundTrip() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        String? tokenMaybe = createTheSessionToken(tokenKeys, 42, 7);
        assert(@ok(tokenMaybe), "the token must create");
        String tokenText = tokenMaybe!!;
        assert(tokenText.starts_with("v1."), "the version prefix");
        assert(countTheDotsInTheText(tokenText) == 4, "v1.client.epoch.expiry.signature");

        Session session = { .clientId = 0, .epoch = 0 };
        assert(checkTheSessionToken(tokenKeys, tokenText, &session), "the token verifies");
        assert(session.clientId == 42, "the client id comes back out");
        assert(session.epoch == 7, "the epoch comes back out");

        /* Large numbers survive the text round trip too. */
        String? wideMaybe = createTheSessionToken(tokenKeys, 907199254740993, 123456789012);
        assert(@ok(wideMaybe), "the wide token must create");
        Session wideSession = { .clientId = 0, .epoch = 0 };
        assert(checkTheSessionToken(tokenKeys, wideMaybe!!, &wideSession), "the wide token verifies");
        assert(wideSession.clientId == 907199254740993, "the wide client id");
        assert(wideSession.epoch == 123456789012, "the wide epoch");

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- tampering ---------------------------------------------------------------------- */

fn void aTamperedSignatureIsRefused() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        String? tokenMaybe = createTheSessionToken(tokenKeys, 42, 7);
        assert(@ok(tokenMaybe), "the token must create");
        String tamperedText = tokenMaybe!!;
        sz lastByteIndex = tamperedText.len - 1;
        char lastByte = tamperedText[lastByteIndex];
        tamperedText[lastByteIndex] = lastByte == 'A' ? 'B' : 'A'; /* still valid base64url */

        Session session = { .clientId = 0, .epoch = 0 };
        assert(!checkTheSessionToken(tokenKeys, tamperedText, &session), "the tampered signature refuses");

        disposeTheTokenKeys(tokenKeys);
    };
}

fn void aTamperedPayloadIsRefused() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        long expirySeconds = getTheCurrentTime() + 3600;
        String payloadText = string::tformat("v1.42.7.%d", expirySeconds);
        String tokenText = buildTheSignedTokenText(TEST_SIGNING_KEY_TEXT, payloadText);

        /* The same signature, but the client id inside the payload changed. */
        sz? lastDotIndex = tokenText.rindex_of_char('.');
        assert(@ok(lastDotIndex), "the payload/signature dot exists");
        String signatureText = tokenText[lastDotIndex!! + 1..];
        String forgedText = string::tformat("v1.43.7.%d.%s", expirySeconds, signatureText);

        Session session = { .clientId = 0, .epoch = 0 };
        assert(!checkTheSessionToken(tokenKeys, forgedText, &session), "the forged client id refuses");

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- expiry ---------------------------------------------------------------------------- */

fn void anExpiredTokenIsRefused() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);

        long pastExpirySeconds = getTheCurrentTime() - 100;
        String expiredTokenText = buildTheSignedTokenText(TEST_SIGNING_KEY_TEXT, string::tformat("v1.42.7.%d", pastExpirySeconds));

        Session session = { .clientId = 0, .epoch = 0 };
        assert(!checkTheSessionToken(tokenKeys, expiredTokenText, &session), "the past expiry refuses");

        /* An expiry of exactly the current second is expired too (now >= expiry). */
        long nowExpirySeconds = getTheCurrentTime();
        String nowTokenText = buildTheSignedTokenText(TEST_SIGNING_KEY_TEXT, string::tformat("v1.42.7.%d", nowExpirySeconds));
        assert(!checkTheSessionToken(tokenKeys, nowTokenText, &session), "the now expiry refuses");

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- the legacy shape -------------------------------------------------------------------- */

fn void aLegacyFourPartTokenRidesAtEpochZero() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);

        long futureExpirySeconds = getTheCurrentTime() + 3600;
        String legacyTokenText = buildTheSignedTokenText(TEST_SIGNING_KEY_TEXT, string::tformat("v1.99.%d", futureExpirySeconds));
        assert(countTheDotsInTheText(legacyTokenText) == 3, "v1.client.expiry.signature");

        Session session = { .clientId = 0, .epoch = -5 };
        assert(checkTheSessionToken(tokenKeys, legacyTokenText, &session), "the legacy token verifies");
        assert(session.clientId == 99, "the legacy client id");
        assert(session.epoch == 0, "the legacy epoch rides at zero");

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- keys and malformed shapes --------------------------------------------------------------- */

fn void aWrongKeyIsRefused() @test
{
    @pool()
    {
        TokenKeys* signingKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);
        TokenKeys* otherKeys = createTheTokenKeys(OTHER_SIGNING_KEY_TEXT);

        String? tokenMaybe = createTheSessionToken(signingKeys, 42, 7);
        assert(@ok(tokenMaybe), "the token must create");
        Session session = { .clientId = 0, .epoch = 0 };
        assert(!checkTheSessionToken(otherKeys, tokenMaybe!!, &session), "the wrong key refuses");

        disposeTheTokenKeys(signingKeys);
        disposeTheTokenKeys(otherKeys);
    };
}

fn void malformedTokensFailClosed() @test
{
    @pool()
    {
        TokenKeys* tokenKeys = createTheTokenKeys(TEST_SIGNING_KEY_TEXT);

        String[7] malformedTokenTexts = { "", "v1", "v1.42", "v1.42.7", "not-a-token", "v1.42.7.123.signature.extra", "v1.42.7.123.!!!bad!!!" };
        foreach (String malformedTokenText : malformedTokenTexts)
        {
            Session session = { .clientId = 0, .epoch = 0 };
            assert(!checkTheSessionToken(tokenKeys, malformedTokenText, &session), "the malformed shape refuses");
        }

        Session session = { .clientId = 0, .epoch = 0 };
        assert(!checkTheSessionToken(null, "v1.42.7.123.signature", &session), "the nil keys refuse");
        assert(!checkTheSessionToken(tokenKeys, "v1.42.7.123.signature", null), "the nil destination refuses");

        /* The dispose accepts a null pointer (the C nil twin). */
        disposeTheTokenKeys(null);

        disposeTheTokenKeys(tokenKeys);
    };
}

/* --- cookies ------------------------------------------------------------------------------------
 */

fn void theSessionCookieIsExact() @test
{
    @pool()
    {
        String developmentCookieText = createTheSessionCookie("the-token-value", createTheDevelopmentalSessionCookieOptions());
        assert(developmentCookieText == "auth=the-token-value; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800", "the development cookie is byte-exact");

        String productionCookieText = createTheSessionCookie("the-token-value", createTheDefaultSessionCookieOptions());
        assert(productionCookieText == "auth=the-token-value; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure", "the production cookie is byte-exact");

        assert(SESSION_TOKEN_LIFETIME_SECONDS == 604800, "the frozen lifetime");
        assert(createTheDefaultSessionCookieOptions().nameText == DEFAULT_SESSION_COOKIE_NAME_TEXT, "the default cookie name");
    };
}

fn void theExpiredSessionCookieIsExact() @test
{
    @pool()
    {
        String developmentCookieText = createTheExpiredSessionCookie(createTheDevelopmentalSessionCookieOptions());
        assert(developmentCookieText == "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0", "the development logout cookie is byte-exact");

        String productionCookieText = createTheExpiredSessionCookie(createTheDefaultSessionCookieOptions());
        assert(productionCookieText == "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure", "the production logout cookie is byte-exact");
    };
}

/* --- the cookie options as parameters ------------------------------------------------------------ */

fn void theCookieOptionsReshapeTheHeader() @test
{
    @pool()
    {
        /* A different name and path ride through; empty attributes are
           omitted; the flags come off. */
        SessionCookieOptions reshapedOptions;
        reshapedOptions.nameText = "sid";
        reshapedOptions.pathText = "/api";
        reshapedOptions.sameSiteText = "";
        reshapedOptions.isHttpOnly = false;
        reshapedOptions.isSecure = false;
        String reshapedCookieText = createTheSessionCookie("t", reshapedOptions);
        assert(reshapedCookieText == "sid=t; Path=/api; Max-Age=604800", "the reshaped cookie is byte-exact");

        /* The logout twin honors the same options. */
        String expiredCookieText = createTheExpiredSessionCookie(reshapedOptions);
        assert(expiredCookieText == "sid=; Path=/api; Max-Age=0", "the reshaped logout cookie is byte-exact");
    };
}

/* --- the constant-time compare door ---------------------------------------------------------- */

fn void theConstantTimeCompareDoorAnswersEveryShape() @test
{
    assert(checkIfTheTokenTextMatchesInConstantTime("same-text", "same-text"), "equal texts match");
    assert(!checkIfTheTokenTextMatchesInConstantTime("same-text", "same-texu"), "a differing byte refuses");
    assert(!checkIfTheTokenTextMatchesInConstantTime("same-text", "same-textx"), "a length mismatch refuses");
    assert(!checkIfTheTokenTextMatchesInConstantTime("", "x"), "the empty twin refuses");
    assert(checkIfTheTokenTextMatchesInConstantTime("", ""), "empty equals empty");
}

/* --- the webhook-signature door --------------------------------------------------------------- */

fn void theWebhookSignatureDoorAnswersEveryShape() @test
{
    @pool()
    {
        char[32] digestBytes = hmacSha256(TEST_SIGNING_KEY_TEXT, "the-manifest");
        String expectedSignatureText = hex::tencode(digestBytes[..]);
        assert(checkIfTheHmacSignatureTextMatches("the-manifest", expectedSignatureText, TEST_SIGNING_KEY_TEXT), "the same secret verifies");
        assert(!checkIfTheHmacSignatureTextMatches("the-manifest", expectedSignatureText, OTHER_SIGNING_KEY_TEXT), "another secret refuses");
        assert(!checkIfTheHmacSignatureTextMatches("the-manifest", expectedSignatureText[:expectedSignatureText.len - 1], TEST_SIGNING_KEY_TEXT), "a short signature refuses");
        assert(!checkIfTheHmacSignatureTextMatches("the-manifest", string::tformat("%sx", expectedSignatureText), TEST_SIGNING_KEY_TEXT), "a long signature refuses");
        assert(!checkIfTheHmacSignatureTextMatches("the-manifest", "", TEST_SIGNING_KEY_TEXT), "the empty signature refuses");
        assert(!checkIfTheHmacSignatureTextMatches("the-manifest", expectedSignatureText, ""), "the empty secret refuses");
    };
}

/* --- the cookie reader door --------------------------------------------------------------- */

fn void theCookieReaderDoorAnswersEveryShape() @test
{
    @pool()
    {
        char[64] destinationText;

        String? firstMaybe = readTheTokenFromTheCookieText("other=1; auth=the-token; third=3", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(@ok(firstMaybe) && firstMaybe!! == "the-token", "the auth pair reads out");

        /* The FIRST matching pair wins. */
        String? secondMaybe = readTheTokenFromTheCookieText("auth=first; auth=second", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(@ok(secondMaybe) && secondMaybe!! == "first", "the first match wins");

        /* The pair is trimmed on both ends; the value is taken as written
           after the prefix. */
        String? trimmedMaybe = readTheTokenFromTheCookieText("\t auth= the-token ;", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(@ok(trimmedMaybe) && trimmedMaybe!! == " the-token", "the pair trims, the value stays as written");

        /* An empty value does not count — the walk keeps looking. */
        String? emptyValueMaybe = readTheTokenFromTheCookieText("auth=; auth=second", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(@ok(emptyValueMaybe) && emptyValueMaybe!! == "second", "the empty value does not count");

        /* No pair matched. */
        String? noMatchMaybe = readTheTokenFromTheCookieText("session=abc; other=1", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(!@ok(noMatchMaybe), "no pair, no token");

        /* A hostile oversized value never authenticates. */
        char[8] smallDestinationText;
        String? oversizedMaybe = readTheTokenFromTheCookieText("auth=a-long-token-value", DEFAULT_SESSION_COOKIE_NAME_TEXT, smallDestinationText[..]);
        assert(!@ok(oversizedMaybe), "the oversized value refuses");
    };
}

/* --- the cookie name as a parameter ----------------------------------------------------------- */

fn void theCookieReaderHonorsTheNameParameter() @test
{
    @pool()
    {
        char[64] destinationText;

        /* A configured name reads its own pair and ignores the default one. */
        String? sidMaybe = readTheTokenFromTheCookieText("auth=decoy; sid=the-token", "sid", destinationText[..]);
        assert(@ok(sidMaybe) && sidMaybe!! == "the-token", "the configured name reads out");
        String? authMaybe = readTheTokenFromTheCookieText("auth=the-token", "sid", destinationText[..]);
        assert(!@ok(authMaybe), "another name's pair does not count");
    };
}

/* --- the Bearer reader door ---------------------------------------------------------------- */

fn void theBearerReaderDoorAnswersEveryShape() @test
{
    @pool()
    {
        char[64] destinationText;

        String? upperMaybe = readTheTokenFromTheAuthorizationText("BEARER the-token", destinationText[..]);
        assert(@ok(upperMaybe) && upperMaybe!! == "the-token", "the uppercase prefix folds");
        String? lowerMaybe = readTheTokenFromTheAuthorizationText("bearer the-token", destinationText[..]);
        assert(@ok(lowerMaybe) && lowerMaybe!! == "the-token", "the lowercase prefix folds");

        String? bareMaybe = readTheTokenFromTheAuthorizationText("Bearer ", destinationText[..]);
        assert(!@ok(bareMaybe), "a bare Bearer refuses");
        String? shortMaybe = readTheTokenFromTheAuthorizationText("Bearer", destinationText[..]);
        assert(!@ok(shortMaybe), "a short prefix refuses");
        String? blankMaybe = readTheTokenFromTheAuthorizationText("Bearer    ", destinationText[..]);
        assert(!@ok(blankMaybe), "a blank value refuses");

        char[4] smallDestinationText;
        String? oversizedMaybe = readTheTokenFromTheAuthorizationText("Bearer a-long-token-value", smallDestinationText[..]);
        assert(!@ok(oversizedMaybe), "the oversized value refuses");
    };
}

/* --- the cookie-first-then-Bearer extraction order ------------------------------------------- */

fn void theHeaderExtractionOrderIsCookieThenBearer() @test
{
    @pool()
    {
        char[64] destinationText;

        String? cookieWinMaybe = readTheTokenTextFromTheHeaderValues("auth=cookie-token", "Bearer bearer-token", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(@ok(cookieWinMaybe) && cookieWinMaybe!! == "cookie-token", "the Cookie header wins");

        String? bearerMaybe = readTheTokenTextFromTheHeaderValues("other=1", "Bearer bearer-token", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(@ok(bearerMaybe) && bearerMaybe!! == "bearer-token", "the Authorization header answers second");

        String? noneMaybe = readTheTokenTextFromTheHeaderValues("", "", DEFAULT_SESSION_COOKIE_NAME_TEXT, destinationText[..]);
        assert(!@ok(noneMaybe), "neither header, no token");
    };
}
