module auth;

// anonymous_session.c3 — the ONE anonymous-session issuer.
//
// The anonymous session token a client mints at session start and echoes
// back as x-session-token (or Bearer) is
//   base64url-no-pad(payload) + '.' + HMAC-SHA-256(payload) base64url
// where the payload is the JSON byte stream of the anonymous-session shape
// in its DECLARATION order —
//   {"anonymous_id":"<uuid v4>","issued_at":<unix seconds>,"expires_at":<unix seconds>}
// (the wire was frozen against a serde_json serializer that prints struct
// fields in declaration order and carries no rename attribute) — signed
// with the SAME TokenKeys the client session token signs with. The
// lifetime is 300 seconds.
//
// The signature rides the ONE signing step of token.c3
// (signThePayloadIntoTheBuffer, itself the probe-pinned std HMAC door); the
// hex rides std::encoding::hex; the randomness rides fillTheRandomBytes
// (std::crypto::entropy, the operating-system door — exactly what the
// getrandom::fill twin was). The module VALIDATES nothing: gateless by
// design, it ONLY issues — validation and gating live above this module.
// Mechanics only: no database, no request reading, like the token story
// beside it.
//
// C3 reshapes pinned here:
// - the arena parameters are gone (answers ride the caller's request pool);
// - the payload and the response body ride string::tformat with the FROZEN
//   JSON skeletons — every value here is JSON-inert (the uuid is lowercase
//   hex + dashes, the numbers are plain integers), so the byte stream is
//   identical without a JSON writer;
// - the dashed uuid splice rides slices of the hex text instead of the C
//   "%.8s-%.4s-…" printf precision (same bytes, no precision spelling).

import std::encoding::base64;

// The empty answer of the String? door (the randomness fault) — the caller
// judges with @ok/@catch.
excuse SESSION_REFUSED;
import std::encoding::hex;

/* The frozen anonymous-session lifetime — the number the response body
   carries as expires_in and the payload bakes into expires_at. */
const long ANONYMOUS_SESSION_LIFETIME_SECONDS = 300;

/* The frozen response keys of the body (the field names the wire was
   frozen against). */
const String ANONYMOUS_SESSION_TOKEN_KEY_TEXT = "token";
const String ANONYMOUS_SESSION_EXPIRES_IN_KEY_TEXT = "expires_in";

// The dashed UUID v4 text: 32 hexadecimal digits + 4 dashes = 36 bytes.
const sz ANONYMOUS_SESSION_IDENTIFIER_HEX_DIGIT_COUNT = 32;
// The base64url spelling of the 32 HMAC-SHA-256 bytes carries no padding:
// 43 bytes, the same length the session-token sign path refuses short of.
const sz ANONYMOUS_SESSION_SIGNATURE_BASE64URL_LENGTH = 43;

// One mint: what the payload carried and the token text itself. The texts
// ride the caller's pool.
struct IssuedAnonymousSession
{
    String anonymousIdText;
    long issuedAtSeconds;
    long expiresAtSeconds;
    String tokenText;
}

/* The UUID v4 text of one mint: 16 random bytes through the ONE randomness
   door of the auth module (fillTheRandomBytes in password.c3), the version
   nibble 4 and the variant 10 set exactly like the UUID v4 grammar, the
   lowercase hex through the ONE hex door, and the dashed splice onto the
   pool. CONTRACT: byte-level is the v4 bit surgery — the version/variant
   nibbles of bytes 6 and 8 are set in place, the one step a text door
   cannot answer. Null when the operating system's randomness failed — the
   caller's service-unavailable path. */
fn String? generateTheAnonymousIdentifierText()
{
    char[16] randomBytes;
    if (!fillTheRandomBytes(randomBytes[..]))
    {
        return SESSION_REFUSED~;
    }
    randomBytes[6] = (char)((randomBytes[6] & 0x0F) | 0x40);
    randomBytes[8] = (char)((randomBytes[8] & 0x3F) | 0x80);
    String hexadecimalText = hex::tencode(randomBytes[..]);
    mem::zero_volatile(randomBytes[..]);
    /* The dashed splice rides the LENGTH slice form (a[i:n] = start i, n
       elements — the end-index trap the build pinned): the 8/4/4/4/12
       groups of the 32-digit hex text, then the dashes. */
    return string::tformat("%s-%s-%s-%s-%s", hexadecimalText[:8], hexadecimalText[8:4], hexadecimalText[12:4], hexadecimalText[16:4], hexadecimalText[20:ANONYMOUS_SESSION_IDENTIFIER_HEX_DIGIT_COUNT - 20]);
}

/* Mints one anonymous session: a fresh UUID v4 anonymous_id, issued_at =
   now, expires_at = now + 300, the payload spelled in the declaration
   order, and the shared signing step of token.c3 over it. False when the
   keys, the destination, the randomness or the signature write failed —
   the caller answers the failure however its wire demands. The signature
   signs the RAW payload string (sign(&payload)); the token's FIRST part is
   the payload BASE64URL-ENCODED (base64_url_without_padding of the payload
   bytes). The 43-length refusal is the sweep-fixed guard of
   createTheSessionToken (a truncated tail must never ship as a
   signature). */
fn bool createTheAnonymousSession(TokenKeys* tokenKeys, IssuedAnonymousSession* outIssuedSession)
{
    if (tokenKeys == null || outIssuedSession == null)
    {
        return false;
    }
    String? anonymousIdMaybe = generateTheAnonymousIdentifierText();
    if (!@ok(anonymousIdMaybe))
    {
        return false;
    }
    String anonymousIdText = anonymousIdMaybe!!;
    long issuedAtSeconds = getTheCurrentTime();
    long expiresAtSeconds = issuedAtSeconds + ANONYMOUS_SESSION_LIFETIME_SECONDS;
    /* The payload is the anonymous-session JSON byte stream, member for
       member, in the DECLARATION order (anonymous_id, issued_at,
       expires_at). See the file header for the tformat spelling judgment. */
    String payloadText = string::tformat("{\"anonymous_id\":\"%s\",\"issued_at\":%d,\"expires_at\":%d}", anonymousIdText, issuedAtSeconds, expiresAtSeconds);
    if (payloadText.len == 0)
    {
        return false;
    }
    DString signatureBuilder;
    signatureBuilder.tinit();
    signThePayloadIntoTheBuffer(tokenKeys, payloadText, &signatureBuilder);
    String signatureText = signatureBuilder.str_view();
    if (signatureText.len != ANONYMOUS_SESSION_SIGNATURE_BASE64URL_LENGTH)
    {
        return false; // the signature buffer truncated — refusing the token
    }
    String encodedPayloadText = base64::tencode(payloadText, base64::NO_PAD, &base64::URL);
    if (encodedPayloadText.len == 0)
    {
        return false;
    }
    outIssuedSession.anonymousIdText = anonymousIdText;
    outIssuedSession.issuedAtSeconds = issuedAtSeconds;
    outIssuedSession.expiresAtSeconds = expiresAtSeconds;
    outIssuedSession.tokenText = string::tformat("%s.%s", encodedPayloadText, signatureText);
    return true;
}

/* Writes the response body the issuing route serializes: {"token":"…",
   "expires_in":300} — the DECLARATION order of the body shape (token
   first, then expires_in; the wire was frozen against a serializer that
   prints struct fields in declaration order, so an alphabetical
   expiry-first spelling would NOT match the production wire). The DString
   is the C3 buffer twin: the body is APPENDED (a nil session writes
   nothing, exactly the C twin). */
fn void writeTheAnonymousSessionBodyToTheBuffer(IssuedAnonymousSession* issuedSession, DString* bodyBuffer)
{
    if (issuedSession == null || bodyBuffer == null)
    {
        return;
    }
    bodyBuffer.appendf("{\"%s\":\"%s\",\"%s\":%d}", ANONYMOUS_SESSION_TOKEN_KEY_TEXT, issuedSession.tokenText, ANONYMOUS_SESSION_EXPIRES_IN_KEY_TEXT, ANONYMOUS_SESSION_LIFETIME_SECONDS);
}
