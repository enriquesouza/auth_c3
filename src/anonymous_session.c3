module auth;

import std::encoding::base64;
excuse SESSION_REFUSED;
import std::encoding::hex;

const long ANONYMOUS_SESSION_LIFETIME_SECONDS = 300;
const String ANONYMOUS_SESSION_TOKEN_KEY_TEXT = "token";
const String ANONYMOUS_SESSION_EXPIRES_IN_KEY_TEXT = "expires_in";
const sz ANONYMOUS_SESSION_IDENTIFIER_HEX_DIGIT_COUNT = 32;
const sz ANONYMOUS_SESSION_SIGNATURE_BASE64URL_LENGTH = 43;

struct IssuedAnonymousSession
{
    String anonymousIdText;
    long issuedAtSeconds;
    long expiresAtSeconds;
    String tokenText;
}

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
    return string::tformat("%s-%s-%s-%s-%s", hexadecimalText[:8], hexadecimalText[8:4], hexadecimalText[12:4], hexadecimalText[16:4], hexadecimalText[20:ANONYMOUS_SESSION_IDENTIFIER_HEX_DIGIT_COUNT - 20]);
}

fn bool createTheAnonymousSession(TokenKeys* tokenKeys, IssuedAnonymousSession* outIssuedSession)
{
    if (tokenKeys == null || outIssuedSession == null)
    {
        return false;
    }
    String? anonymousIdText = generateTheAnonymousIdentifierText();
    if (catch anonymousIdText)
    {
        return false;
    }
    long issuedAtSeconds = getTheCurrentTime();
    long expiresAtSeconds = issuedAtSeconds + ANONYMOUS_SESSION_LIFETIME_SECONDS;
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
        return false;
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

fn void writeTheAnonymousSessionBodyToTheBuffer(IssuedAnonymousSession* issuedSession, DString* bodyBuffer)
{
    if (issuedSession == null || bodyBuffer == null)
    {
        return;
    }
    bodyBuffer.appendf("{\"%s\":\"%s\",\"%s\":%d}", ANONYMOUS_SESSION_TOKEN_KEY_TEXT, issuedSession.tokenText, ANONYMOUS_SESSION_EXPIRES_IN_KEY_TEXT, ANONYMOUS_SESSION_LIFETIME_SECONDS);
}
