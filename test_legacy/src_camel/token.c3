module auth;

import std::encoding::base64;
excuse TOKEN_REFUSED;
import std::encoding::hex;
import std::hash::hmac;
import std::hash::sha256;

alias hmacSha256 = hmac::hash{Sha256, 32, 64};

const long SESSION_TOKEN_LIFETIME_SECONDS = 604800;
const String DEFAULT_SESSION_COOKIE_NAME_TEXT = "auth";
const String DEFAULT_SESSION_COOKIE_PATH_TEXT = "/";
const String DEFAULT_SESSION_COOKIE_SAME_SITE_TEXT = "Lax";
const sz SESSION_TOKEN_MAXIMUM_TEXT_BYTES = 256;
const sz SESSION_TOKEN_PART_MAXIMUM_COUNT = 5;
const String ACTOR_BEARER_PREFIX_TEXT = "Bearer ";
const sz ACTOR_BEARER_PREFIX_BYTE_COUNT = 7;
const sz SIGNATURE_BASE64URL_LENGTH = 43;

struct SessionCookieOptions
{
    String nameText;
    String pathText;
    String sameSiteText;
    bool isHttpOnly;
    bool isSecure;
}

fn SessionCookieOptions createTheDefaultSessionCookieOptions()
{
    SessionCookieOptions cookieOptions;
    cookieOptions.nameText = DEFAULT_SESSION_COOKIE_NAME_TEXT;
    cookieOptions.pathText = DEFAULT_SESSION_COOKIE_PATH_TEXT;
    cookieOptions.sameSiteText = DEFAULT_SESSION_COOKIE_SAME_SITE_TEXT;
    cookieOptions.isHttpOnly = true;
    cookieOptions.isSecure = true;
    return cookieOptions;
}

struct TokenKeys
{
    char[] keyBytes;
}

struct Session
{
    long clientId;
    long epoch;
}

fn TokenKeys* createTheTokenKeys(String keyText)
{
    TokenKeys* tokenKeys = mem::new(TokenKeys);
    if (keyText.len > 0)
    {
        tokenKeys.keyBytes = keyText.copy(mem);
    }
    return tokenKeys;
}

fn void disposeTheTokenKeys(TokenKeys* tokenKeys)
{
    if (tokenKeys == null)
    {
        return;
    }
    mem::zero_volatile(tokenKeys.keyBytes[..]);
    if (tokenKeys.keyBytes.len > 0)
    {
        alloc::free(mem, (void*)tokenKeys.keyBytes.ptr);
    }
    tokenKeys.keyBytes = {};
    mem::free((void*)tokenKeys);
}

fn void signThePayloadIntoTheBuffer(TokenKeys* tokenKeys, String tokenPayloadText, DString* signatureBuffer)
{
    if (tokenKeys == null || signatureBuffer == null)
    {
        return;
    }
    char[32] signatureBytes = hmacSha256(tokenKeys.keyBytes[..], tokenPayloadText);
    signatureBuffer.append(base64::tencode(signatureBytes[..], base64::NO_PAD, &base64::URL));
}

fn bool checkIfTheTokenTextMatchesInConstantTime(String presentedTokenText, String expectedTokenText)
{
    if (presentedTokenText.len != expectedTokenText.len)
    {
        return false;
    }
    return compareTheBytesInConstantTime(presentedTokenText, expectedTokenText);
}

fn bool checkIfTheHmacSignatureTextMatches(String manifestText, String receivedSignatureText, String secretText)
{
    if (secretText.len == 0 || receivedSignatureText.len == 0)
    {
        return false;
    }
    char[32] computedBytes = hmacSha256(secretText, manifestText);
    String computedText = hex::tencode(computedBytes[..]);
    if (receivedSignatureText.len != computedText.len)
    {
        return false;
    }
    return compareTheBytesInConstantTime(computedText, receivedSignatureText);
}

fn String? createTheSessionToken(TokenKeys* tokenKeys, long clientId, long epoch)
{
    if (tokenKeys == null)
    {
        return TOKEN_REFUSED~;
    }
    long expirySeconds = getTheCurrentTime() + SESSION_TOKEN_LIFETIME_SECONDS;
    String tokenPayloadText = string::tformat("v1.%d.%d.%d", clientId, epoch, expirySeconds);
    DString signatureBuilder;
    signatureBuilder.tinit();
    signThePayloadIntoTheBuffer(tokenKeys, tokenPayloadText, &signatureBuilder);
    String signatureText = signatureBuilder.str_view();
    if (signatureText.len != SIGNATURE_BASE64URL_LENGTH)
    {
        return TOKEN_REFUSED~;
    }
    return string::tformat("%s.%s", tokenPayloadText, signatureText);
}

struct TokenParts
{
    String[SESSION_TOKEN_PART_MAXIMUM_COUNT] partSpans;
    sz partCount;
    sz lastDotPosition;
}

fn void splitTheTokenIntoParts(String tokenText, TokenParts* outParts)
{
    outParts.partCount = 0;
    outParts.lastDotPosition = 0;
    String[]? splitSpans = tokenText.split_to_buffer(".", outParts.partSpans[..]);
    if (catch splitSpans)
    {
        return;
    }
    outParts.partCount = splitSpans.len;
    if (outParts.partCount > 1 && outParts.partCount <= SESSION_TOKEN_PART_MAXIMUM_COUNT)
    {
        sz? lastDotPosition = tokenText.rindex_of_char('.');
        if (catch lastDotPosition)
        {
            return;
        }
        outParts.lastDotPosition = lastDotPosition;
    }
}

fn bool readTheWholeNumberFromTheSpan(String numberSpan, long* outNumber)
{
    sz startIndex = 0;
    if (numberSpan.len > 0 && numberSpan[0] == '-')
    {
        startIndex = 1;
    }
    String digitSpan = numberSpan[startIndex..];
    if (digitSpan.len == 0)
    {
        return false;
    }
    foreach (char character : digitSpan)
    {
        if (!character.is_digit())
        {
            return false;
        }
    }
    if (try long parsedNumber = numberSpan.to_long())
    {
        *outNumber = parsedNumber;
        return true;
    }
    return false;
}

fn bool checkIfTheSignatureMatches(TokenKeys* tokenKeys, String tokenPayloadText, String signatureText)
{
    if (tokenPayloadText.len == 0 || tokenPayloadText.len >= 96)
    {
        return false;
    }
    DString expectedBuilder;
    expectedBuilder.tinit();
    signThePayloadIntoTheBuffer(tokenKeys, tokenPayloadText, &expectedBuilder);
    String expectedSignatureText = expectedBuilder.str_view();
    if (expectedSignatureText.len != signatureText.len)
    {
        return false;
    }
    return compareTheBytesInConstantTime(expectedSignatureText, signatureText);
}

fn bool checkTheSessionToken(TokenKeys* tokenKeys, String tokenText, Session* outSession)
{
    if (tokenKeys == null || outSession == null)
    {
        return false;
    }
    if (tokenText.len == 0 || tokenText.len > SESSION_TOKEN_MAXIMUM_TEXT_BYTES)
    {
        return false;
    }
    TokenParts parts;
    splitTheTokenIntoParts(tokenText, &parts);
    if (parts.partSpans[0] != "v1")
    {
        return false;
    }
    bool hasEpochPart = parts.partCount == 5;
    bool hasLegacyShape = parts.partCount == 4;
    if (!hasEpochPart && !hasLegacyShape)
    {
        return false;
    }
    sz signaturePartIndex = hasEpochPart ? 4 : 3;
    sz expiryPartIndex = hasEpochPart ? 3 : 2;
    if (!checkIfTheSignatureMatches(tokenKeys, tokenText[:parts.lastDotPosition], parts.partSpans[signaturePartIndex]))
    {
        return false;
    }
    long expirySeconds = 0;
    if (!readTheWholeNumberFromTheSpan(parts.partSpans[expiryPartIndex], &expirySeconds) || getTheCurrentTime() >= expirySeconds)
    {
        return false;
    }
    long clientId = 0;
    if (!readTheWholeNumberFromTheSpan(parts.partSpans[1], &clientId))
    {
        return false;
    }
    long epoch = 0;
    if (hasEpochPart && !readTheWholeNumberFromTheSpan(parts.partSpans[2], &epoch))
    {
        return false;
    }
    outSession.clientId = clientId;
    outSession.epoch = epoch;
    return true;
}

fn String writeTheCookieHeaderText(String tokenText, long maximumAgeSeconds, SessionCookieOptions cookieOptions)
{
    return string::tformat("%s=%s%s%s%s; Max-Age=%d%s",
        cookieOptions.nameText, tokenText,
        cookieOptions.pathText.len > 0 ? string::tformat("; Path=%s", cookieOptions.pathText) : "",
        cookieOptions.isHttpOnly ? "; HttpOnly" : "",
        cookieOptions.sameSiteText.len > 0 ? string::tformat("; SameSite=%s", cookieOptions.sameSiteText) : "",
        maximumAgeSeconds,
        cookieOptions.isSecure ? "; Secure" : "");
}

fn String createTheSessionCookie(String tokenText, SessionCookieOptions cookieOptions)
{
    return writeTheCookieHeaderText(tokenText, SESSION_TOKEN_LIFETIME_SECONDS, cookieOptions);
}

fn String createTheExpiredSessionCookie(SessionCookieOptions cookieOptions)
{
    return writeTheCookieHeaderText("", 0, cookieOptions);
}

fn String? readTheTokenFromTheCookieText(String cookieHeaderText, String cookieNameText, char[] destinationText)
{
    sz nameByteCount = cookieNameText.len;
    Splitter cookiePairSplitter = cookieHeaderText.tokenize_all(";");
    while (try String cookiePairText = cookiePairSplitter.next())
    {
        String trimmedPairText = cookiePairText.trim();
        if (trimmedPairText.len > nameByteCount + 1
            && trimmedPairText[nameByteCount] == '='
            && trimmedPairText[:nameByteCount] == cookieNameText)
        {
            String cookieValueText = trimmedPairText[nameByteCount + 1..];
            if (cookieValueText.len >= destinationText.len)
            {
                return TOKEN_REFUSED~;
            }
            destinationText[:cookieValueText.len] = cookieValueText[..];
            destinationText[cookieValueText.len] = '\0';
            return (String)destinationText[:cookieValueText.len];
        }
    }
    return TOKEN_REFUSED~;
}

fn String? readTheTokenFromTheAuthorizationText(String authorizationText, char[] destinationText)
{
    if (authorizationText.len <= ACTOR_BEARER_PREFIX_BYTE_COUNT || !checkIfTheTextStartsWithIgnoringCase(authorizationText, ACTOR_BEARER_PREFIX_TEXT))
    {
        return TOKEN_REFUSED~;
    }
    String tokenText = authorizationText[ACTOR_BEARER_PREFIX_BYTE_COUNT..].trim();
    if (tokenText.len == 0 || tokenText.len >= destinationText.len)
    {
        return TOKEN_REFUSED~;
    }
    destinationText[:tokenText.len] = tokenText[..];
    destinationText[tokenText.len] = '\0';
    return (String)destinationText[:tokenText.len];
}

fn bool checkIfTheTextStartsWithIgnoringCase(String text, String prefixText)
{
    if (text.len < prefixText.len)
    {
        return false;
    }
    return text[:prefixText.len].compare_to_ignore_case(prefixText) == 0;
}

fn String? readTheTokenTextFromTheHeaderValues(String cookieHeaderText, String authorizationHeaderText, String cookieNameText, char[] destinationText)
{
    if (cookieHeaderText.len > 0)
    {
        if (try cookieToken = readTheTokenFromTheCookieText(cookieHeaderText, cookieNameText, destinationText))
        {
            return cookieToken;
        }
    }
    if (authorizationHeaderText.len == 0)
    {
        return TOKEN_REFUSED~;
    }
    return readTheTokenFromTheAuthorizationText(authorizationHeaderText, destinationText);
}
