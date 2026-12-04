module auth;

// token.c3 — the ONE token story.
//
// Session tokens are
//   v1.{clientId}.{epoch}.{expiry}.{hmac-sha256-base64url}
// where the signature covers the payload "v1.{client}.{epoch}.{expiry}" with
// the configured signing-key bytes and is base64url without padding. Legacy
// 4-part tokens (no epoch field) are accepted during a compatibility window
// at epoch 0. Cookies are
//   auth=…; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800[; Secure]
// where the name, the Path, the SameSite value and the HttpOnly/Secure flags
// are DEFAULTS carried as parameters on every cookie door
// (createTheDefaultSessionCookieOptions spells them); the 604800-second
// lifetime is the frozen default constant.
//
// The signature engine is std::hash::hmac{Sha256, 32, 64} — pinned
// byte-identical with a streaming HMAC construction (a C twin's
// init/update/final doors built the same single message the std
// hash{Sha256, 32, 64} hash answers in one shot), so the library links NO
// C library: std hmac, sha256, base64 and hex only. The webhook door rides
// the same std homes.
//
// Mechanics only: this module touches no database and reads no request
// type — extraction takes the header VALUES. Token checking answers the
// session identity (client id + the mint epoch); what a caller does with
// that epoch (revocation sweeps, rotation gates) lives above this module.
//
// C3 reshapes pinned here:
// - the arena parameters are gone (answers ride the caller's request pool);
// - the C Buffer* doors (the signature accumulator, the cookie readers'
//   char* + capacity pair) become DString appends and char[] destinations —
//   the DString is the C3 buffer twin (append-only, never cleared first,
//   exactly the C contract);
// - the payload NUL-termination copy is gone: C3 slices carry their length,
//   so the signature signs the payload slice directly;
// - the request-level extraction door rides the two header VALUES (no
//   request type of any particular web stack) — the cookie-first-then-
//   Bearer order is preserved in readTheTokenTextFromTheHeaderValues;
// - the C nil guards ride as the empty texts and null pointers.

import std::encoding::base64;

// The empty answer of the String? doors (randomness faults, capacity
// refusals, absent cookies) — callers judge with @ok/@catch.
excuse TOKEN_REFUSED;
import std::encoding::hex;
import std::hash::hmac;
import std::hash::sha256;

// The stdlib instantiation idiom: alias the generic hash with the SHA-256
// parameters (HASH_SIZE 32, block 64) — the probe-pinned HMAC door.
alias hmacSha256 = hmac::hash{Sha256, 32, 64};

// 7 days, the frozen DEFAULT lifetime of a session.
const long SESSION_TOKEN_LIFETIME_SECONDS = 604800;

// The DEFAULT cookie spelling (the wire the library was carved from): the
// name rides as a parameter on every reader/writer door, and these are the
// values createTheDefaultSessionCookieOptions answers.
const String DEFAULT_SESSION_COOKIE_NAME_TEXT = "auth";
const String DEFAULT_SESSION_COOKIE_PATH_TEXT = "/";
const String DEFAULT_SESSION_COOKIE_SAME_SITE_TEXT = "Lax";

const sz SESSION_TOKEN_MAXIMUM_TEXT_BYTES = 256;
const sz SESSION_TOKEN_PART_MAXIMUM_COUNT = 5;
const String ACTOR_BEARER_PREFIX_TEXT = "Bearer ";
const sz ACTOR_BEARER_PREFIX_BYTE_COUNT = 7;

// The base64url spelling of the 32 HMAC-SHA-256 bytes carries no padding:
// 43 bytes, the length the sign paths refuse short of (a truncated tail must
// never ship as a signature that authenticates once and fails the next
// request — the 2026-09-20 sweep guard).
const sz SIGNATURE_BASE64URL_LENGTH = 43;

// The cookie configuration of the session family: name and attributes as
// parameters. An empty pathText or sameSiteText omits that attribute; the
// two flags turn HttpOnly / Secure off. The default door below spells the
// frozen wire: "auth", Path=/, HttpOnly, SameSite=Lax, both flags on.
struct SessionCookieOptions
{
    String nameText;
    String pathText;
    String sameSiteText;
    bool isHttpOnly;
    bool isSecure;
}

/* The DEFAULT cookie options — the byte-exact wire the library was carved
   from. A caller reshapes what it needs: an options value is a plain struct
   (designate-init a field, e.g. `.isSecure = false` behind TLS-terminating
   development), and every door below takes it whole. */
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

// The signing keys. The key material is a secret: disposeTheTokenKeys wipes
// it. The heap key copy is the eternal-lifetime rule of this type.
struct TokenKeys
{
    char[] keyBytes;
}

// One checked session: which client it names and the epoch it was minted at.
struct Session
{
    long clientId;
    long epoch;
}

/* --- keys ------------------------------------------------------------------- */

/* Copies the signing key text into the key bytes the token functions use —
   the stdlib String.copy door, an eternal-lifetime heap twin of the C heap
   copy (C3 slices assign by rebinding, so an owned copy must ride the
   allocator). An empty key text is a valid (empty) HMAC key, like the C ""
   twin. */
fn TokenKeys* createTheTokenKeys(String keyText)
{
    TokenKeys* tokenKeys = mem::new(TokenKeys);
    if (keyText.len > 0)
    {
        tokenKeys.keyBytes = keyText.copy(mem);
    }
    return tokenKeys;
}

/* Zeroes the key bytes (mem::zero_volatile — the sodium_memzero wipe door on
   key material) and frees the keys; accepts a null pointer. The dispose
   order is the ownership rule: bytes first, struct second. */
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

/* --- signing ---------------------------------------------------------------- */

/* Appends the unpadded base64url HMAC-SHA-256 signature of one payload text
   to the caller's DString — the ONE signing step every HMAC token of the
   family shares (the session token below, the anonymous session beside it,
   any webhook or feed token a caller mints with the same keys). The buffer
   is NOT cleared first; a caller wanting a fresh answer starts an empty
   one. The key bytes ride whatever TokenKeys signs the family. */
fn void signThePayloadIntoTheBuffer(TokenKeys* tokenKeys, String tokenPayloadText, DString* signatureBuffer)
{
    if (tokenKeys == null || signatureBuffer == null)
    {
        return;
    }
    char[32] signatureBytes = hmacSha256(tokenKeys.keyBytes[..], tokenPayloadText);
    signatureBuffer.append(base64::tencode(signatureBytes[..], base64::NO_PAD, &base64::URL));
}

/* The constant-time compare of one presented signature-bearing token against
   the expected text — equal lengths required, then the constant-time walk
   of the auth module (CONTRACT: timing parity). False for anything of a
   different length. */
fn bool checkIfTheTokenTextMatchesInConstantTime(String presentedTokenText, String expectedTokenText)
{
    if (presentedTokenText.len != expectedTokenText.len)
    {
        return false;
    }
    return compareTheBytesInConstantTime(presentedTokenText, expectedTokenText);
}

/* The webhook-signature door: HMAC-SHA-256 over one manifest text with a
   secret, lowercase hex, and the constant-time compare against the received
   signature — false on empty texts or a length mismatch (the one crypto
   home every outbound webhook verification of the family shares). The
   streaming init/update/final of a C twin built the same single message the
   std hash answers in one shot (probe-pinned). */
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

/* Signs one session token (HMAC-SHA-256, unpadded base64url) for one client
   and epoch; the expiry is now + the frozen default lifetime. The text rides
   the pool. Null when the keys are missing or the signature would ship
   short (the sweep guard). */
fn String? createTheSessionToken(TokenKeys* tokenKeys, long clientId, long epoch)
{
    if (tokenKeys == null)
    {
        return TOKEN_REFUSED~;
    }
    long expirySeconds = getTheCurrentTime() + SESSION_TOKEN_LIFETIME_SECONDS;
    String tokenPayloadText = string::tformat("v1.%d.%d.%d", clientId, epoch, expirySeconds);
    DString signatureBuilder;
    signatureBuilder.tinit(); // the temp pool, exactly the pem.c3 builder shape
    signThePayloadIntoTheBuffer(tokenKeys, tokenPayloadText, &signatureBuilder);
    String signatureText = signatureBuilder.str_view();
    if (signatureText.len != SIGNATURE_BASE64URL_LENGTH)
    {
        return TOKEN_REFUSED~; // refuse the token instead of shipping a shortened signature
    }
    return string::tformat("%s.%s", tokenPayloadText, signatureText);
}

/* --- checking --------------------------------------------------------------- */

/* Splits on dots through the one split door of the auth module (password.c3):
   borrowed spans, the trailing-empty part after a trailing dot included, and
   the count CONTINUES past the span capacity — which is how
   checkTheSessionToken rejects shapes with too many parts. lastDotPosition
   (the payload/signature boundary) is derived from the last stored part for
   the shapes that reach it: the caller rejects every partCount outside {4, 5}
   BEFORE reading lastDotPosition, so an over-capacity shape (6+ segments,
   where the last dot sits past the stored window and cannot be derived) never
   consumes the answer — the fail-closed gate order is load-bearing, and
   lastDotPosition stays 0 as the unreachable placeholder. */
struct TokenParts
{
    String[SESSION_TOKEN_PART_MAXIMUM_COUNT] partSpans;
    sz partCount;
    sz lastDotPosition;
}

fn void splitTheTokenIntoParts(String tokenText, TokenParts* outParts)
{
    outParts.partCount = splitTheTextIntoSpansOnTheByte(tokenText, '.', outParts.partSpans[..]);
    outParts.lastDotPosition = 0;
    if (outParts.partCount > 1 && outParts.partCount <= SESSION_TOKEN_PART_MAXIMUM_COUNT)
    {
        outParts.lastDotPosition = tokenText.len - outParts.partSpans[outParts.partCount - 1].len - 1;
    }
}

/* Rust str::parse::<i64> behind the one span door: the empty span, a lone
   sign, any stray byte, and every out-of-range value refuse; i64::MIN is
   accepted exactly (the magnitude ceiling for the negative arm is
   (ulong)long::min — 2^63 itself). CONTRACT: byte-level is the exact
   overflow ladder — the accumulate ceiling (ulong::max - digit) / 10
   subsumes any byte-count cap (any digit run beyond ulong overflows the
   guard and refuses), and the i64::MIN wrap is the spelling the std
   parsers do not promise. */
fn bool readTheWholeNumberFromTheSpan(String numberSpan, long* outNumber)
{
    if (numberSpan.len == 0)
    {
        return false;
    }
    sz startIndex = 0;
    bool isNegative = false;
    if (numberSpan[0] == '+' || numberSpan[0] == '-')
    {
        isNegative = numberSpan[0] == '-';
        startIndex = 1;
        if (numberSpan.len == 1)
        {
            return false; // a lone sign is never a number
        }
    }
    ulong magnitude = 0;
    foreach (char character : numberSpan[startIndex..])
    {
        if (character < '0' || character > '9')
        {
            return false;
        }
        ulong digitValue = (ulong)(character - '0');
        if (magnitude > (ulong::max - digitValue) / 10)
        {
            return false;
        }
        magnitude = magnitude * 10 + digitValue;
    }
    if (isNegative)
    {
        if (magnitude > (ulong)long::min)
        {
            return false;
        }
        /* The wrap is the exact i64::MIN spelling: magnitude 2^63 (allowed)
           wraps to the most negative long under the truncating cast. */
        *outNumber = (long)((ulong)0 - magnitude);
        return true;
    }
    if (magnitude > (ulong)long::max)
    {
        return false;
    }
    *outNumber = (long)magnitude;
    return true;
}

/* Constant-time signature comparison; differing lengths fail like ct_eq.
   CONTRACT: the payload is verified as its exact byte span of the token,
   the text before the last dot, which equals what the wire engine
   reassembled from the parsed parts. The capacity refusal is the
   hostile-shape guard (a payload at or beyond the 96-byte budget never
   signs). */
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

/* Checks one token shape in constant time and gives back the session when
   the signature holds and the token has not expired. The legacy/epoch shape
   rules and their order are the frozen token contract: "v1" first, then
   exactly 4 parts (legacy, epoch 0) or 5 parts (epoch shape), then the
   signature over the payload span, then expiry (now >= expiry is expired —
   an expiry of exactly the current second refuses), then client id, then
   epoch. */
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

    /* The legacy shape v1.{clientId}.{expiry}.{signature} rides at epoch 0. */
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

/* --- cookies ---------------------------------------------------------------- */

/* The cookie attribute order (name, Path, HttpOnly, SameSite, Max-Age,
   Secure last) is the response contract — one pool format. An empty pathText
   or sameSiteText omits its attribute; the flags omit theirs. */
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

/* Builds the Set-Cookie text for a new session (Max-Age = the frozen
   default lifetime). */
fn String createTheSessionCookie(String tokenText, SessionCookieOptions cookieOptions)
{
    return writeTheCookieHeaderText(tokenText, SESSION_TOKEN_LIFETIME_SECONDS, cookieOptions);
}

/* Builds the Set-Cookie text that clears the session on logout (the expired
   twin: empty token, Max-Age=0). */
fn String createTheExpiredSessionCookie(SessionCookieOptions cookieOptions)
{
    return writeTheCookieHeaderText("", 0, cookieOptions);
}

/* --- request extraction (cookie first, then Bearer) -------------------------- */

/* The extraction mechanics ride with the token story: they carry no
   database and no session particulars — the caller hands the header VALUES
   and the cookie name it configured. */

/* Reads one cookie pair of the form "<name>=<value>" off the Cookie header
   text; the pair is trimmed on both ends (pair.trim() — the six ASCII
   whitespace bytes), the value is taken as written after the prefix, and an
   empty value does not count. CONTRACT: byte-level walk with bounds — the
   matched value is copied into destinationText (NUL-terminated, the C
   char* + capacity twin) and answered as a slice of it; null when no pair
   matched or the value would not fit (a hostile oversized cookie never
   authenticates). The ';' pair walk keeps the first-match return — a
   count-and-spans pass would store every pair only to discard them. */
fn String? readTheTokenFromTheCookieText(String cookieHeaderText, String cookieNameText, char[] destinationText)
{
    sz nameByteCount = cookieNameText.len;
    sz pairStartIndex = 0;
    for (sz positionIndex = 0; positionIndex <= cookieHeaderText.len; positionIndex++)
    {
        if (positionIndex != cookieHeaderText.len && cookieHeaderText[positionIndex] != ';')
        {
            continue;
        }
        /* a[i:n] is START + LENGTH (the end-index trap the build pinned):
           the pair covering [pairStartIndex, positionIndex) is
           positionIndex - pairStartIndex elements. */
        String cookiePairText = cookieHeaderText[pairStartIndex:positionIndex - pairStartIndex].trim();
        if (cookiePairText.len > nameByteCount + 1
            && cookiePairText[nameByteCount] == '='
            && cookiePairText[:nameByteCount] == cookieNameText)
        {
            String cookieValueText = cookiePairText[nameByteCount + 1..];
            if (cookieValueText.len >= destinationText.len)
            {
                return TOKEN_REFUSED~; // a hostile oversized cookie never authenticates
            }
            foreach (byteIndex, char valueByte : cookieValueText)
            {
                destinationText[byteIndex] = valueByte;
            }
            destinationText[cookieValueText.len] = '\0';
            return (String)destinationText[:cookieValueText.len];
        }
        pairStartIndex = positionIndex + 1;
    }
    return TOKEN_REFUSED~;
}

/* Reads the Bearer token off the Authorization header text: the
   case-insensitive "Bearer " prefix, then the post-prefix span trimmed on
   both ends. Null for a bare "Bearer ", a blank value, or an oversized one.
   CONTRACT: byte-level bounds — the length guard keeps a bare "Bearer "
   (nothing after the prefix) and every shorter shape out, and the value is
   copied NUL-terminated into the caller's bounded destination (the C
   char* + capacity twin; a hostile oversized value refuses). */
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
    foreach (byteIndex, char tokenByte : tokenText)
    {
        destinationText[byteIndex] = tokenByte;
    }
    destinationText[tokenText.len] = '\0';
    return (String)destinationText[:tokenText.len];
}

/* The ASCII-case fold of the Bearer prefix door: exactly A-Z against a-z,
   byte for byte (the C checkIfTheTextStartsWithIgnoringCase twin). The walk
   rides the stdlib compare_to_ignore_case over the prefix span: that door
   folds ASCII-only (to_upper, non-letters ride unchanged), and both folds
   partition the bytes identically — two bytes fold together under one fold
   exactly when they fold together under the other — so the prefix answer is
   the same for every header byte the wire can carry. */
fn bool checkIfTheTextStartsWithIgnoringCase(String text, String prefixText)
{
    if (text.len < prefixText.len)
    {
        return false;
    }
    return text[:prefixText.len].compare_to_ignore_case(prefixText) == 0;
}

/* The cookie-first-then-Bearer extraction of one session token off the
   request headers: the Cookie header first, the Authorization header
   second. Null when neither header carries a token. */
fn String? readTheTokenTextFromTheHeaderValues(String cookieHeaderText, String authorizationHeaderText, String cookieNameText, char[] destinationText)
{
    if (cookieHeaderText.len > 0)
    {
        String? cookieTokenMaybe = readTheTokenFromTheCookieText(cookieHeaderText, cookieNameText, destinationText);
        if (@ok(cookieTokenMaybe))
        {
            return cookieTokenMaybe!!;
        }
    }
    if (authorizationHeaderText.len == 0)
    {
        return TOKEN_REFUSED~;
    }
    return readTheTokenFromTheAuthorizationText(authorizationHeaderText, destinationText);
}
