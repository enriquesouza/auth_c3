# auth_c3

Credential mechanics for [C3](https://c3-lang.org): HMAC session tokens, anonymous-session issuance, and Argon2id password hashing/verification.

Pure stdlib — `std::crypto::argon2`, `std::crypto::entropy`, `std::hash::hmac{Sha256, 32, 64}`, `std::hash::sha256`, `std::encoding::{base64, hex}`, `std::time`. No C libraries, no dependencies.

The package is `auth_c3.c3l`; the module stays `foundation::auth`. Keys and configuration travel as parameters — the library carries no environment, no request type, no storage and no domain concepts. Every identifier a token carries (`clientId`, `epoch`, the anonymous id) is opaque to these engines: they sign what they are given and answer what they read back.

## Doors

```c3
import foundation::auth;

@pool()
{
    TokenKeys* keys = createTheTokenKeys(keyText);        // heap copy; zeroed on dispose

    // passwords
    String? hashText = createThePasswordHash(passwordText);
    PasswordVerdict verdict = checkThePassword(presentedText, storedText);
    if (verdict.currentMatches && verdict.needsMigration) { /* rehash */ }

    // session tokens
    String? tokenText = createTheSessionToken(keys, clientId, epoch);
    Session session;
    if (checkTheSessionToken(keys, presentedText, &session)) { /* session.clientId / .epoch */ }

    // anonymous sessions
    IssuedAnonymousSession issued;
    if (createTheAnonymousSession(keys, &issued)) { /* issued.token, .anonymousId, .expiresAtSeconds */ }

    disposeTheTokenKeys(keys);
};
```

Answers ride the caller's `@pool()` — request-scoped memory dies with the scope in one bulk release. The keys are the exception: `createTheTokenKeys` heap-copies them for a longer lifetime, and `disposeTheTokenKeys` zeroes the bytes (`mem::zero_volatile`) before freeing.

## Session tokens

```
v1.{clientId}.{epoch}.{expiry}.{hmac-sha256-base64url}
```

Signed with the `TokenKeys` bytes (HMAC-SHA-256, unpadded base64url, 43 characters). The signature length is enforced on sign — a truncated tail never ships — and verification compares in constant time. `checkTheSessionToken` refuses tampered signatures and payloads, expired tokens (an expiry of exactly now is expired), the wrong key, and every malformed shape; the whole token is capped at 256 bytes and 5 parts. Legacy 4-part tokens (`v1.{clientId}.{expiry}.{signature}`, no epoch field) verify at epoch 0 during the compatibility window.

Cookies are the frozen wire, with `Secure` as the only parameter:

```c3
String cookie = createTheSessionCookie(tokenText, isDevelopment);
// auth=<token>; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800[; Secure]
String expired = createTheExpiredSessionCookie(isDevelopment);
// auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0[; Secure]
```

`readTheTokenTextFromTheHeaderValues(cookieHeaderText, authorizationHeaderText, destination)` reads header values, never a request type: the `auth=` Cookie pair first, then `Authorization: Bearer …` (prefix compared case-insensitively). The token is copied NUL-terminated into the caller's bounded destination; an oversized or absent value answers the `TOKEN_REFUSED` fault. `readTheTokenFromTheCookie` and `readTheTokenFromTheAuthorization` are the single-header doors.

`checkIfTheTokenTextMatchesInConstantTime` is the generic constant-time text door, and `checkIfTheHmacSignatureTextMatches(manifest, receivedSignatureHex, secret)` is the webhook-style door: hex HMAC-SHA-256 over a manifest, compared in constant time. `signThePayloadIntoTheBuffer` appends the base64url signature of any payload.

## Anonymous sessions

```c3
IssuedAnonymousSession issued;
if (createTheAnonymousSession(keys, &issued))
{
    // issued.anonymousId      — UUID v4 text, 36 bytes, lowercase hex
    // issued.issuedAtSeconds  — now
    // issued.expiresAtSeconds — now + 300
    // issued.token            — base64url(payload) "." base64url(signature)
}

DString body;
body.tinit();
writeTheAnonymousSessionBodyToTheBuffer(&issued, &body);
// {"token":"…","expires_in":300}
```

The payload is the JSON byte stream in declaration order — `{"anonymous_id":"…","issued_at":…,"expires_at":…}` — signed with the same `TokenKeys` as a session token. The lifetime is 300 seconds (`ANONYMOUS_SESSION_LIFETIME_SECONDS`) and the response body spells it as `expires_in`. `generateTheAnonymousIdentifier()` answers the 36-byte UUID v4 text (version nibble `4`, variant `8`/`9`/`a`/`b`), or `SESSION_REFUSED` when entropy fails. The module only issues — verification and gating live above it.

## Passwords

`createThePasswordHash` writes the current PHC format:

```
$argon2id$v=19$m=19456,t=2,p=1$<salt-22>$<tag-43>
```

Argon2id v=0x13, m=19456 KiB, t=2, p=1, a fresh random 16-byte salt per hash, a 32-byte tag, unpadded standard base64 parts.

`checkThePassword` answers a `PasswordVerdict` (`currentMatches` + `needsMigration`) for every stored shape, in the frozen order — envelopes, blank checks, lock sentinel, PHC, legacy, fail closed:

| shape | spelling |
|---|---|
| current PHC hash | `$argon2id$v=19$m=…,t=…,p=1$<salt>$<tag>` (unpadded base64) |
| legacy hash | `argon2id$m=…,t=…,p=1$<salt>$<tag>` (padded canonical base64) |
| temporary envelope | `tmp:<deadline>:<inner>` — nestable; every peel checks its own deadline |
| reset-link envelope | `rst:<deadline>:<sha256-hex>` |
| lock sentinel | `!locked$…` — refuses everything |

- The m/t/p triple rides inside each stored hash; verification never consults configuration. `p` must be 1, `m` at least 8, `t` at least 1. A PHC hash below the current cost answers `needsMigration` on a match.
- The legacy shape always answers `needsMigration` — rehash it on the next successful login.
- The base64 decode of stored fields is a dual-mode decoder: unpadded PHC mode and padded legacy mode, both refusing non-zero trailing bits, data after padding, and non-canonical padding. Everything else fails closed.
- Digit caps are the grammar: an 18-digit deadline ceiling, 9-digit parameters. A nineteen-digit run of leading zeros is refused by the digit count, not the value.
- Signatures and digests compare through one constant-time diff-accumulate walk (no early exit; nothing leaks but the public length).

Reset links are the same module's sealed envelope: `createTheResetLinkSecret()` answers 64 lowercase hex characters (32 random bytes), `signTheResetLinkSecret(deadlineUnixSeconds, secret)` writes `rst:<deadline>:<sha256 hex>`, and `checkIfTheResetLinkSecretMatches(envelope, secret)` enforces the deadline and compares the digest in constant time. The secret itself never rides the envelope.

## Laws

- **Constant time** for every secret comparison — no early exit.
- **Fail closed**: every malformed shape answers `false` or a failed verdict; refusals ride the optionals as `TOKEN_REFUSED`, `SESSION_REFUSED` and `PASSWORD_REFUSED`.
- **No hidden state**: keys and secrets are parameters; the only allocation that outlives the caller is `TokenKeys`, and disposing it zeroes the bytes first.
- **No business rules**: the engines do not know what a client, an epoch or an anonymous id means; callers decide.

## Build

```sh
c3c build   # build/auth_c3.c3l — the source-lib package to depend on
c3c test    # 29 tests, self-contained, no network, no database
```

Depend on it the way any `.c3l` is consumed: put `auth_c3.c3l` on a `dependency-search-paths` entry, list `auth_c3` under `dependencies`, then `import foundation::auth;`.

Compiled and tested with c3c 0.8.x.

## File map

**`src/token.c3`** — `TokenKeys`, `Session`, `createTheTokenKeys`, `disposeTheTokenKeys`, `createTheSessionToken`, `checkTheSessionToken`, `createTheSessionCookie`, `createTheExpiredSessionCookie`, `writeTheCookieHeader`, `readTheTokenFromTheCookie`, `readTheTokenFromTheAuthorization`, `readTheTokenTextFromTheHeaderValues`, `checkIfTheTokenTextMatchesInConstantTime`, `checkIfTheHmacSignatureTextMatches`, `signThePayloadIntoTheBuffer`, `readTheWholeNumberFromTheSpan`, `splitTheTokenIntoParts`, `checkIfTheSignatureMatches`, `checkIfTheTextStartsWithIgnoringCase`; constants `SESSION_TOKEN_LIFETIME_SECONDS` (604800), `SESSION_TOKEN_MAXIMUM_TEXT_BYTES` (256), `SESSION_TOKEN_PART_MAXIMUM_COUNT` (5), `SESSION_COOKIE_NAME_TEXT` (`auth`), `ACTOR_BEARER_PREFIX_TEXT` (`Bearer `), `ACTOR_COOKIE_NAME_EQUALS_TEXT` (`auth=`), `SIGNATURE_BASE64URL_LENGTH` (43); fault `TOKEN_REFUSED`.

**`src/anonymous_session.c3`** — `IssuedAnonymousSession`, `createTheAnonymousSession`, `generateTheAnonymousIdentifier`, `writeTheAnonymousSessionBodyToTheBuffer`; constants `ANONYMOUS_SESSION_LIFETIME_SECONDS` (300), `ANONYMOUS_SESSION_TOKEN_KEY_TEXT` (`token`), `ANONYMOUS_SESSION_EXPIRES_IN_KEY_TEXT` (`expires_in`); fault `SESSION_REFUSED`.

**`src/password.c3`** — `PasswordVerdict`, `checkThePassword`, `createThePasswordHash`, `createTheResetLinkSecret`, `signTheResetLinkSecret`, `checkIfTheResetLinkSecretMatches`; Argon2 constants, the `!locked$` / `tmp:` / `rst:` prefixes and the PHC prefix; the shared text/byte doors `getTheCurrentTime`, `fillTheRandomBytes`, `compareTheBytesInConstantTime`, `splitTheTextIntoSpansOnTheByte`, `readTheCappedDigitNumberFromTheSpan`; fault `PASSWORD_REFUSED`.