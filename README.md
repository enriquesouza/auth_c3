# auth_c3

Credential mechanics for [C3](https://c3-lang.org): HMAC session tokens, anonymous-session issuance, and Argon2id password hashing/verification.

Pure stdlib — `std::crypto::argon2`, `std::crypto::entropy`, `std::hash::hmac{Sha256, 32, 64}`, `std::hash::sha256`, `std::encoding::{base64, hex}`, `std::time`. No C libraries, no dependencies.

The package is `auth_c3.c3l`; the module stays `foundation::auth`. Keys and configuration travel as parameters — the library carries no environment, no request type, no storage and no domain concepts. Every identifier a token carries (`client_id`, `token_version`, the anonymous id) is opaque to these engines: they sign what they are given and answer what they read back.

## Doors

```c3
import foundation::auth;

@pool()
{
    TokenKeys* keys = create_the_token_keys(key_text);        // heap copy; zeroed on dispose

    // passwords
    String? hash_text = create_the_password_hash(password_text);
    PasswordVerdict verdict = check_the_password(presented_text, stored_text);
    if (verdict.current_matches && verdict.needs_migration) { /* rehash */ }

    // session tokens
    String? token_text = create_the_session_token(keys, client_id, token_version);
    Session session;
    if (check_the_session_token(keys, presented_text, &session)) { /* session.client_id / .token_version */ }

    // anonymous sessions
    IssuedAnonymousSession issued;
    if (create_the_anonymous_session(keys, &issued)) { /* issued.token, .anonymous_id, .expires_at_seconds */ }

    dispose_the_token_keys(keys);
};
```

Answers ride the caller's `@pool()` — request-scoped memory dies with the scope in one bulk release. The keys are the exception: `create_the_token_keys` heap-copies them for a longer lifetime, and `dispose_the_token_keys` zeroes the bytes (`mem::zero_volatile`) before freeing.

## Session tokens

```
v1.{client_id}.{token_version}.{expiry}.{hmac-sha256-base64url}
```

Signed with the `TokenKeys` bytes (HMAC-SHA-256, unpadded base64url, 43 characters). The signature length is enforced on sign — a truncated tail never ships — and verification compares in constant time. `check_the_session_token` refuses tampered signatures and payloads, expired tokens (an expiry of exactly now is expired), the wrong key, and every malformed shape; the whole token is capped at 256 bytes and 5 parts. Legacy 4-part tokens (`v1.{client_id}.{expiry}.{signature}`, no version field) verify at `token_version = 0` during the compatibility window.

Cookies are the frozen wire, with `Secure` as the only parameter:

```c3
String cookie = create_the_session_cookie(token_text, is_development);
// auth=<token>; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800[; Secure]
String expired = create_the_expired_session_cookie(is_development);
// auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0[; Secure]
```

`read_the_token_text_from_the_header_values(cookie_header_text, authorization_header_text, destination)` reads header values, never a request type: the `auth=` Cookie pair first, then `Authorization: Bearer …` (prefix compared case-insensitively). The token is copied NUL-terminated into the caller's bounded destination; an oversized or absent value answers the `TOKEN_REFUSED` fault. `read_the_token_from_the_cookie` and `read_the_token_from_the_authorization` are the single-header doors.

`check_if_the_token_text_matches_in_constant_time` is the generic constant-time text door, and `check_if_the_hmac_signature_text_matches(manifest, received_signature_hex, secret)` is the webhook-style door: hex HMAC-SHA-256 over a manifest, compared in constant time. `sign_the_payload_into_the_buffer` appends the base64url signature of any payload.

## Anonymous sessions

```c3
IssuedAnonymousSession issued;
if (create_the_anonymous_session(keys, &issued))
{
    // issued.anonymous_id       — UUID v4 text, 36 bytes, lowercase hex
    // issued.issued_at_seconds  — now
    // issued.expires_at_seconds — now + 300
    // issued.token              — base64url(payload) "." base64url(signature)
}

DString body;
body.tinit();
write_the_anonymous_session_body_to_the_buffer(&issued, &body);
// {"token":"…","expires_in":300}
```

The payload is the JSON byte stream in declaration order — `{"anonymous_id":"…","issued_at":…,"expires_at":…}` — signed with the same `TokenKeys` as a session token. The lifetime is 300 seconds (`ANONYMOUS_SESSION_LIFETIME`) and the response body spells it as `expires_in`. `generate_the_anonymous_identifier()` answers the 36-byte UUID v4 text (version nibble `4`, variant `8`/`9`/`a`/`b`), or `SESSION_REFUSED` when entropy fails. The module only issues — verification and gating live above it.

## Passwords

`create_the_password_hash` writes the current PHC format:

```
$argon2id$v=19$m=19456,t=2,p=1$<salt-22>$<tag-43>
```

Argon2id v=0x13, m=19456 KiB, t=2, p=1, a fresh random 16-byte salt per hash, a 32-byte tag, unpadded standard base64 parts.

`check_the_password` answers a `PasswordVerdict` (`current_matches` + `needs_migration`) for every stored shape, in the frozen order — envelopes, blank checks, lock sentinel, PHC, legacy, fail closed:

| shape | spelling |
|---|---|
| current PHC hash | `$argon2id$v=19$m=…,t=…,p=1$<salt>$<tag>` (unpadded base64) |
| legacy hash | `argon2id$m=…,t=…,p=1$<salt>$<tag>` (padded canonical base64) |
| temporary envelope | `tmp:<deadline>:<inner>` — nestable; every peel checks its own deadline |
| reset-link envelope | `rst:<deadline>:<sha256-hex>` |
| lock sentinel | `!locked$…` — refuses everything |

- The m/t/p triple rides inside each stored hash; verification never consults configuration. `p` must be 1, `m` at least 8, `t` at least 1. A PHC hash below the current cost answers `needs_migration` on a match.
- The legacy shape always answers `needs_migration` — rehash it on the next successful login.
- The base64 decode of stored fields is a dual-mode decoder: unpadded PHC mode and padded legacy mode, both refusing non-zero trailing bits, data after padding, and non-canonical padding. Everything else fails closed.
- Digit caps are the grammar: an 18-digit deadline ceiling, 9-digit parameters. A nineteen-digit run of leading zeros is refused by the digit count, not the value.
- Signatures and digests compare through one constant-time diff-accumulate walk (no early exit; nothing leaks but the public length).

Reset links are the same module's sealed envelope: `create_the_reset_link_secret()` answers 64 lowercase hex characters (32 random bytes), `sign_the_reset_link_secret(deadline_unix_seconds, secret)` writes `rst:<deadline>:<sha256 hex>`, and `check_if_the_reset_link_secret_matches(envelope, secret)` enforces the deadline and compares the digest in constant time. The secret itself never rides the envelope.

## Laws

- **Constant time** for every secret comparison — no early exit.
- **Fail closed**: every malformed shape answers `false` or a failed verdict; refusals ride the optionals as `TOKEN_REFUSED`, `SESSION_REFUSED` and `PASSWORD_REFUSED`.
- **No hidden state**: keys and secrets are parameters; the only allocation that outlives the caller is `TokenKeys`, and disposing it zeroes the bytes first.
- **No business rules**: the engines do not know what a client, a token version or an anonymous id means; callers decide.

## Build & Dependencies

Zero external dependencies — `auth_c3` uses only the C3 standard library (`c3c 0.8.x`), with no C libraries, network, or database required.

```sh
c3c build          # build/auth_c3.c3l — the source-lib package to depend on
c3c test           # 27 tests (3 smoke + 24 Lean conformance tests), self-contained
c3c benchmark bench
```

Depend on it the way any `.c3l` is consumed: put `auth_c3.c3l` on a `dependency-search-paths` entry, list `auth_c3` under `dependencies`, then `import foundation::auth;`.

## Benchmarks

Measured on Apple M3 Max (16 cores, macOS arm64), `c3c 0.8.6` (LLVM 23.1.2), `-O3` (`c3c benchmark bench --benchmark-csv-report`):

| Benchmark | Iterations | Avg Latency | StdDev | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `create_session_token` | 20,000 | 1.32 us | 692 ns | ~758k ops/s |
| `verify_session_token` | 50,000 | 997 ns | 864 ns | ~1.00M ops/s |
| `constant_time_compare_64b` | 100,000 | 31 ns | 95 ns | ~32.3M ops/s |
| `verify_hmac_signature` | 50,000 | 890 ns | 514 ns | ~1.12M ops/s |
| `sign_reset_link_secret` | 20,000 | 808 ns | 729 ns | ~1.24M ops/s |
| `verify_reset_link_secret` | 20,000 | 551 ns | 942 ns | ~1.81M ops/s |
| `argon2id_hash_password` | 5 | 20.09 ms | 194.68 us | ~49.8 ops/s |
| `argon2id_verify_password` | 5 | 20.11 ms | 260.76 us | ~49.7 ops/s |

*(Argon2id latency reflects the intentional `m=19456,t=2,p=1` work factor.)*

## File map

**`src/token.c3`** — `TokenKeys`, `Session`, `create_the_token_keys`, `dispose_the_token_keys`, `create_the_session_token`, `check_the_session_token`, `create_the_session_cookie`, `create_the_expired_session_cookie`, `write_the_cookie_header`, `read_the_token_from_the_cookie`, `read_the_token_from_the_authorization`, `read_the_token_text_from_the_header_values`, `check_if_the_token_text_matches_in_constant_time`, `check_if_the_hmac_signature_text_matches`, `sign_the_payload_into_the_buffer`, `read_the_whole_number_from_the_span`, `split_the_token_into_parts`, `check_if_the_signature_matches`, `check_if_the_text_starts_with_ignoring_case`; constants `SESSION_TOKEN_LIFETIME` (`time::WEEK`), `SESSION_TOKEN_MAXIMUM_TEXT_BYTES` (256), `SESSION_TOKEN_PART_MAXIMUM_COUNT` (5), `SESSION_COOKIE_NAME_TEXT` (`auth`), `ACTOR_BEARER_PREFIX_TEXT` (`Bearer `), `ACTOR_COOKIE_NAME_EQUALS_TEXT` (`auth=`), `SIGNATURE_BASE64URL_LENGTH` (43); fault `TOKEN_REFUSED`.

**`src/anonymous_session.c3`** — `IssuedAnonymousSession`, `create_the_anonymous_session`, `generate_the_anonymous_identifier`, `write_the_anonymous_session_body_to_the_buffer`, `AnonymousSessionBodyKey`; constants `ANONYMOUS_SESSION_LIFETIME` (`300 * time::SEC`), `ANONYMOUS_SESSION_IDENTIFIER_HEX_DIGIT_COUNT` (32), `ANONYMOUS_SESSION_SIGNATURE_BASE64URL_LENGTH` (43); fault `SESSION_REFUSED`.

**`src/password.c3`** — `PasswordVerdict`, `check_the_password`, `create_the_password_hash`, `create_the_reset_link_secret`, `sign_the_reset_link_secret`, `check_if_the_reset_link_secret_matches`; Argon2 constants, `PasswordPrefix` (`!locked$` / `tmp:` / `rst:` / PHC prefix); the shared text/byte doors `get_the_current_time`, `fill_the_random_bytes`, `compare_the_bytes_in_constant_time`, `decode_the_base64_span`, `read_the_capped_digit_number_from_the_span`; fault `PASSWORD_REFUSED`.