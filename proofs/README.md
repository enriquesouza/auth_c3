# Formal Verification of `auth_c3` (`AuthSpec`, Lean 4 `v4.36.0`)

Because C3 has no Aeneas translator, `AuthSpec` verifies `auth_c3` in **core Lean 4 `v4.36.0`** (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `partial def` in anything a theorem mentions) through a four-stage pipeline:

1. **Byte-level executable model**: Each `auth_c3` parsing, encoding, formatting, cryptographic-glue, and comparison rule is modeled over `List UInt8` / `Int` / `Nat` matching C3 `0.8.6` and its standard library (`lib/std`) semantics.
2. **Loop-independent declarative spec & proofs**: Non-circular relational/inductive specs (`LastValidSegmentSpec`, `ValidArgon2VerificationInputs`, `ReadCookieRelSpec`, `ReadHeaderValuesRelSpec`, `WholeNumberSpec`, `IsCanonicalSignedDec`, `WriteCookieHeaderSpec`, `AnonymousSessionBodySpec`, `safeCompareTrace`/`safeCompareSteps`) capture the security invariants independently of the executable loops, and Lean theorems prove soundness, completeness, bounds, injectivity, full-scan access traces, and non-malleability.
3. **Conformance vector generation**: `GenVectors` (`lake exe gen_vectors`) emits deterministic C3 test suites (`../test/lean_*_conformance_test.c3`) combining adversarial edge cases and bounded exhaustive enumerations against `sha256`, `hmacSha256`, `hexEncode`, and Base64 URL/standard codecs.
4. **C3 execution & CI parity**: `c3c test` executes all pre-existing unit tests alongside all generated conformance tables (plus dynamic wall-clock `now == deadline` / `now - 1 == deadline` boundary assertions in `lean_passwordenvelope_conformance_test.c3`).

## Modules (`proofs/AuthSpec/*.lean`)

| Module | Functions Modeled | Public Theorems (`total` incl. `private`) | Generated Vectors | Key Guarantees |
| --- | --- | --- | --- | --- |
| `Crypto.lean` | `sha256`, `hmacSha256`, `hexNibble`, `hexEncode`, `isLowerHexByte` | 5 (5) | — (used by `PasswordEnvelope` & `TokenText`) | Exact FIPS 180-4 SHA-256 & RFC 2104 HMAC-SHA-256 lengths (`32` bytes), `hexEncode` length (`2 * n`), lowercase hex output invariant (`0–9a–f` only). |
| `Base64AndCompare.lean` | `compareTheBytesInConstantTime`, `safeCompareTrace`, `safeCompareSteps`, `decodeTheBase64Span`, `canonicalEncodeWith`, `decodeLen`, `encodeLen`, `standardEncode`/`urlEncode` | 50 (78) | 1,124 (3 tables) | Full-scan non-short-circuiting index trace over equal-length buffers (`safeCompareSteps` visits every `0 ≤ i < len` regardless of NUL or mismatch position); exact `==` iff for `compare_the_bytes_in_constant_time`; URL & standard Base64 roundtrip/injectivity, canonical non-zero pad-bit rejection, `encodeLen` / `decode_len` destination ceiling bounds, `tencode(32B, NO_PAD, &URL).length = 43`, cookie/JSON byte safety of Base64URL output. |
| `PasswordEnvelope.lean` | `readCappedDigitNumber`, `readDeadlineNumber`, `readOneParameterSegment`, `readArgon2Parameters`, `checkArgon2Parameters`, `peelTemporaryEnvelopes`, `parsePhcEnvelope`, `parseLegacyEnvelope`, `classifyPasswordEnvelope`, `formatResetLinkEnvelope`, `parseResetLinkEnvelope`, `checkResetLinkEnvelopeStructure`, `checkResetLinkSecretMatches`, `checkArgon2VerificationPreconditions` | 63 (75) | 848 (8 tables) | Last-valid-segment declarative spec for Argon2 parameters; exact 3-fault flag characterization (`unknownSegmentSeen`, `unknownNameSeen`, `knownValueWasInvalid`); `ValidArgon2VerificationInputs` preconditions (`m >= 8`, `t >= 1`, `p == 1`, 16B salt, 16B/32B..96B tag, canonical Base64); strict PHC injectivity; universal rejection of non-digit/overlong digits and empty secrets; reset-link expiration (`now > d` rejected, `now == d` accepted) & collision-resistant deadline/secret non-forgery; exact `!locked$` / nested `tmp:` envelope dispatch. |
| `TokenText.lean` | `startsWithIgnoreCase`, `splitTokenIntoParts`, `readWholeNumberFromSpan`, `readTokenFromCookie`, `readTokenFromAuthorization`, `readTokenTextFromHeaderValues`, `writeCookieHeader`, `createSessionCookie`, `createExpiredSessionCookie`, `writeAnonymousSessionBody`, `writeAnonymousSessionBodyToBuffer`, `*IntoBuffer`, `checkTokenTextMatchesConstantTime`, `checkHmacSignatureTextMatches`, `signPayload`, `checkSignatureMatches`, `createSessionToken`, `checkSessionToken`, `createAnonymousSession` | 72 (121) | 691 (14 tables) | Non-circular relational cookie & header-precedence specs (`ReadCookieRelSpec`, `ReadHeaderValuesRelSpec`); NUL-terminated buffer writes that leave the tail intact; canonical signed decimal uniqueness; cookie header injection safety (`;` / `CR` / `LF` / `NUL` preconditions) and JSON body boundary safety (`"` / `\` / control byte preconditions); `createSessionToken` roundtrip, `payload.length < 96`, `token.length <= 256`, `now >= expiry` rejection, legacy 4-part `token_version = 0` vs 5-part parsing, `lastDotPosition` payload non-malleability, lowercase 64-hex HMAC verification, and `createAnonymousSession` Base64URL+dot safety. |
| **Total** | — | **190 (279)** | **2,663 (25 tables)** | 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `partial def`. |

## C3 Bugs Found and Fixed (`src/password.c3`)

1. **`read_the_argon2_parameters` dead fault classification flags (`src/password.c3:224-232`)**:
   All faults from `read_one_parameter_segment` previously fell into `*out_known_value_was_invalid = true`, leaving `*out_unknown_segment_seen` and `*out_unknown_name_seen` unreachable. Fixed with a `switch (err)` dispatching `ARGON2_MISSING_SEPARATOR` and `ARGON2_UNKNOWN_PARAMETER` to their respective flags.
2. **`check_the_phc` missing empty leading slot check (`src/password.c3:268`)**:
   When called directly (bypassing `check_the_password`'s `$` prefix check), inputs such as `"junk$argon2id$v=19$m=19456,t=2,p=1$<salt>$<tag>"` split into 6 parts and skipped checking `field_slots[0].len == 0`. Fixed by requiring `field_slots[0].len != 0` to fail verification.
3. **`check_if_the_reset_link_secret_matches` accepted empty `secret` (`src/password.c3:402`)**:
   An empty `secret` (`""`) allowed verifying `rst:<deadline>:<sha256("<deadline>:")>` without any secret key material. Fixed by returning `false` when `secret.len == 0`.

### Documented Intentional / Parity Behaviors Kept Open

- **`check_the_legacy` parameter-flag discard & unconditional `needs_migration = true` (`src/password.c3:297-299`)**: Legacy hashes (`argon2id$...`) intentionally discard parameter parse flags and always set `needs_migration = true` (including on mismatch/malformed params), pinned by `test_legacy/test_camel/password_test.c3`.
- **Leading zeros in `read_the_capped_digit_number_from_the_span` (`src/password.c3:66-85`) & unbounded nested `tmp:` peeling (`src/password.c3:313-336`)**: Both leading zeros up to the cap (`"tmp:0000000000000000001:x"`) and arbitrarily nested `tmp:<deadline>:` prefixes are kept for parity with legacy tests; `check_if_the_reset_link_secret_matches` still hashes canonical `%d:%s`, creating leading-zero alias envelopes (`rst:0<deadline>:<sig>`).
- **Exact expiry inequality difference**: `peel_the_temporary_envelopes` / `check_if_the_reset_link_secret_matches` reject `now > deadline` (accepting `now == deadline`), whereas `check_the_session_token` rejects `now >= expiry_seconds`.
- **Cookie parsing quirks (`src/token.c3:249-277`)**: `cookie_pair.trim()` preserves leading whitespace in the token after `"auth="`, and an oversized first `"auth="` cookie causes `read_the_token_from_the_cookie` to return `false` (`read_the_token_text_from_the_header_values` then falls back to `Authorization: Bearer ...`).
- **`read_the_whole_number_from_the_span` signedness & `sign_the_reset_link_secret` formatting**: `read_the_whole_number_from_the_span` accepts `+`, `-`, and leading zeros (including `client_id` / `token_version`); `sign_the_reset_link_secret` formats negative/`>= 19`-digit deadlines via `%d` that `check_if_the_reset_link_secret_matches` refuses.

## Reproducible Commands

From the repository root, with `lake` from an [elan](https://github.com/leanprover/elan) install on the `PATH`:

```bash
cd proofs
lake build
lake exe gen_vectors
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|partial)\b' AuthSpec
grep -c '^theorem\|^lemma' AuthSpec/*.lean
cd .. && c3c build && c3c test
```

`lake exe gen_vectors` rewrites `../test/lean_*_conformance_test.c3`; a second run leaves them unchanged.
