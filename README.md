# auth_c3

Self-contained authentication and cryptographic primitives for [C3](https://c3-lang.org) (`0.8.x`): Argon2id password hashing/verification, HMAC-SHA256 session tokens, HttpOnly session cookies, short-lived anonymous sessions, password-reset envelopes, and constant-time comparisons.

- **Zero external dependencies**: Uses only the C3 standard library (`std::crypto::argon2`, `std::crypto::entropy`, `std::hash::hmac`, `std::hash::sha256`, `std::encoding::{base64, hex}`, `std::time`). No OpenSSL or libsodium required.
- **Constant-time verification**: All HMAC signatures, digests, and tokens are compared without early exits (`crypto::safe_compare`).
- **Fail-closed parsing**: Every malformed shape, expired timestamp, wrong key, or non-canonical Base64 padding fails safely with false/refusal faults (`TOKEN_REFUSED`, `SESSION_REFUSED`, `PASSWORD_REFUSED`).
- **Lean 4 formally verified**: Parser invariants and envelope state machines are backed by 190 public (279 total) Lean 4 theorems and 2,663 conformance vectors ([`proofs/`](./proofs/README.md)).

---

## Download & Install

### Option A — Add to your C3 project (prebuilt `.c3l` package)

Download [`auth_c3.c3l`](https://github.com/enriquesouza/auth_c3/releases/download/v0.1.0/auth_c3.c3l) into your project's `lib/` folder:

```sh
mkdir -p lib
curl -fSL https://github.com/enriquesouza/auth_c3/releases/download/v0.1.0/auth_c3.c3l -o lib/auth_c3.c3l
```

Register `lib/` and `"auth_c3"` in your `project.json`:

```json
{
  "dependency-search-paths": [ "lib" ],
  "dependencies": [ "auth_c3" ]
}
```

Then `import foundation::auth;` in your C3 modules.

### Option B — Build from source

```sh
git clone https://github.com/enriquesouza/auth_c3
cd auth_c3

c3c build            # Outputs build/auth_c3.c3l
c3c test             # Runs all 27 tests (self-contained, no DB or network)
c3c benchmark bench  # Runs -O3 native benchmarks
```

---

## Quick Start

```c3
module example;

import foundation::auth;
import std::io;

fn void main()
{
	TokenKeys* keys = auth::create_the_token_keys("replace-with-32-plus-byte-signing-secret");
	if (keys == null)
	{
		return;
	}
	// Zeros key memory with mem::zero_volatile before freeing
	defer auth::dispose_the_token_keys(keys);

	@pool()
	{
		// 1. Hash and verify a password (Argon2id PHC)
		String? stored_hash = auth::create_the_password_hash("correct-horse-battery-staple");
		if (try hash_text = stored_hash)
		{
			PasswordVerdict verdict = auth::check_the_password("correct-horse-battery-staple", hash_text);
			if (verdict.current_matches)
			{
				// 2. Issue and verify an HMAC-SHA256 session token
				if (try token = auth::create_the_session_token(keys, 42, 1))
				{
					Session session;
					if (auth::check_the_session_token(keys, token, &session))
					{
						io::printfn("Authenticated client_id=%d token_version=%d", session.client_id, session.token_version);
					}
				}
			}
		}
	};
}
```

---

## Implementation Examples

### 1. Password verification with automatic hash migration

`check_the_password` returns a `PasswordVerdict { bool current_matches; bool needs_migration; }`, supporting current PHC hashes, legacy padded hashes, time-limited temporary wrappers (`tmp:`), reset envelopes (`rst:`), and locked accounts (`!locked$`):

```c3
PasswordVerdict verdict = auth::check_the_password(submitted_password, user.password_hash);
if (!verdict.current_matches)
{
	// Reject login (never inspect which check failed)
	return;
}
if (verdict.needs_migration)
{
	// Re-hash using current Argon2id parameters (m=19456, t=2, p=1) and persist
	if (try upgraded_hash = auth::create_the_password_hash(submitted_password))
	{
		save_new_hash(user.id, upgraded_hash);
	}
}
```

| Stored Format | Shape | `needs_migration` on match |
| --- | --- | --- |
| Current PHC | `$argon2id$v=19$m=19456,t=2,p=1$<salt>$<tag>` | `false` (or `true` if `m`/`t` below current cost) |
| Legacy hash | `argon2id$m=…,t=…,p=1$<padded-salt>$<padded-tag>` | `true` |
| Temporary password | `tmp:<unix-deadline>:<inner-hash>` (nestable) | Inherits inner verdict |
| Locked sentinel | `!locked$...` | Always refused (`current_matches = false`) |

### 2. HTTP session cookies & header extraction

`auth_c3` formats `HttpOnly; SameSite=Lax` cookies (`Max-Age=604800`, adding `; Secure` when `is_development == false`) and parses session tokens from either `Cookie` (`auth=...`) or `Authorization: Bearer ...` headers:

```c3
// Issuing a Set-Cookie value
bool is_dev = false;
String set_cookie_value = auth::create_the_session_cookie(token, is_dev);
// "auth=<token>; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure"

// Logging out / clearing cookie
String clear_cookie_value = auth::create_the_expired_session_cookie(is_dev);

// Extracting token on an incoming request (checks cookie first, then bearer)
char[auth::SESSION_TOKEN_MAXIMUM_TEXT_BYTES] token_buf;
if (try presented = auth::read_the_token_text_from_the_header_values(cookie_hdr, auth_hdr, token_buf[..]))
{
	Session session;
	if (auth::check_the_session_token(keys, presented, &session))
	{
		// session.client_id and session.token_version are valid and unexpired
	}
}
```

### 3. Short-lived anonymous sessions (300 s TTL)

Issue signed guest tokens containing a random UUID v4 identifier (`36` chars) and ready-to-send JSON response payload:

```c3
IssuedAnonymousSession issued;
if (auth::create_the_anonymous_session(keys, &issued))
{
	DString json_body;
	json_body.tinit();
	auth::write_the_anonymous_session_body_to_the_buffer(&issued, &json_body);
	// Writes: {"token":"<base64url>.<sig>","expires_in":300}
	// Use issued.anonymous_id, issued.expires_at_seconds, and json_body.str_view()
}
```

### 4. Password reset links & HMAC webhook verification

```c3
// Create and store a password-reset envelope in the user's record
if (try secret = auth::create_the_reset_link_secret()) // 64 lowercase hex chars (32 random bytes)
{
	long deadline = auth::get_the_current_time() + 1800; // Valid for 30 minutes
	String stored_envelope = auth::sign_the_reset_link_secret(deadline, secret);
	// Send `secret` via email; store only `stored_envelope` ("rst:<deadline>:<sha256-hex>")

	// Later when user submits `secret`:
	if (auth::check_if_the_reset_link_secret_matches(stored_envelope, secret))
	{
		// Secret matches and deadline has not passed
	}
}

// Webhook HMAC-SHA256 verification (hex signature vs secret)
bool valid_webhook = auth::check_if_the_hmac_signature_text_matches(payload_manifest, header_hex_sig, webhook_secret);
```

---

## Security & Memory Model

- **Request/temp arena**: Functions returning `String` allocate inside `@pool()` (`tmem`).
- **Heap keys**: `TokenKeys` is the single heap-allocated handle; `dispose_the_token_keys` scrubs key bytes using `mem::zero_volatile` before freeing.
- **No implicit globals**: Signing secrets, deadlines, and client IDs are passed explicitly.

---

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

---

## Formal Verification

Constant-time comparison symmetry/transitivity, canonical Base64 decoding, Argon2id PHC/legacy parameter grammar, token expiry/tamper refusal, and reset-envelope verification are formally proven in Lean 4 (`v4.36.0`, core Lean only, `0 sorry` / `0 axiom`) with **190 public (279 total) theorems** and **2,663 conformance vectors** in [`proofs/`](./proofs/README.md):

```sh
cd proofs && lake build && lake exe gen_vectors
```

---

## License

MIT — see [LICENSE](./LICENSE).
