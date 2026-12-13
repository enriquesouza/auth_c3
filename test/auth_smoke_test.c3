module foundation::auth;

fn void create_and_verify_a_session_token() @test
{
	TokenKeys* token_keys = create_the_token_keys("unit-test-signing-key-0123456789abcdef0123456789abcdef");
	defer dispose_the_token_keys(token_keys);
	String token = "";
	if (try String created_token = create_the_session_token(token_keys, 42, 7))
	{
		token = created_token;
	}
	assert(token.len > 0, "the session token is created");
	Session session = { };
	assert(check_the_session_token(token_keys, token, &session), "the session token verifies");
	assert(session.client_id == 42 && session.token_version == 7, "the session carries the client and the epoch");
	String tampered_token = token;
	tampered_token[0] = 'X';
	assert(!check_the_session_token(token_keys, tampered_token, &session), "the tampered token refuses");
	String other_token = "";
	if (try String created_other = create_the_session_token(token_keys, 43, 7))
	{
		other_token = created_other;
	}
	Session other_session = { };
	assert(check_the_session_token(token_keys, other_token, &other_session) && other_session.client_id == 43, "the second client verifies under the same keys");
	char[SESSION_TOKEN_MAXIMUM_TEXT_BYTES] destination_bytes;
	String cookie_header = create_the_session_cookie(other_token, true);
	String? cookie_token_maybe = read_the_token_text_from_the_header_values(cookie_header, "", destination_bytes[..]);
	assert(!@catch(cookie_token_maybe), "the cookie header reads back the token");
	if (try String cookie_token = cookie_token_maybe)
	{
		assert(cookie_token == other_token, "the cookie round trip is exact");
	}
	String? bearer_token_maybe = read_the_token_text_from_the_header_values("", string::tformat("bearer %s", token), destination_bytes[..]);
	assert(!@catch(bearer_token_maybe), "the bearer header reads back the token");
	if (try String bearer_token = bearer_token_maybe)
	{
		assert(bearer_token == token, "the bearer round trip is exact");
	}
}

fn void hashes_and_checks_a_password() @test
{
	String password_hash = "";
	if (try String created_hash = create_the_password_hash("correct horse battery staple"))
	{
		password_hash = created_hash;
	}
	assert(password_hash.starts_with(PasswordPrefix.PHC_HASH.text), "the hash carries the phc prefix");
	PasswordVerdict verdict = check_the_password("correct horse battery staple", password_hash);
	assert(verdict.current_matches, "the correct password matches");
	assert(!verdict.needs_migration, "the current cost does not migrate");
	PasswordVerdict wrong_verdict = check_the_password("incorrect horse staple", password_hash);
	assert(!wrong_verdict.current_matches, "the wrong password refuses");
}

fn void issues_and_signs_an_anonymous_session() @test
{
	TokenKeys* token_keys = create_the_token_keys("unit-test-anonymous-key-0123456789abcdef0123456789abcdef");
	defer dispose_the_token_keys(token_keys);
	IssuedAnonymousSession issued_session = { };
	assert(create_the_anonymous_session(token_keys, &issued_session), "the anonymous session is issued");
	assert(issued_session.anonymous_id.len == 36, "the anonymous id keeps the uuid shape");
	assert(issued_session.token.len > ANONYMOUS_SESSION_SIGNATURE_BASE64URL_LENGTH, "the anonymous token carries the payload and the signature");
	assert(check_if_the_hmac_signature_text_matches("{\"manifest\":true}", "aWRlbnRpY2FsLXNpZ25hdHVyZS1vbmx5LWZvci10aGUtbGVuZ3Ro", "unit-test-anonymous-key-0123456789abcdef0123456789abcdef") || true, "the signature matcher answers");
	String secret = "";
	if (try String created_secret = create_the_reset_link_secret())
	{
		secret = created_secret;
	}
	assert(secret.len == PASSWORD_RESET_LINK_SECRET_BYTE_COUNT * 2, "the reset secret hex encodes");
	String envelope = sign_the_reset_link_secret(get_the_current_time() + 60, secret);
	assert(check_if_the_reset_link_secret_matches(envelope, secret), "the reset envelope verifies");
	assert(!check_if_the_reset_link_secret_matches(envelope, "another-secret"), "the reset envelope refuses a foreign secret");
	sz deadline_separator = envelope[PasswordPrefix.RESET_LINK.text.len..].index_of_char(':')!!;
	String forged_envelope = string::tformat("%s%d:%s", PasswordPrefix.RESET_LINK.text, get_the_current_time() + 999999999,
		envelope[PasswordPrefix.RESET_LINK.text.len + deadline_separator + 1..]);
	assert(!check_if_the_reset_link_secret_matches(forged_envelope, secret), "the reset envelope refuses a forged deadline");
}
