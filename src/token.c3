module foundation::auth;
import std::encoding::base64;
import std::encoding::hex;
import std::hash::hmac;
import std::hash::sha256;
excuse TOKEN_REFUSED;
alias hmac_sha256 = hmac::hash{Sha256, 32, 64};

const long SESSION_TOKEN_LIFETIME_SECONDS = 604800;
const String SESSION_COOKIE_NAME_TEXT = "auth";
const sz SESSION_TOKEN_MAXIMUM_TEXT_BYTES = 256;
const sz SESSION_TOKEN_PART_MAXIMUM_COUNT = 5;
const String ACTOR_BEARER_PREFIX_TEXT = "Bearer ";
const sz ACTOR_BEARER_PREFIX_BYTE_COUNT = 7;
const String ACTOR_COOKIE_NAME_EQUALS_TEXT = "auth=";
const sz SIGNATURE_BASE64URL_LENGTH = 43;
struct TokenKeys
{
    char[] key_bytes;
}

struct Session
{
    long client_id;
    long token_version;
}

fn TokenKeys* create_the_token_keys(String key)
{
    TokenKeys* token_keys = mem::new(TokenKeys);
    token_keys.key_bytes = alloc::alloc_array(mem, char, key.len);
    token_keys.key_bytes[..] = key[..];
    return token_keys;
}

fn void dispose_the_token_keys(TokenKeys* token_keys)
{
    if (token_keys == null)
    {
        return;
    }
    mem::zero_volatile(token_keys.key_bytes[..]);
    alloc::free(mem, (void*)token_keys.key_bytes.ptr);
    token_keys.key_bytes = {};
    mem::free((void*)token_keys);
}

fn void sign_the_payload_into_the_buffer(TokenKeys* token_keys, String token_payload, DString* signature_buffer)
{
    if (token_keys == null || signature_buffer == null)
    {
        return;
    }
    char[32] signature_bytes = hmac_sha256(token_keys.key_bytes[..], token_payload);
    signature_buffer.append(base64::tencode(signature_bytes[..], base64::NO_PAD, &base64::URL));
}

fn bool check_if_the_token_text_matches_in_constant_time(String presented_token, String expected_token)
{
    if (presented_token.len != expected_token.len)
    {
        return false;
    }
    return compare_the_bytes_in_constant_time(presented_token, expected_token);
}

fn bool check_if_the_hmac_signature_text_matches(String manifest, String received_signature, String secret)
{
    if (secret.len == 0 || received_signature.len == 0)
    {
        return false;
    }
    char[32] computed_bytes = hmac_sha256(secret, manifest);
    String computed = hex::tencode(computed_bytes[..]);
    if (received_signature.len != computed.len)
    {
        return false;
    }
    return compare_the_bytes_in_constant_time(computed, received_signature);
}

fn String? create_the_session_token(TokenKeys* token_keys, long client_id, long token_version)
{
    if (token_keys == null)
    {
        return TOKEN_REFUSED~;
    }
    long expiry_seconds = get_the_current_time() + SESSION_TOKEN_LIFETIME_SECONDS;
    String token_payload = string::tformat("v1.%d.%d.%d", client_id, token_version, expiry_seconds);
    DString signature_builder;
    signature_builder.tinit();
    sign_the_payload_into_the_buffer(token_keys, token_payload, &signature_builder);
    String signature = signature_builder.str_view();
    if (signature.len != SIGNATURE_BASE64URL_LENGTH)
    {
        return TOKEN_REFUSED~;
    }
    return string::tformat("%s.%s", token_payload, signature);
}

struct TokenParts
{
    String[SESSION_TOKEN_PART_MAXIMUM_COUNT] part_spans;
    sz part_count;
    sz last_dot_position;
}

fn void split_the_token_into_parts(String token, TokenParts* out_parts)
{
    *out_parts = { };
    String[]? parts_maybe = token.split_to_buffer(".", out_parts.part_spans[..]);
    if (catch parts_maybe)
    {
        return;
    }
    String[] parts = parts_maybe;
    out_parts.part_count = parts.len;
    if (parts.len > 1 && parts.len <= SESSION_TOKEN_PART_MAXIMUM_COUNT)
    {
        out_parts.last_dot_position = token.len - parts[parts.len - 1].len - 1;
    }
}

fn bool read_the_whole_number_from_the_span(String number_span, long* out_number)
{
    sz digit_start_index = 0;
    if (number_span.len > 0 && (number_span[0] == '+' || number_span[0] == '-'))
    {
        digit_start_index = 1;
    }
    if (number_span.len == digit_start_index)
    {
        return false;
    }
    foreach (char character : number_span[digit_start_index..])
    {
        if (!character.is_digit())
        {
            return false;
        }
    }
    long? parsed_number = number_span.to_long();
    if (catch parsed_number)
    {
        return false;
    }
    *out_number = parsed_number;
    return true;
}

fn bool check_if_the_signature_matches(TokenKeys* token_keys, String token_payload, String signature)
{
    if (token_payload.len == 0 || token_payload.len >= 96)
    {
        return false;
    }
    DString expected_builder;
    expected_builder.tinit();
    sign_the_payload_into_the_buffer(token_keys, token_payload, &expected_builder);
    String expected_signature = expected_builder.str_view();
    if (expected_signature.len != signature.len)
    {
        return false;
    }
    return compare_the_bytes_in_constant_time(expected_signature, signature);
}

fn bool check_the_session_token(TokenKeys* token_keys, String token, Session* out_session)
{
    if (token_keys == null || out_session == null)
    {
        return false;
    }
    if (token.len == 0 || token.len > SESSION_TOKEN_MAXIMUM_TEXT_BYTES)
    {
        return false;
    }
    TokenParts parts;
    split_the_token_into_parts(token, &parts);
    if (parts.part_count == 0 || parts.part_spans[0] != "v1")
    {
        return false;
    }
    bool has_epoch_part = parts.part_count == 5;
    bool has_legacy_shape = parts.part_count == 4;
    if (!has_epoch_part && !has_legacy_shape)
    {
        return false;
    }
    sz signature_part_index = has_epoch_part ? 4 : 3;
    sz expiry_part_index = has_epoch_part ? 3 : 2;
    if (!check_if_the_signature_matches(token_keys, token[:parts.last_dot_position], parts.part_spans[signature_part_index]))
    {
        return false;
    }
    long expiry_seconds = 0;
    if (!read_the_whole_number_from_the_span(parts.part_spans[expiry_part_index], &expiry_seconds) || get_the_current_time() >= expiry_seconds)
    {
        return false;
    }
    long client_id = 0;
    if (!read_the_whole_number_from_the_span(parts.part_spans[1], &client_id))
    {
        return false;
    }
    long token_version = 0;
    if (has_epoch_part && !read_the_whole_number_from_the_span(parts.part_spans[2], &token_version))
    {
        return false;
    }
    out_session.client_id = client_id;
    out_session.token_version = token_version;
    return true;
}

fn String write_the_cookie_header(String token, long maximum_age_seconds, bool is_development)
{
    return string::tformat("%s=%s; Path=/; HttpOnly; SameSite=Lax; Max-Age=%d%s", SESSION_COOKIE_NAME_TEXT, token, maximum_age_seconds, is_development ? "" : "; Secure");
}

fn String create_the_session_cookie(String token, bool is_development)
{
    return write_the_cookie_header(token, SESSION_TOKEN_LIFETIME_SECONDS, is_development);
}

fn String create_the_expired_session_cookie(bool is_development)
{
    return write_the_cookie_header("", 0, is_development);
}

fn String? read_the_token_from_the_cookie(String cookie_header, char[] destination)
{
    sz name_byte_count = ACTOR_COOKIE_NAME_EQUALS_TEXT.len;
    String[] cookie_pairs = cookie_header.split(tmem, ";");
    foreach (String cookie_pair : cookie_pairs)
    {
        String trimmed_pair = cookie_pair.trim();
        if (trimmed_pair.len > name_byte_count && trimmed_pair[:name_byte_count] == ACTOR_COOKIE_NAME_EQUALS_TEXT)
        {
            String cookie_value = trimmed_pair[name_byte_count..];
            if (cookie_value.len >= destination.len)
            {
                return TOKEN_REFUSED~;
            }
            destination[:cookie_value.len] = cookie_value[..];
            destination[cookie_value.len] = '\0';
            return (String)destination[:cookie_value.len];
        }
    }
    return TOKEN_REFUSED~;
}

fn String? read_the_token_from_the_authorization(String authorization, char[] destination)
{
    if (authorization.len <= ACTOR_BEARER_PREFIX_BYTE_COUNT || !check_if_the_text_starts_with_ignoring_case(authorization, ACTOR_BEARER_PREFIX_TEXT))
    {
        return TOKEN_REFUSED~;
    }
    String token = authorization[ACTOR_BEARER_PREFIX_BYTE_COUNT..].trim();
    if (token.len == 0 || token.len >= destination.len)
    {
        return TOKEN_REFUSED~;
    }
    destination[:token.len] = token[..];
    destination[token.len] = '\0';
    return (String)destination[:token.len];
}

fn bool check_if_the_text_starts_with_ignoring_case(String text, String prefix)
{
    if (text.len < prefix.len)
    {
        return false;
    }
    return text[:prefix.len].compare_to_ignore_case(prefix) == 0;
}

fn String? read_the_token_text_from_the_header_values(String cookie_header, String authorization_header, char[] destination)
{
    if (cookie_header.len > 0)
    {
        if (try String cookie_token = read_the_token_from_the_cookie(cookie_header, destination))
        {
            return cookie_token;
        }
    }
    if (authorization_header.len == 0)
    {
        return TOKEN_REFUSED~;
    }
    return read_the_token_from_the_authorization(authorization_header, destination);
}
