module foundation::auth;
import std::atomic;
import std::crypto::entropy;
import std::encoding::base64;
import std::thread;
excuse SESSION_REFUSED;
import std::encoding::hex;


const long ANONYMOUS_SESSION_LIFETIME_SECONDS = 300;


const String ANONYMOUS_SESSION_TOKEN_KEY_TEXT = "token";
const String ANONYMOUS_SESSION_EXPIRES_IN_KEY_TEXT = "expires_in";


const sz ANONYMOUS_SESSION_IDENTIFIER_HEX_DIGIT_COUNT = 32;


const sz ANONYMOUS_SESSION_SIGNATURE_BASE64URL_LENGTH = 43;

const sz ANONYMOUS_IDENTIFIER_RANDOM_POOL_BYTE_COUNT = 65536;
const sz ANONYMOUS_IDENTIFIER_RANDOM_BYTE_COUNT = 16;

char[ANONYMOUS_IDENTIFIER_RANDOM_POOL_BYTE_COUNT] the_identifier_random_pool;
Atomic{sz} the_identifier_random_pool_cursor = { .data = ANONYMOUS_IDENTIFIER_RANDOM_POOL_BYTE_COUNT };
Atomic{int} the_identifier_random_pool_refilling = { .data = 0 };

fn bool read_the_identifier_random_bytes(char[] destination)
{
    while (true)
    {
        sz window_start = the_identifier_random_pool_cursor.add(ANONYMOUS_IDENTIFIER_RANDOM_BYTE_COUNT);
        if (window_start + ANONYMOUS_IDENTIFIER_RANDOM_BYTE_COUNT <= ANONYMOUS_IDENTIFIER_RANDOM_POOL_BYTE_COUNT)
        {
            for (sz byte_index = 0; byte_index < ANONYMOUS_IDENTIFIER_RANDOM_BYTE_COUNT; byte_index++)
            {
                destination[byte_index] = the_identifier_random_pool[window_start + byte_index];
            }
            return true;
        }
        int refilling_state = 0;
        if (the_identifier_random_pool_refilling.compare_exchange(&refilling_state, 1))
        {
            bool pool_filled = false;
            if (try entropy::fill(&the_identifier_random_pool))
            {
                the_identifier_random_pool_cursor.store(0);
                pool_filled = true;
            }
            the_identifier_random_pool_refilling.store(0);
            if (!pool_filled)
            {
                return false;
            }
            continue;
        }
        thread::yield();
    }
}

struct IssuedAnonymousSession
{
    String anonymous_id;
    long issued_at_seconds;
    long expires_at_seconds;
    String token;
}


fn String? generate_the_anonymous_identifier()
{
    char[16] random_bytes;
    if (!read_the_identifier_random_bytes(random_bytes[..]))
    {
        return SESSION_REFUSED~;
    }
    random_bytes[6] = (char)((random_bytes[6] & 0x0F) | 0x40);
    random_bytes[8] = (char)((random_bytes[8] & 0x3F) | 0x80);
    String hexadecimal = hex::tencode(random_bytes[..]);
    mem::zero_volatile(random_bytes[..]);

    return string::tformat("%s-%s-%s-%s-%s", hexadecimal[:8], hexadecimal[8:4], hexadecimal[12:4], hexadecimal[16:4], hexadecimal[20:ANONYMOUS_SESSION_IDENTIFIER_HEX_DIGIT_COUNT - 20]);
}


fn bool create_the_anonymous_session(TokenKeys* token_keys, IssuedAnonymousSession* out_issued_session)
{
    if (token_keys == null || out_issued_session == null)
    {
        return false;
    }
    String? anonymous_id_maybe = generate_the_anonymous_identifier();
    if (catch anonymous_id_maybe)
    {
        return false;
    }
    String anonymous_id = anonymous_id_maybe;
    long issued_at_seconds = get_the_current_time();
    long expires_at_seconds = issued_at_seconds + ANONYMOUS_SESSION_LIFETIME_SECONDS;

    String payload = string::tformat("{\"anonymous_id\":\"%s\",\"issued_at\":%d,\"expires_at\":%d}", anonymous_id, issued_at_seconds, expires_at_seconds);
    if (payload.len == 0)
    {
        return false;
    }
    DString signature_builder;
    signature_builder.tinit();
    sign_the_payload_into_the_buffer(token_keys, payload, &signature_builder);
    String signature = signature_builder.str_view();
    if (signature.len != ANONYMOUS_SESSION_SIGNATURE_BASE64URL_LENGTH)
    {
        return false;
    }
    String encoded_payload = base64::tencode(payload, base64::NO_PAD, &base64::URL);
    if (encoded_payload.len == 0)
    {
        return false;
    }
    out_issued_session.anonymous_id = anonymous_id;
    out_issued_session.issued_at_seconds = issued_at_seconds;
    out_issued_session.expires_at_seconds = expires_at_seconds;
    out_issued_session.token = string::tformat("%s.%s", encoded_payload, signature);
    return true;
}


fn void write_the_anonymous_session_body_to_the_buffer(IssuedAnonymousSession* issued_session, DString* body_buffer)
{
    if (issued_session == null || body_buffer == null)
    {
        return;
    }
    body_buffer.appendf("{\"%s\":\"%s\",\"%s\":%d}", ANONYMOUS_SESSION_TOKEN_KEY_TEXT, issued_session.token, ANONYMOUS_SESSION_EXPIRES_IN_KEY_TEXT, ANONYMOUS_SESSION_LIFETIME_SECONDS);
}
