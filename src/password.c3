module foundation::auth;
import std::crypto;
import std::crypto::argon2;
import std::crypto::entropy;
import std::encoding::base64;
import std::encoding::hex;
import std::hash::sha256;
import std::time;
excuse PASSWORD_REFUSED;

const long PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES = 19456;
const long PASSWORD_ARGON2_TIME_COST = 2;
const long PASSWORD_ARGON2_PARALLELISM = 1;
const sz PASSWORD_ARGON2_TAG_BYTE_COUNT = 32;
const sz PASSWORD_SALT_BYTE_COUNT = 16;
const String PASSWORD_LOCKED_PREFIX_TEXT = "!locked$";
const String PASSWORD_TEMPORARY_PREFIX_TEXT = "tmp:";
const String PASSWORD_RESET_LINK_PREFIX_TEXT = "rst:";
const sz PASSWORD_RESET_LINK_SECRET_BYTE_COUNT = 32;
const String PHC_HASH_PREFIX_TEXT = "$argon2id$v=19$m=19456,t=2,p=1$";
const String LEGACY_ALGORITHM_TEXT = "argon2id";
const String PHC_VERSION_TEXT = "v=19";
const sz PASSWORD_SALT_MAXIMUM_BYTE_COUNT = 64;
const sz PASSWORD_TAG_MAXIMUM_BYTE_COUNT = 96;
struct PasswordVerdict
{
    bool current_matches;
    bool needs_migration;
}

struct Argon2Parameters
{
    long memory_kibibytes;
    long time_cost;
    long parallelism;
}

fn long get_the_current_time()
{
    return (long)time::now() / (long)time::SEC;
}

fn bool fill_the_random_bytes(char[] destination_bytes)
{
    if (catch entropy::fill(destination_bytes))
    {
        return false;
    }
    return true;
}

fn bool compare_the_bytes_in_constant_time(char[] left_bytes, char[] right_bytes)
{
    if (left_bytes.len != right_bytes.len)
    {
        return false;
    }
    return crypto::safe_compare(left_bytes.ptr, right_bytes.ptr, left_bytes.len);
}

fn bool read_the_capped_digit_number_from_the_span(String number_span, sz maximum_digit_count, long* out_number)
{
    if (number_span.len == 0 || number_span.len > maximum_digit_count)
    {
        return false;
    }
    foreach (char character : number_span)
    {
        if (!character.is_digit())
        {
            return false;
        }
    }
    long? number = number_span.to_long();
    if (catch number)
    {
        return false;
    }
    *out_number = number;
    return true;
}

fn int read_the_base64_value_for_the_character(char character)
{
    int table_value = base64::STANDARD.reverse[character];
    if (table_value > 63)
    {
        return -1;
    }
    return table_value;
}

fn bool decode_the_base64_span(String field_span, bool needs_padded, char[] destination_bytes, sz* out_byte_count)
{
    uint bit_buffer = 0;
    sz buffered_bit_count = 0;
    sz written_byte_count = 0;
    sz padding_character_count = 0;
    for (sz character_index = 0; character_index < field_span.len; character_index++)
    {
        char character = field_span[character_index];
        if (character == '=')
        {
            padding_character_count++;
            continue;
        }
        if (padding_character_count > 0)
        {
            return false;
        }
        int six_bit_value = read_the_base64_value_for_the_character(character);
        if (six_bit_value < 0)
        {
            return false;
        }
        bit_buffer = (bit_buffer << 6) | (uint)six_bit_value;
        buffered_bit_count += 6;
        if (buffered_bit_count >= 8)
        {
            if (written_byte_count >= destination_bytes.len)
            {
                return false;
            }
            buffered_bit_count -= 8;
            destination_bytes[written_byte_count++] = (char)((bit_buffer >> buffered_bit_count) & 0xFF);
        }
    }
    if (buffered_bit_count > 0 && (bit_buffer & (((uint)1 << buffered_bit_count) - 1)) != 0)
    {
        return false;
    }
    if (needs_padded)
    {
        sz data_byte_count = field_span.len - padding_character_count;
        sz remainder_byte_count = data_byte_count % 4;
        sz needed_padding_count = remainder_byte_count == 0 ? 0 : 4 - remainder_byte_count;
        if (padding_character_count != needed_padding_count)
        {
            return false;
        }
    }
    else if (padding_character_count > 0 || field_span.len % 4 == 1)
    {
        return false;
    }
    *out_byte_count = written_byte_count;
    return true;
}

fn bool run_the_argon2id_comparison(String password, long memory_kibibytes, long time_cost, long parallelism, String salt_span, String tag_span, sz minimum_tag_byte_count, bool needs_padded)
{
    char[PASSWORD_SALT_MAXIMUM_BYTE_COUNT] salt_bytes;
    char[PASSWORD_TAG_MAXIMUM_BYTE_COUNT] tag_bytes;
    char[PASSWORD_TAG_MAXIMUM_BYTE_COUNT] derived_bytes;
    sz salt_byte_count = 0;
    sz tag_byte_count = 0;
    bool salt_decoded = decode_the_base64_span(salt_span, needs_padded, salt_bytes[..], &salt_byte_count);
    bool tag_decoded = decode_the_base64_span(tag_span, needs_padded, tag_bytes[..], &tag_byte_count);
    if (!salt_decoded || !tag_decoded || tag_byte_count < minimum_tag_byte_count || tag_byte_count < 16 || salt_byte_count != PASSWORD_SALT_BYTE_COUNT || parallelism != PASSWORD_ARGON2_PARALLELISM)
    {
        return false;
    }
    if (memory_kibibytes < 8 || time_cost < 1)
    {
        return false;
    }
    Argon2Options options = { .algorithm = Argon2Algorithm.ARGON2_ID, .salt = salt_bytes[:salt_byte_count], .lanes = (uint)parallelism, .mem_size = (uint)memory_kibibytes, .iterations = (uint)time_cost };
    argon2::hash_raw(derived_bytes[:tag_byte_count], password, options);
    return compare_the_bytes_in_constant_time(derived_bytes[:tag_byte_count], tag_bytes[:tag_byte_count]);
}

fn void read_one_parameter_segment(String segment_span, Argon2Parameters* out_parameters, bool* out_known_value_was_invalid, bool* out_unknown_segment_seen, bool* out_unknown_name_seen)
{
    sz? equals_index = segment_span.index_of_char('=');
    if (catch equals_index)
    {
        *out_unknown_segment_seen = true;
        return;
    }
    String name_span = segment_span[:equals_index];
    String value_span = segment_span[equals_index + 1..];
    if (name_span.len != 1 || (name_span[0] != 'm' && name_span[0] != 't' && name_span[0] != 'p'))
    {
        *out_unknown_name_seen = true;
        return;
    }
    long parameter_number = 0;
    if (!read_the_capped_digit_number_from_the_span(value_span, 9, &parameter_number))
    {
        *out_known_value_was_invalid = true;
        return;
    }
    switch (name_span[0])
    {
        case 'm': out_parameters.memory_kibibytes = parameter_number;
        case 't': out_parameters.time_cost = parameter_number;
        default: out_parameters.parallelism = parameter_number;
    }
}

fn void read_the_argon2_parameters(String parameters_span, Argon2Parameters* out_parameters, bool* out_known_value_was_invalid, bool* out_unknown_segment_seen, bool* out_unknown_name_seen)
{
    out_parameters.memory_kibibytes = PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES;
    out_parameters.time_cost = PASSWORD_ARGON2_TIME_COST;
    out_parameters.parallelism = PASSWORD_ARGON2_PARALLELISM;
    *out_known_value_was_invalid = false;
    *out_unknown_segment_seen = false;
    *out_unknown_name_seen = false;
    String[] parameter_segments = parameters_span.split(tmem, ",");
    foreach (String segment_span : parameter_segments)
    {
        read_one_parameter_segment(segment_span, out_parameters, out_known_value_was_invalid, out_unknown_segment_seen, out_unknown_name_seen);
    }
}

fn bool check_if_the_argon2_parameters_raised_a_flag(String parameters_span, Argon2Parameters* out_parameters)
{
    bool known_value_was_invalid = false;
    bool unknown_segment_seen = false;
    bool unknown_name_seen = false;
    read_the_argon2_parameters(parameters_span, out_parameters, &known_value_was_invalid, &unknown_segment_seen, &unknown_name_seen);
    return known_value_was_invalid || unknown_segment_seen || unknown_name_seen;
}

fn PasswordVerdict get_the_failed_verdict()
{
    PasswordVerdict failed_verdict = { .current_matches = false, .needs_migration = false };
    return failed_verdict;
}

fn PasswordVerdict check_the_phc(String password, String stored)
{
    String[6] field_spans;
    String[]? field_slots_maybe = stored.split_to_buffer("$", field_spans[..]);
    if (catch field_slots_maybe)
    {
        return get_the_failed_verdict();
    }
    String[] field_slots = field_slots_maybe;
    if (field_slots.len != 6 || field_slots[1] != LEGACY_ALGORITHM_TEXT || field_slots[2] != PHC_VERSION_TEXT)
    {
        return get_the_failed_verdict();
    }
    Argon2Parameters parameters;
    if (check_if_the_argon2_parameters_raised_a_flag(field_slots[3], &parameters))
    {
        return get_the_failed_verdict();
    }
    bool matches = run_the_argon2id_comparison(password, parameters.memory_kibibytes, parameters.time_cost, parameters.parallelism, field_slots[4], field_slots[5], 0, false);
    bool is_below_current_cost = parameters.memory_kibibytes < PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES || parameters.time_cost < PASSWORD_ARGON2_TIME_COST;
    PasswordVerdict verdict = { .current_matches = matches, .needs_migration = matches && is_below_current_cost };
    return verdict;
}

fn PasswordVerdict check_the_legacy(String password, String stored)
{
    String[4] field_spans;
    String[]? field_slots_maybe = stored.split_to_buffer("$", field_spans[..]);
    if (catch field_slots_maybe)
    {
        return get_the_failed_verdict();
    }
    String[] field_slots = field_slots_maybe;
    if (field_slots.len != 4 || field_slots[0] != LEGACY_ALGORITHM_TEXT)
    {
        return get_the_failed_verdict();
    }
    Argon2Parameters parameters;
    check_if_the_argon2_parameters_raised_a_flag(field_slots[1], &parameters);
    bool matches = run_the_argon2id_comparison(password, parameters.memory_kibibytes, parameters.time_cost, parameters.parallelism, field_slots[2], field_slots[3], PASSWORD_ARGON2_TAG_BYTE_COUNT, true);
    PasswordVerdict verdict = { .current_matches = matches, .needs_migration = true };
    return verdict;
}

fn bool read_the_deadline_number_from_the_span(String number_span, long* out_number)
{
    return read_the_capped_digit_number_from_the_span(number_span, 18, out_number);
}

fn String? peel_the_temporary_envelopes(String stored)
{
    while (stored.starts_with(PASSWORD_TEMPORARY_PREFIX_TEXT))
    {
        String envelope = stored[PASSWORD_TEMPORARY_PREFIX_TEXT.len..];
        sz? separator_index = envelope.index_of_char(':');
        if (catch separator_index)
        {
            return PASSWORD_REFUSED~;
        }
        String deadline_span = envelope[:separator_index];
        long deadline_seconds = 0;
        if (!read_the_deadline_number_from_the_span(deadline_span, &deadline_seconds) || get_the_current_time() > deadline_seconds)
        {
            return PASSWORD_REFUSED~;
        }
        stored = envelope[separator_index + 1..];
    }
    return stored;
}

fn PasswordVerdict check_the_password(String password, String stored)
{
    String? peeled_maybe = peel_the_temporary_envelopes(stored);
    if (catch peeled_maybe)
    {
        return get_the_failed_verdict();
    }
    String peeled = peeled_maybe;
    if (peeled.len == 0 || password.len == 0)
    {
        return get_the_failed_verdict();
    }
    if (peeled.starts_with(PASSWORD_LOCKED_PREFIX_TEXT))
    {
        return get_the_failed_verdict();
    }
    if (peeled.starts_with("$"))
    {
        return check_the_phc(password, peeled);
    }
    if (peeled.starts_with("argon2id$"))
    {
        return check_the_legacy(password, peeled);
    }
    return get_the_failed_verdict();
}

fn String? create_the_password_hash(String password)
{
    char[PASSWORD_SALT_BYTE_COUNT] salt_bytes;
    if (!fill_the_random_bytes(salt_bytes[..]))
    {
        return PASSWORD_REFUSED~;
    }
    char[PASSWORD_ARGON2_TAG_BYTE_COUNT] tag_bytes;
    Argon2Options options = { .algorithm = Argon2Algorithm.ARGON2_ID, .salt = salt_bytes[..], .lanes = (uint)PASSWORD_ARGON2_PARALLELISM, .mem_size = (uint)PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES, .iterations = (uint)PASSWORD_ARGON2_TIME_COST };
    argon2::hash_raw(tag_bytes[..], password, options);
    String salt = base64::tencode(salt_bytes[..], base64::NO_PAD);
    String tag = base64::tencode(tag_bytes[..], base64::NO_PAD);
    mem::zero_volatile(salt_bytes[..]);
    mem::zero_volatile(tag_bytes[..]);
    return string::tformat("%s%s$%s", PHC_HASH_PREFIX_TEXT, salt, tag);
}

fn String create_the_secret_digest(String secret)
{
    char[32] digest_bytes = sha256::hash(secret);
    String digest = hex::tencode(digest_bytes[..]);
    mem::zero_volatile(digest_bytes[..]);
    return digest;
}

fn String? create_the_reset_link_secret()
{
    char[PASSWORD_RESET_LINK_SECRET_BYTE_COUNT] secret_bytes;
    if (!fill_the_random_bytes(secret_bytes[..]))
    {
        return PASSWORD_REFUSED~;
    }
    String secret = hex::tencode(secret_bytes[..]);
    mem::zero_volatile(secret_bytes[..]);
    return secret;
}

fn String sign_the_reset_link_secret(long deadline_unix_seconds, String secret)
{
    String signed_payload = string::tformat("%d:%s", deadline_unix_seconds, secret);
    String digest         = create_the_secret_digest(signed_payload);
    return string::tformat("%s%d:%s", PASSWORD_RESET_LINK_PREFIX_TEXT, deadline_unix_seconds, digest);
}

fn bool check_if_the_reset_link_secret_matches(String envelope, String secret)
{
    if (!envelope.starts_with(PASSWORD_RESET_LINK_PREFIX_TEXT))
    {
        return false;
    }
    String rest = envelope[PASSWORD_RESET_LINK_PREFIX_TEXT.len..];
    sz? separator_index = rest.index_of_char(':');
    if (catch separator_index)
    {
        return false;
    }
    String deadline_span = rest[:separator_index];
    long deadline_seconds = 0;
    if (!read_the_deadline_number_from_the_span(deadline_span, &deadline_seconds) || get_the_current_time() > deadline_seconds)
    {
        return false;
    }
    String expected_digest = create_the_secret_digest(string::tformat("%d:%s", deadline_seconds, secret));
    String stored_digest   = rest[separator_index + 1..];
    if (stored_digest.len != expected_digest.len)
    {
        return false;
    }
    return compare_the_bytes_in_constant_time(stored_digest, expected_digest);
}
