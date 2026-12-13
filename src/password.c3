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
enum PasswordPrefix : (String text)
{
    LOCKED     { "!locked$" },
    TEMPORARY  { "tmp:" },
    RESET_LINK { "rst:" },
    PHC_HASH   { "$argon2id$v=19$m=19456,t=2,p=1$" },
}
const sz PASSWORD_RESET_LINK_SECRET_BYTE_COUNT = 32;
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

fn void? fill_the_random_bytes(char[] destination_bytes)
{
    if (catch entropy::fill(destination_bytes))
    {
        return PASSWORD_REFUSED~;
    }
}

fn bool compare_the_bytes_in_constant_time(char[] left_bytes, char[] right_bytes)
{
    if (left_bytes.len != right_bytes.len)
    {
        return false;
    }
    return crypto::safe_compare(left_bytes.ptr, right_bytes.ptr, left_bytes.len);
}

fn long? read_the_capped_digit_number_from_the_span(String number_span, sz maximum_digit_count)
{
    if (number_span.len == 0 || number_span.len > maximum_digit_count)
    {
        return PASSWORD_REFUSED~;
    }
    foreach (char character : number_span)
    {
        if (!character.is_digit())
        {
            return PASSWORD_REFUSED~;
        }
    }
    long? number = number_span.to_long();
    if (catch number)
    {
        return PASSWORD_REFUSED~;
    }
    return number;
}

enum Base64Padding : (char pad_char)
{
    UNPADDED { base64::NO_PAD },
    PADDED   { base64::DEFAULT_PAD },
}

fn char[]? decode_the_base64_span(String field_span, Base64Padding padding, char[] destination_bytes)
{
    sz? expected_len = base64::decode_len(field_span.len, padding.pad_char);
    if (catch expected_len)
    {
        return PASSWORD_REFUSED~;
    }
    if (expected_len > destination_bytes.len)
    {
        return PASSWORD_REFUSED~;
    }
    char[]? decoded_bytes = base64::decode_into(destination_bytes, field_span, padding.pad_char);
    if (catch decoded_bytes)
    {
        return PASSWORD_REFUSED~;
    }
    if (field_span.len > 0)
    {
        switch (padding)
        {
            case PADDED:
                if (field_span[^1] == '=')
                {
                    if (field_span[^2] == '=')
                    {
                        if ((base64::STANDARD.reverse[field_span[^3]] & 0x0F) != 0)
                        {
                            return PASSWORD_REFUSED~;
                        }
                    }
                    else
                    {
                        if ((base64::STANDARD.reverse[field_span[^2]] & 0x03) != 0)
                        {
                            return PASSWORD_REFUSED~;
                        }
                    }
                }
            case UNPADDED:
                sz remainder = field_span.len % 4;
                if (remainder == 2)
                {
                    if ((base64::STANDARD.reverse[field_span[^1]] & 0x0F) != 0)
                    {
                        return PASSWORD_REFUSED~;
                    }
                }
                if (remainder == 3)
                {
                    if ((base64::STANDARD.reverse[field_span[^1]] & 0x03) != 0)
                    {
                        return PASSWORD_REFUSED~;
                    }
                }
        }
    }
    return decoded_bytes;
}

fn bool run_the_argon2id_comparison(String password, Argon2Parameters parameters, String salt_span, String tag_span, sz minimum_tag_byte_count, Base64Padding padding)
{
    char[PASSWORD_SALT_MAXIMUM_BYTE_COUNT] salt_buffer;
    char[PASSWORD_TAG_MAXIMUM_BYTE_COUNT] tag_buffer;
    char[PASSWORD_TAG_MAXIMUM_BYTE_COUNT] derived_bytes;
    char[]? salt_bytes = decode_the_base64_span(salt_span, padding, salt_buffer[..]);
    if (catch salt_bytes)
    {
        return false;
    }
    char[]? tag_bytes = decode_the_base64_span(tag_span, padding, tag_buffer[..]);
    if (catch tag_bytes)
    {
        return false;
    }
    if (tag_bytes.len < minimum_tag_byte_count || tag_bytes.len < 16 || salt_bytes.len != PASSWORD_SALT_BYTE_COUNT || parameters.parallelism != PASSWORD_ARGON2_PARALLELISM)
    {
        return false;
    }
    if (parameters.memory_kibibytes < 8 || parameters.time_cost < 1)
    {
        return false;
    }
    Argon2Options options = { .algorithm = Argon2Algorithm.ARGON2_ID, .salt = salt_bytes, .lanes = (uint)parameters.parallelism, .mem_size = (uint)parameters.memory_kibibytes, .iterations = (uint)parameters.time_cost };
    argon2::hash_raw(derived_bytes[:tag_bytes.len], password, options);
    return compare_the_bytes_in_constant_time(derived_bytes[:tag_bytes.len], tag_bytes);
}

enum Argon2Parameter : (String key)
{
    MEMORY      { "m" },
    TIME_COST   { "t" },
    PARALLELISM { "p" },
}

excuse ARGON2_MISSING_SEPARATOR, ARGON2_UNKNOWN_PARAMETER, ARGON2_INVALID_VALUE;

fn void? read_one_parameter_segment(String segment_span, Argon2Parameters* out_parameters)
{
    sz? equals_index = segment_span.index_of_char('=');
    if (catch equals_index)
    {
        return ARGON2_MISSING_SEPARATOR~;
    }
    String name_span = segment_span[:equals_index];
    String value_span = segment_span[equals_index + 1..];
    Argon2Parameter? parameter = Argon2Parameter::lookup_field(key, name_span);
    if (catch parameter)
    {
        return ARGON2_UNKNOWN_PARAMETER~;
    }
    long? parameter_number = read_the_capped_digit_number_from_the_span(value_span, 9);
    if (catch parameter_number)
    {
        return ARGON2_INVALID_VALUE~;
    }
    switch (parameter)
    {
        case MEMORY: out_parameters.memory_kibibytes = parameter_number;
        case TIME_COST: out_parameters.time_cost = parameter_number;
        case PARALLELISM: out_parameters.parallelism = parameter_number;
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
    Splitter segments = parameters_span.tokenize_all(",");
    while (try String segment_span = segments.next())
    {
        if (catch err = read_one_parameter_segment(segment_span, out_parameters))
        {
            switch (err)
            {
                case ARGON2_MISSING_SEPARATOR: *out_unknown_segment_seen = true;
                case ARGON2_UNKNOWN_PARAMETER: *out_unknown_name_seen = true;
                default: *out_known_value_was_invalid = true;
            }
        }
    }
}

struct Argon2ParametersParse
{
    Argon2Parameters parameters;
    bool raised_flag;
}

fn Argon2ParametersParse check_if_the_argon2_parameters_raised_a_flag(String parameters_span)
{
    Argon2Parameters parameters;
    bool known_value_was_invalid = false;
    bool unknown_segment_seen = false;
    bool unknown_name_seen = false;
    read_the_argon2_parameters(parameters_span, &parameters, &known_value_was_invalid, &unknown_segment_seen, &unknown_name_seen);
    Argon2ParametersParse result = { .parameters = parameters, .raised_flag = known_value_was_invalid || unknown_segment_seen || unknown_name_seen };
    return result;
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
    if (field_slots.len != 6 || field_slots[0].len != 0 || field_slots[1] != LEGACY_ALGORITHM_TEXT || field_slots[2] != PHC_VERSION_TEXT)
    {
        return get_the_failed_verdict();
    }
    Argon2ParametersParse parameter_parse = check_if_the_argon2_parameters_raised_a_flag(field_slots[3]);
    if (parameter_parse.raised_flag)
    {
        return get_the_failed_verdict();
    }
    Argon2Parameters parameters = parameter_parse.parameters;
    bool matches = run_the_argon2id_comparison(password, parameters, field_slots[4], field_slots[5], 0, Base64Padding.UNPADDED);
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
    Argon2Parameters parameters = check_if_the_argon2_parameters_raised_a_flag(field_slots[1]).parameters;
    bool matches = run_the_argon2id_comparison(password, parameters, field_slots[2], field_slots[3], PASSWORD_ARGON2_TAG_BYTE_COUNT, Base64Padding.PADDED);
    PasswordVerdict verdict = { .current_matches = matches, .needs_migration = true };
    return verdict;
}

fn long? read_the_deadline_number_from_the_span(String number_span)
{
    return read_the_capped_digit_number_from_the_span(number_span, 18);
}

fn String? peel_the_temporary_envelopes(String stored)
{
    while (stored.starts_with(PasswordPrefix.TEMPORARY.text))
    {
        String envelope = stored[PasswordPrefix.TEMPORARY.text.len..];
        sz? separator_index = envelope.index_of_char(':');
        if (catch separator_index)
        {
            return PASSWORD_REFUSED~;
        }
        String deadline_span = envelope[:separator_index];
        long? deadline_seconds = read_the_deadline_number_from_the_span(deadline_span);
        if (catch deadline_seconds)
        {
            return PASSWORD_REFUSED~;
        }
        if (get_the_current_time() > deadline_seconds)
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
    if (peeled.starts_with(PasswordPrefix.LOCKED.text))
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
    defer mem::zero_volatile(salt_bytes[..]);
    if (catch fill_the_random_bytes(salt_bytes[..]))
    {
        return PASSWORD_REFUSED~;
    }
    char[PASSWORD_ARGON2_TAG_BYTE_COUNT] tag_bytes;
    defer mem::zero_volatile(tag_bytes[..]);
    Argon2Options options = { .algorithm = Argon2Algorithm.ARGON2_ID, .salt = salt_bytes[..], .lanes = (uint)PASSWORD_ARGON2_PARALLELISM, .mem_size = (uint)PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES, .iterations = (uint)PASSWORD_ARGON2_TIME_COST };
    argon2::hash_raw(tag_bytes[..], password, options);
    return argon2::tencode(tag_bytes[..], options);
}

fn String create_the_secret_digest(Allocator allocator, String secret)
{
    char[sha256::HASH_SIZE] digest_bytes = sha256::hash(secret);
    defer mem::zero_volatile(digest_bytes[..]);
    return hex::encode(allocator, digest_bytes[..]);
}

fn String? create_the_reset_link_secret()
{
    char[PASSWORD_RESET_LINK_SECRET_BYTE_COUNT] secret_bytes;
    defer mem::zero_volatile(secret_bytes[..]);
    if (catch fill_the_random_bytes(secret_bytes[..]))
    {
        return PASSWORD_REFUSED~;
    }
    return hex::tencode(secret_bytes[..]);
}

fn String sign_the_reset_link_secret(long deadline_unix_seconds, String secret)
{
    String signed_payload = string::tformat("%d:%s", deadline_unix_seconds, secret);
    String digest         = create_the_secret_digest(tmem, signed_payload);
    return string::tformat("%s%d:%s", PasswordPrefix.RESET_LINK.text, deadline_unix_seconds, digest);
}

fn bool check_if_the_reset_link_secret_matches(String envelope, String secret)
{
    if (secret.len == 0 || !envelope.starts_with(PasswordPrefix.RESET_LINK.text))
    {
        return false;
    }
    String rest = envelope[PasswordPrefix.RESET_LINK.text.len..];
    sz? separator_index = rest.index_of_char(':');
    if (catch separator_index)
    {
        return false;
    }
    String deadline_span = rest[:separator_index];
    long? deadline_seconds = read_the_deadline_number_from_the_span(deadline_span);
    if (catch deadline_seconds)
    {
        return false;
    }
    if (get_the_current_time() > deadline_seconds)
    {
        return false;
    }
    @pool()
    {
        String expected_digest = create_the_secret_digest(tmem, string::tformat("%d:%s", deadline_seconds, secret));
        String stored_digest   = rest[separator_index + 1..];
        if (stored_digest.len != expected_digest.len)
        {
            return false;
        }
        return compare_the_bytes_in_constant_time(stored_digest, expected_digest);
    };
}
