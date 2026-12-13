module foundation::auth;

struct LeanPasswordEnvelopeCappedDigitVector
{
	String number_span;
	sz max_digits;
	bool has_value;
	long expected_value;
}

struct LeanPasswordEnvelopeDeadlineVector
{
	String number_span;
	bool has_value;
	long expected_value;
}

struct LeanPasswordEnvelopeSegmentVector
{
	String segment_span;
	bool expected_ok;
	long expected_memory;
	long expected_time_cost;
	long expected_parallelism;
}

struct LeanPasswordEnvelopeParamsVector
{
	String parameters_span;
	long expected_memory;
	long expected_time_cost;
	long expected_parallelism;
	bool expected_raised_flag;
	bool expected_known_invalid;
	bool expected_unknown_segment;
	bool expected_unknown_name;
}

struct LeanPasswordEnvelopePeelVector
{
	String stored;
	bool has_value;
	String expected_peeled;
}

struct LeanPasswordEnvelopePasswordVector
{
	String password;
	String stored;
	bool expected_current_matches;
	bool expected_needs_migration;
}

struct LeanPasswordEnvelopeResetRawVector
{
	String envelope;
	String secret;
	bool expected_matches;
}

struct LeanPasswordEnvelopeResetSignVector
{
	long deadline;
	String secret;
	bool expected_signed_matches;
}

const LeanPasswordEnvelopeCappedDigitVector[194] LEAN_PASSWORD_ENVELOPE_CAPPED_DIGIT_VECTORS = {
	{ .number_span = "", .max_digits = 0, .has_value = false, .expected_value = 0L },
	{ .number_span = "", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "", .max_digits = 18, .has_value = false, .expected_value = 0L },
	{ .number_span = "0", .max_digits = 0, .has_value = false, .expected_value = 0L },
	{ .number_span = "0", .max_digits = 1, .has_value = true, .expected_value = 0L },
	{ .number_span = "0", .max_digits = 9, .has_value = true, .expected_value = 0L },
	{ .number_span = "00", .max_digits = 9, .has_value = true, .expected_value = 0L },
	{ .number_span = "007", .max_digits = 9, .has_value = true, .expected_value = 7L },
	{ .number_span = "000000000", .max_digits = 9, .has_value = true, .expected_value = 0L },
	{ .number_span = "999999999", .max_digits = 9, .has_value = true, .expected_value = 999999999L },
	{ .number_span = "1000000000", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1000000000", .max_digits = 18, .has_value = true, .expected_value = 1000000000L },
	{ .number_span = "000000000000000000", .max_digits = 18, .has_value = true, .expected_value = 0L },
	{ .number_span = "999999999999999999", .max_digits = 18, .has_value = true, .expected_value = 999999999999999999L },
	{ .number_span = "1000000000000000000", .max_digits = 18, .has_value = false, .expected_value = 0L },
	{ .number_span = "1000000000000000000", .max_digits = 19, .has_value = true, .expected_value = 1000000000000000000L },
	{ .number_span = "9223372036854775807", .max_digits = 19, .has_value = true, .expected_value = 9223372036854775807L },
	{ .number_span = "9223372036854775808", .max_digits = 19, .has_value = false, .expected_value = 0L },
	{ .number_span = "9999999999999999999", .max_digits = 19, .has_value = false, .expected_value = 0L },
	{ .number_span = "9223372036854775807", .max_digits = 20, .has_value = true, .expected_value = 9223372036854775807L },
	{ .number_span = "18446744073709551615", .max_digits = 20, .has_value = false, .expected_value = 0L },
	{ .number_span = "-1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "+1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = " 1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1 ", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x091", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1\x0a", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0x10", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0b10", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0o10", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1_0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "/", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1\x002", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "\xff", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0000000001", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0000000000000000001", .max_digits = 18, .has_value = false, .expected_value = 0L },
	{ .number_span = "09223372036854775807", .max_digits = 19, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x0b1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x0c1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x0d1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0", .max_digits = 2, .has_value = true, .expected_value = 0L },
	{ .number_span = "1", .max_digits = 2, .has_value = true, .expected_value = 1L },
	{ .number_span = "9", .max_digits = 2, .has_value = true, .expected_value = 9L },
	{ .number_span = "-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "00", .max_digits = 2, .has_value = true, .expected_value = 0L },
	{ .number_span = "01", .max_digits = 2, .has_value = true, .expected_value = 1L },
	{ .number_span = "09", .max_digits = 2, .has_value = true, .expected_value = 9L },
	{ .number_span = "0-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "0+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "0 ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "0x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "0:", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "0\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "10", .max_digits = 2, .has_value = true, .expected_value = 10L },
	{ .number_span = "11", .max_digits = 2, .has_value = true, .expected_value = 11L },
	{ .number_span = "19", .max_digits = 2, .has_value = true, .expected_value = 19L },
	{ .number_span = "1-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "1+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "1 ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "1x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "1:", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "1\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "90", .max_digits = 2, .has_value = true, .expected_value = 90L },
	{ .number_span = "91", .max_digits = 2, .has_value = true, .expected_value = 91L },
	{ .number_span = "99", .max_digits = 2, .has_value = true, .expected_value = 99L },
	{ .number_span = "9-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "9+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "9 ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "9x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "9:", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "9\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "-0", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "-1", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "-9", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "--", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "-+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "- ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "-x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "-:", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "-\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+0", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+1", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+9", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "++", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+ ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+:", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "+\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " 0", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " 1", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " 9", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " -", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " +", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "  ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " :", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = " \x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x0", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x1", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x9", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "xx", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x:", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "x\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":0", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":1", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":9", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ": ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "::", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = ":\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x000", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x001", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x009", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x00-", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x00+", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x00 ", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x00x", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x00:", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "\x00\x00", .max_digits = 2, .has_value = false, .expected_value = 0L },
	{ .number_span = "000", .max_digits = 9, .has_value = true, .expected_value = 0L },
	{ .number_span = "001", .max_digits = 9, .has_value = true, .expected_value = 1L },
	{ .number_span = "00:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "00-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "010", .max_digits = 9, .has_value = true, .expected_value = 10L },
	{ .number_span = "011", .max_digits = 9, .has_value = true, .expected_value = 11L },
	{ .number_span = "01:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "01-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0:0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0:1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0::", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0:-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0-0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0-1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0-:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "0--", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "100", .max_digits = 9, .has_value = true, .expected_value = 100L },
	{ .number_span = "101", .max_digits = 9, .has_value = true, .expected_value = 101L },
	{ .number_span = "10:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "10-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "110", .max_digits = 9, .has_value = true, .expected_value = 110L },
	{ .number_span = "111", .max_digits = 9, .has_value = true, .expected_value = 111L },
	{ .number_span = "11:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "11-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1:0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1:1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1::", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1:-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1-0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1-1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1-:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "1--", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":00", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":01", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":0:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":0-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":10", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":11", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":1:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":1-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "::0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "::1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":::", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "::-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":-0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":-1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":-:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = ":--", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-00", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-01", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-0:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-0-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-10", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-11", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-1:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-1-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-:0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-:1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-::", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "-:-", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "--0", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "--1", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "--:", .max_digits = 9, .has_value = false, .expected_value = 0L },
	{ .number_span = "---", .max_digits = 9, .has_value = false, .expected_value = 0L }
};

const LeanPasswordEnvelopeDeadlineVector[61] LEAN_PASSWORD_ENVELOPE_DEADLINE_VECTORS = {
	{ .number_span = "", .has_value = false, .expected_value = 0L },
	{ .number_span = "0", .has_value = true, .expected_value = 0L },
	{ .number_span = "00", .has_value = true, .expected_value = 0L },
	{ .number_span = "007", .has_value = true, .expected_value = 7L },
	{ .number_span = "1700000000", .has_value = true, .expected_value = 1700000000L },
	{ .number_span = "9000000000", .has_value = true, .expected_value = 9000000000L },
	{ .number_span = "000000009000000000", .has_value = true, .expected_value = 9000000000L },
	{ .number_span = "000000000000000000", .has_value = true, .expected_value = 0L },
	{ .number_span = "999999999999999999", .has_value = true, .expected_value = 999999999999999999L },
	{ .number_span = "1000000000000000000", .has_value = false, .expected_value = 0L },
	{ .number_span = "9223372036854775807", .has_value = false, .expected_value = 0L },
	{ .number_span = "9223372036854775808", .has_value = false, .expected_value = 0L },
	{ .number_span = "-1", .has_value = false, .expected_value = 0L },
	{ .number_span = "+1", .has_value = false, .expected_value = 0L },
	{ .number_span = " 1", .has_value = false, .expected_value = 0L },
	{ .number_span = "1 ", .has_value = false, .expected_value = 0L },
	{ .number_span = "\x099", .has_value = false, .expected_value = 0L },
	{ .number_span = "0x10", .has_value = false, .expected_value = 0L },
	{ .number_span = "0b10", .has_value = false, .expected_value = 0L },
	{ .number_span = "0o10", .has_value = false, .expected_value = 0L },
	{ .number_span = "1:2", .has_value = false, .expected_value = 0L },
	{ .number_span = "1\x00", .has_value = false, .expected_value = 0L },
	{ .number_span = "/", .has_value = false, .expected_value = 0L },
	{ .number_span = ":", .has_value = false, .expected_value = 0L },
	{ .number_span = "\xff", .has_value = false, .expected_value = 0L },
	{ .number_span = "00", .has_value = true, .expected_value = 0L },
	{ .number_span = "09", .has_value = true, .expected_value = 9L },
	{ .number_span = "0-", .has_value = false, .expected_value = 0L },
	{ .number_span = "0 ", .has_value = false, .expected_value = 0L },
	{ .number_span = "0:", .has_value = false, .expected_value = 0L },
	{ .number_span = "0a", .has_value = false, .expected_value = 0L },
	{ .number_span = "90", .has_value = true, .expected_value = 90L },
	{ .number_span = "99", .has_value = true, .expected_value = 99L },
	{ .number_span = "9-", .has_value = false, .expected_value = 0L },
	{ .number_span = "9 ", .has_value = false, .expected_value = 0L },
	{ .number_span = "9:", .has_value = false, .expected_value = 0L },
	{ .number_span = "9a", .has_value = false, .expected_value = 0L },
	{ .number_span = "-0", .has_value = false, .expected_value = 0L },
	{ .number_span = "-9", .has_value = false, .expected_value = 0L },
	{ .number_span = "--", .has_value = false, .expected_value = 0L },
	{ .number_span = "- ", .has_value = false, .expected_value = 0L },
	{ .number_span = "-:", .has_value = false, .expected_value = 0L },
	{ .number_span = "-a", .has_value = false, .expected_value = 0L },
	{ .number_span = " 0", .has_value = false, .expected_value = 0L },
	{ .number_span = " 9", .has_value = false, .expected_value = 0L },
	{ .number_span = " -", .has_value = false, .expected_value = 0L },
	{ .number_span = "  ", .has_value = false, .expected_value = 0L },
	{ .number_span = " :", .has_value = false, .expected_value = 0L },
	{ .number_span = " a", .has_value = false, .expected_value = 0L },
	{ .number_span = ":0", .has_value = false, .expected_value = 0L },
	{ .number_span = ":9", .has_value = false, .expected_value = 0L },
	{ .number_span = ":-", .has_value = false, .expected_value = 0L },
	{ .number_span = ": ", .has_value = false, .expected_value = 0L },
	{ .number_span = "::", .has_value = false, .expected_value = 0L },
	{ .number_span = ":a", .has_value = false, .expected_value = 0L },
	{ .number_span = "a0", .has_value = false, .expected_value = 0L },
	{ .number_span = "a9", .has_value = false, .expected_value = 0L },
	{ .number_span = "a-", .has_value = false, .expected_value = 0L },
	{ .number_span = "a ", .has_value = false, .expected_value = 0L },
	{ .number_span = "a:", .has_value = false, .expected_value = 0L },
	{ .number_span = "aa", .has_value = false, .expected_value = 0L }
};

const LeanPasswordEnvelopeSegmentVector[73] LEAN_PASSWORD_ENVELOPE_SEGMENT_VECTORS = {
	{ .segment_span = "", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=19456", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t=2", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "p=1", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=0019456", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=999999999", .expected_ok = true, .expected_memory = 999999999L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=1000000000", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "M=19456", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "mem=19456", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = " m=1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m =1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m= 1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=1 ", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=+1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=-1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=0x10", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=1,t=2", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t=1=2", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=1\x00", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m\x00=1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=0", .expected_ok = true, .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=7", .expected_ok = true, .expected_memory = 7L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=07", .expected_ok = true, .expected_memory = 7L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=999999999", .expected_ok = true, .expected_memory = 999999999L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=1000000000", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=-1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=a", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m=1=2", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t=0", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 0L, .expected_parallelism = 1L },
	{ .segment_span = "t=7", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 7L, .expected_parallelism = 1L },
	{ .segment_span = "t=07", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 7L, .expected_parallelism = 1L },
	{ .segment_span = "t=999999999", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 999999999L, .expected_parallelism = 1L },
	{ .segment_span = "t=1000000000", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t=-1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t=", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t=a", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t=1=2", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "p=0", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 0L },
	{ .segment_span = "p=7", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 7L },
	{ .segment_span = "p=07", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 7L },
	{ .segment_span = "p=999999999", .expected_ok = true, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 999999999L },
	{ .segment_span = "p=1000000000", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "p=-1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "p=", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "p=a", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "p=1=2", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=0", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=7", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=07", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=999999999", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=1000000000", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=-1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=a", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v=1=2", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=0", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=7", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=07", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=999999999", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=1000000000", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=-1", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=a", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "=1=2", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "m", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "t", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "p", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "v", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L },
	{ .segment_span = "", .expected_ok = false, .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L }
};

const LeanPasswordEnvelopeParamsVector[109] LEAN_PASSWORD_ENVELOPE_PARAMS_VECTORS = {
	{ .parameters_span = "", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",,", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,t=2,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0019456,t=02,p=01", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0,t=0,p=0", .expected_memory = 0L, .expected_time_cost = 0L, .expected_parallelism = 0L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=999999999,t=999999999,p=999999999", .expected_memory = 999999999L, .expected_time_cost = 999999999L, .expected_parallelism = 999999999L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=1000000000,t=2,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=5", .expected_memory = 19456L, .expected_time_cost = 5L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=1,t=2,m=19456", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,m=8,t=2,p=1", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=2,t=7,p=1,p=4", .expected_memory = 19456L, .expected_time_cost = 7L, .expected_parallelism = 4L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",m=19456", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,,t=2,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "m=8,bad,t=5", .expected_memory = 8L, .expected_time_cost = 5L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "bad,m=8,v=19,p=3,m=invalid", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 3L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = true, .expected_unknown_name = true },
	{ .parameters_span = "m=8,t=2,p=1,extra=1", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "m=19456,t=0x2,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,t=-1,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,t=+2,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,t= 2,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=19456,t=2 ,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8,t=2\x00", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=1", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=bad", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "v=19", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "m=8,m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8,t=1", .expected_memory = 8L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8,p=1", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8,m=0", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8,m=bad", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=8,v=19", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "m=8,", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "t=1,m=8", .expected_memory = 8L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=1,t=1", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=1,p=1", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=1,m=0", .expected_memory = 0L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=1,m=bad", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=1,v=19", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "t=1,", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "p=1,m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=1,t=1", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=1,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=1,m=0", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=1,m=bad", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=1,v=19", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "p=1,", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "m=0,m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0,t=1", .expected_memory = 0L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0,p=1", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0,m=0", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0,m=bad", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=0,v=19", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "m=0,", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "m=bad,m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=bad,t=1", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=bad,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=bad,m=0", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=bad,m=bad", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=bad,v=19", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "m=bad,", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "v=19,m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "v=19,t=1", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "v=19,p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "v=19,m=0", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "v=19,m=bad", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "v=19,v=19", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = true },
	{ .parameters_span = "v=19,", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = true },
	{ .parameters_span = ",m=8", .expected_memory = 8L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",t=1", .expected_memory = 19456L, .expected_time_cost = 1L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",p=1", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",m=0", .expected_memory = 0L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",m=bad", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = true, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = ",v=19", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = true },
	{ .parameters_span = ",", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = true, .expected_known_invalid = false, .expected_unknown_segment = true, .expected_unknown_name = false },
	{ .parameters_span = "m=64,m=64,m=64", .expected_memory = 64L, .expected_time_cost = 2L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,m=64,t=3", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,m=64,p=2", .expected_memory = 64L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,t=3,m=64", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,t=3,t=3", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,t=3,p=2", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,p=2,m=64", .expected_memory = 64L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,p=2,t=3", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "m=64,p=2,p=2", .expected_memory = 64L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,m=64,m=64", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,m=64,t=3", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,m=64,p=2", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,t=3,m=64", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,t=3,t=3", .expected_memory = 19456L, .expected_time_cost = 3L, .expected_parallelism = 1L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,t=3,p=2", .expected_memory = 19456L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,p=2,m=64", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,p=2,t=3", .expected_memory = 19456L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "t=3,p=2,p=2", .expected_memory = 19456L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,m=64,m=64", .expected_memory = 64L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,m=64,t=3", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,m=64,p=2", .expected_memory = 64L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,t=3,m=64", .expected_memory = 64L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,t=3,t=3", .expected_memory = 19456L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,t=3,p=2", .expected_memory = 19456L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,p=2,m=64", .expected_memory = 64L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,p=2,t=3", .expected_memory = 19456L, .expected_time_cost = 3L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false },
	{ .parameters_span = "p=2,p=2,p=2", .expected_memory = 19456L, .expected_time_cost = 2L, .expected_parallelism = 2L, .expected_raised_flag = false, .expected_known_invalid = false, .expected_unknown_segment = false, .expected_unknown_name = false }
};

const LeanPasswordEnvelopePeelVector[110] LEAN_PASSWORD_ENVELOPE_PEEL_VECTORS = {
	{ .stored = "", .has_value = true, .expected_peeled = "" },
	{ .stored = "!locked$abc", .has_value = true, .expected_peeled = "!locked$abc" },
	{ .stored = "rst:9999999999:abc", .has_value = true, .expected_peeled = "rst:9999999999:abc" },
	{ .stored = "$argon2id$v=19$m=19456,t=2,p=1$s$t", .has_value = true, .expected_peeled = "$argon2id$v=19$m=19456,t=2,p=1$s$t" },
	{ .stored = "argon2id$m=19456,t=2,p=1$s$t", .has_value = true, .expected_peeled = "argon2id$m=19456,t=2,p=1$s$t" },
	{ .stored = "tmp", .has_value = true, .expected_peeled = "tmp" },
	{ .stored = "tmp:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmpx:9999999999:abc", .has_value = true, .expected_peeled = "tmpx:9999999999:abc" },
	{ .stored = "TMP:9999999999:abc", .has_value = true, .expected_peeled = "TMP:9999999999:abc" },
	{ .stored = "tmp:9999999999", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:-1:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:+9999999999:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp: 9999999999:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999 :abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0x999999999:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999999999999:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:1:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:1700000000:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9000000000:abc", .has_value = true, .expected_peeled = "abc" },
	{ .stored = "tmp:000000009000000000:abc", .has_value = true, .expected_peeled = "abc" },
	{ .stored = "tmp:999999999999999999:", .has_value = true, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:0:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:9999999999:abc", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:99999999999:tmp:9000000000:ok", .has_value = true, .expected_peeled = "ok" },
	{ .stored = "tmp:9999999999:\x00a", .has_value = true, .expected_peeled = "\x00a" },
	{ .stored = "tmp:9\x00:a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:9999999999:!locked$x", .has_value = true, .expected_peeled = "!locked$x" },
	{ .stored = "tmp:0000000000000000001:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:", .has_value = true, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:x", .has_value = true, .expected_peeled = "x" },
	{ .stored = "tmp:9999999999:!locked$a", .has_value = true, .expected_peeled = "!locked$a" },
	{ .stored = "tmp:9999999999:rst:9999999999:h", .has_value = true, .expected_peeled = "rst:9999999999:h" },
	{ .stored = "tmp:bad:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:0:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:0:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:0:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:0:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:9999999999:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:9999999999:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:9999999999:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:9999999999:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:bad:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:bad:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:bad:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp:bad:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp::", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp::x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp::!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:0:tmp::rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:0:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:0:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:0:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:0:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:9999999999:", .has_value = true, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:9999999999:x", .has_value = true, .expected_peeled = "x" },
	{ .stored = "tmp:9999999999:tmp:9999999999:!locked$a", .has_value = true, .expected_peeled = "!locked$a" },
	{ .stored = "tmp:9999999999:tmp:9999999999:rst:9999999999:h", .has_value = true, .expected_peeled = "rst:9999999999:h" },
	{ .stored = "tmp:9999999999:tmp:bad:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:bad:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:bad:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp:bad:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp::", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp::x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp::!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:9999999999:tmp::rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:0:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:0:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:0:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:0:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:9999999999:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:9999999999:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:9999999999:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:9999999999:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:bad:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:bad:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:bad:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp:bad:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp::", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp::x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp::!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp:bad:tmp::rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:0:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:0:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:0:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:0:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:9999999999:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:9999999999:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:9999999999:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:9999999999:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:bad:", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:bad:x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:bad:!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp:bad:rst:9999999999:h", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp::", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp::x", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp::!locked$a", .has_value = false, .expected_peeled = "" },
	{ .stored = "tmp::tmp::rst:9999999999:h", .has_value = false, .expected_peeled = "" }
};

const LeanPasswordEnvelopePasswordVector[100] LEAN_PASSWORD_ENVELOPE_PASSWORD_VECTORS = {
	{ .password = "", .stored = "", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "plaintext", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "!locked", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "!locked$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "!locked$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "rst:9999999999:0000", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:0:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:bad:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:9999999999:", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:9999999999:!locked$x", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:9999999999:rst:9999999999:0000", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:9999999999:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:9999999999:tmp:9999999999:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$$$$$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=19456,t=2,p=1$s", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=19456,t=2,p=1$s$t$extra", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2i$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2d$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=18$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$bad$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=19456,$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=19456,t=2,p=2$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=0,t=0,p=0$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=8$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=19456,t=2,p=1$$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "$argon2id$v=19$m=19456,t=2,p=1$not!base64$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$m=19456,t=2,p=1$s", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$m=19456,t=2,p=1$s$t$extra", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$bad$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$m=8,bad$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "tmp:9999999999:argon2id$bad$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2id$m=19456,t=2,p=1$$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "", .stored = "argon2i$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "plaintext", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "!locked", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "!locked$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "!locked$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "rst:9999999999:0000", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "tmp:0:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "tmp:bad:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "tmp:9999999999:", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "tmp:9999999999:!locked$x", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "tmp:9999999999:rst:9999999999:0000", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "tmp:9999999999:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "tmp:9999999999:tmp:9999999999:$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$$$$$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$s", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$s$t$extra", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2i$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2d$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=18$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$bad$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=2$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=0,t=0,p=0$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=8$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$not!base64$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "argon2id$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "argon2id$m=19456,t=2,p=1$s", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "argon2id$m=19456,t=2,p=1$s$t$extra", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "argon2id$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "pw", .stored = "argon2id$bad$s$t", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "pw", .stored = "argon2id$$s$t", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "pw", .stored = "argon2id$m=8,bad$s$t", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "pw", .stored = "tmp:9999999999:argon2id$bad$s$t", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "pw", .stored = "argon2id$m=19456,t=2,p=1$$", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "pw", .stored = "argon2i$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "p", .stored = "tmp:9999999999:tmp:0:argon2id$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "p", .stored = "junk$argon2id$v=19$m=19456,t=2,p=1$s$t", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "p", .stored = "$argon2id$v=19$m=8$\x00$\x00", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "correta-mariposa-noturna-2026", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = true, .expected_needs_migration = false },
	{ .password = "wrong-password", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "correta-mariposa-noturna-2026", .stored = "$argon2id$v=19$m=8192,t=1,p=1$EBESExQVFhcYGRobHB0eHw$EQcoqWSkFxnrRd0a74W/gcz6BRoqtt6Y1/2fii3YsYc", .expected_current_matches = true, .expected_needs_migration = true },
	{ .password = "wrong-password", .stored = "$argon2id$v=19$m=8192,t=1,p=1$EBESExQVFhcYGRobHB0eHw$EQcoqWSkFxnrRd0a74W/gcz6BRoqtt6Y1/2fii3YsYc", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "correta-mariposa-noturna-2026", .stored = "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE=", .expected_current_matches = true, .expected_needs_migration = true },
	{ .password = "wrong-password", .stored = "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE=", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "correta-mariposa-noturna-2026", .stored = "tmp:9999999999:$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = true, .expected_needs_migration = false },
	{ .password = "correta-mariposa-noturna-2026", .stored = "tmp:9999999999:argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE=", .expected_current_matches = true, .expected_needs_migration = true },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0e$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHxA$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$EBESExQVFhcYGRobHB0e", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$EBESExQVFhcYGRobHB0eHw", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgo=", .expected_current_matches = false, .expected_needs_migration = true },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=2$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=0$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=7,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=0,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHx$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpF", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "$argon2id$v=19$m=19456,t=2,p=1$s$t$", .expected_current_matches = false, .expected_needs_migration = false },
	{ .password = "pw", .stored = "argon2id$m=19456,t=2,p=1$s$t$", .expected_current_matches = false, .expected_needs_migration = false }
};

const LeanPasswordEnvelopeResetRawVector[161] LEAN_PASSWORD_ENVELOPE_RESET_RAW_VECTORS = {
	{ .envelope = "rst:9000000000:ca5851b966401c5969aa26ea16278bd0cf7ae3425aabaa67e34d90773b3f46f7", .secret = "secret-reset-key", .expected_matches = true },
	{ .envelope = "rst:09000000000:ca5851b966401c5969aa26ea16278bd0cf7ae3425aabaa67e34d90773b3f46f7", .secret = "secret-reset-key", .expected_matches = true },
	{ .envelope = "rst:9000000001:ca5851b966401c5969aa26ea16278bd0cf7ae3425aabaa67e34d90773b3f46f7", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:9000000000:CA5851B966401C5969AA26EA16278BD0CF7AE3425AABAA67E34D90773B3F46F7", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:9000000000:ca5851b966401c5969aa26ea16278bd00f7ae3425aabaa67e34d90773b3f46f7", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:9000000000:ca5851b966401c5969aa26ea16278bd0cf7ae3425aabaa67e34d90773b3f46f0", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:9000000000:ca5851b966401c5969aa26ea16278bd0cf7ae3425aabaa67e34d90773b3f46f7", .secret = "wrong-secret", .expected_matches = false },
	{ .envelope = "rst:9000000000:ca5851b966401c5969aa26ea16278bd0cf7ae3425aabaa67e34d90773b3f46f7:extra", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:1700000000:abc176990f6cc72cfd540e9027ccdf9b8385051a8864c1548d8bdb1f12aa5b23", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:9000000000:440f3fcdd71fdfd76f139ccfaf7f71d67bd98eee91abfc722836e1eba1bc2a45", .secret = "", .expected_matches = false },
	{ .envelope = "rst:9000000000:1c5490cc98690360ea3e0d00873730e6f6250fe3ac08356bfc181fc0197d1496", .secret = "a\x00b", .expected_matches = true },
	{ .envelope = "rst:9000000000:1c5490cc98690360ea3e0d00873730e6f6250fe3ac08356bfc181fc0197d1496", .secret = "a\x00c", .expected_matches = false },
	{ .envelope = "rst:-9223372036854775808:00", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:9223372036854775807:00", .secret = "secret-reset-key", .expected_matches = false },
	{ .envelope = "rst:9999999999", .secret = "sec", .expected_matches = false },
	{ .envelope = "rst:", .secret = "sec", .expected_matches = false },
	{ .envelope = "!locked$rst:9999999999:00", .secret = "sec", .expected_matches = false },
	{ .envelope = "rst: 9999999999:00", .secret = "sec", .expected_matches = false },
	{ .envelope = "rst:+9999999999:00", .secret = "sec", .expected_matches = false },
	{ .envelope = "rst:0x999999999:00", .secret = "sec", .expected_matches = false },
	{ .envelope = "rst:9999999999:\x00", .secret = "sec", .expected_matches = false },
	{ .envelope = ":", .secret = "secret", .expected_matches = false },
	{ .envelope = ":00", .secret = "secret", .expected_matches = false },
	{ .envelope = ":000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = ":0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = ":00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "0:", .secret = "secret", .expected_matches = false },
	{ .envelope = "0:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "0:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "0:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "0:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "1700000000:", .secret = "secret", .expected_matches = false },
	{ .envelope = "1700000000:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "1700000000:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "1700000000:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "1700000000:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "-1:", .secret = "secret", .expected_matches = false },
	{ .envelope = "-1:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "-1:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "-1:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "-1:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "9999999999999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "abc:", .secret = "secret", .expected_matches = false },
	{ .envelope = "abc:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "abc:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "abc:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "abc:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst::", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst::00", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst::000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst::0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst::00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:0:", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:0:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:0:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:0:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:0:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:1700000000:", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:1700000000:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:1700000000:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:1700000000:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:1700000000:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:-1:", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:-1:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:-1:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:-1:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:-1:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:9999999999999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:abc:", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:abc:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:abc:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:abc:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "rst:abc:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST::", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST::00", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST::000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST::0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST::00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:0:", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:0:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:0:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:0:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:0:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:1700000000:", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:1700000000:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:1700000000:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:1700000000:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:1700000000:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:-1:", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:-1:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:-1:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:-1:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:-1:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:9999999999999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:abc:", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:abc:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:abc:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:abc:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "RST:abc:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999::", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999::00", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999::000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999::0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999::00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:0:", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:0:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:0:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:0:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:0:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:1700000000:", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:1700000000:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:1700000000:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:1700000000:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:1700000000:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:-1:", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:-1:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:-1:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:-1:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:-1:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999999999999:", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999999999999:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999999999999:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999999999999:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:9999999999999999999:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:abc:", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:abc:00", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:abc:000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:abc:0000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false },
	{ .envelope = "tmp:9999999999:abc:00000000000000000000000000000000000000000000000000000000000000000", .secret = "secret", .expected_matches = false }
};

const LeanPasswordEnvelopeResetSignVector[40] LEAN_PASSWORD_ENVELOPE_RESET_SIGN_VECTORS = {
	{ .deadline = (-9223372036854775807L - 1), .secret = "", .expected_signed_matches = false },
	{ .deadline = (-9223372036854775807L - 1), .secret = "s", .expected_signed_matches = false },
	{ .deadline = (-9223372036854775807L - 1), .secret = "a:b", .expected_signed_matches = false },
	{ .deadline = (-9223372036854775807L - 1), .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = false },
	{ .deadline = -1L, .secret = "", .expected_signed_matches = false },
	{ .deadline = -1L, .secret = "s", .expected_signed_matches = false },
	{ .deadline = -1L, .secret = "a:b", .expected_signed_matches = false },
	{ .deadline = -1L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = false },
	{ .deadline = 0L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 0L, .secret = "s", .expected_signed_matches = false },
	{ .deadline = 0L, .secret = "a:b", .expected_signed_matches = false },
	{ .deadline = 0L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = false },
	{ .deadline = 1L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 1L, .secret = "s", .expected_signed_matches = false },
	{ .deadline = 1L, .secret = "a:b", .expected_signed_matches = false },
	{ .deadline = 1L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = false },
	{ .deadline = 1700000000L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 1700000000L, .secret = "s", .expected_signed_matches = false },
	{ .deadline = 1700000000L, .secret = "a:b", .expected_signed_matches = false },
	{ .deadline = 1700000000L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = false },
	{ .deadline = 9000000000L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 9000000000L, .secret = "s", .expected_signed_matches = true },
	{ .deadline = 9000000000L, .secret = "a:b", .expected_signed_matches = true },
	{ .deadline = 9000000000L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = true },
	{ .deadline = 9999999999L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 9999999999L, .secret = "s", .expected_signed_matches = true },
	{ .deadline = 9999999999L, .secret = "a:b", .expected_signed_matches = true },
	{ .deadline = 9999999999L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = true },
	{ .deadline = 999999999999999999L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 999999999999999999L, .secret = "s", .expected_signed_matches = true },
	{ .deadline = 999999999999999999L, .secret = "a:b", .expected_signed_matches = true },
	{ .deadline = 999999999999999999L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = true },
	{ .deadline = 1000000000000000000L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 1000000000000000000L, .secret = "s", .expected_signed_matches = false },
	{ .deadline = 1000000000000000000L, .secret = "a:b", .expected_signed_matches = false },
	{ .deadline = 1000000000000000000L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = false },
	{ .deadline = 9223372036854775807L, .secret = "", .expected_signed_matches = false },
	{ .deadline = 9223372036854775807L, .secret = "s", .expected_signed_matches = false },
	{ .deadline = 9223372036854775807L, .secret = "a:b", .expected_signed_matches = false },
	{ .deadline = 9223372036854775807L, .secret = "0123456789abcdef0123456789abcdef", .expected_signed_matches = false }
};

fn void lean_password_envelope_prefixes_test() @test
{
	test::@check(PasswordPrefix.LOCKED.text == "!locked$", "locked prefix matches");
	test::@check(PasswordPrefix.TEMPORARY.text == "tmp:", "temporary prefix matches");
	test::@check(PasswordPrefix.RESET_LINK.text == "rst:", "reset_link prefix matches");
	test::@check(PasswordPrefix.PHC_HASH.text == "$argon2id$v=19$m=19456,t=2,p=1$", "phc_hash prefix matches");
	test::@check(Argon2Parameter.MEMORY.key == "m", "memory key matches");
	test::@check(Argon2Parameter.TIME_COST.key == "t", "time_cost key matches");
	test::@check(Argon2Parameter.PARALLELISM.key == "p", "parallelism key matches");
}

fn void lean_password_envelope_capped_digits_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_CAPPED_DIGIT_VECTORS)
	{
		long? actual = read_the_capped_digit_number_from_the_span(vec.number_span, vec.max_digits);
		bool actual_has = false;
		long actual_val = 0L;
		if (try long v = actual)
		{
			actual_has = true;
			actual_val = v;
		}
		test::@check(actual_has == vec.has_value, "capped_digit presence mismatch at vector %d", idx);
		test::@check(actual_val == vec.expected_value, "capped_digit value mismatch at vector %d", idx);
	}
}

fn void lean_password_envelope_deadlines_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_DEADLINE_VECTORS)
	{
		long? actual = read_the_deadline_number_from_the_span(vec.number_span);
		bool actual_has = false;
		long actual_val = 0L;
		if (try long v = actual)
		{
			actual_has = true;
			actual_val = v;
		}
		test::@check(actual_has == vec.has_value, "deadline presence mismatch at vector %d", idx);
		test::@check(actual_val == vec.expected_value, "deadline value mismatch at vector %d", idx);
	}
}

fn void lean_password_envelope_param_segments_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_SEGMENT_VECTORS)
	{
		Argon2Parameters params = { .memory_kibibytes = 19456L, .time_cost = 2L, .parallelism = 1L };
		bool actual_ok = true;
		if (catch read_one_parameter_segment(vec.segment_span, &params))
		{
			actual_ok = false;
		}
		test::@check(actual_ok == vec.expected_ok, "segment status mismatch at vector %d", idx);
		test::@check(params.memory_kibibytes == vec.expected_memory, "segment memory mismatch at vector %d", idx);
		test::@check(params.time_cost == vec.expected_time_cost, "segment time_cost mismatch at vector %d", idx);
		test::@check(params.parallelism == vec.expected_parallelism, "segment parallelism mismatch at vector %d", idx);
	}
}

fn void lean_password_envelope_argon2_params_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_PARAMS_VECTORS)
	{
		Argon2Parameters params = { };
		bool known_invalid = false;
		bool unknown_segment = false;
		bool unknown_name = false;
		read_the_argon2_parameters(vec.parameters_span, &params, &known_invalid, &unknown_segment, &unknown_name);
		test::@check(params.memory_kibibytes == vec.expected_memory, "params memory mismatch at vector %d", idx);
		test::@check(params.time_cost == vec.expected_time_cost, "params time_cost mismatch at vector %d", idx);
		test::@check(params.parallelism == vec.expected_parallelism, "params parallelism mismatch at vector %d", idx);
		test::@check(known_invalid == vec.expected_known_invalid, "params known_invalid mismatch at vector %d", idx);
		test::@check(unknown_segment == vec.expected_unknown_segment, "params unknown_segment mismatch at vector %d", idx);
		test::@check(unknown_name == vec.expected_unknown_name, "params unknown_name mismatch at vector %d", idx);
		Argon2ParametersParse parsed = check_if_the_argon2_parameters_raised_a_flag(vec.parameters_span);
		test::@check(parsed.raised_flag == vec.expected_raised_flag, "params raised_flag mismatch at vector %d", idx);
		test::@check(parsed.parameters.memory_kibibytes == vec.expected_memory, "parsed memory mismatch at vector %d", idx);
		test::@check(parsed.parameters.time_cost == vec.expected_time_cost, "parsed time_cost mismatch at vector %d", idx);
		test::@check(parsed.parameters.parallelism == vec.expected_parallelism, "parsed parallelism mismatch at vector %d", idx);
	}
}

fn void lean_password_envelope_peel_temporary_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_PEEL_VECTORS)
	{
		String? actual = peel_the_temporary_envelopes(vec.stored);
		bool actual_has = false;
		String actual_peeled = "";
		if (try String s = actual)
		{
			actual_has = true;
			actual_peeled = s;
		}
		test::@check(actual_has == vec.has_value, "peel presence mismatch at vector %d", idx);
		if (actual_has && vec.has_value)
		{
			test::@check(actual_peeled == vec.expected_peeled, "peel text mismatch at vector %d", idx);
		}
	}
	long now_sec = get_the_current_time();
	while (get_the_current_time() != now_sec) { now_sec = get_the_current_time(); }
	String at_now = string::tformat("tmp:%d:ok", now_sec);
	String before_now = string::tformat("tmp:%d:ok", now_sec - 1L);
	String after_now = string::tformat("tmp:%d:ok", now_sec + 60L);
	if (get_the_current_time() == now_sec)
	{
		String? r_at = peel_the_temporary_envelopes(at_now);
		test::@check(!@catch(r_at), "peel accepts deadline == now");
		String? r_before = peel_the_temporary_envelopes(before_now);
		test::@check(@catch(r_before), "peel refuses deadline == now - 1");
		String? r_after = peel_the_temporary_envelopes(after_now);
		test::@check(!@catch(r_after), "peel accepts deadline == now + 60");
	}
}

fn void lean_password_envelope_password_classify_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_PASSWORD_VECTORS)
	{
		PasswordVerdict verdict = check_the_password(vec.password, vec.stored);
		test::@check(verdict.current_matches == vec.expected_current_matches, "password current_matches mismatch at vector %d", idx);
		test::@check(verdict.needs_migration == vec.expected_needs_migration, "password needs_migration mismatch at vector %d", idx);
	}
	PasswordVerdict direct_junk = check_the_phc("correta-mariposa-noturna-2026", "junk$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE");
	test::@check(!direct_junk.current_matches && !direct_junk.needs_migration, "direct check_the_phc refuses non-empty prefix before $");
}

fn void lean_password_envelope_reset_raw_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_RESET_RAW_VECTORS)
	{
		bool actual = check_if_the_reset_link_secret_matches(vec.envelope, vec.secret);
		test::@check(actual == vec.expected_matches, "reset raw match mismatch at vector %d", idx);
	}
}

fn void lean_password_envelope_reset_sign_test() @test
{
	foreach (idx, vec : LEAN_PASSWORD_ENVELOPE_RESET_SIGN_VECTORS)
	{
		String signed_env = sign_the_reset_link_secret(vec.deadline, vec.secret);
		bool actual = check_if_the_reset_link_secret_matches(signed_env, vec.secret);
		test::@check(actual == vec.expected_signed_matches, "reset sign match mismatch at vector %d", idx);
		String tampered = string::tformat("X%s", signed_env[1..]);
		test::@check(!check_if_the_reset_link_secret_matches(tampered, vec.secret), "reset tampered prefix refused at vector %d", idx);
		if (vec.expected_signed_matches && vec.deadline < 100000000000000000L)
		{
			String padded = string::tformat("rst:0%s", signed_env[4..]);
			test::@check(check_if_the_reset_link_secret_matches(padded, vec.secret), "reset leading zero accepted at vector %d", idx);
		}
	}
	long now_sec = get_the_current_time();
	while (get_the_current_time() != now_sec) { now_sec = get_the_current_time(); }
	String env_at = sign_the_reset_link_secret(now_sec, "boundary-secret");
	String env_before = sign_the_reset_link_secret(now_sec - 1L, "boundary-secret");
	if (get_the_current_time() == now_sec)
	{
		test::@check(check_if_the_reset_link_secret_matches(env_at, "boundary-secret"), "reset accepts deadline == now");
		test::@check(!check_if_the_reset_link_secret_matches(env_before, "boundary-secret"), "reset refuses deadline == now - 1");
	}
}
