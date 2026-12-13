module foundation::auth;
import std::encoding::base64;
struct LeanTokenTextStartsWithVector
{
	String text;
	String prefix_text;
	bool expected;
}

struct LeanTokenTextSplitVector
{
	String token;
	sz buffer_capacity;
	bool expected_ok;
	sz expected_last_dot_position;
	sz expected_parts_start;
	sz expected_part_count;
}

struct LeanTokenTextWholeNumberVector
{
	String number_span;
	bool expected_ok;
	long expected_value;
}

struct LeanTokenTextCookieReadVector
{
	String cookie_header;
	sz destination_len;
	bool expected_ok;
	String expected_token;
}

struct LeanTokenTextAuthReadVector
{
	String authorization_header;
	sz destination_len;
	bool expected_ok;
	String expected_token;
}

struct LeanTokenTextHeaderReadVector
{
	String cookie_header;
	String authorization_header;
	sz destination_len;
	bool expected_ok;
	String expected_token;
}

struct LeanTokenTextCookieWriteVector
{
	String token;
	long maximum_age_seconds;
	bool is_development;
	String expected_header;
}

struct LeanTokenTextSessionCookieVector
{
	String token;
	bool is_development;
	String expected_header;
}

struct LeanTokenTextExpiredCookieVector
{
	bool is_development;
	String expected_header;
}

struct LeanTokenTextAnonymousBodyVector
{
	String token;
	String expected_body;
}

struct LeanTokenTextHmacSignatureVector
{
	String manifest;
	String received_signature;
	String secret;
	bool expected;
}

struct LeanTokenTextSignatureMatchVector
{
	String key;
	String payload;
	String signature;
	bool expected;
}

struct LeanTokenTextSessionTokenVector
{
	String key;
	String token;
	bool expected_ok;
	long expected_client_id;
	long expected_token_version;
}

const LeanTokenTextStartsWithVector[*] LEAN_TOKENTEXT_STARTS_WITH_VECTORS = {
	{ .text = "", .prefix_text = "", .expected = true },
	{ .text = "Bearer tok", .prefix_text = "", .expected = true },
	{ .text = "", .prefix_text = "a", .expected = false },
	{ .text = "Bea", .prefix_text = "Bearer ", .expected = false },
	{ .text = "Bearer", .prefix_text = "Bearer ", .expected = false },
	{ .text = "Bearer ", .prefix_text = "Bearer ", .expected = true },
	{ .text = "bearer tok", .prefix_text = "Bearer ", .expected = true },
	{ .text = "BEARER tok", .prefix_text = "Bearer ", .expected = true },
	{ .text = "bEaReR tok", .prefix_text = "Bearer ", .expected = true },
	{ .text = "Bearer\x09tok", .prefix_text = "Bearer ", .expected = false },
	{ .text = " Bearer tok", .prefix_text = "Bearer ", .expected = false },
	{ .text = "Be@rer tok", .prefix_text = "Bearer ", .expected = false },
	{ .text = "Be[rer tok", .prefix_text = "Bearer ", .expected = false },
	{ .text = "Be{rer tok", .prefix_text = "Bearer ", .expected = false },
	{ .text = "@", .prefix_text = "`", .expected = false },
	{ .text = "`", .prefix_text = "@", .expected = false },
	{ .text = "[", .prefix_text = "{", .expected = false },
	{ .text = "{", .prefix_text = "[", .expected = false },
	{ .text = "Az", .prefix_text = "aZ", .expected = true },
	{ .text = "aZ", .prefix_text = "Az", .expected = true },
	{ .text = "\x00A", .prefix_text = "\x00a", .expected = true },
	{ .text = "\x00A", .prefix_text = "\x01a", .expected = false },
	{ .text = "\xc1A", .prefix_text = "\xe1a", .expected = false },
	{ .text = "\xe1A", .prefix_text = "\xe1a", .expected = true },
	{ .text = "\xffz", .prefix_text = "\xffZ", .expected = true },
	{ .text = "", .prefix_text = "aa", .expected = false },
	{ .text = "", .prefix_text = "aA", .expected = false },
	{ .text = "", .prefix_text = "a@", .expected = false },
	{ .text = "", .prefix_text = "Aa", .expected = false },
	{ .text = "", .prefix_text = "AA", .expected = false },
	{ .text = "", .prefix_text = "A@", .expected = false },
	{ .text = "", .prefix_text = "@a", .expected = false },
	{ .text = "", .prefix_text = "@A", .expected = false },
	{ .text = "", .prefix_text = "@@", .expected = false },
	{ .text = "a", .prefix_text = "aa", .expected = false },
	{ .text = "a", .prefix_text = "aA", .expected = false },
	{ .text = "a", .prefix_text = "a@", .expected = false },
	{ .text = "a", .prefix_text = "Aa", .expected = false },
	{ .text = "a", .prefix_text = "AA", .expected = false },
	{ .text = "a", .prefix_text = "A@", .expected = false },
	{ .text = "a", .prefix_text = "@a", .expected = false },
	{ .text = "a", .prefix_text = "@A", .expected = false },
	{ .text = "a", .prefix_text = "@@", .expected = false },
	{ .text = "A", .prefix_text = "aa", .expected = false },
	{ .text = "A", .prefix_text = "aA", .expected = false },
	{ .text = "A", .prefix_text = "a@", .expected = false },
	{ .text = "A", .prefix_text = "Aa", .expected = false },
	{ .text = "A", .prefix_text = "AA", .expected = false },
	{ .text = "A", .prefix_text = "A@", .expected = false },
	{ .text = "A", .prefix_text = "@a", .expected = false },
	{ .text = "A", .prefix_text = "@A", .expected = false },
	{ .text = "A", .prefix_text = "@@", .expected = false },
	{ .text = "@", .prefix_text = "aa", .expected = false },
	{ .text = "@", .prefix_text = "aA", .expected = false },
	{ .text = "@", .prefix_text = "a@", .expected = false },
	{ .text = "@", .prefix_text = "Aa", .expected = false },
	{ .text = "@", .prefix_text = "AA", .expected = false },
	{ .text = "@", .prefix_text = "A@", .expected = false },
	{ .text = "@", .prefix_text = "@a", .expected = false },
	{ .text = "@", .prefix_text = "@A", .expected = false },
	{ .text = "@", .prefix_text = "@@", .expected = false },
	{ .text = "aa", .prefix_text = "aa", .expected = true },
	{ .text = "aa", .prefix_text = "aA", .expected = true },
	{ .text = "aa", .prefix_text = "a@", .expected = false },
	{ .text = "aa", .prefix_text = "Aa", .expected = true },
	{ .text = "aa", .prefix_text = "AA", .expected = true },
	{ .text = "aa", .prefix_text = "A@", .expected = false },
	{ .text = "aa", .prefix_text = "@a", .expected = false },
	{ .text = "aa", .prefix_text = "@A", .expected = false },
	{ .text = "aa", .prefix_text = "@@", .expected = false },
	{ .text = "aA", .prefix_text = "aa", .expected = true },
	{ .text = "aA", .prefix_text = "aA", .expected = true },
	{ .text = "aA", .prefix_text = "a@", .expected = false },
	{ .text = "aA", .prefix_text = "Aa", .expected = true },
	{ .text = "aA", .prefix_text = "AA", .expected = true },
	{ .text = "aA", .prefix_text = "A@", .expected = false },
	{ .text = "aA", .prefix_text = "@a", .expected = false },
	{ .text = "aA", .prefix_text = "@A", .expected = false },
	{ .text = "aA", .prefix_text = "@@", .expected = false },
	{ .text = "a@", .prefix_text = "aa", .expected = false },
	{ .text = "a@", .prefix_text = "aA", .expected = false },
	{ .text = "a@", .prefix_text = "a@", .expected = true },
	{ .text = "a@", .prefix_text = "Aa", .expected = false },
	{ .text = "a@", .prefix_text = "AA", .expected = false },
	{ .text = "a@", .prefix_text = "A@", .expected = true },
	{ .text = "a@", .prefix_text = "@a", .expected = false },
	{ .text = "a@", .prefix_text = "@A", .expected = false },
	{ .text = "a@", .prefix_text = "@@", .expected = false },
	{ .text = "Aa", .prefix_text = "aa", .expected = true },
	{ .text = "Aa", .prefix_text = "aA", .expected = true },
	{ .text = "Aa", .prefix_text = "a@", .expected = false },
	{ .text = "Aa", .prefix_text = "Aa", .expected = true },
	{ .text = "Aa", .prefix_text = "AA", .expected = true },
	{ .text = "Aa", .prefix_text = "A@", .expected = false },
	{ .text = "Aa", .prefix_text = "@a", .expected = false },
	{ .text = "Aa", .prefix_text = "@A", .expected = false },
	{ .text = "Aa", .prefix_text = "@@", .expected = false },
	{ .text = "AA", .prefix_text = "aa", .expected = true },
	{ .text = "AA", .prefix_text = "aA", .expected = true },
	{ .text = "AA", .prefix_text = "a@", .expected = false },
	{ .text = "AA", .prefix_text = "Aa", .expected = true },
	{ .text = "AA", .prefix_text = "AA", .expected = true },
	{ .text = "AA", .prefix_text = "A@", .expected = false },
	{ .text = "AA", .prefix_text = "@a", .expected = false },
	{ .text = "AA", .prefix_text = "@A", .expected = false },
	{ .text = "AA", .prefix_text = "@@", .expected = false },
	{ .text = "A@", .prefix_text = "aa", .expected = false },
	{ .text = "A@", .prefix_text = "aA", .expected = false },
	{ .text = "A@", .prefix_text = "a@", .expected = true },
	{ .text = "A@", .prefix_text = "Aa", .expected = false },
	{ .text = "A@", .prefix_text = "AA", .expected = false },
	{ .text = "A@", .prefix_text = "A@", .expected = true },
	{ .text = "A@", .prefix_text = "@a", .expected = false },
	{ .text = "A@", .prefix_text = "@A", .expected = false },
	{ .text = "A@", .prefix_text = "@@", .expected = false },
	{ .text = "@a", .prefix_text = "aa", .expected = false },
	{ .text = "@a", .prefix_text = "aA", .expected = false },
	{ .text = "@a", .prefix_text = "a@", .expected = false },
	{ .text = "@a", .prefix_text = "Aa", .expected = false },
	{ .text = "@a", .prefix_text = "AA", .expected = false },
	{ .text = "@a", .prefix_text = "A@", .expected = false },
	{ .text = "@a", .prefix_text = "@a", .expected = true },
	{ .text = "@a", .prefix_text = "@A", .expected = true },
	{ .text = "@a", .prefix_text = "@@", .expected = false },
	{ .text = "@A", .prefix_text = "aa", .expected = false },
	{ .text = "@A", .prefix_text = "aA", .expected = false },
	{ .text = "@A", .prefix_text = "a@", .expected = false },
	{ .text = "@A", .prefix_text = "Aa", .expected = false },
	{ .text = "@A", .prefix_text = "AA", .expected = false },
	{ .text = "@A", .prefix_text = "A@", .expected = false },
	{ .text = "@A", .prefix_text = "@a", .expected = true },
	{ .text = "@A", .prefix_text = "@A", .expected = true },
	{ .text = "@A", .prefix_text = "@@", .expected = false },
	{ .text = "@@", .prefix_text = "aa", .expected = false },
	{ .text = "@@", .prefix_text = "aA", .expected = false },
	{ .text = "@@", .prefix_text = "a@", .expected = false },
	{ .text = "@@", .prefix_text = "Aa", .expected = false },
	{ .text = "@@", .prefix_text = "AA", .expected = false },
	{ .text = "@@", .prefix_text = "A@", .expected = false },
	{ .text = "@@", .prefix_text = "@a", .expected = false },
	{ .text = "@@", .prefix_text = "@A", .expected = false },
	{ .text = "@@", .prefix_text = "@@", .expected = true }
};

const String[*] LEAN_TOKENTEXT_SPLIT_PARTS = {
	"",
	"",
	"",
	"",
	"",
	"",
	"a",
	"a",
	"",
	"a",
	"",
	"b",
	"v1",
	"42",
	"9999999999",
	"sig",
	"v1",
	"42",
	"7",
	"9999999999",
	"sig",
	"v1",
	"42",
	"7",
	"9999999999",
	"sig",
	"extra",
	"a",
	"b",
	"c",
	"d",
	"e",
	"a\x00b",
	"c",
	"\xc3\xa1",
	"\xc3\xa9",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"",
	"a",
	"",
	"a",
	"",
	"a",
	"",
	"",
	"a",
	"",
	"a",
	"",
	"a",
	"",
	"",
	"",
	"",
	"",
	"",
	"aa",
	"",
	"aa",
	"",
	"aa",
	"",
	"a",
	"a",
	"a",
	"a",
	"a",
	"a",
	"a",
	"",
	"",
	"a",
	"",
	"",
	"",
	"aa",
	"",
	"aa",
	"",
	"aa",
	"",
	"a",
	"",
	"",
	"a",
	"",
	"",
	"",
	"a",
	"",
	"",
	"a",
	"",
	"",
	"",
	""
};

const LeanTokenTextSplitVector[*] LEAN_TOKENTEXT_SPLIT_VECTORS = {
	{ .token = "", .buffer_capacity = 5, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 0, .expected_part_count = 0 },
	{ .token = "abc", .buffer_capacity = 5, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 0, .expected_part_count = 0 },
	{ .token = ".", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 0, .expected_part_count = 0 },
	{ .token = ".", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 0, .expected_part_count = 0 },
	{ .token = ".", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 0, .expected_part_count = 2 },
	{ .token = "..", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 2, .expected_part_count = 0 },
	{ .token = "..", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 2, .expected_part_count = 3 },
	{ .token = ".a", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 5, .expected_part_count = 2 },
	{ .token = "a.", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 7, .expected_part_count = 2 },
	{ .token = "a..b", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 9, .expected_part_count = 3 },
	{ .token = "v1.42.9999999999.sig", .buffer_capacity = 5, .expected_ok = true, .expected_last_dot_position = 16, .expected_parts_start = 12, .expected_part_count = 4 },
	{ .token = "v1.42.7.9999999999.sig", .buffer_capacity = 5, .expected_ok = true, .expected_last_dot_position = 18, .expected_parts_start = 16, .expected_part_count = 5 },
	{ .token = "v1.42.7.9999999999.sig", .buffer_capacity = 4, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 21, .expected_part_count = 0 },
	{ .token = "v1.42.7.9999999999.sig.extra", .buffer_capacity = 5, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 21, .expected_part_count = 0 },
	{ .token = "v1.42.7.9999999999.sig.extra", .buffer_capacity = 6, .expected_ok = true, .expected_last_dot_position = 22, .expected_parts_start = 21, .expected_part_count = 6 },
	{ .token = "a.b.c.d.e", .buffer_capacity = 5, .expected_ok = true, .expected_last_dot_position = 7, .expected_parts_start = 27, .expected_part_count = 5 },
	{ .token = "a.b.c.d.e.f", .buffer_capacity = 5, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 32, .expected_part_count = 0 },
	{ .token = "a\x00b.c", .buffer_capacity = 5, .expected_ok = true, .expected_last_dot_position = 3, .expected_parts_start = 32, .expected_part_count = 2 },
	{ .token = "\xc3\xa1.\xc3\xa9", .buffer_capacity = 5, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 34, .expected_part_count = 2 },
	{ .token = "....", .buffer_capacity = 5, .expected_ok = true, .expected_last_dot_position = 3, .expected_parts_start = 36, .expected_part_count = 5 },
	{ .token = ".....", .buffer_capacity = 5, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 41, .expected_part_count = 0 },
	{ .token = ".....", .buffer_capacity = 6, .expected_ok = true, .expected_last_dot_position = 4, .expected_parts_start = 41, .expected_part_count = 6 },
	{ .token = "", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "", .buffer_capacity = 3, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "", .buffer_capacity = 4, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "a", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "a", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "a", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "a", .buffer_capacity = 3, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = "a", .buffer_capacity = 4, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = ".", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = ".", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 0 },
	{ .token = ".", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 47, .expected_part_count = 2 },
	{ .token = ".", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 49, .expected_part_count = 2 },
	{ .token = ".", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 51, .expected_part_count = 2 },
	{ .token = "aa", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 53, .expected_part_count = 0 },
	{ .token = "aa", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 53, .expected_part_count = 0 },
	{ .token = "aa", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 53, .expected_part_count = 0 },
	{ .token = "aa", .buffer_capacity = 3, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 53, .expected_part_count = 0 },
	{ .token = "aa", .buffer_capacity = 4, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 53, .expected_part_count = 0 },
	{ .token = "a.", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 53, .expected_part_count = 0 },
	{ .token = "a.", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 53, .expected_part_count = 0 },
	{ .token = "a.", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 53, .expected_part_count = 2 },
	{ .token = "a.", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 55, .expected_part_count = 2 },
	{ .token = "a.", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 57, .expected_part_count = 2 },
	{ .token = ".a", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 59, .expected_part_count = 0 },
	{ .token = ".a", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 59, .expected_part_count = 0 },
	{ .token = ".a", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 59, .expected_part_count = 2 },
	{ .token = ".a", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 61, .expected_part_count = 2 },
	{ .token = ".a", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 63, .expected_part_count = 2 },
	{ .token = "..", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 65, .expected_part_count = 0 },
	{ .token = "..", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 65, .expected_part_count = 0 },
	{ .token = "..", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 65, .expected_part_count = 0 },
	{ .token = "..", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 65, .expected_part_count = 3 },
	{ .token = "..", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 68, .expected_part_count = 3 },
	{ .token = "aaa", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 71, .expected_part_count = 0 },
	{ .token = "aaa", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 71, .expected_part_count = 0 },
	{ .token = "aaa", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 71, .expected_part_count = 0 },
	{ .token = "aaa", .buffer_capacity = 3, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 71, .expected_part_count = 0 },
	{ .token = "aaa", .buffer_capacity = 4, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 71, .expected_part_count = 0 },
	{ .token = "aa.", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 71, .expected_part_count = 0 },
	{ .token = "aa.", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 71, .expected_part_count = 0 },
	{ .token = "aa.", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 71, .expected_part_count = 2 },
	{ .token = "aa.", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 73, .expected_part_count = 2 },
	{ .token = "aa.", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 75, .expected_part_count = 2 },
	{ .token = "a.a", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 77, .expected_part_count = 0 },
	{ .token = "a.a", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 77, .expected_part_count = 0 },
	{ .token = "a.a", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 77, .expected_part_count = 2 },
	{ .token = "a.a", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 79, .expected_part_count = 2 },
	{ .token = "a.a", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 81, .expected_part_count = 2 },
	{ .token = "a..", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 83, .expected_part_count = 0 },
	{ .token = "a..", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 83, .expected_part_count = 0 },
	{ .token = "a..", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 83, .expected_part_count = 0 },
	{ .token = "a..", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 83, .expected_part_count = 3 },
	{ .token = "a..", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 86, .expected_part_count = 3 },
	{ .token = ".aa", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 89, .expected_part_count = 0 },
	{ .token = ".aa", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 89, .expected_part_count = 0 },
	{ .token = ".aa", .buffer_capacity = 2, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 89, .expected_part_count = 2 },
	{ .token = ".aa", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 91, .expected_part_count = 2 },
	{ .token = ".aa", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 0, .expected_parts_start = 93, .expected_part_count = 2 },
	{ .token = ".a.", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 95, .expected_part_count = 0 },
	{ .token = ".a.", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 95, .expected_part_count = 0 },
	{ .token = ".a.", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 95, .expected_part_count = 0 },
	{ .token = ".a.", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 95, .expected_part_count = 3 },
	{ .token = ".a.", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 98, .expected_part_count = 3 },
	{ .token = "..a", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 101, .expected_part_count = 0 },
	{ .token = "..a", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 101, .expected_part_count = 0 },
	{ .token = "..a", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 101, .expected_part_count = 0 },
	{ .token = "..a", .buffer_capacity = 3, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 101, .expected_part_count = 3 },
	{ .token = "..a", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 1, .expected_parts_start = 104, .expected_part_count = 3 },
	{ .token = "...", .buffer_capacity = 0, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 107, .expected_part_count = 0 },
	{ .token = "...", .buffer_capacity = 1, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 107, .expected_part_count = 0 },
	{ .token = "...", .buffer_capacity = 2, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 107, .expected_part_count = 0 },
	{ .token = "...", .buffer_capacity = 3, .expected_ok = false, .expected_last_dot_position = 0, .expected_parts_start = 107, .expected_part_count = 0 },
	{ .token = "...", .buffer_capacity = 4, .expected_ok = true, .expected_last_dot_position = 2, .expected_parts_start = 107, .expected_part_count = 4 }
};

const LeanTokenTextWholeNumberVector[*] LEAN_TOKENTEXT_WHOLE_NUMBER_VECTORS = {
	{ .number_span = "", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "-", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "+0", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "-0", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "00", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "00042", .expected_ok = true, .expected_value = 42L },
	{ .number_span = "-00042", .expected_ok = true, .expected_value = -42L },
	{ .number_span = "+00042", .expected_ok = true, .expected_value = 42L },
	{ .number_span = "++1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "--1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+-1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " 1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "1 ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "\x091", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "1\x0a", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+ 1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "- 1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0x10", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0X10", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0b10", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0B10", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0o10", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0O10", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "-0x1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+0b1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "1a", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "a1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "1_000", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "1.0", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "1e2", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "1\x002", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "\x80", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "9223372036854775807", .expected_ok = true, .expected_value = 9223372036854775807L },
	{ .number_span = "+9223372036854775807", .expected_ok = true, .expected_value = 9223372036854775807L },
	{ .number_span = "9223372036854775808", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "-9223372036854775808", .expected_ok = true, .expected_value = (-9223372036854775807L - 1) },
	{ .number_span = "-9223372036854775809", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0000000000000000000009223372036854775807", .expected_ok = true, .expected_value = 9223372036854775807L },
	{ .number_span = "-000000000000000000009223372036854775808", .expected_ok = true, .expected_value = (-9223372036854775807L - 1) },
	{ .number_span = "99999999999999999999", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "-99999999999999999999", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "\x0b1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "\x0c1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "\x0d1", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+9223372036854775808", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+000000000000000000009223372036854775807", .expected_ok = true, .expected_value = 9223372036854775807L },
	{ .number_span = "-000000000000000000009223372036854775809", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "123\x00", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "9", .expected_ok = true, .expected_value = 9L },
	{ .number_span = "+", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "-", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "x", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "00", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "09", .expected_ok = true, .expected_value = 9L },
	{ .number_span = "0+", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0-", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0 ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "0x", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "90", .expected_ok = true, .expected_value = 90L },
	{ .number_span = "99", .expected_ok = true, .expected_value = 99L },
	{ .number_span = "9+", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "9-", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "9 ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "9x", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+0", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "+9", .expected_ok = true, .expected_value = 9L },
	{ .number_span = "++", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+-", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+ ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "+x", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "-0", .expected_ok = true, .expected_value = 0L },
	{ .number_span = "-9", .expected_ok = true, .expected_value = -9L },
	{ .number_span = "-+", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "--", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "- ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "-x", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " 0", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " 9", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " +", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " -", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "  ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = " x", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "x0", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "x9", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "x+", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "x-", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "x ", .expected_ok = false, .expected_value = 0L },
	{ .number_span = "xx", .expected_ok = false, .expected_value = 0L }
};

const LeanTokenTextCookieReadVector[*] LEAN_TOKENTEXT_COOKIE_READ_VECTORS = {
	{ .cookie_header = "", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = ";", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = ";;;", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=   ", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "  auth=\x09\x0d\x0a  ", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=tok", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = " auth=tok ", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = "\x09auth=tok\x0d\x0a", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = ";;other=1; auth=tok; theme=dark;", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = "AUTH=tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "Auth=tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "xauth=tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth_id=tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth =tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth= tok ", .destination_len = 16, .expected_ok = true, .expected_token = " tok" },
	{ .cookie_header = "auth=; auth=second", .destination_len = 16, .expected_ok = true, .expected_token = "second" },
	{ .cookie_header = "auth=   ; auth=second", .destination_len = 16, .expected_ok = true, .expected_token = "second" },
	{ .cookie_header = "other=1; auth=first; auth=second", .destination_len = 16, .expected_ok = true, .expected_token = "first" },
	{ .cookie_header = "auth=toolong; auth=ok", .destination_len = 5, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=abc", .destination_len = 0, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=abc", .destination_len = 1, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=abc", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=abc", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=abc", .destination_len = 4, .expected_ok = true, .expected_token = "abc" },
	{ .cookie_header = "auth=a b", .destination_len = 16, .expected_ok = true, .expected_token = "a b" },
	{ .cookie_header = "auth=a\x00b", .destination_len = 16, .expected_ok = true, .expected_token = "a\x00b" },
	{ .cookie_header = "auth=v1.1.2.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure", .destination_len = 64, .expected_ok = true, .expected_token = "v1.1.2.sig" },
	{ .cookie_header = "auth=v1.1.2.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800", .destination_len = 64, .expected_ok = true, .expected_token = "v1.1.2.sig" },
	{ .cookie_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure", .destination_len = 64, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", .destination_len = 256, .expected_ok = true, .expected_token = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" },
	{ .cookie_header = "auth=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", .destination_len = 256, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=\x0btok\x0c", .destination_len = 16, .expected_ok = true, .expected_token = "\x0btok" },
	{ .cookie_header = "auth=\x0b\x0c\x0d", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "Max-Age=10; auth=tok", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = "foo=auth=tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=a=b", .destination_len = 16, .expected_ok = true, .expected_token = "a=b" },
	{ .cookie_header = "auth=\"tok\"", .destination_len = 16, .expected_ok = true, .expected_token = "\"tok\"" },
	{ .cookie_header = "auth=tok\x0d\x0aX: y", .destination_len = 32, .expected_ok = true, .expected_token = "tok\x0d\x0aX: y" },
	{ .cookie_header = "", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "AUTH=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "x=1", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = " ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = ";", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = ";auth=", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = ";auth=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = ";auth=ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = ";AUTH=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = ";x=1", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "; ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=;", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=;auth=", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=;auth=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=;auth=ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=;AUTH=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=;x=1", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=; ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=a;", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=a;auth=", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=a;auth=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=a;auth=ab", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=a;AUTH=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=a;x=1", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=a; ", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "auth=ab;", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ab;auth=", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ab;auth=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ab;auth=ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ab;AUTH=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ab;x=1", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ab; ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "AUTH=a;", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "AUTH=a;auth=", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "AUTH=a;auth=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "AUTH=a;auth=ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "AUTH=a;AUTH=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "AUTH=a;x=1", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "AUTH=a; ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "x=1;", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "x=1;auth=", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "x=1;auth=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "x=1;auth=ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "x=1;AUTH=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "x=1;x=1", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "x=1; ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = " ;", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = " ;auth=", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = " ;auth=a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = " ;auth=ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = " ;AUTH=a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = " ;x=1", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = " ; ", .destination_len = 2, .expected_ok = false, .expected_token = "" }
};

const LeanTokenTextAuthReadVector[*] LEAN_TOKENTEXT_AUTH_READ_VECTORS = {
	{ .authorization_header = "", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer ", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "bearer ", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer   ", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer \x09\x0d\x0a\x0c\x0b", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer tok", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .authorization_header = "bearer tok", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .authorization_header = "bEaReR tok", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .authorization_header = "BEARER  \x09tok\x0a ", .destination_len = 16, .expected_ok = true, .expected_token = "tok" },
	{ .authorization_header = "Bearer\x09tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bearer tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Basic tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearertok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer-tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Be@rer tok", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer a b", .destination_len = 16, .expected_ok = true, .expected_token = "a b" },
	{ .authorization_header = "Bearer abc", .destination_len = 0, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer abc", .destination_len = 1, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer abc", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer abc", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer abc", .destination_len = 4, .expected_ok = true, .expected_token = "abc" },
	{ .authorization_header = "Bearer a\x00b", .destination_len = 16, .expected_ok = true, .expected_token = "a\x00b" },
	{ .authorization_header = "Bearer \xe1\xe2", .destination_len = 16, .expected_ok = true, .expected_token = "\xe1\xe2" },
	{ .authorization_header = "Bearer aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", .destination_len = 256, .expected_ok = true, .expected_token = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" },
	{ .authorization_header = "Bearer aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", .destination_len = 256, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer  Bearer tok", .destination_len = 32, .expected_ok = true, .expected_token = "Bearer tok" },
	{ .authorization_header = "Bearer \x00tok", .destination_len = 16, .expected_ok = true, .expected_token = "\x00tok" },
	{ .authorization_header = "Bearer", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearera", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearera", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearerab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearerab", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer a ", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "Bearer a ", .destination_len = 3, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "Bearer ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer  ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer  ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "Bearer a", .destination_len = 3, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "Bearer ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer ab", .destination_len = 3, .expected_ok = true, .expected_token = "ab" },
	{ .authorization_header = "Bearer  a ", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "Bearer  a ", .destination_len = 3, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "bearer ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "bearer ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "bearer  ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "bearer  ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "bearer a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "bearer a", .destination_len = 3, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "bearer ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "bearer ab", .destination_len = 3, .expected_ok = true, .expected_token = "ab" },
	{ .authorization_header = "bearer  a ", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "bearer  a ", .destination_len = 3, .expected_ok = true, .expected_token = "a" },
	{ .authorization_header = "Bearer\x09", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09 ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09 ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09a", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09ab", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09 a ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = "Bearer\x09 a ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear  ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear  ", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear a", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear a", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear ab", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear ab", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear  a ", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .authorization_header = " Bear  a ", .destination_len = 3, .expected_ok = false, .expected_token = "" }
};

const LeanTokenTextHeaderReadVector[*] LEAN_TOKENTEXT_HEADER_READ_VECTORS = {
	{ .cookie_header = "", .authorization_header = "", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ck", .authorization_header = "Bearer au", .destination_len = 16, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "other=1", .authorization_header = "Bearer au", .destination_len = 16, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=", .authorization_header = "Bearer au", .destination_len = 16, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=   ", .authorization_header = "Bearer au", .destination_len = 16, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "AUTH=ck", .authorization_header = "Bearer au", .destination_len = 16, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=toolong", .authorization_header = "Bearer au", .destination_len = 4, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=ck", .authorization_header = "Basic bad", .destination_len = 16, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "other=1", .authorization_header = "Basic bad", .destination_len = 16, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ck", .authorization_header = "", .destination_len = 2, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=ck", .authorization_header = "Bearer a", .destination_len = 2, .expected_ok = true, .expected_token = "a" },
	{ .cookie_header = "", .authorization_header = "bearer tok", .destination_len = 4, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = "", .authorization_header = "bearer tok", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "", .authorization_header = "", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "", .authorization_header = "", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "", .authorization_header = "Bearer", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "", .authorization_header = "Bearer", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "", .authorization_header = "Bearer au", .destination_len = 3, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "", .authorization_header = "Bearer au", .destination_len = 4, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "", .authorization_header = "bearer tok", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "", .authorization_header = "bearer tok", .destination_len = 4, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = "other=1", .authorization_header = "", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "other=1", .authorization_header = "", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "other=1", .authorization_header = "Bearer", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "other=1", .authorization_header = "Bearer", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "other=1", .authorization_header = "Bearer au", .destination_len = 3, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "other=1", .authorization_header = "Bearer au", .destination_len = 4, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "other=1", .authorization_header = "bearer tok", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "other=1", .authorization_header = "bearer tok", .destination_len = 4, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = "auth=", .authorization_header = "", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=", .authorization_header = "", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=", .authorization_header = "Bearer", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=", .authorization_header = "Bearer", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=", .authorization_header = "Bearer au", .destination_len = 3, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=", .authorization_header = "Bearer au", .destination_len = 4, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=", .authorization_header = "bearer tok", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=", .authorization_header = "bearer tok", .destination_len = 4, .expected_ok = true, .expected_token = "tok" },
	{ .cookie_header = "auth=ck", .authorization_header = "", .destination_len = 3, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=ck", .authorization_header = "", .destination_len = 4, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=ck", .authorization_header = "Bearer", .destination_len = 3, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=ck", .authorization_header = "Bearer", .destination_len = 4, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=ck", .authorization_header = "Bearer au", .destination_len = 3, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=ck", .authorization_header = "Bearer au", .destination_len = 4, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=ck", .authorization_header = "bearer tok", .destination_len = 3, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=ck", .authorization_header = "bearer tok", .destination_len = 4, .expected_ok = true, .expected_token = "ck" },
	{ .cookie_header = "auth=long", .authorization_header = "", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=long", .authorization_header = "", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=long", .authorization_header = "Bearer", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=long", .authorization_header = "Bearer", .destination_len = 4, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=long", .authorization_header = "Bearer au", .destination_len = 3, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=long", .authorization_header = "Bearer au", .destination_len = 4, .expected_ok = true, .expected_token = "au" },
	{ .cookie_header = "auth=long", .authorization_header = "bearer tok", .destination_len = 3, .expected_ok = false, .expected_token = "" },
	{ .cookie_header = "auth=long", .authorization_header = "bearer tok", .destination_len = 4, .expected_ok = true, .expected_token = "tok" }
};

const LeanTokenTextCookieWriteVector[*] LEAN_TOKENTEXT_COOKIE_WRITE_VECTORS = {
	{ .token = "", .maximum_age_seconds = 0L, .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure" },
	{ .token = "", .maximum_age_seconds = 0L, .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0" },
	{ .token = "", .maximum_age_seconds = 1L, .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=1; Secure" },
	{ .token = "", .maximum_age_seconds = 1L, .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=1" },
	{ .token = "", .maximum_age_seconds = -1L, .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1; Secure" },
	{ .token = "", .maximum_age_seconds = -1L, .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1" },
	{ .token = "", .maximum_age_seconds = 604800L, .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "", .maximum_age_seconds = 604800L, .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "", .maximum_age_seconds = 9223372036854775807L, .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807; Secure" },
	{ .token = "", .maximum_age_seconds = 9223372036854775807L, .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807" },
	{ .token = "", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808; Secure" },
	{ .token = "", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808" },
	{ .token = "abc", .maximum_age_seconds = 0L, .is_development = false, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure" },
	{ .token = "abc", .maximum_age_seconds = 0L, .is_development = true, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=0" },
	{ .token = "abc", .maximum_age_seconds = 1L, .is_development = false, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=1; Secure" },
	{ .token = "abc", .maximum_age_seconds = 1L, .is_development = true, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=1" },
	{ .token = "abc", .maximum_age_seconds = -1L, .is_development = false, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1; Secure" },
	{ .token = "abc", .maximum_age_seconds = -1L, .is_development = true, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1" },
	{ .token = "abc", .maximum_age_seconds = 604800L, .is_development = false, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "abc", .maximum_age_seconds = 604800L, .is_development = true, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "abc", .maximum_age_seconds = 9223372036854775807L, .is_development = false, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807; Secure" },
	{ .token = "abc", .maximum_age_seconds = 9223372036854775807L, .is_development = true, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807" },
	{ .token = "abc", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = false, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808; Secure" },
	{ .token = "abc", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = true, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 0L, .is_development = false, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 0L, .is_development = true, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=0" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 1L, .is_development = false, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=1; Secure" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 1L, .is_development = true, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=1" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = -1L, .is_development = false, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1; Secure" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = -1L, .is_development = true, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 604800L, .is_development = false, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 604800L, .is_development = true, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 9223372036854775807L, .is_development = false, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807; Secure" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = 9223372036854775807L, .is_development = true, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = false, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808; Secure" },
	{ .token = "v1.42.7.9999999999.sig", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = true, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 0L, .is_development = false, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 0L, .is_development = true, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=0" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 1L, .is_development = false, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=1; Secure" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 1L, .is_development = true, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=1" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = -1L, .is_development = false, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1; Secure" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = -1L, .is_development = true, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 604800L, .is_development = false, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 604800L, .is_development = true, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 9223372036854775807L, .is_development = false, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807; Secure" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = 9223372036854775807L, .is_development = true, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = false, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808; Secure" },
	{ .token = "; Max-Age=0", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = true, .expected_header = "auth=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 0L, .is_development = false, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 0L, .is_development = true, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=0" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 1L, .is_development = false, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=1; Secure" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 1L, .is_development = true, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=1" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = -1L, .is_development = false, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1; Secure" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = -1L, .is_development = true, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 604800L, .is_development = false, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 604800L, .is_development = true, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 9223372036854775807L, .is_development = false, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807; Secure" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = 9223372036854775807L, .is_development = true, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = false, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808; Secure" },
	{ .token = "tok\x0d\x0aSet-Cookie: a=b", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = true, .expected_header = "auth=tok\x0d\x0aSet-Cookie: a=b; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808" },
	{ .token = "t\x00k", .maximum_age_seconds = 0L, .is_development = false, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure" },
	{ .token = "t\x00k", .maximum_age_seconds = 0L, .is_development = true, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=0" },
	{ .token = "t\x00k", .maximum_age_seconds = 1L, .is_development = false, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=1; Secure" },
	{ .token = "t\x00k", .maximum_age_seconds = 1L, .is_development = true, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=1" },
	{ .token = "t\x00k", .maximum_age_seconds = -1L, .is_development = false, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1; Secure" },
	{ .token = "t\x00k", .maximum_age_seconds = -1L, .is_development = true, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=-1" },
	{ .token = "t\x00k", .maximum_age_seconds = 604800L, .is_development = false, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "t\x00k", .maximum_age_seconds = 604800L, .is_development = true, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "t\x00k", .maximum_age_seconds = 9223372036854775807L, .is_development = false, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807; Secure" },
	{ .token = "t\x00k", .maximum_age_seconds = 9223372036854775807L, .is_development = true, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=9223372036854775807" },
	{ .token = "t\x00k", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = false, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808; Secure" },
	{ .token = "t\x00k", .maximum_age_seconds = (-9223372036854775807L - 1), .is_development = true, .expected_header = "auth=t\x00k; Path=/; HttpOnly; SameSite=Lax; Max-Age=-9223372036854775808" }
};

const LeanTokenTextSessionCookieVector[*] LEAN_TOKENTEXT_SESSION_COOKIE_VECTORS = {
	{ .token = "", .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "", .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "abc", .is_development = false, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "abc", .is_development = true, .expected_header = "auth=abc; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" },
	{ .token = "v1.42.7.9999999999.sig", .is_development = false, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure" },
	{ .token = "v1.42.7.9999999999.sig", .is_development = true, .expected_header = "auth=v1.42.7.9999999999.sig; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800" }
};

const LeanTokenTextExpiredCookieVector[*] LEAN_TOKENTEXT_EXPIRED_COOKIE_VECTORS = {
	{ .is_development = false, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0; Secure" },
	{ .is_development = true, .expected_header = "auth=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0" }
};

const LeanTokenTextAnonymousBodyVector[*] LEAN_TOKENTEXT_ANONYMOUS_BODY_VECTORS = {
	{ .token = "", .expected_body = "{\"token\":\"\",\"expires_in\":300}" },
	{ .token = "abc", .expected_body = "{\"token\":\"abc\",\"expires_in\":300}" },
	{ .token = "eyJhbm9ueW1vdXNfaWQiOiJhYmMifQ.AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", .expected_body = "{\"token\":\"eyJhbm9ueW1vdXNfaWQiOiJhYmMifQ.AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\",\"expires_in\":300}" },
	{ .token = "a_b-c.0123456789", .expected_body = "{\"token\":\"a_b-c.0123456789\",\"expires_in\":300}" },
	{ .token = "token with space", .expected_body = "{\"token\":\"token with space\",\"expires_in\":300}" },
	{ .token = "quote\"and\\slash", .expected_body = "{\"token\":\"quote\"and\\slash\",\"expires_in\":300}" },
	{ .token = "A", .expected_body = "{\"token\":\"A\",\"expires_in\":300}" },
	{ .token = "\x0a", .expected_body = "{\"token\":\"\x0a\",\"expires_in\":300}" },
	{ .token = "\x0d", .expected_body = "{\"token\":\"\x0d\",\"expires_in\":300}" },
	{ .token = "\x00", .expected_body = "{\"token\":\"\x00\",\"expires_in\":300}" },
	{ .token = "\x1f", .expected_body = "{\"token\":\"\x1f\",\"expires_in\":300}" }
};

const LeanTokenTextHmacSignatureVector[*] LEAN_TOKENTEXT_HMAC_SIGNATURE_VECTORS = {
	{ .manifest = "{\"manifest\":true}", .received_signature = "7ae23fdc93859d7728e315823049e7b93fa17387718cc203f04eaa0c33da59ac", .secret = "unit-test-hmac-secret-0123456789", .expected = true },
	{ .manifest = "{\"manifest\":true}", .received_signature = "7ae23fdc93859d7728e315823049e7b93fa17387718cc203f04eaa0c33da59ac", .secret = "wrong-secret", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "7AE23FDC93859D7728E315823049E7B93FA17387718CC203F04EAA0C33DA59AC", .secret = "unit-test-hmac-secret-0123456789", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "7ae23fdc93859d7728e315823049e7b93fa17387718cc203f04eaa0c33da59a0", .secret = "unit-test-hmac-secret-0123456789", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "7ae23fdc93859d7728e315823049e7b90fa17387718cc203f04eaa0c33da59ac", .secret = "unit-test-hmac-secret-0123456789", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "7ae23fdc93859d7728e315823049e7b93fa17387718cc203f04eaa0c33da59a", .secret = "unit-test-hmac-secret-0123456789", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "7ae23fdc93859d7728e315823049e7b93fa17387718cc203f04eaa0c33da59acx", .secret = "unit-test-hmac-secret-0123456789", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "", .secret = "unit-test-hmac-secret-0123456789", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "7ae23fdc93859d7728e315823049e7b93fa17387718cc203f04eaa0c33da59ac", .secret = "", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "10c1bc9701631ba58b617bea08dc824c0befd61189583f293104e98043f5cce6", .secret = "", .expected = false },
	{ .manifest = "{\"manifest\":true}", .received_signature = "6866038be205b9192ef48a6c10526f59494c8e12bdd0ef9bd7ce80898c309076", .secret = "a\x00b", .expected = true },
	{ .manifest = "{\"manifest\":true}", .received_signature = "6866038be205b9192ef48a6c10526f59494c8e12bdd0ef9bd7ce80898c309076", .secret = "a\x00c", .expected = false },
	{ .manifest = "", .received_signature = "e8f8ca4026f23e2a1451019f8a5da913a75ffc1d19463be483831d742c62950d", .secret = "unit-test-hmac-secret-0123456789", .expected = true }
};

const LeanTokenTextSignatureMatchVector[*] LEAN_TOKENTEXT_SIGNATURE_MATCH_VECTORS = {
	{ .key = "unit-test-signing-key-0123456789", .payload = "v1.42.7.9000000000", .signature = "HLEWuVCtiJbRbsnu3YocrOX1glUxCCGQDCHUbKARfds", .expected = true },
	{ .key = "unit-test-signing-key-0123456789", .payload = "", .signature = "lw_xlnjCNkRQu_l9QJjvupAXWncDCoukKCR0jFHyqMk", .expected = false },
	{ .key = "unit-test-signing-key-0123456789", .payload = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", .signature = "2p7GaiB0_XXWHum3MTLwWCkg0-WzBGwA78mH3c4R2mM", .expected = true },
	{ .key = "unit-test-signing-key-0123456789", .payload = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", .signature = "-4iGQYWuKgmKebsNnl8s0RQbzhEdRI7HSkXoc-UaPvk", .expected = false },
	{ .key = "unit-test-signing-key-0123456789", .payload = "v1.42.7.9000000000", .signature = "HLEWuVCtiJbRbsnu3YocrOX1glUxCCGQDCHUbKARfdA", .expected = false },
	{ .key = "unit-test-signing-key-0123456789", .payload = "v1.42.7.9000000000", .signature = "HLEWuVCtiJbRbsnu3YocrOX1glUxCCGQDCHUbKARfdsA", .expected = false },
	{ .key = "unit-test-signing-key-0123456789", .payload = "v1.42.7.9000000000", .signature = "HLEWuVCtiJbRbsnu3YocrOX1glUxCCGQDCHUbKARfd", .expected = false },
	{ .key = "other-key", .payload = "v1.42.7.9000000000", .signature = "HLEWuVCtiJbRbsnu3YocrOX1glUxCCGQDCHUbKARfds", .expected = false },
	{ .key = "", .payload = "v1.42.7.9000000000", .signature = "F87JrKRK01Wll5STivHHbzQC8guPbY4mljkUu8D4qhw", .expected = true }
};

const LeanTokenTextSessionTokenVector[*] LEAN_TOKENTEXT_SESSION_TOKEN_VECTORS = {
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7.9000000000.EGAlR0VobNtahCIpq64rzMIUWnfsqPUnkThtiE4Ejbw", .expected_ok = true, .expected_client_id = 42L, .expected_token_version = 7L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.0.9000000000.U0wFB6vwU69rncTfzBXkwUPIg2dV0HfIoT_DyQHqVaI", .expected_ok = true, .expected_client_id = 42L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.99.9000000000.XUkpYveF0jYIeOP3thJV9EeZIsDljZSVAl_5eIKAuig", .expected_ok = true, .expected_client_id = 99L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7.1700000000.TUmGpNajGKhr84LR6mSE-XVjKB1cYLlaLB_YNCNt_ak", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.-1.7.9000000000.Z9TK0S5_Zv06EJTiTiP8y1_L6icMNVbqysKmyLvNSek", .expected_ok = true, .expected_client_id = -1L, .expected_token_version = 7L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7.9000000000.EGAlR0VobNtahCIpq64rzMIUWnfsqPUnkThtiE4Ejbw.extra", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7.9000000000.EGAlR0VobNtahCIpq64rzMIUWnfsqPUnkThtiE4EjbA", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.43.7.9000000000.EGAlR0VobNtahCIpq64rzMIUWnfsqPUnkThtiE4Ejbw", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v2.42.7.9000000000.ml4Rscir_7W7MXrOe1kiW4HYjPbZ4J8KitUl-Kgmr-c", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.abc.7.9000000000.URt6FZRuztyqtNCiTcuKEqfH1heVg7U4ddPcj9LWPlI", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7.abc.FDb0OgmDk3IGqeMHvSSJawZuwOFy36x1IN7W_HbV5A4", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.000000000000000000000000000000000000000000000000000000000000000000000000000000.9000000000.k2TkMEcbqr--ex3QRuaZ2T9NeZOaO58NpVGLwh5HDCc", .expected_ok = true, .expected_client_id = 42L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.0000000000000000000000000000000000000000000000000000000000000000000000000000000.9000000000.b60-lDp6QAl89u0OWCYJnR9pm_6BRqf8uNiPZS6Rs9c", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7.9000000000.AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L },
	{ .key = "unit-test-signing-key-0123456789abcdef", .token = "v1.42.7.9000000000.AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", .expected_ok = false, .expected_client_id = 0L, .expected_token_version = 0L }
};

fn void lean_tokentext_checks_starts_with_ignoring_case() @test
{
	foreach (index, test_case : LEAN_TOKENTEXT_STARTS_WITH_VECTORS)
	{
		bool actual = check_if_the_text_starts_with_ignoring_case(test_case.text, test_case.prefix_text);
		assert(actual == test_case.expected, "starts_with_ignoring_case vector %d mismatch", index);
	}
}

fn void lean_tokentext_splits_token_into_parts() @test
{
	String[16] part_buffer;
	foreach (index, test_case : LEAN_TOKENTEXT_SPLIT_VECTORS)
	{
		TokenParts? actual_maybe = split_the_token_into_parts(test_case.token, part_buffer[:test_case.buffer_capacity]);
		if (try TokenParts actual = actual_maybe)
		{
			assert(test_case.expected_ok, "split_the_token_into_parts vector %d expected refusal", index);
			assert(actual.last_dot_position == test_case.expected_last_dot_position, "split_the_token_into_parts vector %d last_dot_position mismatch", index);
			assert(actual.parts.len == test_case.expected_part_count, "split_the_token_into_parts vector %d part count mismatch", index);
			foreach (part_index, actual_part : actual.parts)
			{
				assert(actual_part == LEAN_TOKENTEXT_SPLIT_PARTS[test_case.expected_parts_start + part_index], "split_the_token_into_parts vector %d part mismatch", index);
			}
		}
		else
		{
			assert(!test_case.expected_ok, "split_the_token_into_parts vector %d expected success", index);
		}
	}
}

fn void lean_tokentext_reads_whole_number_from_span() @test
{
	foreach (index, test_case : LEAN_TOKENTEXT_WHOLE_NUMBER_VECTORS)
	{
		long actual_value = 0;
		bool actual_ok = read_the_whole_number_from_the_span(test_case.number_span, &actual_value);
		assert(actual_ok == test_case.expected_ok, "read_the_whole_number_from_the_span vector %d ok mismatch", index);
		if (actual_ok)
		{
			assert(actual_value == test_case.expected_value, "read_the_whole_number_from_the_span vector %d value mismatch", index);
		}
	}
}

fn void lean_tokentext_reads_token_from_cookie() @test
{
	char[512] destination_buffer;
	foreach (index, test_case : LEAN_TOKENTEXT_COOKIE_READ_VECTORS)
	{
		for (sz k = 0; k < destination_buffer.len; k++) { destination_buffer[k] = 'Z'; }
		String? actual_maybe = read_the_token_from_the_cookie(test_case.cookie_header, destination_buffer[:test_case.destination_len]);
		if (try String actual = actual_maybe)
		{
			assert(test_case.expected_ok, "read_the_token_from_the_cookie vector %d expected refusal", index);
			assert(actual == test_case.expected_token, "read_the_token_from_the_cookie vector %d token mismatch", index);
			assert(destination_buffer[actual.len] == '\0', "read_the_token_from_the_cookie vector %d missing NUL", index);
			for (sz k = actual.len + 1; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', "cookie tail corrupted at %d", index); }
		}
		else
		{
			assert(!test_case.expected_ok, "read_the_token_from_the_cookie vector %d expected token", index);
			for (sz k = 0; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', "cookie refusal mutated buffer at %d", index); }
		}
	}
}

fn void lean_tokentext_reads_token_from_authorization() @test
{
	char[512] destination_buffer;
	foreach (index, test_case : LEAN_TOKENTEXT_AUTH_READ_VECTORS)
	{
		for (sz k = 0; k < destination_buffer.len; k++) { destination_buffer[k] = 'Z'; }
		String? actual_maybe = read_the_token_from_the_authorization(test_case.authorization_header, destination_buffer[:test_case.destination_len]);
		if (try String actual = actual_maybe)
		{
			assert(test_case.expected_ok, "read_the_token_from_the_authorization vector %d expected refusal", index);
			assert(actual == test_case.expected_token, "read_the_token_from_the_authorization vector %d token mismatch", index);
			assert(destination_buffer[actual.len] == '\0', "read_the_token_from_the_authorization vector %d missing NUL", index);
			for (sz k = actual.len + 1; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', "auth tail corrupted at %d", index); }
		}
		else
		{
			assert(!test_case.expected_ok, "read_the_token_from_the_authorization vector %d expected token", index);
			for (sz k = 0; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', "auth refusal mutated buffer at %d", index); }
		}
	}
}

fn void lean_tokentext_reads_token_from_header_values() @test
{
	char[512] destination_buffer;
	foreach (index, test_case : LEAN_TOKENTEXT_HEADER_READ_VECTORS)
	{
		String? actual_maybe = read_the_token_text_from_the_header_values(test_case.cookie_header, test_case.authorization_header, destination_buffer[:test_case.destination_len]);
		if (try String actual = actual_maybe)
		{
			assert(test_case.expected_ok, "read_the_token_text_from_the_header_values vector %d expected refusal", index);
			assert(actual == test_case.expected_token, "read_the_token_text_from_the_header_values vector %d token mismatch", index);
		}
		else
		{
			assert(!test_case.expected_ok, "read_the_token_text_from_the_header_values vector %d expected token", index);
		}
	}
}

fn void lean_tokentext_writes_cookie_headers() @test
{
	@pool()
	{
		foreach (index, test_case : LEAN_TOKENTEXT_COOKIE_WRITE_VECTORS)
		{
			String actual = write_the_cookie_header(test_case.token, test_case.maximum_age_seconds, test_case.is_development);
			assert(actual == test_case.expected_header, "write_the_cookie_header vector %d mismatch", index);
		}
		foreach (index, test_case : LEAN_TOKENTEXT_SESSION_COOKIE_VECTORS)
		{
			String actual = create_the_session_cookie(test_case.token, test_case.is_development);
			assert(actual == test_case.expected_header, "create_the_session_cookie vector %d mismatch", index);
		}
		foreach (index, test_case : LEAN_TOKENTEXT_EXPIRED_COOKIE_VECTORS)
		{
			String actual = create_the_expired_session_cookie(test_case.is_development);
			assert(actual == test_case.expected_header, "create_the_expired_session_cookie vector %d mismatch", index);
		}
	};
}

fn void lean_tokentext_writes_anonymous_session_body() @test
{
	@pool()
	{
		foreach (index, test_case : LEAN_TOKENTEXT_ANONYMOUS_BODY_VECTORS)
		{
			IssuedAnonymousSession issued_session = { .token = test_case.token };
			DString body_buffer;
			body_buffer.tinit();
			write_the_anonymous_session_body_to_the_buffer(&issued_session, &body_buffer);
			assert(body_buffer.str_view() == test_case.expected_body, "write_the_anonymous_session_body_to_the_buffer vector %d mismatch", index);
		}
		DString non_empty_buffer;
		non_empty_buffer.tinit();
		non_empty_buffer.append("prefix:");
		IssuedAnonymousSession append_session = { .token = "abc" };
		write_the_anonymous_session_body_to_the_buffer(&append_session, &non_empty_buffer);
		assert(non_empty_buffer.str_view() == "prefix:{\"token\":\"abc\",\"expires_in\":300}", "anonymous body appends to existing buffer");
		DString null_guard_buffer;
		null_guard_buffer.tinit();
		write_the_anonymous_session_body_to_the_buffer(null, &null_guard_buffer);
		assert(null_guard_buffer.str_view().len == 0, "anonymous body null session vector 0 is a no-op");
		IssuedAnonymousSession ignored_session = { .token = "t" };
		write_the_anonymous_session_body_to_the_buffer(&ignored_session, null);
	};
}

fn void lean_tokentext_checks_hmac_signature_text() @test
{
	@pool()
	{
		foreach (index, test_case : LEAN_TOKENTEXT_HMAC_SIGNATURE_VECTORS)
		{
			bool actual = check_if_the_hmac_signature_text_matches(test_case.manifest, test_case.received_signature, test_case.secret);
			assert(actual == test_case.expected, "hmac signature vector %d mismatch", index);
		}
	};
}

fn void lean_tokentext_checks_signature_matches() @test
{
	@pool()
	{
		foreach (index, test_case : LEAN_TOKENTEXT_SIGNATURE_MATCH_VECTORS)
		{
			TokenKeys* tk = create_the_token_keys(test_case.key);
			defer dispose_the_token_keys(tk);
			bool actual = check_if_the_signature_matches(tk, test_case.payload, test_case.signature);
			assert(actual == test_case.expected, "signature match vector %d mismatch", index);
		}
	};
}

fn void lean_tokentext_checks_session_token() @test
{
	@pool()
	{
		foreach (index, test_case : LEAN_TOKENTEXT_SESSION_TOKEN_VECTORS)
		{
			TokenKeys* tk = create_the_token_keys(test_case.key);
			defer dispose_the_token_keys(tk);
			Session actual_sess = { };
			bool actual_ok = check_the_session_token(tk, test_case.token, &actual_sess);
			assert(actual_ok == test_case.expected_ok, "session token vector %d ok mismatch", index);
			if (actual_ok)
			{
				assert(actual_sess.client_id == test_case.expected_client_id, "session token vector %d client_id mismatch", index);
				assert(actual_sess.token_version == test_case.expected_token_version, "session token vector %d version mismatch", index);
			}
		}
		TokenKeys* tk = create_the_token_keys("unit-test-signing-key-0123456789abcdef");
		defer dispose_the_token_keys(tk);
		Session s = { };
		assert(!check_the_session_token(null, "v1.1.0.9000000000.sig", &s), "null keys refused");
		assert(!check_the_session_token(tk, "v1.1.0.9000000000.sig", null), "null out_session refused");
		assert(@catch(create_the_session_token(null, 1, 0)), "create null keys refused");
		long now_sec = get_the_current_time();
		while (get_the_current_time() != now_sec) { now_sec = get_the_current_time(); }
		String p_at = string::tformat("v1.42.7.%d", now_sec);
		DString sb_at; sb_at.tinit();
		sign_the_payload_into_the_buffer(tk, p_at, &sb_at);
		String tok_at = string::tformat("%s.%s", p_at, sb_at.str_view());
		String p_after = string::tformat("v1.42.7.%d", now_sec + 60L);
		DString sb_after; sb_after.tinit();
		sign_the_payload_into_the_buffer(tk, p_after, &sb_after);
		String tok_after = string::tformat("%s.%s", p_after, sb_after.str_view());
		if (get_the_current_time() == now_sec)
		{
			assert(!check_the_session_token(tk, tok_at, &s), "session token refuses expiry == now");
			assert(check_the_session_token(tk, tok_after, &s) && s.client_id == 42 && s.token_version == 7, "session token accepts expiry == now + 60");
		}
	};
}

fn void lean_tokentext_creates_anonymous_session() @test
{
	@pool()
	{
		TokenKeys* tk = create_the_token_keys("unit-test-anon-key-0123456789abcdef");
		defer dispose_the_token_keys(tk);
		IssuedAnonymousSession issued = { };
		assert(!create_the_anonymous_session(null, &issued), "create_the_anonymous_session null keys refused");
		assert(!create_the_anonymous_session(tk, null), "create_the_anonymous_session null out refused");
		assert(create_the_anonymous_session(tk, &issued), "create_the_anonymous_session succeeds");
		assert(issued.anonymous_id.len == 36, "anonymous_id UUID len");
		assert(issued.expires_at_seconds == issued.issued_at_seconds + 300L, "expires_at = issued_at + 300");
		String[3] parts_buf;
		TokenParts? tp = split_the_token_into_parts(issued.token, parts_buf[..]);
		assert(!@catch(tp), "anonymous token has dot separator");
		if (try TokenParts parts = tp)
		{
			assert(parts.parts.len == 2, "anonymous token has 2 parts");
			assert(parts.parts[1].len == SIGNATURE_BASE64URL_LENGTH, "anonymous signature is 43 base64url chars");
			char[]? decoded_payload = base64::tdecode(parts.parts[0], base64::NO_PAD, &base64::URL);
			assert(!@catch(decoded_payload), "anonymous payload decodes as unpadded base64url");
			if (try char[] payload = decoded_payload)
			{
				String expected_payload = string::tformat("{\"anonymous_id\":\"%s\",\"issued_at\":%d,\"expires_at\":%d}", issued.anonymous_id, issued.issued_at_seconds, issued.expires_at_seconds);
				assert((String)payload == expected_payload, "anonymous JSON payload matches");
				DString expected_sig; expected_sig.tinit();
				sign_the_payload_into_the_buffer(tk, (String)payload, &expected_sig);
				assert(parts.parts[1] == expected_sig.str_view(), "anonymous signature verifies");
			}
		}
	};
}
