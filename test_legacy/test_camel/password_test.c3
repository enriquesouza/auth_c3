module auth;

// password_test.c3 — the ONE password story suite.
//
// Ported from the C twin's suite (the munit harness traded for the C3
// @test runners, the C arenas traded for the request pool).
//
// THE CROSS-VERIFY: every stored vector below was generated in /tmp by a
// standalone helper that calls libsodium's crypto_pwhash DIRECTLY
// (crypto_pwhash_ALG_ARGON2ID13, opslimit 2 / memlimit 19456*1024 for the
// current cost, opslimit 1 / memlimit 8192*1024 for the below-cost vector,
// 32-byte tag, fixed 16-byte salt 0x10..0x1F, password
// "correta-mariposa-noturna-2026"; PHC parts unpadded standard base64,
// legacy parts padded). checkThePassword must agree with that independent
// derivation path, byte for byte — which is what pins the std argon2
// engine to libsodium for this library.
//
// Covers: the current-cost PHC vector (true, no rehash), a wrong password
// (false), the legacy padded shape (true + needsMigration), a below-cost PHC
// (true + needsMigration), the "tmp:<deadline>:<inner>" envelope with a
// future deadline (true) and a past deadline (false) plus the nested and
// per-peel-deadline shapes, the "!locked$" sentinel (false), malformed stored
// values failing closed (including the nineteen-digit deadline cap and the
// trailing-bits / padding-canonicity refusals the dual-mode decoder pins),
// unknown-parameter refusals, and the create-then-check round trip.
//
// C3 reshapes pinned here: the C nil arms ride as the empty texts (the C3
// String carries no nil), and the createThePasswordHash nil-argument asserts
// have no twin (an empty password hashes fine, exactly like the C "" twin).

const String CORRECT_PASSWORD_TEXT = "correta-mariposa-noturna-2026";
const String WRONG_PASSWORD_TEXT = "errada-mariposa-noturna-2026";

// Generated in /tmp by a standalone vector generator (libsodium
// crypto_pwhash, no library code involved). Fixed salt bytes 0x10..0x1F.
const String CURRENT_COST_PHC_TEXT = "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE";
const String CURRENT_COST_LEGACY_TEXT = "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE=";
const String BELOW_COST_PHC_TEXT = "$argon2id$v=19$m=8192,t=1,p=1$EBESExQVFhcYGRobHB0eHw$EQcoqWSkFxnrRd0a74W/gcz6BRoqtt6Y1/2fii3YsYc";

fn void checkTheVerdict(PasswordVerdict verdict, bool expectedMatches, bool expectedMigration)
{
    assert(verdict.currentMatches == expectedMatches, "the match flag diverges");
    assert(verdict.needsMigration == expectedMigration, "the migration flag diverges");
}

/* --- the independent PHC vector ------------------------------------------------ */

fn void theCurrentCostPhcVectorVerifies() @test
{
    @pool() { checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, CURRENT_COST_PHC_TEXT), true, false); };
}

fn void aWrongPasswordFailsAgainstTheVector() @test
{
    @pool()
    {
        checkTheVerdict(checkThePassword(WRONG_PASSWORD_TEXT, CURRENT_COST_PHC_TEXT), false, false);
        checkTheVerdict(checkThePassword("", CURRENT_COST_PHC_TEXT), false, false);
    };
}

/* --- the legacy and below-cost shapes -------------------------------------------- */

fn void theLegacyPaddedVectorVerifiesAndAsksForARehash() @test
{
    @pool()
    {
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, CURRENT_COST_LEGACY_TEXT), true, true);
        /* The legacy branch flags migration unconditionally, mismatch included. */
        checkTheVerdict(checkThePassword(WRONG_PASSWORD_TEXT, CURRENT_COST_LEGACY_TEXT), false, true);
    };
}

fn void aBelowCostPhcVerifiesAndAsksForARehash() @test
{
    @pool()
    {
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, BELOW_COST_PHC_TEXT), true, true);
        checkTheVerdict(checkThePassword(WRONG_PASSWORD_TEXT, BELOW_COST_PHC_TEXT), false, false);
    };
}

/* --- the tmp envelope ---------------------------------------------------------------- */

fn void theTemporaryEnvelopeHonorsItsDeadline() @test
{
    @pool()
    {
        String futureEnvelopeText = string::tformat("tmp:%d:%s", getTheCurrentTime() + 3600, CURRENT_COST_PHC_TEXT);
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, futureEnvelopeText), true, false);
        checkTheVerdict(checkThePassword(WRONG_PASSWORD_TEXT, futureEnvelopeText), false, false);

        /* A legacy inner keeps its own needsMigration verdict through the envelope. */
        String legacyEnvelopeText = string::tformat("tmp:%d:%s", getTheCurrentTime() + 3600, CURRENT_COST_LEGACY_TEXT);
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, legacyEnvelopeText), true, true);

        String pastEnvelopeText = string::tformat("tmp:%d:%s", getTheCurrentTime() - 10, CURRENT_COST_PHC_TEXT);
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, pastEnvelopeText), false, false);
    };
}

fn void theTemporaryEnvelopesPeelNestedAndValidateEachDeadline() @test
{
    @pool()
    {
        /* Two future envelopes nest: the iterative peel walks both. */
        String innerEnvelopeText = string::tformat("tmp:%d:%s", getTheCurrentTime() + 3600, CURRENT_COST_PHC_TEXT);
        String nestedEnvelopeText = string::tformat("tmp:%d:%s", getTheCurrentTime() + 7200, innerEnvelopeText);
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, nestedEnvelopeText), true, false);

        /* A valid outer envelope with an expired inner still refuses: each
           peel validates its own deadline before the remainder is examined. */
        String expiredInnerEnvelopeText = string::tformat("tmp:%d:%s", getTheCurrentTime() - 10, CURRENT_COST_PHC_TEXT);
        String mixedEnvelopeText = string::tformat("tmp:%d:%s", getTheCurrentTime() + 7200, expiredInnerEnvelopeText);
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, mixedEnvelopeText), false, false);
    };
}

/* --- the locked sentinel ---------------------------------------------------------------- */

fn void theLockedSentinelRefusesEverything() @test
{
    @pool()
    {
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, "!locked$argon2id$whatever"), false, false);
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, PASSWORD_LOCKED_PREFIX_TEXT), false, false);
        checkTheVerdict(checkThePassword(WRONG_PASSWORD_TEXT, "!locked$anything"), false, false);
    };
}

/* --- fail-closed shapes -------------------------------------------------------------------- */

fn void malformedStoredValuesFailClosed() @test
{
    @pool()
    {
        String[10] malformedStoredTexts = {
            "",
            "plain-text-with-no-shape",
            "$argon2id$garbage",
            "$argon2id$v=19$m=19456,t=2,p=1$tooshort$alsotooshort",
            "argon2id$m=19456,t=2,p=1$",
            "tmp:not-a-deadline",
            "rst:not-a-deadline",
            /* The nineteen-digit deadline cap: the value (1) fits, the digit
               count is the contract — the envelope grammar refuses. */
            "tmp:0000000000000000001:x",
            /* An unknown parameter name fails the PHC path (the PHC
               parameter grammar refuses; the legacy hand parser would
               ignore). */
            "$argon2id$v=19$m=19456,t=2,p=1,x=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE",
            /* The trailing-bits refusal: the salt's final base64 character
               carries non-zero discarded bits — both crate engines refuse. */
            "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHx$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE",
        };
        foreach (String malformedStoredText : malformedStoredTexts)
        {
            checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, malformedStoredText), false, false);
        }
    };
}

fn void theLegacyPaddingCanonicityRefusalFailsClosed() @test
{
    @pool()
    {
        /* The legacy salt keeps 22 data characters but carries ONE '=' where
           the canonical padding is TWO — the STANDARD engine refuses. */
        String wrongPaddingText = "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw=$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE=";
        /* Ground truth is the C verdict assembly: once the 4-field legacy
           shape holds, the verdict carries needsMigration=true even when the
           comparison refuses — only SHAPE-gate refusals answer false/false.
           The C twin and the Rust twin ship that byte-for-byte. */
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, wrongPaddingText), false, true);
        /* Data after padding is never canonical. */
        String dataAfterPaddingText = "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==Zx$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE=";
        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, dataAfterPaddingText), false, true);
    };
}

/* --- the create-then-check round trip ----------------------------------------------------------
 */

fn void createThenCheckRoundTrip() @test
{
    @pool()
    {
        String? hashMaybe = createThePasswordHash(CORRECT_PASSWORD_TEXT);
        assert(@ok(hashMaybe), "the hash must create");
        String hashText = hashMaybe!!;
        assert(hashText.starts_with("$argon2id$v=19$m=19456,t=2,p=1$"), "the PHC prefix");
        /* prefix 31 + salt 22 + '$' + tag 43 = 97: the exact stored length. */
        assert(hashText.len == 97, "the stored hash length");

        checkTheVerdict(checkThePassword(CORRECT_PASSWORD_TEXT, hashText), true, false);
        checkTheVerdict(checkThePassword(WRONG_PASSWORD_TEXT, hashText), false, false);

        /* Each hash gets its own random 16-byte salt. */
        String? secondMaybe = createThePasswordHash(CORRECT_PASSWORD_TEXT);
        assert(@ok(secondMaybe), "the second hash must create");
        assert(secondMaybe!! != hashText, "each hash carries its own salt");
    };
}

/* --- the reset-link envelopes
 * --------------------------------------------------------------------- */

fn void theResetLinkEnvelopeRoundTrip() @test
{
    @pool()
    {
        String? secretMaybe = createTheResetLinkSecret();
        assert(@ok(secretMaybe), "the secret must create");
        String secretText = secretMaybe!!;
        assert(secretText.len == PASSWORD_RESET_LINK_SECRET_BYTE_COUNT * 2, "64 hex digits");
        foreach (char character : secretText)
        {
            assert((character >= '0' && character <= '9') || (character >= 'a' && character <= 'f'), "lowercase hex");
        }

        String envelopeText = signTheResetLinkSecret(getTheCurrentTime() + 3600, secretText);
        assert(envelopeText.starts_with(PASSWORD_RESET_LINK_PREFIX_TEXT), "the rst: prefix");
        assert(checkIfTheResetLinkSecretMatches(envelopeText, secretText), "the envelope verifies");
        assert(!checkIfTheResetLinkSecretMatches(envelopeText, WRONG_PASSWORD_TEXT), "another secret refuses");

        String pastEnvelopeText = signTheResetLinkSecret(getTheCurrentTime() - 10, secretText);
        assert(!checkIfTheResetLinkSecretMatches(pastEnvelopeText, secretText), "the past deadline refuses");

        /* The C nil twins ride as the empty texts. */
        assert(!checkIfTheResetLinkSecretMatches("", secretText), "the empty envelope refuses");
        assert(!checkIfTheResetLinkSecretMatches(envelopeText, ""), "the empty secret refuses");
    };
}
