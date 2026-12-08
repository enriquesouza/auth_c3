module auth;

import std::time;
import std::crypto;
import std::crypto::argon2;
import std::crypto::entropy;
import std::encoding::base64;
excuse PASSWORD_REFUSED;
import std::encoding::hex;
import std::hash::sha256;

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
    bool currentMatches;
    bool needsMigration;
}

struct Argon2Parameters
{
    long memoryKibibytes;
    long timeCost;
    long parallelism;
}

fn long getTheCurrentTime()
{
    return (long)time::now() / (long)time::SEC;
}

fn bool fillTheRandomBytes(char[] destinationBytes)
{
    return @ok(entropy::fill(destinationBytes));
}

fn bool compareTheBytesInConstantTime(char[] leftBytes, char[] rightBytes)
{
    if (leftBytes.len != rightBytes.len)
    {
        return false;
    }
    return crypto::safe_compare(leftBytes.ptr, rightBytes.ptr, leftBytes.len);
}

fn bool readTheCappedDigitNumberFromTheSpan(String numberSpan, sz maximumDigitCount, long* outNumber)
{
    if (numberSpan.len == 0 || numberSpan.len > maximumDigitCount)
    {
        return false;
    }
    foreach (char character : numberSpan)
    {
        if (!character.is_digit())
        {
            return false;
        }
    }
    if (try long parsedNumber = numberSpan.to_long())
    {
        *outNumber = parsedNumber;
        return true;
    }
    return false;
}

fn int readTheBase64ValueForTheCharacter(char character)
{
    int tableValue = base64::STANDARD.reverse[character];
    if (tableValue < 0 || tableValue > 63)
    {
        return -1;
    }
    return tableValue;
}

fn bool decodeTheBase64Span(String fieldSpan, bool needsPaddedText, char[] destinationBytes, sz* outByteCount)
{
    uint bitBuffer = 0;
    sz bufferedBitCount = 0;
    sz writtenByteCount = 0;
    sz paddingCharacterCount = 0;
    foreach (char character : fieldSpan)
    {
        if (character == '=')
        {
            paddingCharacterCount++;
            continue;
        }
        if (paddingCharacterCount > 0)
        {
            return false;
        }
        int sixBitValue = readTheBase64ValueForTheCharacter(character);
        if (sixBitValue < 0)
        {
            return false;
        }
        bitBuffer = (bitBuffer << 6) | (uint)sixBitValue;
        bufferedBitCount += 6;
        if (bufferedBitCount >= 8)
        {
            if (writtenByteCount >= destinationBytes.len)
            {
                return false;
            }
            bufferedBitCount -= 8;
            destinationBytes[writtenByteCount++] = (char)((bitBuffer >> bufferedBitCount) & 0xFF);
        }
    }
    if (bufferedBitCount > 0 && (bitBuffer & (((uint)1 << bufferedBitCount) - 1)) != 0)
    {
        return false;
    }
    if (needsPaddedText)
    {
        sz dataByteCount = fieldSpan.len - paddingCharacterCount;
        sz remainderByteCount = dataByteCount % 4;
        sz neededPaddingCount = remainderByteCount == 0 ? 0 : 4 - remainderByteCount;
        if (paddingCharacterCount != neededPaddingCount)
        {
            return false;
        }
    }
    else if (paddingCharacterCount > 0 || fieldSpan.len % 4 == 1)
    {
        return false;
    }
    *outByteCount = writtenByteCount;
    return true;
}

fn bool runTheArgon2idComparison(String passwordText, long memoryKibibytes, long timeCost, long parallelism, String saltSpan, String tagSpan, sz minimumTagByteCount, bool needsPaddedText)
{
    char[PASSWORD_SALT_MAXIMUM_BYTE_COUNT] saltBytes;
    char[PASSWORD_TAG_MAXIMUM_BYTE_COUNT] tagBytes;
    char[PASSWORD_TAG_MAXIMUM_BYTE_COUNT] derivedBytes;
    sz saltByteCount = 0;
    sz tagByteCount = 0;
    bool saltDecoded = decodeTheBase64Span(saltSpan, needsPaddedText, saltBytes[..], &saltByteCount);
    bool tagDecoded = decodeTheBase64Span(tagSpan, needsPaddedText, tagBytes[..], &tagByteCount);
    if (!saltDecoded || !tagDecoded || tagByteCount < minimumTagByteCount || tagByteCount < 16 || saltByteCount != PASSWORD_SALT_BYTE_COUNT || parallelism != PASSWORD_ARGON2_PARALLELISM)
    {
        return false;
    }
    if (memoryKibibytes < 8 || timeCost < 1)
    {
        return false;
    }
    Argon2Options options = { .algorithm = Argon2Algorithm.ARGON2_ID, .salt = saltBytes[:saltByteCount], .lanes = (uint)parallelism, .mem_size = (uint)memoryKibibytes, .iterations = (uint)timeCost };
    argon2::hash_raw(derivedBytes[:tagByteCount], passwordText, options);
    return compareTheBytesInConstantTime(derivedBytes[:tagByteCount], tagBytes[:tagByteCount]);
}

fn void readOneParameterSegment(String segmentSpan, Argon2Parameters* outParameters, bool* outKnownValueWasInvalid, bool* outUnknownSegmentSeen, bool* outUnknownNameSeen)
{
    sz? equalsOffset = segmentSpan.index_of_char('=');
    if (catch equalsOffset)
    {
        *outUnknownSegmentSeen = true;
        return;
    }
    String nameSpan = segmentSpan[:equalsOffset];
    String valueSpan = segmentSpan[equalsOffset + 1..];
    if (nameSpan.len != 1 || (nameSpan[0] != 'm' && nameSpan[0] != 't' && nameSpan[0] != 'p'))
    {
        *outUnknownNameSeen = true;
        return;
    }
    long parameterNumber = 0;
    if (!readTheCappedDigitNumberFromTheSpan(valueSpan, 9, &parameterNumber))
    {
        *outKnownValueWasInvalid = true;
        return;
    }
    switch (nameSpan[0])
    {
        case 'm': outParameters.memoryKibibytes = parameterNumber;
        case 't': outParameters.timeCost = parameterNumber;
        default: outParameters.parallelism = parameterNumber;
    }
}

fn void readTheArgon2Parameters(String parametersSpan, Argon2Parameters* outParameters, bool* outKnownValueWasInvalid, bool* outUnknownSegmentSeen, bool* outUnknownNameSeen)
{
    outParameters.memoryKibibytes = PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES;
    outParameters.timeCost = PASSWORD_ARGON2_TIME_COST;
    outParameters.parallelism = PASSWORD_ARGON2_PARALLELISM;
    *outKnownValueWasInvalid = false;
    *outUnknownSegmentSeen = false;
    *outUnknownNameSeen = false;
    Splitter parameterSplitter = parametersSpan.tokenize_all(",");
    while (try String segmentSpan = parameterSplitter.next())
    {
        readOneParameterSegment(segmentSpan, outParameters, outKnownValueWasInvalid, outUnknownSegmentSeen, outUnknownNameSeen);
    }
}

fn bool checkIfTheArgon2ParametersRaisedAFlag(String parametersSpan, Argon2Parameters* outParameters)
{
    bool knownValueWasInvalid = false;
    bool unknownSegmentSeen = false;
    bool unknownNameSeen = false;
    readTheArgon2Parameters(parametersSpan, outParameters, &knownValueWasInvalid, &unknownSegmentSeen, &unknownNameSeen);
    return knownValueWasInvalid || unknownSegmentSeen || unknownNameSeen;
}

fn PasswordVerdict getTheFailedVerdict()
{
    PasswordVerdict failedVerdict = { .currentMatches = false, .needsMigration = false };
    return failedVerdict;
}

fn PasswordVerdict checkThePhcText(String passwordText, String storedText)
{
    String[6] fieldSpans;
    String[]? splitFieldSpans = storedText.split_to_buffer("$", fieldSpans[..]);
    if (catch splitFieldSpans)
    {
        return getTheFailedVerdict();
    }
    if (splitFieldSpans.len != 6 || fieldSpans[1] != LEGACY_ALGORITHM_TEXT || fieldSpans[2] != PHC_VERSION_TEXT)
    {
        return getTheFailedVerdict();
    }
    Argon2Parameters parameters;
    if (checkIfTheArgon2ParametersRaisedAFlag(fieldSpans[3], &parameters))
    {
        return getTheFailedVerdict();
    }
    bool matches = runTheArgon2idComparison(passwordText, parameters.memoryKibibytes, parameters.timeCost, parameters.parallelism, fieldSpans[4], fieldSpans[5], 0, false);
    bool isBelowCurrentCost = parameters.memoryKibibytes < PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES || parameters.timeCost < PASSWORD_ARGON2_TIME_COST;
    PasswordVerdict verdict = { .currentMatches = matches, .needsMigration = matches && isBelowCurrentCost };
    return verdict;
}

fn PasswordVerdict checkTheLegacyText(String passwordText, String storedText)
{
    String[4] fieldSpans;
    String[]? splitFieldSpans = storedText.split_to_buffer("$", fieldSpans[..]);
    if (catch splitFieldSpans)
    {
        return getTheFailedVerdict();
    }
    if (splitFieldSpans.len != 4 || fieldSpans[0] != LEGACY_ALGORITHM_TEXT)
    {
        return getTheFailedVerdict();
    }
    Argon2Parameters parameters;
    checkIfTheArgon2ParametersRaisedAFlag(fieldSpans[1], &parameters);
    bool matches = runTheArgon2idComparison(passwordText, parameters.memoryKibibytes, parameters.timeCost, parameters.parallelism, fieldSpans[2], fieldSpans[3], PASSWORD_ARGON2_TAG_BYTE_COUNT, true);
    PasswordVerdict verdict = { .currentMatches = matches, .needsMigration = true };
    return verdict;
}

fn bool readTheDeadlineNumberFromTheSpan(String numberSpan, long* outNumber)
{
    return readTheCappedDigitNumberFromTheSpan(numberSpan, 18, outNumber);
}

fn String? peelTheTemporaryEnvelopes(String storedText)
{
    while (storedText.starts_with(PASSWORD_TEMPORARY_PREFIX_TEXT))
    {
        String envelopeText = storedText[PASSWORD_TEMPORARY_PREFIX_TEXT.len..];
        sz? separatorOffset = envelopeText.index_of_char(':');
        if (catch separatorOffset)
        {
            return PASSWORD_REFUSED~;
        }
        String deadlineSpan = envelopeText[:separatorOffset];
        long deadlineSeconds = 0;
        if (!readTheDeadlineNumberFromTheSpan(deadlineSpan, &deadlineSeconds) || getTheCurrentTime() > deadlineSeconds)
        {
            return PASSWORD_REFUSED~;
        }
        storedText = envelopeText[separatorOffset + 1..];
    }
    return storedText;
}

fn PasswordVerdict checkThePassword(String passwordText, String storedText)
{
    String? peeledText = peelTheTemporaryEnvelopes(storedText);
    if (catch peeledText)
    {
        return getTheFailedVerdict();
    }
    if (peeledText.len == 0 || passwordText.len == 0)
    {
        return getTheFailedVerdict();
    }
    if (peeledText.starts_with(PASSWORD_LOCKED_PREFIX_TEXT))
    {
        return getTheFailedVerdict();
    }
    if (peeledText.starts_with("$"))
    {
        return checkThePhcText(passwordText, peeledText);
    }
    if (peeledText.starts_with("argon2id$"))
    {
        return checkTheLegacyText(passwordText, peeledText);
    }
    return getTheFailedVerdict();
}

fn String? createThePasswordHash(String passwordText)
{
    char[PASSWORD_SALT_BYTE_COUNT] saltBytes;
    if (!fillTheRandomBytes(saltBytes[..]))
    {
        return PASSWORD_REFUSED~;
    }
    char[PASSWORD_ARGON2_TAG_BYTE_COUNT] tagBytes;
    Argon2Options options = { .algorithm = Argon2Algorithm.ARGON2_ID, .salt = saltBytes[..], .lanes = (uint)PASSWORD_ARGON2_PARALLELISM, .mem_size = (uint)PASSWORD_ARGON2_MEMORY_IN_KIBIBYTES, .iterations = (uint)PASSWORD_ARGON2_TIME_COST };
    argon2::hash_raw(tagBytes[..], passwordText, options);
    String saltText = base64::tencode(saltBytes[..], base64::NO_PAD);
    String tagText = base64::tencode(tagBytes[..], base64::NO_PAD);
    mem::zero_volatile(saltBytes[..]);
    mem::zero_volatile(tagBytes[..]);
    return string::tformat("%s%s$%s", PHC_HASH_PREFIX_TEXT, saltText, tagText);
}

fn String createTheSecretDigestText(String secretText)
{
    char[32] digestBytes = sha256::hash(secretText);
    String digestText = hex::tencode(digestBytes[..]);
    mem::zero_volatile(digestBytes[..]);
    return digestText;
}

fn String? createTheResetLinkSecret()
{
    char[PASSWORD_RESET_LINK_SECRET_BYTE_COUNT] secretBytes;
    if (!fillTheRandomBytes(secretBytes[..]))
    {
        return PASSWORD_REFUSED~;
    }
    String secretText = hex::tencode(secretBytes[..]);
    mem::zero_volatile(secretBytes[..]);
    return secretText;
}

fn String signTheResetLinkSecret(long deadlineUnixSeconds, String secretText)
{
    String digestText = createTheSecretDigestText(secretText);
    return string::tformat("%s%d:%s", PASSWORD_RESET_LINK_PREFIX_TEXT, deadlineUnixSeconds, digestText);
}

fn bool checkIfTheResetLinkSecretMatches(String envelopeText, String secretText)
{
    if (!envelopeText.starts_with(PASSWORD_RESET_LINK_PREFIX_TEXT))
    {
        return false;
    }
    String restText = envelopeText[PASSWORD_RESET_LINK_PREFIX_TEXT.len..];
    sz? separatorOffset = restText.index_of_char(':');
    if (catch separatorOffset)
    {
        return false;
    }
    String deadlineSpan = restText[:separatorOffset];
    long deadlineSeconds = 0;
    if (!readTheDeadlineNumberFromTheSpan(deadlineSpan, &deadlineSeconds) || getTheCurrentTime() > deadlineSeconds)
    {
        return false;
    }
    String expectedDigestText = createTheSecretDigestText(secretText);
    String storedDigestText = restText[separatorOffset + 1..];
    if (storedDigestText.len != expectedDigestText.len)
    {
        return false;
    }
    return compareTheBytesInConstantTime(storedDigestText, expectedDigestText);
}
