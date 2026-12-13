import AuthSpec.Emit
import AuthSpec.Base64AndCompare
import AuthSpec.Crypto

namespace AuthSpec.TokenText

open AuthSpec.Emit
open AuthSpec.Base64AndCompare
open AuthSpec.Crypto

/-! ## 1. Constants & Byte Predicates (Mirroring `src/token.c3` and `src/anonymous_session.c3`) -/

def sessionCookieNameBytes : List UInt8 :=
  [97, 117, 116, 104] -- "auth"

def actorCookieNameEqualsBytes : List UInt8 :=
  [97, 117, 116, 104, 61] -- "auth="

def actorBearerPrefixBytes : List UInt8 :=
  [66, 101, 97, 114, 101, 114, 32] -- "Bearer "

def cookieMiddlePrefixBytes : List UInt8 :=
  [59, 32, 80, 97, 116, 104, 61, 47, 59, 32, 72, 116, 116, 112, 79, 110, 108, 121,
   59, 32, 83, 97, 109, 101, 83, 105, 116, 101, 61, 76, 97, 120, 59, 32, 77, 97, 120, 45, 65, 103, 101, 61]
  -- "; Path=/; HttpOnly; SameSite=Lax; Max-Age="

def cookieSecureSuffixBytes : List UInt8 :=
  [59, 32, 83, 101, 99, 117, 114, 101] -- "; Secure"

def anonymousSessionBodyPrefix : List UInt8 :=
  [123, 34, 116, 111, 107, 101, 110, 34, 58, 34] -- "{\"token\":\""

def anonymousSessionBodySuffix : List UInt8 :=
  [34, 44, 34, 101, 120, 112, 105, 114, 101, 115, 95, 105, 110, 34, 58, 51, 48, 48, 125]
  -- "\",\"expires_in\":300}"

def sessionTokenMaximumTextBytes : Nat := 256
def sessionTokenPartMaximumCount : Nat := 5
def sessionTokenLifetimeSeconds : Int := 604800
def anonymousSessionLifetimeSeconds : Int := 300
def signatureBase64UrlLength : Nat := 43
def signaturePayloadMaxLen : Nat := 96
def v1Bytes : List UInt8 := [118, 49] -- "v1"

structure Session where
  clientId : Int
  tokenVersion : Int
  deriving DecidableEq, Repr

structure IssuedAnonymousSession where
  anonymousId : List UInt8
  issuedAtSeconds : Int
  expiresAtSeconds : Int
  token : List UInt8
  deriving DecidableEq, Repr

def longMin : Int := -9223372036854775808
def longMax : Int := 9223372036854775807

def isDigitByte (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

def isTrimByte (b : UInt8) : Bool :=
  b == 32 || b == 10 || b == 9 || b == 13 || b == 12 || b == 11

def asciiToUpper (b : UInt8) : UInt8 :=
  if 97 ≤ b && b ≤ 122 then b - 32 else b

def isAsciiLetterByte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

def isBase64UrlOrDotByte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || isDigitByte b || b == 45 || b == 95 || b == 46

/-! ## 2. Executable Models (Byte-for-Byte Mirrors of C3) -/

/-! ### 2.1 `check_if_the_text_starts_with_ignoring_case` (`src/token.c3:287-294`) -/

def compareIgnoreCaseLoop : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
    let au := asciiToUpper a
    let bu := asciiToUpper b
    if au < bu then -1
    else if au > bu then 1
    else compareIgnoreCaseLoop as bs

def startsWithIgnoreCase (text prefix_ : List UInt8) : Bool :=
  if text.length < prefix_.length then false
  else compareIgnoreCaseLoop (text.take prefix_.length) prefix_ == 0

/-! ### 2.2 `split_the_token_into_parts` (`src/token.c3:106-123`) -/

def splitOnByte (sep : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs =>
    if b == sep then [] :: splitOnByte sep bs
    else
      match splitOnByte sep bs with
      | [] => [[b]]
      | p :: ps => (b :: p) :: ps

def splitToBufferDot (token : List UInt8) (bufferCap : Nat) : Option (List (List UInt8)) :=
  let parts := splitOnByte 46 token
  if parts.length ≤ bufferCap then some parts else none

def rindexOfByte (target : UInt8) : List UInt8 → Option Nat
  | [] => none
  | b :: bs =>
    match rindexOfByte target bs with
    | some idx => some (idx + 1)
    | none => if b == target then some 0 else none

structure TokenParts where
  parts : List (List UInt8)
  lastDotPosition : Nat
  deriving DecidableEq, Repr

def splitTokenIntoParts (token : List UInt8) (bufferCap : Nat) : Option TokenParts :=
  match splitToBufferDot token bufferCap with
  | none => none
  | some parts =>
    if parts.length ≤ 1 then none
    else
      match rindexOfByte 46 token with
      | none => none
      | some pos => some { parts := parts, lastDotPosition := pos }

/-! ### 2.3 `read_the_whole_number_from_the_span` (`src/token.c3:125-150`) -/

def parseLongDigitsLoop (neg : Bool) (acc : Int) : List UInt8 → Option Int
  | [] => some acc
  | b :: bs =>
    if !isDigitByte b then none
    else
      let d : Int := ↑(b.toNat - 48)
      let next := if neg then acc * 10 - d else acc * 10 + d
      if next < longMin || next > longMax then none
      else parseLongDigitsLoop neg next bs

def readWholeNumberFromSpan (span : List UInt8) : Option Int :=
  match span with
  | [] => none
  | b :: bs =>
    let (neg, digits) :=
      if b == 43 then (false, bs)
      else if b == 45 then (true, bs)
      else (false, b :: bs)
    if digits.isEmpty then none
    else if !digits.all isDigitByte then none
    else parseLongDigitsLoop neg 0 digits

/-! ### 2.4 `read_the_token_from_the_cookie` (`src/token.c3:249-269`) -/

def trimLeft : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if isTrimByte b then trimLeft bs else b :: bs

def trimRight (bs : List UInt8) : List UInt8 :=
  (trimLeft bs.reverse).reverse

def trimBytes (bs : List UInt8) : List UInt8 :=
  trimRight (trimLeft bs)

def startsWithExact (text prefix_ : List UInt8) : Bool :=
  if text.length < prefix_.length then false
  else text.take prefix_.length == prefix_

def tokenizeByte (sep : UInt8) (bs : List UInt8) : List (List UInt8) :=
  (splitOnByte sep bs).filter (fun seg => !seg.isEmpty)

def readTokenFromCookieLoop (destLen : Nat) : List (List UInt8) → Option (List UInt8)
  | [] => none
  | pair :: rest =>
    let trimmed := trimBytes pair
    if startsWithExact trimmed actorCookieNameEqualsBytes && trimmed.length > 5 then
      let val := trimmed.drop 5
      if val.length ≥ destLen then none
      else some val
    else
      readTokenFromCookieLoop destLen rest

def readTokenFromCookie (cookieHeader : List UInt8) (destLen : Nat) : Option (List UInt8) :=
  readTokenFromCookieLoop destLen (tokenizeByte 59 cookieHeader)

/-! ### 2.5 `read_the_token_from_the_authorization` (`src/token.c3:271-285`) -/

def readTokenFromAuthorization (authorization : List UInt8) (destLen : Nat) : Option (List UInt8) :=
  if authorization.length ≤ 7 || !startsWithIgnoreCase authorization actorBearerPrefixBytes then none
  else
    let token := trimBytes (authorization.drop 7)
    if token.isEmpty || token.length ≥ destLen then none
    else some token

/-! ### 2.6 `read_the_token_text_from_the_header_values` (`src/token.c3:296-310`) -/

def readTokenTextFromHeaderValues (cookieHeader authHeader : List UInt8) (destLen : Nat) : Option (List UInt8) :=
  if cookieHeader.length > 0 then
    match readTokenFromCookie cookieHeader destLen with
    | some cookieToken => some cookieToken
    | none =>
      if authHeader.length == 0 then none
      else readTokenFromAuthorization authHeader destLen
  else
    if authHeader.length == 0 then none
    else readTokenFromAuthorization authHeader destLen

/-! ### 2.7 `write_the_cookie_header`, `create_the_session_cookie`, `create_the_expired_session_cookie` (`src/token.c3:229-247`) -/

def natToDecBytesAux (n : Nat) (acc : List UInt8) : List UInt8 :=
  let d : UInt8 := UInt8.ofNat (48 + n % 10)
  if h : n < 10 then d :: acc
  else natToDecBytesAux (n / 10) (d :: acc)
termination_by n
decreasing_by omega

def natToDecBytes (n : Nat) : List UInt8 :=
  natToDecBytesAux n []

def intToDecBytes (i : Int) : List UInt8 :=
  if i ≥ 0 then natToDecBytes i.toNat
  else 45 :: natToDecBytes (-i).toNat

def writeCookieHeader (token : List UInt8) (maxAgeSeconds : Int) (isDevelopment : Bool) : List UInt8 :=
  let secureAttr := if isDevelopment then [] else cookieSecureSuffixBytes
  actorCookieNameEqualsBytes ++ token ++ cookieMiddlePrefixBytes ++ intToDecBytes maxAgeSeconds ++ secureAttr

def createSessionCookie (token : List UInt8) (isDevelopment : Bool) : List UInt8 :=
  writeCookieHeader token sessionTokenLifetimeSeconds isDevelopment

def createExpiredSessionCookie (isDevelopment : Bool) : List UInt8 :=
  writeCookieHeader [] 0 isDevelopment

/-! ### 2.8 `write_the_anonymous_session_body_to_the_buffer` (`src/anonymous_session.c3:132-145`) -/

def writeAnonymousSessionBody (token : List UInt8) : List UInt8 :=
  anonymousSessionBodyPrefix ++ token ++ anonymousSessionBodySuffix

def writeAnonymousSessionBodyToBuffer (existing : List UInt8) (sessionPresent : Bool) (token : List UInt8) : List UInt8 :=
  if !sessionPresent then existing else existing ++ writeAnonymousSessionBody token

/-! ### 2.9 Session-Token, HMAC & Anonymous-Session Core (`src/token.c3:57-98,152-227`, `src/anonymous_session.c3:89-129`) -/

def writeBufferWithNul (dst val : List UInt8) : List UInt8 :=
  val ++ [0] ++ dst.drop (val.length + 1)

def readTokenFromCookieIntoBuffer (cookieHeader dst : List UInt8) : Option (List UInt8) × List UInt8 :=
  match readTokenFromCookie cookieHeader dst.length with
  | none => (none, dst)
  | some val => (some val, writeBufferWithNul dst val)

def readTokenFromAuthorizationIntoBuffer (authorization dst : List UInt8) : Option (List UInt8) × List UInt8 :=
  match readTokenFromAuthorization authorization dst.length with
  | none => (none, dst)
  | some tok => (some tok, writeBufferWithNul dst tok)

def checkTokenTextMatchesConstantTime (presentedToken expectedToken : List UInt8) : Bool :=
  compareTheBytesInConstantTime presentedToken expectedToken

def checkHmacSignatureTextMatches (manifest receivedSignature secret : List UInt8) : Bool :=
  if secret.isEmpty || receivedSignature.isEmpty then false
  else
    let computed := hexEncode (hmacSha256 secret manifest)
    compareTheBytesInConstantTime computed receivedSignature

def signPayload (keyBytes tokenPayload : List UInt8) : List UInt8 :=
  canonicalEncodeWith .url (hmacSha256 keyBytes tokenPayload) .unpadded

def createSessionToken (keysPresent : Bool) (keyBytes : List UInt8)
    (now clientId tokenVersion : Int) : Option (List UInt8) :=
  if !keysPresent then none
  else
    let expirySeconds := now + sessionTokenLifetimeSeconds
    let tokenPayload :=
      v1Bytes ++ [46] ++ intToDecBytes clientId ++ [46] ++ intToDecBytes tokenVersion ++ [46] ++ intToDecBytes expirySeconds
    let sig := signPayload keyBytes tokenPayload
    if sig.length != signatureBase64UrlLength then none
    else some (tokenPayload ++ [46] ++ sig)

def checkSignatureMatches (keyBytes tokenPayload sig : List UInt8) : Bool :=
  if tokenPayload.isEmpty || tokenPayload.length ≥ signaturePayloadMaxLen then false
  else
    let expected := signPayload keyBytes tokenPayload
    compareTheBytesInConstantTime expected sig

def checkSessionToken (keysPresent outPresent : Bool) (keyBytes token : List UInt8) (now : Int) : Option Session :=
  if !keysPresent || !outPresent then none
  else if token.isEmpty || token.length > sessionTokenMaximumTextBytes then none
  else
    match splitTokenIntoParts token sessionTokenPartMaximumCount with
    | none => none
    | some tp =>
      if h0 : tp.parts.length = 0 then none
      else if tp.parts[0] != v1Bytes then none
      else
        let hasEpochPart := tp.parts.length == 5
        let hasLegacyShape := tp.parts.length == 4
        if !hasEpochPart && !hasLegacyShape then none
        else
          let sigIdx := if hasEpochPart then 4 else 3
          let expIdx := if hasEpochPart then 3 else 2
          let sigPart := tp.parts[sigIdx]?.getD []
          if !checkSignatureMatches keyBytes (token.take tp.lastDotPosition) sigPart then none
          else
            match readWholeNumberFromSpan (tp.parts[expIdx]?.getD []) with
            | none => none
            | some expirySeconds =>
              if now ≥ expirySeconds then none
              else
                match readWholeNumberFromSpan (tp.parts[1]?.getD []) with
                | none => none
                | some clientId =>
                  if hasEpochPart then
                    match readWholeNumberFromSpan (tp.parts[2]?.getD []) with
                    | none => none
                    | some tokenVersion => some { clientId := clientId, tokenVersion := tokenVersion }
                  else
                    some { clientId := clientId, tokenVersion := 0 }

-- "{\"anonymous_id\":\"...\",\"issued_at\":...,\"expires_at\":...}"
def anonPayloadPrefix : List UInt8 :=
  [123, 34, 97, 110, 111, 110, 121, 109, 111, 117, 115, 95, 105, 100, 34, 58, 34]
def anonPayloadMid1 : List UInt8 :=
  [34, 44, 34, 105, 115, 115, 117, 101, 100, 95, 97, 116, 34, 58]

def createAnonymousSession (keysPresent outPresent : Bool) (keyBytes anonymousId : List UInt8)
    (issuedAtSeconds : Int) : Option IssuedAnonymousSession :=
  if !keysPresent || !outPresent then none
  else
    let expiresAtSeconds := issuedAtSeconds + anonymousSessionLifetimeSeconds
    let expiresAtKey : List UInt8 := [44, 34, 101, 120, 112, 105, 114, 101, 115, 95, 97, 116, 34, 58] -- ,"expires_at":
    let payload :=
      anonPayloadPrefix ++ anonymousId ++ anonPayloadMid1 ++ intToDecBytes issuedAtSeconds ++
        expiresAtKey ++ intToDecBytes expiresAtSeconds ++ [125]
    if payload.isEmpty then none
    else
      let sig := signPayload keyBytes payload
      if sig.length != signatureBase64UrlLength then none
      else
        let encodedPayload := canonicalEncodeWith .url payload .unpadded
        if encodedPayload.isEmpty then none
        else
          some { anonymousId := anonymousId
               , issuedAtSeconds := issuedAtSeconds
               , expiresAtSeconds := expiresAtSeconds
               , token := encodedPayload ++ [46] ++ sig }

/-! ## 3. Declarative Specifications (Loop-Independent) -/

def StartsWithIgnoreCaseSpec (text prefix_ : List UInt8) : Prop :=
  prefix_.length ≤ text.length ∧
  (text.take prefix_.length).map asciiToUpper = prefix_.map asciiToUpper

def joinWithByte (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [p] => p
  | p :: ps => p ++ [sep] ++ joinWithByte sep ps

def SplitTokenSpec (token : List UInt8) (bufferCap : Nat) (res : TokenParts) : Prop :=
  2 ≤ res.parts.length ∧
  res.parts.length ≤ bufferCap ∧
  (∀ p ∈ res.parts, (46 : UInt8) ∉ p) ∧
  joinWithByte 46 res.parts = token ∧
  res.lastDotPosition < token.length ∧
  token[res.lastDotPosition]? = some 46 ∧
  (∀ j, res.lastDotPosition < j → j < token.length → token[j]? ≠ some 46) ∧
  token.take res.lastDotPosition = joinWithByte 46 res.parts.dropLast ∧
  token.drop (res.lastDotPosition + 1) = res.parts.getLast!

def natOfDigits : List UInt8 → Nat
  | [] => 0
  | b :: bs => (b.toNat - 48) * 10 ^ bs.length + natOfDigits bs

def WholeNumberSpec (span : List UInt8) (v : Int) : Prop :=
  ∃ (neg : Bool) (digits : List UInt8),
    1 ≤ digits.length ∧
    (∀ b ∈ digits, isDigitByte b = true) ∧
    ((neg = false ∧ span = digits) ∨ (neg = false ∧ span = 43 :: digits) ∨ (neg = true ∧ span = 45 :: digits)) ∧
    v = (if neg then -(↑(natOfDigits digits) : Int) else (↑(natOfDigits digits) : Int)) ∧
    longMin ≤ v ∧ v ≤ longMax

def CookiePairRejectsAuth (pair : List UInt8) : Prop :=
  (trimBytes pair).take 5 ≠ actorCookieNameEqualsBytes ∨ (trimBytes pair).length ≤ 5

def ReadCookieRelSpec (cookieHeader : List UInt8) (destLen : Nat) (res : Option (List UInt8)) : Prop :=
  (∃ front pair back tok,
    splitOnByte 59 cookieHeader = front ++ [pair] ++ back ∧
    (∀ s ∈ front, s = [] ∨ CookiePairRejectsAuth s) ∧
    pair ≠ [] ∧
    (trimBytes pair).take 5 = actorCookieNameEqualsBytes ∧
    trimBytes pair = actorCookieNameEqualsBytes ++ tok ∧
    1 ≤ tok.length ∧
    res = (if tok.length < destLen then some tok else none)) ∨
  ((∀ s ∈ splitOnByte 59 cookieHeader, s = [] ∨ CookiePairRejectsAuth s) ∧ res = none)

def ReadAuthSpec (authorization : List UInt8) (destLen : Nat) (tok : List UInt8) : Prop :=
  StartsWithIgnoreCaseSpec authorization actorBearerPrefixBytes ∧
  tok = trimBytes (authorization.drop 7) ∧
  1 ≤ tok.length ∧
  tok.length < destLen

def ReadHeaderValuesRelSpec (cookieHeader authHeader : List UInt8) (destLen : Nat) (res : Option (List UInt8)) : Prop :=
  (∃ tok, ReadCookieRelSpec cookieHeader destLen (some tok) ∧ res = some tok) ∨
  (ReadCookieRelSpec cookieHeader destLen none ∧
    ((∃ tok, ReadAuthSpec authHeader destLen tok ∧ res = some tok) ∨
     ((∀ tok, ¬ ReadAuthSpec authHeader destLen tok) ∧ res = none)))

def IsCanonicalSignedDec (bs : List UInt8) : Prop :=
  bs = [48] ∨
  (∃ d ds, bs = d :: ds ∧ isDigitByte d = true ∧ d ≠ 48 ∧ ∀ x ∈ ds, isDigitByte x = true) ∨
  (∃ d ds, bs = 45 :: d :: ds ∧ isDigitByte d = true ∧ d ≠ 48 ∧ ∀ x ∈ ds, isDigitByte x = true)

def WriteCookieHeaderSpec (token : List UInt8) (maxAgeSeconds : Int) (isDevelopment : Bool) (hdr : List UInt8) : Prop :=
  ∃ ageBytes middle : List UInt8,
    WholeNumberSpec ageBytes maxAgeSeconds ∧
    IsCanonicalSignedDec ageBytes ∧
    hdr = actorCookieNameEqualsBytes ++ token ++ middle ∧
    middle.take cookieMiddlePrefixBytes.length = cookieMiddlePrefixBytes ∧
    (isDevelopment = false ↔ middle.drop cookieMiddlePrefixBytes.length = ageBytes ++ cookieSecureSuffixBytes) ∧
    (isDevelopment = true ↔ middle.drop cookieMiddlePrefixBytes.length = ageBytes)

def AnonymousSessionBodySpec (token out : List UInt8) : Prop :=
  out.length = token.length + 29 ∧
  out.take 10 = anonymousSessionBodyPrefix ∧
  (out.drop 10).take token.length = token ∧
  out.drop (10 + token.length) = anonymousSessionBodySuffix

/-! ## 4. Proofs & Security Theorems -/

/-! ### 4.1 `startsWithIgnoreCase` Proofs -/

private theorem uint8_lt_ne {x y : UInt8} (h : x < y) : x ≠ y := by
  intro heq
  subst heq
  exact Nat.lt_irrefl x.toNat h

private theorem uint8_eq_of_not_lt_not_gt {x y : UInt8} (h1 : ¬ x < y) (h2 : ¬ x > y) : x = y := by
  have h1' : ¬ x.toNat < y.toNat := fun h => h1 ((UInt8.lt_iff_toNat_lt).mpr h)
  have h2' : ¬ y.toNat < x.toNat := fun h => h2 ((UInt8.lt_iff_toNat_lt).mpr h)
  have hnat : x.toNat = y.toNat := by omega
  cases x with
  | ofBitVec bx =>
    cases y with
    | ofBitVec by_ =>
      exact congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq hnat)

private theorem compareIgnoreCaseLoop_zero_iff (xs ys : List UInt8) :
    compareIgnoreCaseLoop xs ys = 0 ↔ xs.map asciiToUpper = ys.map asciiToUpper := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [compareIgnoreCaseLoop]
    | cons b bs => simp [compareIgnoreCaseLoop]
  | cons a as ih =>
    cases ys with
    | nil => simp [compareIgnoreCaseLoop]
    | cons b bs =>
      simp only [compareIgnoreCaseLoop, List.map_cons, List.cons.injEq]
      by_cases hlt : asciiToUpper a < asciiToUpper b
      · have hne : asciiToUpper a ≠ asciiToUpper b := uint8_lt_ne hlt
        simp [hlt, hne]
      · by_cases hgt : asciiToUpper a > asciiToUpper b
        · have hne : asciiToUpper a ≠ asciiToUpper b := (uint8_lt_ne hgt).symm
          simp [hlt, hgt, hne]
        · have heq : asciiToUpper a = asciiToUpper b := uint8_eq_of_not_lt_not_gt hlt hgt
          have h1 : ¬ asciiToUpper b < asciiToUpper b := Nat.lt_irrefl _
          rw [heq]
          simp [h1, ih bs]

theorem startsWithIgnoreCase_iff_spec (text prefix_ : List UInt8) :
    startsWithIgnoreCase text prefix_ = true ↔ StartsWithIgnoreCaseSpec text prefix_ := by
  unfold startsWithIgnoreCase StartsWithIgnoreCaseSpec
  by_cases hlt : text.length < prefix_.length
  · simp [hlt]
    omega
  · have hle : prefix_.length ≤ text.length := Nat.le_of_not_lt hlt
    simp [hlt, hle, compareIgnoreCaseLoop_zero_iff]

theorem startsWithIgnoreCase_empty_prefix (text : List UInt8) :
    startsWithIgnoreCase text [] = true := by
  simp [startsWithIgnoreCase, compareIgnoreCaseLoop]

theorem startsWithIgnoreCase_length_bound {text prefix_ : List UInt8}
    (h : startsWithIgnoreCase text prefix_ = true) :
    prefix_.length ≤ text.length :=
  ((startsWithIgnoreCase_iff_spec text prefix_).mp h).1

theorem startsWithIgnoreCase_append_right {text prefix_ suffix : List UInt8}
    (h : startsWithIgnoreCase text prefix_ = true) :
    startsWithIgnoreCase (text ++ suffix) prefix_ = true := by
  rcases (startsWithIgnoreCase_iff_spec text prefix_).mp h with ⟨hle, hmap⟩
  apply (startsWithIgnoreCase_iff_spec (text ++ suffix) prefix_).mpr
  refine ⟨by simp; omega, ?_⟩
  rw [List.take_append_of_le_length hle]
  exact hmap

theorem startsWithIgnoreCase_reflexive (text : List UInt8) :
    startsWithIgnoreCase text text = true := by
  apply (startsWithIgnoreCase_iff_spec text text).mpr
  exact ⟨Nat.le_refl _, by simp⟩

theorem asciiToUpper_non_letter_injective {a b : UInt8}
    (hb : isAsciiLetterByte b = false)
    (heq : asciiToUpper a = asciiToUpper b) : a = b := by
  unfold isAsciiLetterByte at hb
  unfold asciiToUpper at heq
  have ha_nat := congrArg UInt8.toNat heq
  by_cases ha : (97 ≤ a && a ≤ 122) = true
  · have ha_bounds : 97 ≤ a.toNat ∧ a.toNat ≤ 122 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨ha.1, ha.2⟩
    by_cases hbc : (97 ≤ b && b ≤ 122) = true
    · simp only [hbc, Bool.or_true] at hb
      contradiction
    · have hb_not_upper : ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90) := by
        intro hbu
        have : (65 ≤ b && b ≤ 90) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact hbu
        simp [this] at hb
      simp only [ha, ↓reduceIte, hbc, Bool.false_eq_true] at ha_nat
      have hsub : (a - 32).toNat = a.toNat - 32 := by
        rw [UInt8.toNat_sub_of_le]
        · simp
        · exact Nat.le_trans (by omega : 32 ≤ 97) ha_bounds.1
      rw [hsub] at ha_nat
      omega
  · by_cases hbc : (97 ≤ b && b ≤ 122) = true
    · simp only [hbc, Bool.or_true] at hb
      contradiction
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, hbc] at heq
      exact heq

theorem startsWithIgnoreCase_non_letter_byte_exact {text prefix_ : List UInt8}
    {i : Nat} (hi : i < prefix_.length)
    (hnon : isAsciiLetterByte (prefix_[i]'hi) = false)
    (hmatch : startsWithIgnoreCase text prefix_ = true) :
    text[i]? = some (prefix_[i]'hi) := by
  rcases (startsWithIgnoreCase_iff_spec text prefix_).mp hmatch with ⟨hle, hmap⟩
  have hlt_text : i < text.length := Nat.lt_of_lt_of_le hi hle
  have h1 : ((text.take prefix_.length).map asciiToUpper)[i]? =
      some (asciiToUpper (text[i]'hlt_text)) := by
    rw [List.getElem?_map, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hlt_text]
    rfl
  have h2 : (prefix_.map asciiToUpper)[i]? = some (asciiToUpper (prefix_[i]'hi)) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  rw [hmap] at h1
  rw [h1] at h2
  injection h2 with hu
  have heq : text[i]'hlt_text = prefix_[i]'hi := asciiToUpper_non_letter_injective hnon hu
  rw [List.getElem?_eq_getElem hlt_text, heq]

/-! ### 4.2 `splitTokenIntoParts` Proofs -/

private theorem splitOnByte_ne_nil (sep : UInt8) (bs : List UInt8) :
    splitOnByte sep bs ≠ [] := by
  induction bs with
  | nil => simp [splitOnByte]
  | cons b bs ih =>
    unfold splitOnByte
    by_cases hb : b == sep
    · simp [hb]
    · simp [hb]
      cases h : splitOnByte sep bs with
      | nil => exact absurd h ih
      | cons p ps => simp

private theorem splitOnByte_mem_no_sep (sep : UInt8) (bs : List UInt8) :
    ∀ p ∈ splitOnByte sep bs, sep ∉ p := by
  induction bs with
  | nil => simp [splitOnByte]
  | cons b bs ih =>
    unfold splitOnByte
    by_cases hb : b == sep
    · simp only [hb, ↓reduceIte, List.mem_cons]
      rintro p (rfl | hp)
      · simp
      · exact ih p hp
    · have hne : b ≠ sep := by simpa using hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases h : splitOnByte sep bs with
      | nil => exact absurd h (splitOnByte_ne_nil sep bs)
      | cons hd tl =>
        intro p hp
        rw [h] at ih
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp only [List.mem_cons, not_or]
          exact ⟨hne.symm, ih hd (by simp)⟩
        · exact ih p (by simp [hp])

private theorem joinWithByte_splitOnByte (sep : UInt8) (bs : List UInt8) :
    joinWithByte sep (splitOnByte sep bs) = bs := by
  induction bs with
  | nil => simp [splitOnByte, joinWithByte]
  | cons b bs ih =>
    unfold splitOnByte
    by_cases hb : b == sep
    · have heq : b = sep := by simpa using hb
      simp only [hb, ↓reduceIte]
      cases h : splitOnByte sep bs with
      | nil => exact absurd h (splitOnByte_ne_nil sep bs)
      | cons p ps =>
        rw [h] at ih
        cases ps with
        | nil => simp [joinWithByte, heq] at ih ⊢; exact ih
        | cons q qs => simp [joinWithByte, heq] at ih ⊢; exact ih
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases h : splitOnByte sep bs with
      | nil => exact absurd h (splitOnByte_ne_nil sep bs)
      | cons p ps =>
        rw [h] at ih
        cases ps with
        | nil => simp [joinWithByte] at ih ⊢; exact ih
        | cons q qs => simp [joinWithByte] at ih ⊢; exact ih

private theorem splitOnByte_joinWithByte (sep : UInt8) (parts : List (List UInt8))
    (hne : parts ≠ []) (hnosep : ∀ p ∈ parts, sep ∉ p) :
    splitOnByte sep (joinWithByte sep parts) = parts := by
  induction parts with
  | nil => contradiction
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [joinWithByte]
      have hp : sep ∉ p := hnosep p (by simp)
      clear ih hne hnosep
      induction p with
      | nil => simp [splitOnByte]
      | cons c cs ihc =>
        simp only [List.mem_cons, not_or] at hp
        have hc : (c == sep) = false := beq_false_of_ne (Ne.symm hp.1)
        unfold splitOnByte
        rw [hc]
        simp [ihc hp.2]
    | cons q qs =>
      simp only [joinWithByte]
      have hp : sep ∉ p := hnosep p (by simp)
      have hrec : splitOnByte sep (joinWithByte sep (q :: qs)) = q :: qs :=
        ih (by simp) (fun x hx => hnosep x (by simp [hx]))
      clear ih hne hnosep
      induction p with
      | nil =>
        simp [splitOnByte, hrec]
      | cons c cs ihc =>
        simp only [List.mem_cons, not_or] at hp
        have hc : (c == sep) = false := beq_false_of_ne (Ne.symm hp.1)
        have hcs := ihc hp.2
        unfold splitOnByte
        simp only [List.cons_append, hc, Bool.false_eq_true, ↓reduceIte]
        rw [hcs]

private theorem splitOnByte_length_eq_one_iff (sep : UInt8) (bs : List UInt8) :
    (splitOnByte sep bs).length ≤ 1 ↔ sep ∉ bs := by
  induction bs with
  | nil => simp [splitOnByte]
  | cons b bs ih =>
    unfold splitOnByte
    by_cases hb : b == sep
    · have heq : b = sep := by simpa using hb
      have hne := splitOnByte_ne_nil sep bs
      have hpos : 0 < (splitOnByte sep bs).length := by
        cases h : splitOnByte sep bs with
        | nil => exact absurd h hne
        | cons _ _ => simp
      simp only [hb, ↓reduceIte, List.length_cons]
      constructor
      · intro hle; omega
      · intro hnot
        exfalso
        apply hnot
        simp [heq]
    · have hne_b : b ≠ sep := by simpa using hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases h : splitOnByte sep bs with
      | nil => exact absurd h (splitOnByte_ne_nil sep bs)
      | cons p ps =>
        rw [h] at ih
        simp only [List.length_cons, List.mem_cons, not_or]
        constructor
        · intro hle
          exact ⟨hne_b.symm, ih.mp (by simp at hle ⊢; omega)⟩
        · intro ⟨_, hnot⟩
          have hle := ih.mpr hnot
          simp at hle ⊢
          omega

private theorem rindexOfByte_spec (target : UInt8) (bs : List UInt8) :
    (rindexOfByte target bs = none → target ∉ bs) ∧
    (∀ pos, rindexOfByte target bs = some pos →
      pos < bs.length ∧ bs[pos]? = some target ∧
      ∀ j, pos < j → j < bs.length → bs[j]? ≠ some target) := by
  induction bs with
  | nil =>
    simp [rindexOfByte]
  | cons b bs ih =>
    constructor
    · intro hnone
      unfold rindexOfByte at hnone
      cases hr : rindexOfByte target bs with
      | some idx =>
        rw [hr] at hnone
        simp at hnone
      | none =>
        rw [hr] at hnone
        by_cases hb : b == target
        · simp [hb] at hnone
        · have hne : b ≠ target := by simpa using hb
          have hnot := ih.1 hr
          simp [hne.symm, hnot]
    · intro pos hsome
      unfold rindexOfByte at hsome
      cases hr : rindexOfByte target bs with
      | some idx =>
        rw [hr] at hsome
        simp only [Option.some.injEq] at hsome
        subst hsome
        rcases ih.2 idx hr with ⟨hlen, hget, hmax⟩
        refine ⟨by simp; omega, ?_, ?_⟩
        · simpa using hget
        · intro j hj1 hj2
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem?_cons_succ]
            exact hmax j' (by omega) (by simp at hj2; omega)
      | none =>
        rw [hr] at hsome
        by_cases hb : b == target
        · have heq : b = target := by simpa using hb
          simp only [hb, ↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          refine ⟨by simp, by simp [heq], ?_⟩
          intro j hj1 hj2
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem?_cons_succ]
            have hnot := ih.1 hr
            intro hmem
            apply hnot
            exact List.mem_of_getElem? hmem
        · simp [hb] at hsome

private theorem list_getLast!_cons_cons {α : Type} [Inhabited α] (x y : α) (zs : List α) :
    (x :: y :: zs).getLast! = (y :: zs).getLast! := rfl

private theorem list_dropLast_single {α : Type} (x : α) :
    [x].dropLast = [] := rfl

private theorem joinWithByte_cons_cons (sep : UInt8) (a b : List UInt8) (cs : List (List UInt8)) :
    joinWithByte sep (a :: b :: cs) = a ++ [sep] ++ joinWithByte sep (b :: cs) := rfl

private theorem splitOnByte_last_partition (sep : UInt8) (bs : List UInt8) (pos : Nat)
    (hpos : rindexOfByte sep bs = some pos) :
    bs.take pos = joinWithByte sep (splitOnByte sep bs).dropLast ∧
    bs.drop (pos + 1) = (splitOnByte sep bs).getLast! := by
  induction bs generalizing pos with
  | nil => simp [rindexOfByte] at hpos
  | cons b bs ih =>
    unfold rindexOfByte at hpos
    cases hr : rindexOfByte sep bs with
    | some idx =>
      rw [hr] at hpos
      simp only [Option.some.injEq] at hpos
      subst hpos
      have hrec := ih idx hr
      have hlen_ge : 2 ≤ (splitOnByte sep bs).length := by
        cases hlt : (splitOnByte sep bs).length with
        | zero => exact absurd (List.length_eq_zero_iff.mp hlt) (splitOnByte_ne_nil sep bs)
        | succ k =>
          cases k with
          | zero =>
            have hle : (splitOnByte sep bs).length ≤ 1 := by omega
            have hnot : sep ∉ bs := (splitOnByte_length_eq_one_iff sep bs).mp hle
            rcases (rindexOfByte_spec sep bs).2 idx hr with ⟨_, hget, _⟩
            exact absurd (List.mem_of_getElem? hget) hnot
          | succ _ => omega
      unfold splitOnByte
      by_cases hb : b == sep
      · have heq : b = sep := by simpa using hb
        simp only [hb, ↓reduceIte]
        cases hs : splitOnByte sep bs with
        | nil => simp [hs] at hlen_ge
        | cons p ps =>
          cases ps with
          | nil => simp [hs] at hlen_ge
          | cons q qs =>
            rw [hs] at hrec
            simp only [List.dropLast_cons_of_ne_nil (by simp : q :: qs ≠ []),
              list_getLast!_cons_cons] at hrec ⊢
            constructor
            · have hdl1 : ([] :: p :: q :: qs).dropLast = [] :: (p :: q :: qs).dropLast := rfl
              have hdl2 : (p :: q :: qs).dropLast = p :: (q :: qs).dropLast := rfl
              simp only [List.take_succ_cons, heq]
              rw [hdl1, hdl2, joinWithByte_cons_cons]
              cases hdl : (q :: qs).dropLast with
              | nil =>
                have hqnil : qs = [] := by
                  cases qs with
                  | nil => rfl
                  | cons _ _ => simp at hdl
                subst hqnil
                rw [list_dropLast_single] at hrec
                simp only [joinWithByte] at hrec
                rw [hrec.1]
                simp [joinWithByte]
              | cons r rs =>
                rw [hdl] at hrec
                rw [joinWithByte_cons_cons] at hrec
                rw [hrec.1]
                simp [joinWithByte]
            · exact hrec.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        cases hs : splitOnByte sep bs with
        | nil => simp [hs] at hlen_ge
        | cons p ps =>
          cases ps with
          | nil => simp [hs] at hlen_ge
          | cons q qs =>
            rw [hs] at hrec
            simp only [List.dropLast_cons_of_ne_nil (by simp : q :: qs ≠ []),
              list_getLast!_cons_cons] at hrec ⊢
            constructor
            · simp only [List.take_succ_cons]
              cases hdl : (q :: qs).dropLast with
              | nil =>
                have hqnil : qs = [] := by
                  cases qs with
                  | nil => rfl
                  | cons _ _ => simp at hdl
                subst hqnil
                rw [list_dropLast_single] at hrec
                simp only [joinWithByte] at hrec ⊢
                rw [hrec.1]
              | cons r rs =>
                rw [hdl] at hrec
                rw [joinWithByte_cons_cons] at hrec ⊢
                rw [hrec.1]
                simp
            · exact hrec.2
    | none =>
      rw [hr] at hpos
      by_cases hb : b == sep
      · simp only [hb, ↓reduceIte, Option.some.injEq] at hpos
        subst hpos
        have hnot : sep ∉ bs := (rindexOfByte_spec sep bs).1 hr
        have hle : (splitOnByte sep bs).length ≤ 1 := (splitOnByte_length_eq_one_iff sep bs).mpr hnot
        have hne := splitOnByte_ne_nil sep bs
        cases hs : splitOnByte sep bs with
        | nil => exact absurd hs hne
        | cons p ps =>
          cases ps with
          | nil =>
            have hj := joinWithByte_splitOnByte sep bs
            rw [hs] at hj
            simp only [joinWithByte] at hj
            unfold splitOnByte
            simp [hb, hs, hj, joinWithByte]
          | cons q qs =>
            rw [hs] at hle
            simp at hle
      · simp [hb] at hpos

theorem splitTokenIntoParts_sound {token : List UInt8} {cap : Nat} {res : TokenParts}
    (h : splitTokenIntoParts token cap = some res) :
    SplitTokenSpec token cap res := by
  unfold splitTokenIntoParts splitToBufferDot at h
  simp only at h
  by_cases hcap : (splitOnByte 46 token).length ≤ cap
  · simp only [hcap, ↓reduceIte] at h
    by_cases hgt1 : (splitOnByte 46 token).length ≤ 1
    · simp [hgt1] at h
    · simp only [hgt1, ↓reduceIte] at h
      cases hr : rindexOfByte 46 token with
      | none => simp [hr] at h
      | some pos =>
        simp only [hr, Option.some.injEq] at h
        subst h
        have hrspec := (rindexOfByte_spec 46 token).2 pos hr
        have hpart := splitOnByte_last_partition 46 token pos hr
        refine ⟨?_, hcap, splitOnByte_mem_no_sep 46 token,
          joinWithByte_splitOnByte 46 token, hrspec.1, hrspec.2.1, hrspec.2.2,
          hpart.1, hpart.2⟩
        simp only
        omega
  · simp [hcap] at h

theorem splitTokenIntoParts_complete {token : List UInt8} {cap : Nat}
    {parts : List (List UInt8)}
    (hlen_lo : 2 ≤ parts.length) (hlen_hi : parts.length ≤ cap)
    (hnosep : ∀ p ∈ parts, (46 : UInt8) ∉ p)
    (hjoin : joinWithByte 46 parts = token) :
    ∃ res, splitTokenIntoParts token cap = some res ∧ res.parts = parts := by
  have hne : parts ≠ [] := by intro h; simp [h] at hlen_lo
  have hsplit : splitOnByte 46 token = parts := by
    rw [← hjoin]
    exact splitOnByte_joinWithByte 46 parts hne hnosep
  cases hr : rindexOfByte 46 token with
  | none =>
    have hnot : (46 : UInt8) ∉ token := (rindexOfByte_spec 46 token).1 hr
    have hle := (splitOnByte_length_eq_one_iff 46 token).mpr hnot
    rw [hsplit] at hle
    omega
  | some pos =>
    refine ⟨{ parts := parts, lastDotPosition := pos }, ?_, rfl⟩
    unfold splitTokenIntoParts splitToBufferDot
    have hnotgt : ¬ parts.length ≤ 1 := by omega
    simp [hsplit, hlen_hi, hnotgt, hr]

theorem splitTokenIntoParts_rejects_no_dot {token : List UInt8} {cap : Nat}
    (hnot : (46 : UInt8) ∉ token) :
    splitTokenIntoParts token cap = none := by
  have hle := (splitOnByte_length_eq_one_iff 46 token).mpr hnot
  unfold splitTokenIntoParts splitToBufferDot
  by_cases hcap : (splitOnByte 46 token).length ≤ cap
  · simp [hcap, hle]
  · simp [hcap]

theorem splitTokenIntoParts_rejects_overflow {token : List UInt8} {cap : Nat}
    (hgt : (splitOnByte 46 token).length > cap) :
    splitTokenIntoParts token cap = none := by
  unfold splitTokenIntoParts splitToBufferDot
  have hnot : ¬ (splitOnByte 46 token).length ≤ cap := by omega
  simp [hnot]

theorem splitTokenIntoParts_rejects_cap_le_one {token : List UInt8} {cap : Nat}
    (hcap : cap ≤ 1) :
    splitTokenIntoParts token cap = none := by
  unfold splitTokenIntoParts splitToBufferDot
  by_cases hle : (splitOnByte 46 token).length ≤ cap
  · have h1 : (splitOnByte 46 token).length ≤ 1 := by omega
    simp [hle, h1]
  · simp [hle]

theorem splitTokenIntoParts_payload_sig_partition {token : List UInt8} {cap : Nat} {res : TokenParts}
    (h : splitTokenIntoParts token cap = some res) :
    token = token.take res.lastDotPosition ++ [46] ++ res.parts.getLast! := by
  have hs := splitTokenIntoParts_sound h
  rcases hs with ⟨_, _, _, _, hlt, hget, _, _, hdrop⟩
  have htake : token.take (res.lastDotPosition + 1) = token.take res.lastDotPosition ++ [46] := by
    rw [List.take_add_one]
    simp [hget]
  have hre := List.take_append_drop (res.lastDotPosition + 1) token
  rw [htake, hdrop] at hre
  exact hre.symm

/-! ### 4.3 `readWholeNumberFromSpan` Proofs -/

private theorem digit_bounds_of_isDigitByte {b : UInt8} (h : isDigitByte b = true) :
    48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  unfold isDigitByte at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

private theorem int_pow10_succ_add (a : Int) (k : Nat) (d n : Int) :
    a * (↑((10 : Nat) ^ (k + 1)) : Int) + (d * (↑((10 : Nat) ^ k) : Int) + n) =
      (a * 10 + d) * (↑((10 : Nat) ^ k) : Int) + n := by
  have hnat : (10 : Nat) ^ (k + 1) = (10 : Nat) ^ k * 10 := Nat.pow_succ 10 k
  have hcast : (↑((10 : Nat) ^ (k + 1)) : Int) = (↑((10 : Nat) ^ k) : Int) * 10 := by
    rw [hnat]; omega
  rw [hcast, Int.mul_comm (↑((10 : Nat) ^ k) : Int) 10, ← Int.mul_assoc, Int.add_mul, Int.add_assoc]

private theorem int_pow10_succ_sub (a : Int) (k : Nat) (d n : Int) :
    a * (↑((10 : Nat) ^ (k + 1)) : Int) - (d * (↑((10 : Nat) ^ k) : Int) + n) =
      (a * 10 - d) * (↑((10 : Nat) ^ k) : Int) - n := by
  have hnat : (10 : Nat) ^ (k + 1) = (10 : Nat) ^ k * 10 := Nat.pow_succ 10 k
  have hcast : (↑((10 : Nat) ^ (k + 1)) : Int) = (↑((10 : Nat) ^ k) : Int) * 10 := by
    rw [hnat]; omega
  rw [hcast, Int.mul_comm (↑((10 : Nat) ^ k) : Int) 10, ← Int.mul_assoc, Int.sub_mul]
  omega

private theorem parseLongDigitsLoop_pos_inv (acc : Int) (hlo : 0 ≤ acc) (hhi : acc ≤ longMax)
    (ds : List UInt8) (v : Int) :
    parseLongDigitsLoop false acc ds = some v ↔
      (∀ b ∈ ds, isDigitByte b = true) ∧
      v = acc * (↑(10 ^ ds.length) : Int) + (↑(natOfDigits ds) : Int) ∧
      v ≤ longMax := by
  induction ds generalizing acc with
  | nil =>
    simp only [parseLongDigitsLoop, Option.some.injEq, List.length_nil, natOfDigits]
    constructor
    · intro heq
      subst heq
      refine ⟨?_, by omega, hhi⟩
      intro _ hmem; cases hmem
    · rintro ⟨_, hv, _⟩
      omega
  | cons b bs ih =>
    unfold parseLongDigitsLoop
    by_cases hdig : isDigitByte b = true
    · simp only [hdig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let d : Int := ↑(b.toNat - 48)
      let next : Int := acc * 10 + d
      have hdb := digit_bounds_of_isDigitByte hdig
      have hnext_lo : 0 ≤ next := by omega
      by_cases hnext_hi : next ≤ longMax
      · have hcond : (next < longMin || next > longMax) = false := by
          unfold longMin longMax at *
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          omega
        change (if (next < longMin || next > longMax) = true then none else parseLongDigitsLoop false next bs) = some v ↔ _
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have ih_inst := ih next hnext_lo hnext_hi
        rw [ih_inst]
        have hexp : acc * (↑(10 ^ (bs.length + 1)) : Int) +
            (↑((b.toNat - 48) * 10 ^ bs.length + natOfDigits bs) : Int) =
            next * (↑(10 ^ bs.length) : Int) + (↑(natOfDigits bs) : Int) := by
          have := int_pow10_succ_add acc bs.length d (↑(natOfDigits bs))
          have h1 : (↑((b.toNat - 48) * 10 ^ bs.length + natOfDigits bs) : Int) =
              d * (↑(10 ^ bs.length) : Int) + (↑(natOfDigits bs) : Int) := by
            rw [Int.natCast_add, Int.natCast_mul]
            rfl
          rw [h1]
          exact this
        constructor
        · rintro ⟨hmem, hv, hvhi⟩
          refine ⟨?_, ?_, hvhi⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hdig
            · exact hmem x hx
          · rw [hv, List.length_cons, natOfDigits]
            exact hexp.symm
        · rintro ⟨hmem, hv, hvhi⟩
          refine ⟨fun x hx => hmem x (by simp [hx]), ?_, hvhi⟩
          rw [hv, List.length_cons, natOfDigits]
          exact hexp
      · have hcond : (next < longMin || next > longMax) = true := by
          unfold longMin longMax at *
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          omega
        change (if (next < longMin || next > longMax) = true then none else parseLongDigitsLoop false next bs) = some v ↔ _
        simp only [hcond, ↓reduceIte]
        constructor
        · intro h; contradiction
        · rintro ⟨hmem, hv, hvhi⟩
          have hpow : (1 : Int) ≤ ↑((10 : Nat) ^ bs.length) :=
            Int.ofNat_le.mpr (Nat.one_le_pow _ _ (by omega))
          have hmul : next * 1 ≤ next * (↑((10 : Nat) ^ bs.length) : Int) :=
            Int.mul_le_mul_of_nonneg_left hpow hnext_lo
          have hnat_nonneg : (0 : Int) ≤ ↑(natOfDigits bs) := Int.natCast_nonneg _
          have hexp : v = next * (↑((10 : Nat) ^ bs.length) : Int) + (↑(natOfDigits bs) : Int) := by
            have := int_pow10_succ_add acc bs.length d (↑(natOfDigits bs))
            have h1 : (↑((b.toNat - 48) * 10 ^ bs.length + natOfDigits bs) : Int) =
                d * (↑((10 : Nat) ^ bs.length) : Int) + (↑(natOfDigits bs) : Int) := by
              rw [Int.natCast_add, Int.natCast_mul]
            rw [hv, List.length_cons, natOfDigits, h1]
            exact this
          omega
    · simp only [hdig, Bool.not_false, ↓reduceIte]
      constructor
      · intro h; contradiction
      · rintro ⟨hmem, _⟩
        exact absurd (hmem b (by simp)) hdig

private theorem parseLongDigitsLoop_neg_inv (acc : Int) (hlo : longMin ≤ acc) (hhi : acc ≤ 0)
    (ds : List UInt8) (v : Int) :
    parseLongDigitsLoop true acc ds = some v ↔
      (∀ b ∈ ds, isDigitByte b = true) ∧
      v = acc * (↑(10 ^ ds.length) : Int) - (↑(natOfDigits ds) : Int) ∧
      longMin ≤ v := by
  induction ds generalizing acc with
  | nil =>
    simp only [parseLongDigitsLoop, Option.some.injEq, List.length_nil, natOfDigits]
    constructor
    · intro heq
      subst heq
      refine ⟨?_, by omega, hlo⟩
      intro _ hmem; cases hmem
    · rintro ⟨_, hv, _⟩
      omega
  | cons b bs ih =>
    unfold parseLongDigitsLoop
    by_cases hdig : isDigitByte b = true
    · simp only [hdig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let d : Int := ↑(b.toNat - 48)
      let next : Int := acc * 10 - d
      have hdb := digit_bounds_of_isDigitByte hdig
      have hnext_hi : next ≤ 0 := by omega
      by_cases hnext_lo : longMin ≤ next
      · have hcond : (next < longMin || next > longMax) = false := by
          unfold longMin longMax at *
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          omega
        change (if (next < longMin || next > longMax) = true then none else parseLongDigitsLoop true next bs) = some v ↔ _
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have ih_inst := ih next hnext_lo hnext_hi
        rw [ih_inst]
        have hexp : acc * (↑(10 ^ (bs.length + 1)) : Int) -
            (↑((b.toNat - 48) * 10 ^ bs.length + natOfDigits bs) : Int) =
            next * (↑(10 ^ bs.length) : Int) - (↑(natOfDigits bs) : Int) := by
          have := int_pow10_succ_sub acc bs.length d (↑(natOfDigits bs))
          have h1 : (↑((b.toNat - 48) * 10 ^ bs.length + natOfDigits bs) : Int) =
              d * (↑(10 ^ bs.length) : Int) + (↑(natOfDigits bs) : Int) := by
            rw [Int.natCast_add, Int.natCast_mul]
            rfl
          rw [h1]
          exact this
        constructor
        · rintro ⟨hmem, hv, hvlo⟩
          refine ⟨?_, ?_, hvlo⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hdig
            · exact hmem x hx
          · rw [hv, List.length_cons, natOfDigits]
            exact hexp.symm
        · rintro ⟨hmem, hv, hvlo⟩
          refine ⟨fun x hx => hmem x (by simp [hx]), ?_, hvlo⟩
          rw [hv, List.length_cons, natOfDigits]
          exact hexp
      · have hcond : (next < longMin || next > longMax) = true := by
          unfold longMin longMax at *
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          omega
        change (if (next < longMin || next > longMax) = true then none else parseLongDigitsLoop true next bs) = some v ↔ _
        simp only [hcond, ↓reduceIte]
        constructor
        · intro h; contradiction
        · rintro ⟨hmem, hv, hvlo⟩
          have hpow : (1 : Int) ≤ ↑((10 : Nat) ^ bs.length) :=
            Int.ofNat_le.mpr (Nat.one_le_pow _ _ (by omega))
          have hmul : (-next) * 1 ≤ (-next) * (↑((10 : Nat) ^ bs.length) : Int) :=
            Int.mul_le_mul_of_nonneg_left hpow (by omega)
          have hmul' : next * (↑((10 : Nat) ^ bs.length) : Int) ≤ next := by
            have hnegmul : (-next) * (↑((10 : Nat) ^ bs.length) : Int) = -(next * (↑((10 : Nat) ^ bs.length) : Int)) := by
              rw [Int.neg_mul]
            omega
          have hnat_nonneg : (0 : Int) ≤ ↑(natOfDigits bs) := Int.natCast_nonneg _
          have hexp : v = next * (↑((10 : Nat) ^ bs.length) : Int) - (↑(natOfDigits bs) : Int) := by
            have := int_pow10_succ_sub acc bs.length d (↑(natOfDigits bs))
            have h1 : (↑((b.toNat - 48) * 10 ^ bs.length + natOfDigits bs) : Int) =
                d * (↑((10 : Nat) ^ bs.length) : Int) + (↑(natOfDigits bs) : Int) := by
              rw [Int.natCast_add, Int.natCast_mul]
            rw [hv, List.length_cons, natOfDigits, h1]
            exact this
          omega
    · have hnd : (!isDigitByte b) = true := by simp [hdig]
      simp only [hnd, ↓reduceIte]
      constructor
      · intro h; contradiction
      · rintro ⟨hmem, _⟩
        exact absurd (hmem b (by simp)) hdig

theorem readWholeNumberFromSpan_iff_spec (span : List UInt8) (v : Int) :
    readWholeNumberFromSpan span = some v ↔ WholeNumberSpec span v := by
  constructor
  · intro h
    cases span with
    | nil => simp [readWholeNumberFromSpan] at h
    | cons b bs =>
      unfold readWholeNumberFromSpan at h
      by_cases hbplus : b == 43
      · have hbeq : b = 43 := by simpa using hbplus
        simp only [hbplus, ↓reduceIte] at h
        by_cases hemp : bs.isEmpty
        · simp [hemp] at h
        · have hne_len : 1 ≤ bs.length := by cases bs <;> simp at hemp ⊢
          by_cases hall : bs.all isDigitByte
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true] at h
            have hpos := (parseLongDigitsLoop_pos_inv 0 (by omega) (by unfold longMax; omega) bs v).mp h
            rcases hpos with ⟨hmem, hv, hvhi⟩
            refine ⟨false, bs, hne_len, hmem, Or.inr (Or.inl ⟨rfl, by simp [hbeq]⟩), ?_, ?_, hvhi⟩
            · simp [hv]
            · unfold longMin; omega
          · simp [hemp, hall] at h
      · by_cases hbminus : b == 45
        · have hbeq : b = 45 := by simpa using hbminus
          simp only [hbplus, Bool.false_eq_true, ↓reduceIte, hbminus] at h
          by_cases hemp : bs.isEmpty
          · simp [hemp] at h
          · have hne_len : 1 ≤ bs.length := by cases bs <;> simp at hemp ⊢
            by_cases hall : bs.all isDigitByte
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true] at h
              have hneg := (parseLongDigitsLoop_neg_inv 0 (by unfold longMin; omega) (by omega) bs v).mp h
              rcases hneg with ⟨hmem, hv, hvlo⟩
              refine ⟨true, bs, hne_len, hmem, Or.inr (Or.inr ⟨rfl, by simp [hbeq]⟩), ?_, hvlo, ?_⟩
              · simp [hv]
              · unfold longMax; omega
            · simp [hemp, hall] at h
        · simp only [hbplus, Bool.false_eq_true, ↓reduceIte, hbminus, List.isEmpty_cons] at h
          by_cases hall : (b :: bs).all isDigitByte
          · simp only [hall, Bool.not_true] at h
            have hpos := (parseLongDigitsLoop_pos_inv 0 (by omega) (by unfold longMax; omega) (b :: bs) v).mp h
            rcases hpos with ⟨hmem, hv, hvhi⟩
            refine ⟨false, b :: bs, by simp, hmem, Or.inl ⟨rfl, rfl⟩, ?_, ?_, hvhi⟩
            · simp [hv]
            · unfold longMin; omega
          · simp [hall] at h
  · rintro ⟨neg, digits, hlen, hmem, hshape, hv, hlo, hhi⟩
    have hemp : digits.isEmpty = false := by cases digits <;> simp at hlen ⊢
    have hall : digits.all isDigitByte = true := by
      rw [List.all_eq_true]
      exact hmem
    rcases hshape with ⟨rfl, hspan⟩ | ⟨rfl, hspan⟩ | ⟨rfl, hspan⟩
    · rw [hspan]
      cases digits with
      | nil => simp at hlen
      | cons d ds =>
        have hd : isDigitByte d = true := hmem d (by simp)
        have hnot43 : (d == 43) = false := by
          have := digit_bounds_of_isDigitByte hd
          exact beq_false_of_ne (by intro h; rw [h] at this; simp at this)
        have hnot45 : (d == 45) = false := by
          have := digit_bounds_of_isDigitByte hd
          exact beq_false_of_ne (by intro h; rw [h] at this; simp at this)
        unfold readWholeNumberFromSpan
        simp only [hnot43, Bool.false_eq_true, ↓reduceIte, hnot45, List.isEmpty_cons, hall,
          Bool.not_true]
        apply (parseLongDigitsLoop_pos_inv 0 (by omega) (by unfold longMax; omega) (d :: ds) v).mpr
        exact ⟨hmem, by simpa using hv, hhi⟩
    · rw [hspan]
      unfold readWholeNumberFromSpan
      simp only [beq_self_eq_true, ↓reduceIte, hemp, Bool.false_eq_true, hall, Bool.not_true]
      apply (parseLongDigitsLoop_pos_inv 0 (by omega) (by unfold longMax; omega) digits v).mpr
      exact ⟨hmem, by simpa using hv, hhi⟩
    · rw [hspan]
      unfold readWholeNumberFromSpan
      have h45_43 : ((45 : UInt8) == 43) = false := rfl
      simp only [h45_43, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hemp, hall, Bool.not_true]
      apply (parseLongDigitsLoop_neg_inv 0 (by unfold longMin; omega) (by omega) digits v).mpr
      exact ⟨hmem, by simpa using hv, hlo⟩

theorem readWholeNumberFromSpan_in_range {span : List UInt8} {v : Int}
    (h : readWholeNumberFromSpan span = some v) :
    longMin ≤ v ∧ v ≤ longMax := by
  rcases (readWholeNumberFromSpan_iff_spec span v).mp h with ⟨_, _, _, _, _, _, hlo, hhi⟩
  exact ⟨hlo, hhi⟩

theorem readWholeNumberFromSpan_rejects_non_digit_tail {span : List UInt8}
    {b : UInt8} (hmem : b ∈ span.drop 1) (hnd : isDigitByte b = false) :
    readWholeNumberFromSpan span = none := by
  cases h : readWholeNumberFromSpan span with
  | none => rfl
  | some v =>
    exfalso
    rcases (readWholeNumberFromSpan_iff_spec span v).mp h with ⟨_, digits, _, hdig, hshape, _, _⟩
    rcases hshape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (hdig b (List.mem_of_mem_drop hmem)) (by simp [hnd])
    · simp only [List.drop_succ_cons, List.drop_zero] at hmem
      exact absurd (hdig b hmem) (by simp [hnd])
    · simp only [List.drop_succ_cons, List.drop_zero] at hmem
      exact absurd (hdig b hmem) (by simp [hnd])

theorem readWholeNumberFromSpan_rejects_whitespace {span : List UInt8}
    {b : UInt8} (hmem : b ∈ span) (hws : isTrimByte b = true) :
    readWholeNumberFromSpan span = none := by
  have hnd : isDigitByte b = false := by
    unfold isTrimByte at hws
    simp only [Bool.or_eq_true, beq_iff_eq] at hws
    rcases hws with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  cases h : readWholeNumberFromSpan span with
  | none => rfl
  | some v =>
    exfalso
    rcases (readWholeNumberFromSpan_iff_spec span v).mp h with ⟨_, digits, _, hdig, hshape, _, _⟩
    rcases hshape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (hdig b hmem) (by simp [hnd])
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · revert hws; decide
      · exact absurd (hdig b hmem) (by simp [hnd])
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · revert hws; decide
      · exact absurd (hdig b hmem) (by simp [hnd])

theorem readWholeNumberFromSpan_rejects_radix_prefix {span : List UInt8}
    {b : UInt8} (hmem : b ∈ span)
    (hradix : b == 120 || b == 88 || b == 98 || b == 66 || b == 111 || b == 79) :
    readWholeNumberFromSpan span = none := by
  have hnd : isDigitByte b = false := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hradix
    rcases hradix with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  have hnot43 : b ≠ 43 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hradix
    rcases hradix with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  have hnot45 : b ≠ 45 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hradix
    rcases hradix with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  cases h : readWholeNumberFromSpan span with
  | none => rfl
  | some v =>
    exfalso
    rcases (readWholeNumberFromSpan_iff_spec span v).mp h with ⟨_, digits, _, hdig, hshape, _, _⟩
    rcases hshape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (hdig b hmem) (by simp [hnd])
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact absurd rfl hnot43
      · exact absurd (hdig b hmem) (by simp [hnd])
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact absurd rfl hnot45
      · exact absurd (hdig b hmem) (by simp [hnd])

private theorem natOfDigits_append_digit (ds : List UInt8) (b : UInt8) :
    natOfDigits (ds ++ [b]) = natOfDigits ds * 10 + (b.toNat - 48) := by
  induction ds with
  | nil => simp [natOfDigits]
  | cons d ds ih =>
    simp only [List.cons_append, natOfDigits, List.length_append, List.length_singleton, ih]
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

private theorem natToDecBytesAux_spec (n : Nat) (acc : List UInt8) :
    (natToDecBytesAux n acc).length =
      (natToDecBytesAux n []).length + acc.length ∧
    (∀ b ∈ natToDecBytesAux n [], isDigitByte b = true) ∧
    (natToDecBytesAux n [] ++ acc = natToDecBytesAux n acc) ∧
    1 ≤ (natToDecBytesAux n []).length ∧
    natOfDigits (natToDecBytesAux n []) = n := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold natToDecBytesAux
    by_cases hlt : n < 10
    · simp only [hlt, ↓reduceDIte]
      have h48 : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n := by
        change (48 + n % 10) % 256 = 48 + n
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      have hd_dig : isDigitByte (UInt8.ofNat (48 + n % 10)) = true := by
        unfold isDigitByte
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
        change 48 ≤ (UInt8.ofNat (48 + n % 10)).toNat ∧ (UInt8.ofNat (48 + n % 10)).toNat ≤ 57
        omega
      refine ⟨by simp; omega, ?_, by simp, by simp, ?_⟩
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact hd_dig
      · simp only [natOfDigits, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        omega
    · have hge : 10 ≤ n := Nat.le_of_not_lt hlt
      have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      simp only [hlt, ↓reduceDIte]
      have ih_acc := ih (n / 10) hdiv_lt (UInt8.ofNat (48 + n % 10) :: acc)
      have ih_nil := ih (n / 10) hdiv_lt [UInt8.ofNat (48 + n % 10)]
      have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
      have h48 : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10 := by
        change (48 + n % 10) % 256 = 48 + n % 10
        exact Nat.mod_eq_of_lt (by omega)
      have hd_dig : isDigitByte (UInt8.ofNat (48 + n % 10)) = true := by
        unfold isDigitByte
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
        change 48 ≤ (UInt8.ofNat (48 + n % 10)).toNat ∧ (UInt8.ofNat (48 + n % 10)).toNat ≤ 57
        omega
      have hjoin_acc : natToDecBytesAux (n / 10) [UInt8.ofNat (48 + n % 10)] ++ acc =
          natToDecBytesAux (n / 10) (UInt8.ofNat (48 + n % 10) :: acc) := by
        rw [← ih_nil.2.2.1, ← ih_acc.2.2.1, List.append_assoc, List.singleton_append]
      refine ⟨?_, ?_, hjoin_acc, ?_, ?_⟩
      · rw [ih_acc.1, ih_nil.1]; simp; omega
      · rw [← ih_nil.2.2.1]
        intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact ih_nil.2.1 b hb
        · exact hd_dig
      · rw [← ih_nil.2.2.1]; simp
      · rw [← ih_nil.2.2.1, natOfDigits_append_digit, ih_nil.2.2.2.2, h48]
        omega

private theorem natToDecBytesAux_canonical (n : Nat) :
    (natToDecBytesAux n [] = [48] ∧ n = 0) ∨
    (∃ d ds, natToDecBytesAux n [] = d :: ds ∧ isDigitByte d = true ∧ d ≠ 48 ∧ ∀ x ∈ ds, isDigitByte x = true) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToDecBytesAux
    by_cases hlt : n < 10
    · simp only [hlt, ↓reduceDIte]
      by_cases hz : n = 0
      · subst hz; left; exact ⟨rfl, rfl⟩
      · right
        have hpos : 0 < n := by omega
        have h48 : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n := by
          change (48 + n % 10) % 256 = 48 + n
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
        refine ⟨UInt8.ofNat (48 + n % 10), [], rfl, ?_, ?_, fun _ hm => by cases hm⟩
        · unfold isDigitByte
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
          change 48 ≤ (UInt8.ofNat (48 + n % 10)).toNat ∧ (UInt8.ofNat (48 + n % 10)).toNat ≤ 57
          omega
        · intro heq
          have := congrArg UInt8.toNat heq
          rw [h48] at this
          have h48_0 : (48 : UInt8).toNat = 48 := rfl
          omega
    · have hge : 10 ≤ n := Nat.le_of_not_lt hlt
      have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      have hdiv_pos : 0 < n / 10 := by omega
      simp only [hlt, ↓reduceDIte]
      have hs := natToDecBytesAux_spec (n / 10) [UInt8.ofNat (48 + n % 10)]
      rw [← hs.2.2.1]
      have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
      have h48 : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10 := by
        change (48 + n % 10) % 256 = 48 + n % 10
        exact Nat.mod_eq_of_lt (by omega)
      have hd_dig : isDigitByte (UInt8.ofNat (48 + n % 10)) = true := by
        unfold isDigitByte
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
        change 48 ≤ (UInt8.ofNat (48 + n % 10)).toNat ∧ (UInt8.ofNat (48 + n % 10)).toNat ≤ 57
        omega
      rcases ih (n / 10) hdiv_lt with ⟨_, hz⟩ | ⟨d, ds, heq, hd, hdne, hds⟩
      · omega
      · right
        rw [heq]
        refine ⟨d, ds ++ [UInt8.ofNat (48 + n % 10)], rfl, hd, hdne, ?_⟩
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hds x hx
        · exact hd_dig

theorem readWholeNumberFromSpan_canonical_roundtrip {v : Int}
    (hlo : longMin ≤ v) (hhi : v ≤ longMax) :
    readWholeNumberFromSpan (intToDecBytes v) = some v := by
  apply (readWholeNumberFromSpan_iff_spec (intToDecBytes v) v).mpr
  unfold intToDecBytes natToDecBytes
  by_cases hnonneg : v ≥ 0
  · simp only [hnonneg, ↓reduceIte]
    have hs := natToDecBytesAux_spec v.toNat []
    refine ⟨false, natToDecBytesAux v.toNat [], hs.2.2.2.1, hs.2.1, Or.inl ⟨rfl, rfl⟩, ?_, hlo, hhi⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hs.2.2.2.2]
    omega
  · simp only [hnonneg, ↓reduceIte]
    have hs := natToDecBytesAux_spec (-v).toNat []
    refine ⟨true, natToDecBytesAux (-v).toNat [], hs.2.2.2.1, hs.2.1, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, hlo, hhi⟩
    simp only [↓reduceIte, hs.2.2.2.2]
    omega

theorem intToDecBytes_spec {v : Int} (hlo : longMin ≤ v) (hhi : v ≤ longMax) :
    WholeNumberSpec (intToDecBytes v) v ∧ IsCanonicalSignedDec (intToDecBytes v) := by
  constructor
  · exact (readWholeNumberFromSpan_iff_spec (intToDecBytes v) v).mp
      (readWholeNumberFromSpan_canonical_roundtrip hlo hhi)
  · unfold intToDecBytes natToDecBytes
    by_cases hnonneg : v ≥ 0
    · simp only [hnonneg, ↓reduceIte]
      rcases natToDecBytesAux_canonical v.toNat with ⟨heq, _⟩ | ⟨d, ds, heq, hd, hdne, hds⟩
      · left; exact heq
      · right; left; exact ⟨d, ds, heq, hd, hdne, hds⟩
    · simp only [hnonneg, ↓reduceIte]
      rcases natToDecBytesAux_canonical (-v).toNat with ⟨heq, hz⟩ | ⟨d, ds, heq, hd, hdne, hds⟩
      · omega
      · right; right; rw [heq]; exact ⟨d, ds, rfl, hd, hdne, hds⟩

private theorem natOfDigits_lt_pow10 :
    ∀ bs : List UInt8, (∀ b ∈ bs, isDigitByte b = true) → natOfDigits bs < 10 ^ bs.length
  | [], _ => by simp [natOfDigits]
  | b :: bs, hdig => by
    have hb := digit_bounds_of_isDigitByte (hdig b (by simp))
    have hrest := natOfDigits_lt_pow10 bs (fun x hx => hdig x (by simp [hx]))
    have hmul : (b.toNat - 48) * 10 ^ bs.length ≤ 9 * 10 ^ bs.length :=
      Nat.mul_le_mul_right (10 ^ bs.length) (by omega)
    unfold natOfDigits
    rw [List.length_cons, Nat.pow_succ']
    omega

private theorem canonical_digits_unique_aux :
    ∀ (n : Nat) (xs ys : List UInt8),
      xs.length = n → ys.length = n →
      (∀ x ∈ xs, isDigitByte x = true) → (∀ y ∈ ys, isDigitByte y = true) →
      natOfDigits xs = natOfDigits ys → xs = ys
  | 0, [], [], _, _, _, _, _ => rfl
  | 0, _ :: _, _, hx, _, _, _, _ => by simp at hx
  | 0, _, _ :: _, _, hy, _, _, _ => by simp at hy
  | n + 1, [], _, hx, _, _, _, _ => by simp at hx
  | n + 1, _, [], _, hy, _, _, _ => by simp at hy
  | n + 1, x :: xs, y :: ys, hx, hy, hdx, hdy, heq => by
    simp only [List.length_cons] at hx hy
    have hxsLen : xs.length = n := by omega
    have hysLen : ys.length = n := by omega
    have hxDig := digit_bounds_of_isDigitByte (hdx x (by simp))
    have hyDig := digit_bounds_of_isDigitByte (hdy y (by simp))
    have hxsDig : ∀ a ∈ xs, isDigitByte a = true := fun a ha => hdx a (by simp [ha])
    have hysDig : ∀ a ∈ ys, isDigitByte a = true := fun a ha => hdy a (by simp [ha])
    have hxsLt : natOfDigits xs < 10 ^ n := by rw [← hxsLen]; exact natOfDigits_lt_pow10 xs hxsDig
    have hysLt : natOfDigits ys < 10 ^ n := by rw [← hysLen]; exact natOfDigits_lt_pow10 ys hysDig
    unfold natOfDigits at heq
    rw [hxsLen, hysLen] at heq
    have hdxNat : x.toNat - 48 = y.toNat - 48 := by
      by_cases hlt : x.toNat - 48 < y.toNat - 48
      · have hmul : ((x.toNat - 48) + 1) * 10 ^ n ≤ (y.toNat - 48) * 10 ^ n :=
          Nat.mul_le_mul_right (10 ^ n) hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · by_cases hgt : y.toNat - 48 < x.toNat - 48
        · have hmul : ((y.toNat - 48) + 1) * 10 ^ n ≤ (x.toNat - 48) * 10 ^ n :=
            Nat.mul_le_mul_right (10 ^ n) hgt
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · omega
    have hxy : x = y := UInt8.toNat_inj.mp (by omega)
    have htail : xs = ys := canonical_digits_unique_aux n xs ys hxsLen hysLen hxsDig hysDig (by rw [hdxNat] at heq; omega)
    rw [hxy, htail]

private theorem canonical_digits_unique
    (d1 d2 : List UInt8)
    (hc1 : d1 = [48] ∨ (∃ d ds, d1 = d :: ds ∧ isDigitByte d = true ∧ d ≠ 48 ∧ ∀ x ∈ ds, isDigitByte x = true))
    (hc2 : d2 = [48] ∨ (∃ d ds, d2 = d :: ds ∧ isDigitByte d = true ∧ d ≠ 48 ∧ ∀ x ∈ ds, isDigitByte x = true))
    (hval : natOfDigits d1 = natOfDigits d2) :
    d1 = d2 := by
  have hdig1 : ∀ b ∈ d1, isDigitByte b = true := by
    rcases hc1 with rfl | ⟨d, ds, rfl, hd, _, hds⟩
    · decide
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hd
      · exact hds b hb
  have hdig2 : ∀ b ∈ d2, isDigitByte b = true := by
    rcases hc2 with rfl | ⟨d, ds, rfl, hd, _, hds⟩
    · decide
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hd
      · exact hds b hb
  rcases hc1 with rfl | ⟨x, xs, rfl, hxd, hxne, _⟩
  · rcases hc2 with rfl | ⟨y, ys, rfl, hyd, hyne, _⟩
    · rfl
    · exfalso
      have hyb := digit_bounds_of_isDigitByte hyd
      have hyPos : 1 ≤ y.toNat - 48 := by
        have : y.toNat ≠ 48 := fun h => hyne (UInt8.toNat_inj.mp (by simpa using h))
        omega
      have hpow : 1 ≤ 10 ^ ys.length := Nat.pow_pos (by omega)
      have hge : 1 ≤ (y.toNat - 48) * 10 ^ ys.length := Nat.mul_pos hyPos hpow
      simp [natOfDigits] at hval; omega
  · rcases hc2 with rfl | ⟨y, ys, rfl, hyd, hyne, _⟩
    · exfalso
      have hxb := digit_bounds_of_isDigitByte hxd
      have hxPos : 1 ≤ x.toNat - 48 := by
        have : x.toNat ≠ 48 := fun h => hxne (UInt8.toNat_inj.mp (by simpa using h))
        omega
      have hpow : 1 ≤ 10 ^ xs.length := Nat.pow_pos (by omega)
      have hge : 1 ≤ (x.toNat - 48) * 10 ^ xs.length := Nat.mul_pos hxPos hpow
      simp [natOfDigits] at hval; omega
    · have hlenEq : (x :: xs).length = (y :: ys).length := by
        have hxb := digit_bounds_of_isDigitByte hxd
        have hyb := digit_bounds_of_isDigitByte hyd
        have hxPos : 1 ≤ x.toNat - 48 := by
          have : x.toNat ≠ 48 := fun h => hxne (UInt8.toNat_inj.mp (by simpa using h))
          omega
        have hyPos : 1 ≤ y.toNat - 48 := by
          have : y.toNat ≠ 48 := fun h => hyne (UInt8.toNat_inj.mp (by simpa using h))
          omega
        by_cases hlt : (x :: xs).length < (y :: ys).length
        · exfalso
          have hxsLt := natOfDigits_lt_pow10 (x :: xs) hdig1
          have hpow1 : 10 ^ (x :: xs).length ≤ 10 ^ ys.length :=
            Nat.pow_le_pow_right (by omega) (by simp at hlt ⊢; omega)
          have hyGe : 10 ^ ys.length ≤ natOfDigits (y :: ys) := by
            unfold natOfDigits
            have h1 := Nat.le_mul_of_pos_left (10 ^ ys.length) hyPos
            omega
          omega
        · by_cases hgt : (y :: ys).length < (x :: xs).length
          · exfalso
            have hysLt := natOfDigits_lt_pow10 (y :: ys) hdig2
            have hpow1 : 10 ^ (y :: ys).length ≤ 10 ^ xs.length :=
              Nat.pow_le_pow_right (by omega) (by simp at hgt ⊢; omega)
            have hxGe : 10 ^ xs.length ≤ natOfDigits (x :: xs) := by
              unfold natOfDigits
              have h1 := Nat.le_mul_of_pos_left (10 ^ xs.length) hxPos
              omega
            omega
          · omega
      exact canonical_digits_unique_aux (x :: xs).length (x :: xs) (y :: ys) rfl hlenEq.symm hdig1 hdig2 hval

private theorem wholeNumber_zero_val {v : Int} (hw : WholeNumberSpec [48] v) : v = 0 := by
  rcases hw with ⟨neg, digits, _, _, hsh, hv, _⟩
  rcases hsh with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · rw [← heq] at hv; simp [natOfDigits] at hv; exact hv
  · simp at heq
  · simp at heq

private theorem wholeNumber_pos_val {x : UInt8} {xs : List UInt8} {v : Int}
    (hx : isDigitByte x = true) (hxne : x ≠ 48) (hw : WholeNumberSpec (x :: xs) v) :
    (v : Int) = (natOfDigits (x :: xs) : Int) ∧ 1 ≤ natOfDigits (x :: xs) := by
  rcases hw with ⟨neg, digits, _, _, hsh, hv, _⟩
  have hxb := digit_bounds_of_isDigitByte hx
  have hxPos : 1 ≤ x.toNat - 48 := by
    have : x.toNat ≠ 48 := fun h => hxne (UInt8.toNat_inj.mp (by simpa using h))
    omega
  have hge : 1 ≤ natOfDigits (x :: xs) := by
    unfold natOfDigits
    have hpow : 1 ≤ 10 ^ xs.length := Nat.pow_pos (by omega)
    have hmul : 1 ≤ (x.toNat - 48) * 10 ^ xs.length := Nat.mul_pos hxPos hpow
    omega
  rcases hsh with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · rw [← heq] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv; exact ⟨hv, hge⟩
  · injection heq with h43 _; exact absurd (h43 ▸ hx) (by decide)
  · injection heq with h45 _; exact absurd (h45 ▸ hx) (by decide)

private theorem wholeNumber_neg_val {x : UInt8} {xs : List UInt8} {v : Int}
    (hw : WholeNumberSpec (45 :: x :: xs) v) (hxs : ∀ b ∈ x :: xs, isDigitByte b = true)
    (hxne : x ≠ 48) :
    v = - (natOfDigits (x :: xs) : Int) ∧ 1 ≤ natOfDigits (x :: xs) := by
  rcases hw with ⟨neg, digits, _, hdig, hsh, hv, _⟩
  have hx := hxs x (by simp)
  have hxb := digit_bounds_of_isDigitByte hx
  have hxPos : 1 ≤ x.toNat - 48 := by
    have : x.toNat ≠ 48 := fun h => hxne (UInt8.toNat_inj.mp (by simpa using h))
    omega
  have hge : 1 ≤ natOfDigits (x :: xs) := by
    unfold natOfDigits
    have hpow : 1 ≤ 10 ^ xs.length := Nat.pow_pos (by omega)
    have hmul : 1 ≤ (x.toNat - 48) * 10 ^ xs.length := Nat.mul_pos hxPos hpow
    omega
  rcases hsh with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · have h45 : isDigitByte 45 = true := hdig 45 (by rw [← heq]; simp)
    exact absurd h45 (by decide)
  · simp at heq
  · injection heq with _ hd_eq
    rw [← hd_eq] at hv
    simp only [↓reduceIte] at hv
    exact ⟨hv, hge⟩

theorem canonicalSignedDec_unique {b1 b2 : List UInt8} {v : Int}
    (hw1 : WholeNumberSpec b1 v) (hc1 : IsCanonicalSignedDec b1)
    (hw2 : WholeNumberSpec b2 v) (hc2 : IsCanonicalSignedDec b2) :
    b1 = b2 := by
  rcases hc1 with rfl | ⟨x1, xs1, rfl, hx1, hx1ne, hxs1⟩ | ⟨x1, xs1, rfl, hx1, hx1ne, hxs1⟩
  · have hv1 := wholeNumber_zero_val hw1
    rcases hc2 with rfl | ⟨x2, xs2, rfl, hx2, hx2ne, _⟩ | ⟨x2, xs2, rfl, hx2, hx2ne, hxs2⟩
    · rfl
    · have hv2 := wholeNumber_pos_val hx2 hx2ne hw2; omega
    · have hdig2' : ∀ b ∈ x2 :: xs2, isDigitByte b = true := fun b hb => by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hx2
        · exact hxs2 b hb
      have hv2 := wholeNumber_neg_val hw2 hdig2' hx2ne
      omega
  · have hv1 := wholeNumber_pos_val hx1 hx1ne hw1
    rcases hc2 with rfl | ⟨x2, xs2, rfl, hx2, hx2ne, hxs2⟩ | ⟨x2, xs2, rfl, hx2, hx2ne, hxs2⟩
    · have hv2 := wholeNumber_zero_val hw2; omega
    · have hv2 := wholeNumber_pos_val hx2 hx2ne hw2
      exact canonical_digits_unique (x1 :: xs1) (x2 :: xs2)
        (Or.inr ⟨x1, xs1, rfl, hx1, hx1ne, hxs1⟩)
        (Or.inr ⟨x2, xs2, rfl, hx2, hx2ne, hxs2⟩) (by omega)
    · have hdig2' : ∀ b ∈ x2 :: xs2, isDigitByte b = true := fun b hb => by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hx2
        · exact hxs2 b hb
      have hv2 := wholeNumber_neg_val hw2 hdig2' hx2ne
      omega
  · have hdig1' : ∀ b ∈ x1 :: xs1, isDigitByte b = true := fun b hb => by
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hx1
      · exact hxs1 b hb
    have hv1 := wholeNumber_neg_val hw1 hdig1' hx1ne
    rcases hc2 with rfl | ⟨x2, xs2, rfl, hx2, hx2ne, _⟩ | ⟨x2, xs2, rfl, hx2, hx2ne, hxs2⟩
    · have hv2 := wholeNumber_zero_val hw2; omega
    · have hv2 := wholeNumber_pos_val hx2 hx2ne hw2; omega
    · have hdig2' : ∀ b ∈ x2 :: xs2, isDigitByte b = true := fun b hb => by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hx2
        · exact hxs2 b hb
      have hv2 := wholeNumber_neg_val hw2 hdig2' hx2ne
      congr 1
      exact canonical_digits_unique (x1 :: xs1) (x2 :: xs2)
        (Or.inr ⟨x1, xs1, rfl, hx1, hx1ne, hxs1⟩)
        (Or.inr ⟨x2, xs2, rfl, hx2, hx2ne, hxs2⟩) (by omega)

/-! ### 4.4 `readTokenFromCookie` Proofs -/

private theorem trimLeft_head_not_trim {bs : List UInt8} {b : UInt8}
    (h : (trimLeft bs).head? = some b) : isTrimByte b = false := by
  induction bs with
  | nil => simp [trimLeft] at h
  | cons x xs ih =>
    unfold trimLeft at h
    by_cases hx : isTrimByte x = true
    · simp only [hx, ↓reduceIte] at h
      exact ih h
    · have hxf : isTrimByte x = false := by cases h' : isTrimByte x <;> simp_all
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.some.injEq] at h
      subst h
      exact hxf

private theorem trimBytes_last_not_trim {bs : List UInt8} {b : UInt8}
    (h : (trimBytes bs).getLast? = some b) : isTrimByte b = false := by
  unfold trimBytes trimRight at h
  rw [List.getLast?_reverse] at h
  exact trimLeft_head_not_trim h

private theorem trimLeft_append_not_trim (xs : List UInt8) {y : UInt8} (hy : isTrimByte y = false) :
    trimLeft (xs ++ [y]) = trimLeft xs ++ [y] := by
  induction xs with
  | nil => simp [trimLeft, hy]
  | cons x xs ih =>
    unfold trimLeft
    by_cases hx : isTrimByte x = true
    · simp [hx, ih]
    · simp [hx]

private theorem trimRight_cons_not_trim {x : UInt8} (xs : List UInt8) (hx : isTrimByte x = false) :
    trimRight (x :: xs) = x :: trimRight xs := by
  unfold trimRight
  rw [List.reverse_cons, trimLeft_append_not_trim xs.reverse hx, List.reverse_append]
  simp

private theorem trimLeft_idempotent (bs : List UInt8) :
    trimLeft (trimLeft bs) = trimLeft bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : isTrimByte x = true
    · have h1 : trimLeft (x :: xs) = trimLeft xs := by simp [trimLeft, hx]
      rw [h1]
      exact ih
    · have h1 : trimLeft (x :: xs) = x :: xs := by simp [trimLeft, hx]
      rw [h1, h1]

private theorem trimRight_idempotent (bs : List UInt8) :
    trimRight (trimRight bs) = trimRight bs := by
  unfold trimRight
  rw [List.reverse_reverse, trimLeft_idempotent]

theorem trimBytes_idempotent (bs : List UInt8) :
    trimBytes (trimBytes bs) = trimBytes bs := by
  unfold trimBytes
  cases h : trimLeft bs with
  | nil => simp [trimRight, trimLeft]
  | cons x xs =>
    have hx : isTrimByte x = false := trimLeft_head_not_trim (by rw [h]; rfl)
    have htr : trimRight (x :: xs) = x :: trimRight xs := trimRight_cons_not_trim xs hx
    rw [htr, trimLeft]
    simp only [hx, Bool.false_eq_true, ↓reduceIte]
    rw [← htr, trimRight_idempotent]

private theorem trimLeft_all_trim {bs : List UInt8}
    (h : ∀ b ∈ bs, isTrimByte b = true) : trimLeft bs = [] := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    unfold trimLeft
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem trimBytes_all_trim {bs : List UInt8}
    (h : ∀ b ∈ bs, isTrimByte b = true) : trimBytes bs = [] := by
  unfold trimBytes trimRight
  rw [trimLeft_all_trim h]
  simp [trimLeft]

private theorem mem_of_mem_trimLeft {b : UInt8} {bs : List UInt8}
    (h : b ∈ trimLeft bs) : b ∈ bs := by
  induction bs with
  | nil => simp [trimLeft] at h
  | cons x xs ih =>
    unfold trimLeft at h
    by_cases hx : isTrimByte x = true
    · simp only [hx, ↓reduceIte] at h
      exact List.mem_cons_of_mem x (ih h)
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      exact h

private theorem mem_of_mem_trimBytes {b : UInt8} {bs : List UInt8}
    (h : b ∈ trimBytes bs) : b ∈ bs := by
  unfold trimBytes trimRight at h
  rw [List.mem_reverse] at h
  have h1 := mem_of_mem_trimLeft h
  rw [List.mem_reverse] at h1
  exact mem_of_mem_trimLeft h1

private theorem list_getLast?_append_right {α : Type} (xs ys : List α) (hy : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hxy : xs ++ ys with
    | nil =>
      exfalso
      cases xs <;> simp_all
    | cons u us =>
      have hcons : (x :: u :: us).getLast? = (u :: us).getLast? := rfl
      rw [List.cons_append, hxy, hcons, ← hxy]
      exact ih

private theorem trimRight_append_all_trim {xs ws : List UInt8}
    (hws : ∀ b ∈ ws, isTrimByte b = true) :
    trimRight (xs ++ ws) = trimRight xs := by
  unfold trimRight
  rw [List.reverse_append]
  have hrev : ∀ b ∈ ws.reverse, isTrimByte b = true := by
    intro b hb
    rw [List.mem_reverse] at hb
    exact hws b hb
  clear hws
  have hprefix : ∀ l1 l2 : List UInt8, (∀ b ∈ l1, isTrimByte b = true) → trimLeft (l1 ++ l2) = trimLeft l2 := by
    intro l1 l2 hl1
    induction l1 with
    | nil => simp
    | cons x xs ih =>
      simp only [List.cons_append, trimLeft, hl1 x (by simp), ↓reduceIte]
      exact ih (fun y hy => hl1 y (by simp [hy]))
  rw [hprefix ws.reverse xs.reverse hrev]

private theorem trimLeft_append_all_trim {ws xs : List UInt8}
    (hws : ∀ b ∈ ws, isTrimByte b = true) :
    trimLeft (ws ++ xs) = trimLeft xs := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.cons_append, trimLeft, hws w (by simp), ↓reduceIte]
    exact ih (fun y hy => hws y (by simp [hy]))

private theorem readTokenFromCookieLoop_nil_cons (destLen : Nat) (ss : List (List UInt8)) :
    readTokenFromCookieLoop destLen ([] :: ss) = readTokenFromCookieLoop destLen ss := by
  rfl

private theorem readTokenFromCookieLoop_filter_empty (destLen : Nat) (segs : List (List UInt8)) :
    readTokenFromCookieLoop destLen (segs.filter (fun s => !s.isEmpty)) =
      readTokenFromCookieLoop destLen segs := by
  induction segs with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | nil =>
      simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih, readTokenFromCookieLoop_nil_cons]
    | cons b bs =>
      have hne : (!(b :: bs).isEmpty) = true := rfl
      simp only [List.filter_cons, hne, ↓reduceIte]
      unfold readTokenFromCookieLoop
      by_cases hm : (startsWithExact (trimBytes (b :: bs)) actorCookieNameEqualsBytes && decide ((trimBytes (b :: bs)).length > 5)) = true
      · simp [hm]
      · simp [hm, ih]

private theorem readTokenFromCookieLoop_iff_rel_aux (destLen : Nat) (segs : List (List UInt8)) (res : Option (List UInt8)) :
    readTokenFromCookieLoop destLen segs = res ↔
      ((∃ front pair back tok,
        segs = front ++ [pair] ++ back ∧
        (∀ s ∈ front, s = [] ∨ CookiePairRejectsAuth s) ∧
        pair ≠ [] ∧
        (trimBytes pair).take 5 = actorCookieNameEqualsBytes ∧
        trimBytes pair = actorCookieNameEqualsBytes ++ tok ∧
        1 ≤ tok.length ∧
        res = (if tok.length < destLen then some tok else none)) ∨
      ((∀ s ∈ segs, s = [] ∨ CookiePairRejectsAuth s) ∧ res = none)) := by
  induction segs with
  | nil =>
    simp [readTokenFromCookieLoop, eq_comm]
  | cons p ps ih =>
    unfold readTokenFromCookieLoop
    by_cases hm : (startsWithExact (trimBytes p) actorCookieNameEqualsBytes && decide ((trimBytes p).length > 5)) = true
    · have hm' := hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
      have htake : (trimBytes p).take 5 = actorCookieNameEqualsBytes := by
        unfold startsWithExact at hm'
        have hlt : ¬ (trimBytes p).length < 5 := by omega
        simpa [hlt, actorCookieNameEqualsBytes] using hm'.1
      have hpne : p ≠ [] := by
        intro hnil; subst hnil; simp [trimBytes, trimRight, trimLeft] at hm'
      have htokEq : trimBytes p = actorCookieNameEqualsBytes ++ (trimBytes p).drop 5 := by
        have hre := List.take_append_drop 5 (trimBytes p)
        rw [htake] at hre
        exact hre.symm
      have htokLen : 1 ≤ ((trimBytes p).drop 5).length := by
        simp [List.length_drop]; omega
      have hnotRej : ¬ (p = [] ∨ CookiePairRejectsAuth p) := by
        rintro (rfl | hrej)
        · exact hpne rfl
        · rcases hrej with h1 | h2
          · exact h1 htake
          · omega
      simp only [hm, ↓reduceIte]
      constructor
      · intro hres
        left
        refine ⟨[], p, ps, (trimBytes p).drop 5, rfl, (fun _ h => by cases h), hpne, htake, htokEq, htokLen, ?_⟩
        by_cases hlt : ((trimBytes p).drop 5).length < destLen
        · have hge : ¬ ((trimBytes p).drop 5).length ≥ destLen := by omega
          simp only [List.length_drop] at hlt hge
          simp [hlt, hge] at hres ⊢; exact hres.symm
        · have hge : ((trimBytes p).drop 5).length ≥ destLen := by omega
          simp only [List.length_drop] at hlt hge
          simp [hlt, hge] at hres ⊢; exact hres.symm
      · rintro (⟨front, pair, back, tok, hsplit, hfront, hpairNe, hptake, hptok, htokL, hres⟩ | ⟨hall, hres⟩)
        · cases front with
          | nil =>
            simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hsplit
            rcases hsplit with ⟨rfl, rfl⟩
            have htok_eq : tok = (trimBytes p).drop 5 := by
              have hd := congrArg (List.drop 5) hptok
              have h5 : actorCookieNameEqualsBytes.length = 5 := rfl
              simpa [h5] using hd.symm
            subst htok_eq
            by_cases hlt : ((trimBytes p).drop 5).length < destLen
            · have hge : ¬ ((trimBytes p).drop 5).length ≥ destLen := by omega
              simp only [List.length_drop] at hlt hge
              simp [hlt, hge] at hres ⊢; exact hres.symm
            · have hge : ((trimBytes p).drop 5).length ≥ destLen := by omega
              simp only [List.length_drop] at hlt hge
              simp [hlt, hge] at hres ⊢; exact hres.symm
          | cons f fs =>
            exfalso
            simp only [List.cons_append, List.cons.injEq] at hsplit
            rcases hsplit with ⟨rfl, _⟩
            exact hnotRej (hfront p (by simp))
        · exfalso
          exact hnotRej (hall p (by simp))
    · have hrejP : p = [] ∨ CookiePairRejectsAuth p := by
        by_cases hp0 : p = []
        · left; exact hp0
        · right
          unfold CookiePairRejectsAuth
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt] at hm
          by_cases hlen : (trimBytes p).length ≤ 5
          · right; exact hlen
          · left
            have hgt : (trimBytes p).length > 5 := by omega
            have hns : startsWithExact (trimBytes p) actorCookieNameEqualsBytes = false := by
              cases hs : startsWithExact (trimBytes p) actorCookieNameEqualsBytes <;> simp_all
            unfold startsWithExact at hns
            have hnotlt : ¬ (trimBytes p).length < actorCookieNameEqualsBytes.length := by
              change ¬ (trimBytes p).length < 5; omega
            have hlen5 : actorCookieNameEqualsBytes.length = 5 := rfl
            intro htake
            simp only [hlen5, htake] at hns
            have : (trimBytes p).length < 5 := by
              cases hlt : decide ((trimBytes p).length < 5) <;> simp_all
            omega
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro (⟨front, pair, back, tok, hsplit, hfront, hpairNe, hptake, hptok, htokL, hres⟩ | ⟨hall, hres⟩)
        · left
          refine ⟨p :: front, pair, back, tok, by simp [hsplit], ?_, hpairNe, hptake, hptok, htokL, hres⟩
          intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmem
          · exact hrejP
          · exact hfront s hmem
        · right
          refine ⟨fun s hs => ?_, hres⟩
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmem
          · exact hrejP
          · exact hall s hmem
      · rintro (⟨front, pair, back, tok, hsplit, hfront, hpairNe, hptake, hptok, htokL, hres⟩ | ⟨hall, hres⟩)
        · cases front with
          | nil =>
            exfalso
            simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hsplit
            rcases hsplit with ⟨rfl, _⟩
            rcases hrejP with rfl | (h1 | h2)
            · exact hpairNe rfl
            · exact h1 hptake
            · have hl := congrArg List.length hptok
              have h5 : actorCookieNameEqualsBytes.length = 5 := rfl
              simp [h5] at hl; omega
          | cons f fs =>
            left
            simp only [List.cons_append, List.cons.injEq] at hsplit
            rcases hsplit with ⟨rfl, htail⟩
            exact ⟨fs, pair, back, tok, htail, fun s hs => hfront s (by simp [hs]), hpairNe, hptake, hptok, htokL, hres⟩
        · right
          exact ⟨fun s hs => hall s (by simp [hs]), hres⟩

theorem readTokenFromCookie_iff_rel_spec (cookieHeader : List UInt8) (destLen : Nat) (res : Option (List UInt8)) :
    readTokenFromCookie cookieHeader destLen = res ↔ ReadCookieRelSpec cookieHeader destLen res := by
  unfold readTokenFromCookie tokenizeByte ReadCookieRelSpec
  rw [readTokenFromCookieLoop_filter_empty]
  exact readTokenFromCookieLoop_iff_rel_aux destLen (splitOnByte 59 cookieHeader) res

private theorem readTokenFromCookieLoop_length_bound {destLen : Nat} {pairs : List (List UInt8)}
    {tok : List UInt8} (h : readTokenFromCookieLoop destLen pairs = some tok) :
    1 ≤ tok.length ∧ tok.length < destLen := by
  induction pairs with
  | nil => simp [readTokenFromCookieLoop] at h
  | cons p ps ih =>
    unfold readTokenFromCookieLoop at h
    by_cases hm : (startsWithExact (trimBytes p) actorCookieNameEqualsBytes && decide ((trimBytes p).length > 5)) = true
    · simp only [hm, ↓reduceIte] at h
      by_cases hge : (trimBytes p).length - 5 ≥ destLen
      · simp [List.length_drop, hge] at h
      · simp only [List.length_drop, hge, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        have hlen5 : (trimBytes p).length > 5 := hm.2
        simp only [List.length_drop]
        omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

theorem readTokenFromCookie_length_bound {cookieHeader : List UInt8} {destLen : Nat} {tok : List UInt8}
    (h : readTokenFromCookie cookieHeader destLen = some tok) :
    1 ≤ tok.length ∧ tok.length < destLen :=
  readTokenFromCookieLoop_length_bound h

private theorem readTokenFromCookieLoop_no_semicolon_no_trailing_ws
    {destLen : Nat} {pairs : List (List UInt8)} {tok : List UInt8}
    (hmem_pairs : ∀ p ∈ pairs, (59 : UInt8) ∉ p)
    (h : readTokenFromCookieLoop destLen pairs = some tok) :
    (59 : UInt8) ∉ tok ∧ (∀ b, tok.getLast? = some b → isTrimByte b = false) := by
  induction pairs with
  | nil => simp [readTokenFromCookieLoop] at h
  | cons p ps ih =>
    unfold readTokenFromCookieLoop at h
    by_cases hm : (startsWithExact (trimBytes p) actorCookieNameEqualsBytes && decide ((trimBytes p).length > 5)) = true
    · simp only [hm, ↓reduceIte] at h
      by_cases hge : (trimBytes p).length - 5 ≥ destLen
      · simp [List.length_drop, hge] at h
      · simp only [List.length_drop, hge, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hnosemi : (59 : UInt8) ∉ p := hmem_pairs p (by simp)
        constructor
        · intro hmem
          apply hnosemi
          exact mem_of_mem_trimBytes (List.mem_of_mem_drop hmem)
        · intro b hlast
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          have hlen5 : 5 < (trimBytes p).length := hm.2
          have hdrop_ne : (trimBytes p).drop 5 ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp only [List.length_drop, List.length_nil] at this
            omega
          have hlast_eq : ((trimBytes p).drop 5).getLast? = (trimBytes p).getLast? := by
            have hre := List.take_append_drop 5 (trimBytes p)
            have := list_getLast?_append_right ((trimBytes p).take 5) ((trimBytes p).drop 5) hdrop_ne
            rw [hre] at this
            exact this.symm
          rw [hlast_eq] at hlast
          exact trimBytes_last_not_trim hlast
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun q hq => hmem_pairs q (by simp [hq])) h

theorem readTokenFromCookie_no_semicolon_no_trailing_ws
    {cookieHeader : List UInt8} {destLen : Nat} {tok : List UInt8}
    (h : readTokenFromCookie cookieHeader destLen = some tok) :
    (59 : UInt8) ∉ tok ∧ (∀ b, tok.getLast? = some b → isTrimByte b = false) := by
  apply readTokenFromCookieLoop_no_semicolon_no_trailing_ws _ h
  intro p hp
  unfold tokenizeByte at hp
  rw [List.mem_filter] at hp
  exact splitOnByte_mem_no_sep 59 cookieHeader p hp.1

private theorem list_ne_nil_split_last {α : Type} (xs : List α) (h : xs ≠ []) :
    ∃ init last, xs = init ++ [last] ∧ xs.getLast? = some last := by
  induction xs with
  | nil => exact absurd rfl h
  | cons a as ih =>
    cases as with
    | nil => exact ⟨[], a, rfl, rfl⟩
    | cons b bs =>
      rcases ih (by simp) with ⟨init, last, hinit, hlast⟩
      refine ⟨a :: init, last, by simp [hinit], ?_⟩
      exact hlast

private theorem trimRight_append_singleton_not_trim (xs : List UInt8) (y : UInt8)
    (hy : isTrimByte y = false) :
    trimRight (xs ++ [y]) = xs ++ [y] := by
  unfold trimRight
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, trimLeft]
  simp [hy]

theorem readTokenFromCookie_rejects_empty_and_whitespace
    (ws : List UInt8) (hws : ∀ b ∈ ws, isTrimByte b = true) (destLen : Nat) :
    readTokenFromCookie (actorCookieNameEqualsBytes ++ ws) destLen = none := by
  have hnotsemi : (59 : UInt8) ∉ actorCookieNameEqualsBytes ++ ws := by
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · unfold actorCookieNameEqualsBytes at h1
      revert h1; decide
    · have := hws 59 h2
      revert this; decide
  have hsplit : splitOnByte 59 (actorCookieNameEqualsBytes ++ ws) = [actorCookieNameEqualsBytes ++ ws] := by
    have := splitOnByte_joinWithByte 59 [actorCookieNameEqualsBytes ++ ws] (by simp) (by
      intro p hp; simp at hp; subst hp; exact hnotsemi)
    simpa [joinWithByte] using this
  have htok : tokenizeByte 59 (actorCookieNameEqualsBytes ++ ws) = [actorCookieNameEqualsBytes ++ ws] := by
    unfold tokenizeByte
    rw [hsplit]
    have hne : (actorCookieNameEqualsBytes ++ ws).isEmpty = false := by
      unfold actorCookieNameEqualsBytes
      simp
    simp [hne]
  have htrim : trimBytes (actorCookieNameEqualsBytes ++ ws) = actorCookieNameEqualsBytes := by
    unfold trimBytes
    have hl : trimLeft (actorCookieNameEqualsBytes ++ ws) = actorCookieNameEqualsBytes ++ ws := by
      unfold actorCookieNameEqualsBytes
      simp [trimLeft, isTrimByte]
    rw [hl, trimRight_append_all_trim hws]
    unfold actorCookieNameEqualsBytes trimRight
    decide
  unfold readTokenFromCookie
  rw [htok]
  unfold readTokenFromCookieLoop
  rw [htrim]
  have hlen5 : ¬ actorCookieNameEqualsBytes.length > 5 := by
    unfold actorCookieNameEqualsBytes; decide
  simp [hlen5, readTokenFromCookieLoop]

theorem readTokenFromCookie_case_sensitive_name
    (val : List UInt8) (hnosemi : (59 : UInt8) ∉ val) (destLen : Nat) :
    readTokenFromCookie ([65, 85, 84, 72, 61] ++ val) destLen = none := by
  have hnotsemi : (59 : UInt8) ∉ ([65, 85, 84, 72, 61] : List UInt8) ++ val := by
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · revert h1; decide
    · exact hnosemi h2
  have hsplit : splitOnByte 59 ([65, 85, 84, 72, 61] ++ val) = [[65, 85, 84, 72, 61] ++ val] := by
    have := splitOnByte_joinWithByte 59 [[65, 85, 84, 72, 61] ++ val] (by simp) (by
      intro p hp; simp at hp; subst hp; exact hnotsemi)
    simpa [joinWithByte] using this
  have htok : tokenizeByte 59 ([65, 85, 84, 72, 61] ++ val) = [[65, 85, 84, 72, 61] ++ val] := by
    unfold tokenizeByte
    rw [hsplit]
    simp
  have hl : trimLeft ([65, 85, 84, 72, 61] ++ val) = [65, 85, 84, 72, 61] ++ val := by
    simp [trimLeft, isTrimByte]
  have htrim : trimBytes ([65, 85, 84, 72, 61] ++ val) = 65 :: trimRight (85 :: 84 :: 72 :: 61 :: val) := by
    unfold trimBytes
    rw [hl]
    exact trimRight_cons_not_trim _ (by decide)
  unfold readTokenFromCookie
  rw [htok]
  unfold readTokenFromCookieLoop
  rw [htrim]
  have hnot : startsWithExact (65 :: trimRight (85 :: 84 :: 72 :: 61 :: val)) actorCookieNameEqualsBytes = false := by
    unfold startsWithExact actorCookieNameEqualsBytes
    change (if (65 :: trimRight (85 :: 84 :: 72 :: 61 :: val)).length < 5 then false
      else List.take 5 (65 :: trimRight (85 :: 84 :: 72 :: 61 :: val)) == [97, 117, 116, 104, 61]) = false
    by_cases hlen : (65 :: trimRight (85 :: 84 :: 72 :: 61 :: val)).length < 5
    · simp only [hlen, ↓reduceIte]
    · simp only [hlen, ↓reduceIte]
      have htake : List.take 5 (65 :: trimRight (85 :: 84 :: 72 :: 61 :: val)) =
          65 :: List.take 4 (trimRight (85 :: 84 :: 72 :: 61 :: val)) := rfl
      rw [htake]
      simp only [beq_eq_false_iff_ne, ne_eq, List.cons.injEq]
      intro ⟨h65, _⟩
      revert h65
      decide
  simp [hnot, readTokenFromCookieLoop]

theorem readTokenFromCookie_first_oversize_blocks_later
    (v1 s2 : List UInt8) (destLen : Nat)
    (hnosemi : (59 : UInt8) ∉ v1)
    (hlast : ∀ b, v1.getLast? = some b → isTrimByte b = false)
    (hbig : destLen ≤ v1.length)
    (hpos : 1 ≤ v1.length) :
    readTokenFromCookie (actorCookieNameEqualsBytes ++ v1 ++ [59] ++ s2) destLen = none := by
  have hp1_nosemi : (59 : UInt8) ∉ actorCookieNameEqualsBytes ++ v1 := by
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · unfold actorCookieNameEqualsBytes at h1; revert h1; decide
    · exact hnosemi h2
  have hjoin : actorCookieNameEqualsBytes ++ v1 ++ [59] ++ s2 =
      joinWithByte 59 ((actorCookieNameEqualsBytes ++ v1) :: splitOnByte 59 s2) := by
    have hs2 := joinWithByte_splitOnByte 59 s2
    cases hsp : splitOnByte 59 s2 with
    | nil => exact absurd hsp (splitOnByte_ne_nil 59 s2)
    | cons q qs =>
      rw [hsp] at hs2
      rw [joinWithByte_cons_cons, hs2, List.append_assoc, List.append_assoc]
  have hsplit : splitOnByte 59 (actorCookieNameEqualsBytes ++ v1 ++ [59] ++ s2) =
      (actorCookieNameEqualsBytes ++ v1) :: splitOnByte 59 s2 := by
    rw [hjoin]
    apply splitOnByte_joinWithByte
    · simp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hp1_nosemi
      · exact splitOnByte_mem_no_sep 59 s2 p hp
  have hne1 : (actorCookieNameEqualsBytes ++ v1).isEmpty = false := by
    unfold actorCookieNameEqualsBytes; simp
  have htok : tokenizeByte 59 (actorCookieNameEqualsBytes ++ v1 ++ [59] ++ s2) =
      (actorCookieNameEqualsBytes ++ v1) :: tokenizeByte 59 s2 := by
    unfold tokenizeByte
    rw [hsplit, List.filter_cons]
    simp [hne1]
  have htrim : trimBytes (actorCookieNameEqualsBytes ++ v1) = actorCookieNameEqualsBytes ++ v1 := by
    unfold trimBytes
    have hl : trimLeft (actorCookieNameEqualsBytes ++ v1) = actorCookieNameEqualsBytes ++ v1 := by
      unfold actorCookieNameEqualsBytes
      simp [trimLeft, isTrimByte]
    rw [hl]
    have hv1_ne : v1 ≠ [] := by intro h; simp [h] at hpos
    rcases list_ne_nil_split_last v1 hv1_ne with ⟨init, last, hsplit_last, hlast_eq⟩
    have hnt := hlast last hlast_eq
    rw [hsplit_last, ← List.append_assoc]
    exact trimRight_append_singleton_not_trim (actorCookieNameEqualsBytes ++ init) last hnt
  unfold readTokenFromCookie
  rw [htok]
  unfold readTokenFromCookieLoop
  rw [htrim]
  have hstart : startsWithExact (actorCookieNameEqualsBytes ++ v1) actorCookieNameEqualsBytes = true := by
    unfold startsWithExact actorCookieNameEqualsBytes
    simp
  have hlen5 : (actorCookieNameEqualsBytes ++ v1).length > 5 := by
    unfold actorCookieNameEqualsBytes
    simp; omega
  have hdrop : (actorCookieNameEqualsBytes ++ v1).drop 5 = v1 := by
    unfold actorCookieNameEqualsBytes
    simp
  have hm : (startsWithExact (actorCookieNameEqualsBytes ++ v1) actorCookieNameEqualsBytes &&
      decide ((actorCookieNameEqualsBytes ++ v1).length > 5)) = true := by
    simp only [hstart, Bool.true_and, decide_eq_true_eq]
    unfold actorCookieNameEqualsBytes
    simp; omega
  simp only [hm, ↓reduceIte, hdrop]
  have hge : v1.length ≥ destLen := hbig
  simp [hge]

theorem readTokenFromCookie_roundtrip_writeCookieHeader
    (tok : List UInt8) (maxAge : Int) (isDev : Bool) (destLen : Nat)
    (hpos : 1 ≤ tok.length) (hlt : tok.length < destLen)
    (hnosemi : (59 : UInt8) ∉ tok)
    (hlast : ∀ b, tok.getLast? = some b → isTrimByte b = false) :
    readTokenFromCookie (writeCookieHeader tok maxAge isDev) destLen = some tok := by
  unfold writeCookieHeader
  dsimp only
  let suffix := cookieMiddlePrefixBytes.drop 1 ++ intToDecBytes maxAge ++
      (if isDev then [] else cookieSecureSuffixBytes)
  have hmid : cookieMiddlePrefixBytes = [59] ++ cookieMiddlePrefixBytes.drop 1 := rfl
  have heq : actorCookieNameEqualsBytes ++ tok ++ cookieMiddlePrefixBytes ++ intToDecBytes maxAge ++
      (if isDev then [] else cookieSecureSuffixBytes) =
      actorCookieNameEqualsBytes ++ tok ++ [59] ++ suffix := by
    rw [hmid]
    simp [suffix, List.append_assoc]
  rw [heq]
  have hp1_nosemi : (59 : UInt8) ∉ actorCookieNameEqualsBytes ++ tok := by
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · unfold actorCookieNameEqualsBytes at h1; revert h1; decide
    · exact hnosemi h2
  have hjoin : actorCookieNameEqualsBytes ++ tok ++ [59] ++ suffix =
      joinWithByte 59 ((actorCookieNameEqualsBytes ++ tok) :: splitOnByte 59 suffix) := by
    have hs := joinWithByte_splitOnByte 59 suffix
    cases hsp : splitOnByte 59 suffix with
    | nil => exact absurd hsp (splitOnByte_ne_nil 59 suffix)
    | cons q qs =>
      rw [hsp] at hs
      rw [joinWithByte_cons_cons, hs, List.append_assoc, List.append_assoc]
  have hsplit : splitOnByte 59 (actorCookieNameEqualsBytes ++ tok ++ [59] ++ suffix) =
      (actorCookieNameEqualsBytes ++ tok) :: splitOnByte 59 suffix := by
    rw [hjoin]
    apply splitOnByte_joinWithByte
    · simp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hp1_nosemi
      · exact splitOnByte_mem_no_sep 59 suffix p hp
  have hne1 : (actorCookieNameEqualsBytes ++ tok).isEmpty = false := by
    unfold actorCookieNameEqualsBytes; simp
  have htok : tokenizeByte 59 (actorCookieNameEqualsBytes ++ tok ++ [59] ++ suffix) =
      (actorCookieNameEqualsBytes ++ tok) :: tokenizeByte 59 suffix := by
    unfold tokenizeByte
    rw [hsplit, List.filter_cons]
    simp [hne1]
  have htrim : trimBytes (actorCookieNameEqualsBytes ++ tok) = actorCookieNameEqualsBytes ++ tok := by
    unfold trimBytes
    have hl : trimLeft (actorCookieNameEqualsBytes ++ tok) = actorCookieNameEqualsBytes ++ tok := by
      unfold actorCookieNameEqualsBytes
      simp [trimLeft, isTrimByte]
    rw [hl]
    have htk_ne : tok ≠ [] := by intro h; simp [h] at hpos
    rcases list_ne_nil_split_last tok htk_ne with ⟨init, last, hsplit_last, hlast_eq⟩
    have hnt := hlast last hlast_eq
    rw [hsplit_last, ← List.append_assoc]
    exact trimRight_append_singleton_not_trim (actorCookieNameEqualsBytes ++ init) last hnt
  unfold readTokenFromCookie
  rw [htok]
  unfold readTokenFromCookieLoop
  rw [htrim]
  have hstart : startsWithExact (actorCookieNameEqualsBytes ++ tok) actorCookieNameEqualsBytes = true := by
    unfold startsWithExact actorCookieNameEqualsBytes; simp
  have hlen5 : (actorCookieNameEqualsBytes ++ tok).length > 5 := by
    unfold actorCookieNameEqualsBytes; simp; omega
  have hdrop : (actorCookieNameEqualsBytes ++ tok).drop 5 = tok := by
    unfold actorCookieNameEqualsBytes; simp
  have hm : (startsWithExact (actorCookieNameEqualsBytes ++ tok) actorCookieNameEqualsBytes &&
      decide ((actorCookieNameEqualsBytes ++ tok).length > 5)) = true := by
    simp only [hstart, Bool.true_and, decide_eq_true_eq]
    unfold actorCookieNameEqualsBytes
    simp; omega
  simp only [hm, ↓reduceIte, hdrop]
  have hnotge : ¬ destLen ≤ tok.length := by omega
  simp [hnotge]

/-! ### 4.5 `readTokenFromAuthorization` Proofs -/

theorem readTokenFromAuthorization_iff_spec (auth : List UInt8) (destLen : Nat) (tok : List UInt8) :
    readTokenFromAuthorization auth destLen = some tok ↔ ReadAuthSpec auth destLen tok := by
  unfold readTokenFromAuthorization ReadAuthSpec
  constructor
  · intro h
    by_cases hle7 : auth.length ≤ 7
    · simp [hle7] at h
    · have hle7f : decide (auth.length ≤ 7) = false := decide_eq_false hle7
      by_cases hpre : startsWithIgnoreCase auth actorBearerPrefixBytes = true
      · simp only [hle7f, hpre, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hemp : (trimBytes (auth.drop 7)).isEmpty = true
        · simp [hemp] at h
        · have hempf : (trimBytes (auth.drop 7)).isEmpty = false := by
            cases hb : (trimBytes (auth.drop 7)).isEmpty <;> simp_all
          by_cases hge : (trimBytes (auth.drop 7)).length ≥ destLen
          · simp [hempf, hge] at h
          · have hgef : decide ((trimBytes (auth.drop 7)).length ≥ destLen) = false := decide_eq_false hge
            simp only [hempf, hgef, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hne_len : 1 ≤ (trimBytes (auth.drop 7)).length := by
              cases htb : trimBytes (auth.drop 7) <;> simp_all
            exact ⟨(startsWithIgnoreCase_iff_spec auth actorBearerPrefixBytes).mp hpre,
              rfl, hne_len, by omega⟩
      · simp [hle7f, hpre] at h
  · rintro ⟨hspec, htok, hlen1, hlt⟩
    have hpre : startsWithIgnoreCase auth actorBearerPrefixBytes = true :=
      (startsWithIgnoreCase_iff_spec auth actorBearerPrefixBytes).mpr hspec
    have hlen7 : ¬ auth.length ≤ 7 := by
      have hdrop_ne : auth.drop 7 ≠ [] := by
        intro hnil
        have : trimBytes (auth.drop 7) = [] := by rw [hnil]; rfl
        rw [this] at htok
        rw [htok] at hlen1
        simp at hlen1
      intro hle
      exact hdrop_ne (List.drop_eq_nil_of_le hle)
    have hle7f : decide (auth.length ≤ 7) = false := decide_eq_false hlen7
    have hemp : (trimBytes (auth.drop 7)).isEmpty = false := by
      rw [← htok]
      cases tok with
      | nil => simp at hlen1
      | cons _ _ => rfl
    have hnotge : decide ((trimBytes (auth.drop 7)).length ≥ destLen) = false := by
      rw [← htok]
      exact decide_eq_false (by omega)
    simp [hle7f, hpre, hemp, hnotge, htok]

theorem readTokenFromAuthorization_length_bound {auth : List UInt8} {destLen : Nat} {tok : List UInt8}
    (h : readTokenFromAuthorization auth destLen = some tok) :
    1 ≤ tok.length ∧ tok.length < destLen := by
  rcases (readTokenFromAuthorization_iff_spec auth destLen tok).mp h with ⟨_, _, h1, h2⟩
  exact ⟨h1, h2⟩

theorem readTokenFromCookieIntoBuffer_preserves_on_none
    (cookieHeader dst : List UInt8)
    (hnone : readTokenFromCookie cookieHeader dst.length = none) :
    readTokenFromCookieIntoBuffer cookieHeader dst = (none, dst) := by
  unfold readTokenFromCookieIntoBuffer
  rw [hnone]

theorem readTokenFromCookieIntoBuffer_writes_nul_and_preserves_tail
    (cookieHeader dst tok : List UInt8)
    (hsome : readTokenFromCookie cookieHeader dst.length = some tok) :
    readTokenFromCookieIntoBuffer cookieHeader dst = (some tok, tok ++ [0] ++ dst.drop (tok.length + 1)) ∧
    (tok ++ [0] ++ dst.drop (tok.length + 1)).length = dst.length ∧
    (tok ++ [0] ++ dst.drop (tok.length + 1))[tok.length]? = some 0 := by
  have hb := readTokenFromCookie_length_bound hsome
  unfold readTokenFromCookieIntoBuffer writeBufferWithNul
  rw [hsome]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, List.length_drop]
    omega
  · rw [List.append_assoc]
    simp

theorem readTokenFromAuthorizationIntoBuffer_preserves_on_none
    (auth dst : List UInt8)
    (hnone : readTokenFromAuthorization auth dst.length = none) :
    readTokenFromAuthorizationIntoBuffer auth dst = (none, dst) := by
  unfold readTokenFromAuthorizationIntoBuffer
  rw [hnone]

theorem readTokenFromAuthorizationIntoBuffer_writes_nul_and_preserves_tail
    (auth dst tok : List UInt8)
    (hsome : readTokenFromAuthorization auth dst.length = some tok) :
    readTokenFromAuthorizationIntoBuffer auth dst = (some tok, tok ++ [0] ++ dst.drop (tok.length + 1)) ∧
    (tok ++ [0] ++ dst.drop (tok.length + 1)).length = dst.length ∧
    (tok ++ [0] ++ dst.drop (tok.length + 1))[tok.length]? = some 0 := by
  have hb := readTokenFromAuthorization_length_bound hsome
  unfold readTokenFromAuthorizationIntoBuffer writeBufferWithNul
  rw [hsome]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, List.length_drop]
    omega
  · rw [List.append_assoc]
    simp

theorem readTokenFromAuthorization_rejects_tab_after_bearer
    (rest : List UInt8) (destLen : Nat) :
    readTokenFromAuthorization ([66, 101, 97, 114, 101, 114, 9] ++ rest) destLen = none := by
  cases h : readTokenFromAuthorization ([66, 101, 97, 114, 101, 114, 9] ++ rest) destLen with
  | none => rfl
  | some tok =>
    exfalso
    rcases (readTokenFromAuthorization_iff_spec _ destLen tok).mp h with ⟨hspec, _⟩
    have hmatch := (startsWithIgnoreCase_iff_spec _ actorBearerPrefixBytes).mpr hspec
    have hex := startsWithIgnoreCase_non_letter_byte_exact (i := 6) (by decide) (by decide) hmatch
    simp [actorBearerPrefixBytes] at hex

theorem readTokenFromAuthorization_rejects_only_whitespace
    (auth : List UInt8) (destLen : Nat)
    (hws : ∀ b ∈ auth.drop 7, isTrimByte b = true) :
    readTokenFromAuthorization auth destLen = none := by
  cases h : readTokenFromAuthorization auth destLen with
  | none => rfl
  | some tok =>
    exfalso
    rcases (readTokenFromAuthorization_iff_spec auth destLen tok).mp h with ⟨_, htok, hlen, _⟩
    rw [trimBytes_all_trim hws] at htok
    subst htok
    simp at hlen

theorem readTokenFromAuthorization_trimmed_edges
    {auth : List UInt8} {destLen : Nat} {tok : List UInt8}
    (h : readTokenFromAuthorization auth destLen = some tok) :
    trimBytes tok = tok := by
  rcases (readTokenFromAuthorization_iff_spec auth destLen tok).mp h with ⟨_, htok, _, _⟩
  rw [htok]
  exact trimBytes_idempotent (auth.drop 7)

theorem readTokenFromAuthorization_case_insensitive_scheme
    (scheme body : List UInt8) (destLen : Nat)
    (hscheme : scheme.map asciiToUpper = actorBearerPrefixBytes.map asciiToUpper)
    (hlen : scheme.length = 7) :
    readTokenFromAuthorization (scheme ++ body) destLen =
      readTokenFromAuthorization (actorBearerPrefixBytes ++ body) destLen := by
  have h1 : startsWithIgnoreCase (scheme ++ body) actorBearerPrefixBytes = true := by
    apply (startsWithIgnoreCase_iff_spec _ _).mpr
    refine ⟨by simp [actorBearerPrefixBytes, hlen], ?_⟩
    rw [show actorBearerPrefixBytes.length = 7 from rfl, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
    exact hscheme
  have h2 : startsWithIgnoreCase (actorBearerPrefixBytes ++ body) actorBearerPrefixBytes = true := by
    apply (startsWithIgnoreCase_iff_spec _ _).mpr
    refine ⟨by simp [actorBearerPrefixBytes], ?_⟩
    rw [show actorBearerPrefixBytes.length = 7 from rfl, List.take_left' (by rfl)]
  unfold readTokenFromAuthorization
  have hdrop1 : (scheme ++ body).drop 7 = body := by simp [hlen]
  have hdrop2 : (actorBearerPrefixBytes ++ body).drop 7 = body := by
    simp [show actorBearerPrefixBytes.length = 7 from rfl]
  by_cases hbody : body.length = 0
  · simp only [List.length_append, hlen, show actorBearerPrefixBytes.length = 7 from rfl, hbody]
    simp
  · have hlen1' : decide (scheme.length + body.length ≤ 7) = false := decide_eq_false (by omega)
    have hlen2' : decide (actorBearerPrefixBytes.length + body.length ≤ 7) = false :=
      decide_eq_false (by simp [show actorBearerPrefixBytes.length = 7 from rfl]; omega)
    simp [List.length_append, hlen1', hlen2', h1, h2, hdrop1, hdrop2]

/-! ### 4.6 `readTokenTextFromHeaderValues` Proofs -/

private theorem readTokenFromCookie_nil (destLen : Nat) :
    readTokenFromCookie [] destLen = none := by
  simp [readTokenFromCookie, tokenizeByte, splitOnByte, readTokenFromCookieLoop]

private theorem readTokenFromAuthorization_nil (destLen : Nat) :
    readTokenFromAuthorization [] destLen = none := by
  simp [readTokenFromAuthorization]

theorem readTokenTextFromHeaderValues_iff_rel_spec
    (cookieHeader authHeader : List UInt8) (destLen : Nat) (res : Option (List UInt8)) :
    readTokenTextFromHeaderValues cookieHeader authHeader destLen = res ↔
      ReadHeaderValuesRelSpec cookieHeader authHeader destLen res := by
  unfold readTokenTextFromHeaderValues ReadHeaderValuesRelSpec
  have hckRel : ∀ r, readTokenFromCookie cookieHeader destLen = r ↔ ReadCookieRelSpec cookieHeader destLen r :=
    readTokenFromCookie_iff_rel_spec cookieHeader destLen
  have hckNil : cookieHeader = [] → ReadCookieRelSpec [] destLen none := by
    intro h; subst h; exact (hckRel none).mp (readTokenFromCookie_nil destLen)
  have hauthIff : ∀ tok, readTokenFromAuthorization authHeader destLen = some tok ↔ ReadAuthSpec authHeader destLen tok :=
    readTokenFromAuthorization_iff_spec authHeader destLen
  have hauthNone : readTokenFromAuthorization authHeader destLen = none ↔ ∀ tok, ¬ ReadAuthSpec authHeader destLen tok := by
    constructor
    · intro hn tok hsp
      have hs := (hauthIff tok).mpr hsp
      rw [hn] at hs; simp at hs
    · intro hno
      cases ha : readTokenFromAuthorization authHeader destLen with
      | none => rfl
      | some tok => exact absurd ((hauthIff tok).mp ha) (hno tok)
  constructor
  · intro h
    by_cases hclen : cookieHeader.length > 0
    · simp only [hclen, ↓reduceIte] at h
      cases hck : readTokenFromCookie cookieHeader destLen with
      | some tok =>
        rw [hck] at h; subst h
        left; exact ⟨tok, (hckRel (some tok)).mp hck, rfl⟩
      | none =>
        rw [hck] at h
        right
        refine ⟨(hckRel none).mp hck, ?_⟩
        by_cases hal : authHeader.length == 0
        · have haNil : authHeader = [] := List.eq_nil_of_length_eq_zero (by simpa using hal)
          subst haNil
          simp only [List.length_nil, beq_self_eq_true, ↓reduceIte] at h
          subst h
          right
          exact ⟨hauthNone.mp (readTokenFromAuthorization_nil destLen), rfl⟩
        · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h
          cases ha : readTokenFromAuthorization authHeader destLen with
          | some tok =>
            rw [ha] at h; subst h
            left; exact ⟨tok, (hauthIff tok).mp ha, rfl⟩
          | none =>
            rw [ha] at h; subst h
            right; exact ⟨hauthNone.mp ha, rfl⟩
    · have hcNil : cookieHeader = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hcNil
      simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte] at h
      right
      refine ⟨hckNil rfl, ?_⟩
      by_cases hal : authHeader.length == 0
      · have haNil : authHeader = [] := List.eq_nil_of_length_eq_zero (by simpa using hal)
        subst haNil
        simp only [List.length_nil, beq_self_eq_true, ↓reduceIte] at h
        subst h
        right
        exact ⟨hauthNone.mp (readTokenFromAuthorization_nil destLen), rfl⟩
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : readTokenFromAuthorization authHeader destLen with
        | some tok =>
          rw [ha] at h; subst h
          left; exact ⟨tok, (hauthIff tok).mp ha, rfl⟩
        | none =>
          rw [ha] at h; subst h
          right; exact ⟨hauthNone.mp ha, rfl⟩
  · rintro (⟨tok, hck, rfl⟩ | ⟨hckNone, (⟨tok, ha, rfl⟩ | ⟨hnoAuth, rfl⟩)⟩)
    · have hckSome := (hckRel (some tok)).mpr hck
      have hne : cookieHeader.length > 0 := by
        cases hce : cookieHeader with
        | nil =>
          subst hce
          rw [readTokenFromCookie_nil] at hckSome
          simp at hckSome
        | cons _ _ => simp
      simp [hne, hckSome]
    · have hckN := (hckRel none).mpr hckNone
      have haSome := (hauthIff tok).mpr ha
      have hane : (authHeader.length == 0) = false := by
        cases hae : authHeader with
        | nil => subst hae; rw [readTokenFromAuthorization_nil] at haSome; simp at haSome
        | cons _ _ => rfl
      by_cases hclen : cookieHeader.length > 0
      · simp [hclen, hckN, hane, haSome]
      · simp [hclen, hane, haSome]
    · have hckN := (hckRel none).mpr hckNone
      have haN := hauthNone.mpr hnoAuth
      by_cases hclen : cookieHeader.length > 0
      · by_cases hal : authHeader.length == 0
        · simp [hclen, hckN, hal]
        · simp [hclen, hckN, hal, haN]
      · by_cases hal : authHeader.length == 0
        · simp [hclen, hal]
        · simp [hclen, hal, haN]

theorem readTokenTextFromHeaderValues_cookie_precedence
    {cookieHeader authHeader : List UInt8} {destLen : Nat} {cookieTok : List UInt8}
    (hcookie : ReadCookieRelSpec cookieHeader destLen (some cookieTok)) :
    readTokenTextFromHeaderValues cookieHeader authHeader destLen = some cookieTok := by
  rw [readTokenTextFromHeaderValues_iff_rel_spec]
  left
  exact ⟨cookieTok, hcookie, rfl⟩

theorem readTokenTextFromHeaderValues_fallback_to_auth
    {cookieHeader authHeader : List UInt8} {destLen : Nat}
    (hcookie : ReadCookieRelSpec cookieHeader destLen none) :
    readTokenTextFromHeaderValues cookieHeader authHeader destLen =
      readTokenFromAuthorization authHeader destLen := by
  cases ha : readTokenFromAuthorization authHeader destLen with
  | some tok =>
    rw [readTokenTextFromHeaderValues_iff_rel_spec]
    right
    exact ⟨hcookie, Or.inl ⟨tok, (readTokenFromAuthorization_iff_spec authHeader destLen tok).mp ha, rfl⟩⟩
  | none =>
    rw [readTokenTextFromHeaderValues_iff_rel_spec]
    right
    refine ⟨hcookie, Or.inr ⟨?_, rfl⟩⟩
    intro tok hsp
    have hs := (readTokenFromAuthorization_iff_spec authHeader destLen tok).mpr hsp
    rw [ha] at hs; simp at hs

theorem readTokenTextFromHeaderValues_length_bound
    {cookieHeader authHeader : List UInt8} {destLen : Nat} {tok : List UInt8}
    (h : readTokenTextFromHeaderValues cookieHeader authHeader destLen = some tok) :
    1 ≤ tok.length ∧ tok.length < destLen := by
  rw [readTokenTextFromHeaderValues_iff_rel_spec] at h
  rcases h with ⟨ctok, hck, heq⟩ | ⟨_, hright⟩
  · injection heq with heq'; rw [heq']
    exact readTokenFromCookie_length_bound ((readTokenFromCookie_iff_rel_spec cookieHeader destLen (some ctok)).mpr hck)
  · rcases hright with ⟨atok, ha, heq⟩ | ⟨_, heq⟩
    · injection heq with heq'; rw [heq']
      exact readTokenFromAuthorization_length_bound ((readTokenFromAuthorization_iff_spec authHeader destLen atok).mpr ha)
    · simp at heq

/-! ### 4.7 `writeCookieHeader`, `createSessionCookie`, `createExpiredSessionCookie` Proofs -/

theorem writeCookieHeader_iff_spec (token : List UInt8) (maxAge : Int) (isDev : Bool) (hdr : List UInt8)
    (hlo : longMin ≤ maxAge) (hhi : maxAge ≤ longMax) :
    hdr = writeCookieHeader token maxAge isDev ↔
      WriteCookieHeaderSpec token maxAge isDev hdr := by
  unfold writeCookieHeader WriteCookieHeaderSpec
  have hdec := intToDecBytes_spec hlo hhi
  constructor
  · intro h
    subst h
    refine ⟨intToDecBytes maxAge, cookieMiddlePrefixBytes ++ intToDecBytes maxAge ++ (if isDev then [] else cookieSecureSuffixBytes),
      hdec.1, hdec.2, by simp [List.append_assoc], ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_left']
      rfl
    · constructor
      · intro hfalse
        simp [hfalse, List.append_assoc]
      · intro heq
        cases isDev
        · rfl
        · simp only [↓reduceIte, List.append_nil] at heq
          have : (intToDecBytes maxAge ++ cookieSecureSuffixBytes).length = (intToDecBytes maxAge).length := by
            have := congrArg List.length heq
            simpa [List.append_assoc] using this
          simp [cookieSecureSuffixBytes] at this
    · constructor
      · intro htrue
        simp [htrue]
      · intro heq
        cases isDev
        · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] at heq
          have : (intToDecBytes maxAge ++ cookieSecureSuffixBytes).length = (intToDecBytes maxAge).length := by
            have := congrArg List.length heq
            simpa [List.append_assoc] using this
          simp [cookieSecureSuffixBytes] at this
        · rfl
  · rintro ⟨ageBytes, middle, hw, hc, rfl, htake, hprod, hdev⟩
    have hage : ageBytes = intToDecBytes maxAge :=
      canonicalSignedDec_unique hw hc hdec.1 hdec.2
    subst hage
    have hre := List.take_append_drop cookieMiddlePrefixBytes.length middle
    rw [htake] at hre
    cases isDev
    · have htail := hprod.mp rfl
      rw [htail] at hre
      rw [← hre]
      simp [List.append_assoc]
    · have htail := hdev.mp rfl
      rw [htail] at hre
      rw [← hre]
      simp [List.append_assoc]

theorem writeCookieHeader_secure_iff_prod (token : List UInt8) (maxAge : Int) (isDev : Bool) :
    isDev = false ↔
      (writeCookieHeader token maxAge isDev).drop
        (actorCookieNameEqualsBytes.length + token.length + cookieMiddlePrefixBytes.length + (intToDecBytes maxAge).length) =
        cookieSecureSuffixBytes := by
  unfold writeCookieHeader
  have hdrop : (actorCookieNameEqualsBytes ++ token ++ cookieMiddlePrefixBytes ++ intToDecBytes maxAge ++
      (if isDev then [] else cookieSecureSuffixBytes)).drop
      (actorCookieNameEqualsBytes.length + token.length + cookieMiddlePrefixBytes.length + (intToDecBytes maxAge).length) =
      (if isDev then [] else cookieSecureSuffixBytes) := by
    have hlen : (actorCookieNameEqualsBytes ++ token ++ cookieMiddlePrefixBytes ++ intToDecBytes maxAge).length =
        actorCookieNameEqualsBytes.length + token.length + cookieMiddlePrefixBytes.length + (intToDecBytes maxAge).length := by
      simp [List.length_append]
      omega
    rw [← hlen, List.drop_left]
  rw [hdrop]
  cases isDev
  · simp
  · simp [cookieSecureSuffixBytes]

theorem writeCookieHeader_injective_token {t1 t2 : List UInt8} {maxAge : Int} {isDev : Bool}
    (h : writeCookieHeader t1 maxAge isDev = writeCookieHeader t2 maxAge isDev) :
    t1 = t2 := by
  unfold writeCookieHeader at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  exact List.append_cancel_right h1

theorem createExpiredSessionCookie_refused_by_cookie_reader
    (isDev : Bool) (destLen : Nat) :
    readTokenFromCookie (createExpiredSessionCookie isDev) destLen = none := by
  unfold createExpiredSessionCookie writeCookieHeader
  dsimp only
  let suffix := cookieMiddlePrefixBytes.drop 1 ++ intToDecBytes 0 ++
      (if isDev then [] else cookieSecureSuffixBytes)
  have hmid : cookieMiddlePrefixBytes = [59] ++ cookieMiddlePrefixBytes.drop 1 := rfl
  have heq : actorCookieNameEqualsBytes ++ [] ++ cookieMiddlePrefixBytes ++ intToDecBytes 0 ++
      (if isDev then [] else cookieSecureSuffixBytes) =
      actorCookieNameEqualsBytes ++ [59] ++ suffix := by
    rw [hmid]; simp [suffix, List.append_assoc]
  rw [heq]
  have hjoin : actorCookieNameEqualsBytes ++ [59] ++ suffix =
      joinWithByte 59 (actorCookieNameEqualsBytes :: splitOnByte 59 suffix) := by
    have hs := joinWithByte_splitOnByte 59 suffix
    cases hsp : splitOnByte 59 suffix with
    | nil => exact absurd hsp (splitOnByte_ne_nil 59 suffix)
    | cons q qs =>
      rw [hsp] at hs
      rw [joinWithByte_cons_cons, hs, List.append_assoc]
  have hnotsemi : (59 : UInt8) ∉ actorCookieNameEqualsBytes := by
    unfold actorCookieNameEqualsBytes; decide
  have hsplit : splitOnByte 59 (actorCookieNameEqualsBytes ++ [59] ++ suffix) =
      actorCookieNameEqualsBytes :: splitOnByte 59 suffix := by
    rw [hjoin]
    apply splitOnByte_joinWithByte
    · simp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hnotsemi
      · exact splitOnByte_mem_no_sep 59 suffix p hp
  have htok : tokenizeByte 59 (actorCookieNameEqualsBytes ++ [59] ++ suffix) =
      actorCookieNameEqualsBytes :: tokenizeByte 59 suffix := by
    unfold tokenizeByte
    rw [hsplit, List.filter_cons]
    unfold actorCookieNameEqualsBytes
    simp
  have htrim : trimBytes actorCookieNameEqualsBytes = actorCookieNameEqualsBytes := by
    unfold trimBytes trimRight actorCookieNameEqualsBytes; decide
  have hlen5 : ¬ actorCookieNameEqualsBytes.length > 5 := by
    unfold actorCookieNameEqualsBytes; decide
  have hsuffix_no_auth : ∀ seg ∈ tokenizeByte 59 suffix,
      (startsWithExact (trimBytes seg) actorCookieNameEqualsBytes && decide ((trimBytes seg).length > 5)) = false := by
    have hzero : intToDecBytes 0 = [48] := by
      unfold intToDecBytes natToDecBytes
      simp [natToDecBytesAux]
    have hsuffix_val : suffix = (cookieMiddlePrefixBytes.drop 1 ++ [48]) ++
        (if isDev then [] else cookieSecureSuffixBytes) := by
      simp [suffix, hzero, List.append_assoc]
    cases isDev <;>
    · rw [hsuffix_val]
      decide
  unfold readTokenFromCookie
  rw [htok]
  unfold readTokenFromCookieLoop
  rw [htrim]
  have heq_false : (startsWithExact actorCookieNameEqualsBytes actorCookieNameEqualsBytes &&
      decide (actorCookieNameEqualsBytes.length > 5)) = false := by
    simp [hlen5]
  simp only [heq_false, Bool.false_eq_true, ↓reduceIte]
  clear heq hjoin hsplit htok htrim hlen5 heq_false
  have hloop : ∀ pairs : List (List UInt8),
      (∀ seg ∈ pairs, (startsWithExact (trimBytes seg) actorCookieNameEqualsBytes && decide ((trimBytes seg).length > 5)) = false) →
      readTokenFromCookieLoop destLen pairs = none := by
    intro pairs hpairs
    induction pairs with
    | nil => rfl
    | cons seg rest ih =>
      unfold readTokenFromCookieLoop
      have hseg := hpairs seg (by simp)
      simp only [hseg, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => hpairs q (by simp [hq]))
  exact hloop (tokenizeByte 59 suffix) hsuffix_no_auth

theorem createSessionCookie_roundtrip
    (tok : List UInt8) (isDev : Bool) (destLen : Nat)
    (hpos : 1 ≤ tok.length) (hlt : tok.length < destLen)
    (hnosemi : (59 : UInt8) ∉ tok)
    (hlast : ∀ b, tok.getLast? = some b → isTrimByte b = false) :
    readTokenFromCookie (createSessionCookie tok isDev) destLen = some tok :=
  readTokenFromCookie_roundtrip_writeCookieHeader tok sessionTokenLifetimeSeconds isDev destLen hpos hlt hnosemi hlast

theorem createSessionCookie_injective {t1 t2 : List UInt8} {isDev : Bool}
    (h : createSessionCookie t1 isDev = createSessionCookie t2 isDev) :
    t1 = t2 :=
  writeCookieHeader_injective_token h

theorem createSessionCookie_spec (tok : List UInt8) (isDev : Bool) :
    WriteCookieHeaderSpec tok sessionTokenLifetimeSeconds isDev (createSessionCookie tok isDev) :=
  (writeCookieHeader_iff_spec tok sessionTokenLifetimeSeconds isDev (createSessionCookie tok isDev)
    (by decide) (by decide)).mp rfl

theorem createSessionCookie_secure_iff_prod (tok : List UInt8) (isDev : Bool) :
    isDev = false ↔
      (createSessionCookie tok isDev).drop
        (actorCookieNameEqualsBytes.length + tok.length + cookieMiddlePrefixBytes.length +
          (intToDecBytes sessionTokenLifetimeSeconds).length) =
        cookieSecureSuffixBytes :=
  writeCookieHeader_secure_iff_prod tok sessionTokenLifetimeSeconds isDev

theorem createExpiredSessionCookie_spec (isDev : Bool) :
    WriteCookieHeaderSpec [] 0 isDev (createExpiredSessionCookie isDev) :=
  (writeCookieHeader_iff_spec [] 0 isDev (createExpiredSessionCookie isDev)
    (by decide) (by decide)).mp rfl

theorem createExpiredSessionCookie_secure_iff_prod (isDev : Bool) :
    isDev = false ↔
      (createExpiredSessionCookie isDev).drop
        (actorCookieNameEqualsBytes.length + cookieMiddlePrefixBytes.length + (intToDecBytes 0).length) =
        cookieSecureSuffixBytes := by
  unfold createExpiredSessionCookie
  simpa using writeCookieHeader_secure_iff_prod [] 0 isDev

theorem writeCookieHeader_injection_safe
    (token : List UInt8) (maxAge : Int) (isDev : Bool)
    (hlo : longMin ≤ maxAge) (hhi : maxAge ≤ longMax)
    (hnoSemi : (59 : UInt8) ∉ token)
    (hnoCR : (13 : UInt8) ∉ token)
    (hnoLF : (10 : UInt8) ∉ token)
    (hnoNul : (0 : UInt8) ∉ token) :
    let hdr := writeCookieHeader token maxAge isDev
    (13 : UInt8) ∉ hdr ∧ (10 : UInt8) ∉ hdr ∧ (0 : UInt8) ∉ hdr ∧
    splitOnByte 59 hdr =
      (actorCookieNameEqualsBytes ++ token) ::
      [32, 80, 97, 116, 104, 61, 47] ::
      [32, 72, 116, 116, 112, 79, 110, 108, 121] ::
      [32, 83, 97, 109, 101, 83, 105, 116, 101, 61, 76, 97, 120] ::
      ([32, 77, 97, 120, 45, 65, 103, 101, 61] ++ intToDecBytes maxAge) ::
      (if isDev then [] else [[32, 83, 101, 99, 117, 114, 101]]) := by
  have hdec := (intToDecBytes_spec hlo hhi).2
  have hdecSafe : ∀ b ∈ intToDecBytes maxAge, b ≠ 59 ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 0 := by
    intro b hb
    rcases hdec with h0 | ⟨d, ds, hpos, hd, _, hds⟩ | ⟨d, ds, hneg, hd, _, hds⟩
    · rw [h0] at hb; simp at hb; subst hb; decide
    · rw [hpos] at hb; simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have := digit_bounds_of_isDigitByte hd
        refine ⟨by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this⟩
      · have := digit_bounds_of_isDigitByte (hds b hb)
        refine ⟨by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this⟩
    · rw [hneg] at hb; simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · decide
      · have := digit_bounds_of_isDigitByte hd
        refine ⟨by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this⟩
      · have := digit_bounds_of_isDigitByte (hds b hb)
        refine ⟨by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this, by intro h; subst h; simp at this⟩
  have hnoBadConst : ∀ (c : UInt8), c ∈ [13, 10, 0] →
      c ∉ actorCookieNameEqualsBytes ∧ c ∉ cookieMiddlePrefixBytes ∧ c ∉ cookieSecureSuffixBytes := by
    intro c hc
    simp at hc
    rcases hc with rfl | rfl | rfl <;> decide
  dsimp only
  unfold writeCookieHeader
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((h1 | h2) | h3) | h4) | h5
    · exact (hnoBadConst 13 (by simp)).1 h1
    · exact hnoCR h2
    · exact (hnoBadConst 13 (by simp)).2.1 h3
    · exact (hdecSafe 13 h4).2.1 rfl
    · cases isDev <;> simp at h5
      exact (hnoBadConst 13 (by simp)).2.2 h5
  · intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((h1 | h2) | h3) | h4) | h5
    · exact (hnoBadConst 10 (by simp)).1 h1
    · exact hnoLF h2
    · exact (hnoBadConst 10 (by simp)).2.1 h3
    · exact (hdecSafe 10 h4).2.2.1 rfl
    · cases isDev <;> simp at h5
      exact (hnoBadConst 10 (by simp)).2.2 h5
  · intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (((h1 | h2) | h3) | h4) | h5
    · exact (hnoBadConst 0 (by simp)).1 h1
    · exact hnoNul h2
    · exact (hnoBadConst 0 (by simp)).2.1 h3
    · exact (hdecSafe 0 h4).2.2.2 rfl
    · cases isDev <;> simp at h5
      exact (hnoBadConst 0 (by simp)).2.2 h5
  · have hsegs_no59 : ∀ p ∈
        ((actorCookieNameEqualsBytes ++ token) ::
         [32, 80, 97, 116, 104, 61, 47] ::
         [32, 72, 116, 116, 112, 79, 110, 108, 121] ::
         [32, 83, 97, 109, 101, 83, 105, 116, 101, 61, 76, 97, 120] ::
         ([32, 77, 97, 120, 45, 65, 103, 101, 61] ++ intToDecBytes maxAge) ::
         (if isDev then [] else [[32, 83, 101, 99, 117, 114, 101]])),
        (59 : UInt8) ∉ p := by
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | hp
      · intro hm; simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · revert h1; unfold actorCookieNameEqualsBytes; decide
        · exact hnoSemi h2
      · decide
      · decide
      · decide
      · intro hm; simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · revert h1; decide
        · exact (hdecSafe 59 h2).1 rfl
      · cases isDev
        · simp at hp; subst hp; decide
        · simp at hp
    have hjoin : actorCookieNameEqualsBytes ++ token ++ cookieMiddlePrefixBytes ++ intToDecBytes maxAge ++
        (if isDev then [] else cookieSecureSuffixBytes) =
        joinWithByte 59
          ((actorCookieNameEqualsBytes ++ token) ::
           [32, 80, 97, 116, 104, 61, 47] ::
           [32, 72, 116, 116, 112, 79, 110, 108, 121] ::
           [32, 83, 97, 109, 101, 83, 105, 116, 101, 61, 76, 97, 120] ::
           ([32, 77, 97, 120, 45, 65, 103, 101, 61] ++ intToDecBytes maxAge) ::
           (if isDev then [] else [[32, 83, 101, 99, 117, 114, 101]])) := by
      cases isDev <;>
      · simp [joinWithByte, actorCookieNameEqualsBytes, cookieMiddlePrefixBytes, cookieSecureSuffixBytes, List.append_assoc]
    rw [hjoin]
    exact splitOnByte_joinWithByte 59 _ (by simp) hsegs_no59

/-! ### 4.8 `writeAnonymousSessionBody` Proofs -/

theorem writeAnonymousSessionBody_iff_spec (token out : List UInt8) :
    out = writeAnonymousSessionBody token ↔ AnonymousSessionBodySpec token out := by
  unfold writeAnonymousSessionBody AnonymousSessionBodySpec
  have hplen : anonymousSessionBodyPrefix.length = 10 := by
    unfold anonymousSessionBodyPrefix; decide
  have hslen : anonymousSessionBodySuffix.length = 19 := by
    unfold anonymousSessionBodySuffix; decide
  constructor
  · intro h
    subst h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hplen, hslen]; omega
    · rw [← hplen, List.append_assoc, List.take_left]
    · rw [← hplen, List.append_assoc, List.drop_left, List.take_left]
    · have h10 : (anonymousSessionBodyPrefix ++ token).length = 10 + token.length := by
        simp [hplen]
      rw [← h10, List.drop_left]
  · rintro ⟨hlen, htake10, hmid, hdrop⟩
    have hre1 := List.take_append_drop 10 out
    have hre2 := List.take_append_drop token.length (out.drop 10)
    rw [hmid, List.drop_drop, hdrop] at hre2
    rw [htake10, ← hre2, ← List.append_assoc] at hre1
    exact hre1.symm

theorem writeAnonymousSessionBody_length (token : List UInt8) :
    (writeAnonymousSessionBody token).length = token.length + 29 :=
  ((writeAnonymousSessionBody_iff_spec token _).mp rfl).1

theorem writeAnonymousSessionBody_injective {t1 t2 : List UInt8}
    (h : writeAnonymousSessionBody t1 = writeAnonymousSessionBody t2) :
    t1 = t2 := by
  unfold writeAnonymousSessionBody at h
  exact List.append_cancel_left (List.append_cancel_right h)

theorem writeAnonymousSessionBody_json_safe
    {token : List UInt8}
    (hnoQuote : (34 : UInt8) ∉ token)
    (hnoBackslash : (92 : UInt8) ∉ token)
    (hnoCtrl : ∀ b ∈ token, 32 ≤ b.toNat) :
    let out := writeAnonymousSessionBody token
    AnonymousSessionBodySpec token out ∧
    (∀ b ∈ (out.drop 10).take token.length, b ≠ 34 ∧ b ≠ 92 ∧ 32 ≤ b.toNat) := by
  have hspec := (writeAnonymousSessionBody_iff_spec token (writeAnonymousSessionBody token)).mp rfl
  refine ⟨hspec, ?_⟩
  rw [hspec.2.2.1]
  intro b hb
  exact ⟨fun heq => hnoQuote (heq ▸ hb), fun heq => hnoBackslash (heq ▸ hb), hnoCtrl b hb⟩

theorem isBase64UrlOrDotByte_json_and_cookie_safe
    {token : List UInt8}
    (hb64 : ∀ b ∈ token, isBase64UrlOrDotByte b = true) :
    (34 : UInt8) ∉ token ∧ (92 : UInt8) ∉ token ∧
    (59 : UInt8) ∉ token ∧ (13 : UInt8) ∉ token ∧ (10 : UInt8) ∉ token ∧ (0 : UInt8) ∉ token ∧
    (∀ b ∈ token, 32 ≤ b.toNat) := by
  have h1 : (34 : UInt8) ∉ token := fun hm => by have := hb64 _ hm; revert this; decide
  have h2 : (92 : UInt8) ∉ token := fun hm => by have := hb64 _ hm; revert this; decide
  have h3 : (59 : UInt8) ∉ token := fun hm => by have := hb64 _ hm; revert this; decide
  have h4 : (13 : UInt8) ∉ token := fun hm => by have := hb64 _ hm; revert this; decide
  have h5 : (10 : UInt8) ∉ token := fun hm => by have := hb64 _ hm; revert this; decide
  have h6 : (0 : UInt8) ∉ token := fun hm => by have := hb64 _ hm; revert this; decide
  have h7 : ∀ b ∈ token, 32 ≤ b.toNat := by
    intro b hm
    have hb := hb64 b hm
    have hlt : b.toNat < 256 := UInt8.toNat_lt b
    unfold isBase64UrlOrDotByte isDigitByte at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, beq_iff_eq] at hb
    rcases hb with (((((hA | ha) | hd) | h45) | h95) | h46)
    · have : 65 ≤ b.toNat := hA.1; omega
    · have : 97 ≤ b.toNat := ha.1; omega
    · have : 48 ≤ b.toNat := hd.1; omega
    · subst h45; decide
    · subst h95; decide
    · subst h46; decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem writeAnonymousSessionBodyToBuffer_appends
    (existing token : List UInt8) :
    writeAnonymousSessionBodyToBuffer existing true token = existing ++ writeAnonymousSessionBody token := by
  rfl

theorem writeAnonymousSessionBodyToBuffer_null_noop
    (existing token : List UInt8) :
    writeAnonymousSessionBodyToBuffer existing false token = existing := by
  rfl

/-! ### 4.9 Session-Token, HMAC & Anonymous-Session Proofs -/

theorem signPayload_length_43 (keyBytes payload : List UInt8) :
    (signPayload keyBytes payload).length = signatureBase64UrlLength := by
  unfold signPayload signatureBase64UrlLength
  exact canonicalEncodeWith_url_32_length _ (hmacSha256_length keyBytes payload)

theorem signPayload_all_urlBytes (keyBytes payload : List UInt8) :
    ∀ b ∈ signPayload keyBytes payload, isUrlBase64Byte b = true := by
  unfold signPayload
  exact canonicalEncodeWith_url_all_urlBytes _

theorem checkSignatureMatches_bounds (keyBytes payload sig : List UInt8)
    (h : checkSignatureMatches keyBytes payload sig = true) :
    1 ≤ payload.length ∧ payload.length < signaturePayloadMaxLen ∧ sig.length = signatureBase64UrlLength := by
  unfold checkSignatureMatches at h
  by_cases hbad : payload.isEmpty || payload.length ≥ signaturePayloadMaxLen
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    have heq := (compare_eq_iff (signPayload keyBytes payload) sig).mp h
    have h1 : 1 ≤ payload.length := by
      cases payload with
      | nil => simp at hbad
      | cons _ _ => simp
    have h2 : payload.length < signaturePayloadMaxLen := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hbad
      exact hbad.2
    have h3 : sig.length = signatureBase64UrlLength := by
      rw [← heq]
      exact signPayload_length_43 keyBytes payload
    exact ⟨h1, h2, h3⟩

theorem checkHmacSignatureTextMatches_iff
    (manifest receivedSignature secret : List UInt8) :
    checkHmacSignatureTextMatches manifest receivedSignature secret = true ↔
      !secret.isEmpty ∧ !receivedSignature.isEmpty ∧
      receivedSignature = hexEncode (hmacSha256 secret manifest) := by
  unfold checkHmacSignatureTextMatches
  by_cases hemp : secret.isEmpty || receivedSignature.isEmpty
  · simp only [hemp, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro ⟨hs, hr, _⟩
    simp_all
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, compare_eq_iff]
    simp only [Bool.or_eq_true, not_or] at hemp
    constructor
    · intro h; exact ⟨by simp [hemp.1], by simp [hemp.2], h.symm⟩
    · intro ⟨_, _, h⟩; exact h.symm

theorem checkHmacSignatureTextMatches_rejects_empty_and_uppercase
    (manifest receivedSignature secret : List UInt8)
    (hbad : secret = [] ∨ receivedSignature = [] ∨ receivedSignature.length ≠ 64 ∨
            ∃ b ∈ receivedSignature, isLowerHexByte b = false) :
    checkHmacSignatureTextMatches manifest receivedSignature secret = false := by
  cases h : checkHmacSignatureTextMatches manifest receivedSignature secret with
  | false => rfl
  | true =>
    exfalso
    rcases (checkHmacSignatureTextMatches_iff manifest receivedSignature secret).mp h with ⟨hs, hr, heq⟩
    rcases hbad with rfl | rfl | hlen | ⟨b, hb, hnot⟩
    · simp at hs
    · simp at hr
    · have hl : (hexEncode (hmacSha256 secret manifest)).length = 64 := by
        rw [hexEncode_length, hmacSha256_length]
      rw [← heq] at hl
      exact hlen hl
    · rw [heq] at hb
      have hlh := hexEncode_all_lowerHex (hmacSha256 secret manifest) b hb
      simp [hnot] at hlh

theorem checkSessionToken_bounds
    (keysPresent outPresent : Bool) (keyBytes token : List UInt8) (now : Int) (sess : Session)
    (h : checkSessionToken keysPresent outPresent keyBytes token now = some sess) :
    keysPresent = true ∧ outPresent = true ∧ 1 ≤ token.length ∧ token.length ≤ sessionTokenMaximumTextBytes := by
  unfold checkSessionToken at h
  by_cases hptr : !keysPresent || !outPresent
  · simp [hptr] at h
  · simp only [hptr, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlen : token.isEmpty || token.length > sessionTokenMaximumTextBytes
    · simp [hlen] at h
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hptr
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hlen
      have h1 : 1 ≤ token.length := by
        cases token with
        | nil => simp at hlen
        | cons _ _ => simp
      exact ⟨by cases keysPresent <;> simp_all, by cases outPresent <;> simp_all, h1, hlen.2⟩

theorem checkSessionToken_rejects_expired
    (keysPresent outPresent : Bool) (keyBytes token : List UInt8) (now : Int)
    (tp : TokenParts) (expirySeconds : Int)
    (hsplit : splitTokenIntoParts token sessionTokenPartMaximumCount = some tp)
    (hexp : readWholeNumberFromSpan (tp.parts[if tp.parts.length == 5 then 3 else 2]?.getD []) = some expirySeconds)
    (hle : expirySeconds ≤ now) :
    checkSessionToken keysPresent outPresent keyBytes token now = none := by
  unfold checkSessionToken
  by_cases hptr : !keysPresent || !outPresent
  · simp [hptr]
  · simp only [hptr, Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : token.isEmpty || token.length > sessionTokenMaximumTextBytes
    · simp [hlen]
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte, hsplit]
      by_cases h0 : tp.parts.length = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        by_cases hv1 : tp.parts[0] != v1Bytes
        · simp [hv1]
        · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
          by_cases hshape : !(tp.parts.length == 5) && !(tp.parts.length == 4)
          · simp [hshape]
          · simp only [hshape, Bool.false_eq_true, ↓reduceIte]
            by_cases hsig : !checkSignatureMatches keyBytes (token.take tp.lastDotPosition)
                (tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD [])
            · have hsigF : checkSignatureMatches keyBytes (token.take tp.lastDotPosition)
                  (tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD []) = false := by
                cases hc : checkSignatureMatches keyBytes (token.take tp.lastDotPosition)
                    (tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD []) <;> simp_all
              simp only [beq_iff_eq] at hsigF
              simp [hsigF]
            · simp only [hsig, Bool.false_eq_true, ↓reduceIte, hexp]
              have hge : now ≥ expirySeconds := hle
              simp [hge]

theorem checkSessionToken_legacy_shape_epoch_zero
    (keysPresent outPresent : Bool) (keyBytes token : List UInt8) (now : Int) (sess : Session)
    (tp : TokenParts)
    (hsplit : splitTokenIntoParts token sessionTokenPartMaximumCount = some tp)
    (hlen4 : tp.parts.length = 4)
    (h : checkSessionToken keysPresent outPresent keyBytes token now = some sess) :
    sess.tokenVersion = 0 := by
  unfold checkSessionToken at h
  by_cases hptr : !keysPresent || !outPresent
  · simp [hptr] at h
  · simp only [hptr, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlen : token.isEmpty || token.length > sessionTokenMaximumTextBytes
    · simp [hlen] at h
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte, hsplit] at h
      have h0 : ¬ tp.parts.length = 0 := by omega
      simp only [h0, ↓reduceDIte] at h
      by_cases hv1 : tp.parts[0] != v1Bytes
      · simp [hv1] at h
      · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h
        have hnot5 : (tp.parts.length == 5) = false := by simp [hlen4]
        have h4 : (tp.parts.length == 4) = true := by simp [hlen4]
        simp only [hnot5, h4, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hsig : !checkSignatureMatches keyBytes (token.take tp.lastDotPosition) (tp.parts[3]?.getD [])
        · simp [hsig] at h
        · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at h
          cases hexp : readWholeNumberFromSpan (tp.parts[2]?.getD []) with
          | none => simp [hexp] at h
          | some exp =>
            simp only [hexp] at h
            by_cases hge : now ≥ exp
            · simp [hge] at h
            · simp only [hge, ↓reduceIte] at h
              cases hcid : readWholeNumberFromSpan (tp.parts[1]?.getD []) with
              | none => simp [hcid] at h
              | some cid =>
                simp only [hcid, Option.some.injEq] at h
                subst h; rfl

theorem checkSessionToken_payload_non_malleable
    (keyBytes token : List UInt8) (now : Int) (sess : Session)
    (h : checkSessionToken true true keyBytes token now = some sess) :
    ∃ tp,
      splitTokenIntoParts token sessionTokenPartMaximumCount = some tp ∧
      (tp.parts.length = 4 ∨ tp.parts.length = 5) ∧
      token = token.take tp.lastDotPosition ++ [46] ++ tp.parts.getLast! ∧
      (token.take tp.lastDotPosition).length < signaturePayloadMaxLen ∧
      checkSignatureMatches keyBytes (token.take tp.lastDotPosition) tp.parts.getLast! = true ∧
      joinWithByte 46 tp.parts.dropLast = token.take tp.lastDotPosition := by
  unfold checkSessionToken at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hlen : token.isEmpty || token.length > sessionTokenMaximumTextBytes
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    cases hsp : splitTokenIntoParts token sessionTokenPartMaximumCount with
    | none => simp [hsp] at h
    | some tp =>
      simp only [hsp] at h
      by_cases h0 : tp.parts.length = 0
      · simp [h0] at h
      · simp only [h0, ↓reduceDIte] at h
        by_cases hv1 : tp.parts[0] != v1Bytes
        · simp [hv1] at h
        · simp only [hv1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hshape : !(tp.parts.length == 5) && !(tp.parts.length == 4)
          · simp [hshape] at h
          · simp only [hshape, Bool.false_eq_true, ↓reduceIte] at h
            have h45 : tp.parts.length = 4 ∨ tp.parts.length = 5 := by
              cases h5 : tp.parts.length == 5 <;> cases h4 : tp.parts.length == 4 <;> simp_all
            have hlastEq : tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD [] = tp.parts.getLast! := by
              rcases h45 with hl4 | hl5
              · cases hps : tp.parts with
                | nil => simp [hps] at hl4
                | cons a as =>
                  cases as with
                  | nil => simp [hps] at hl4
                  | cons b bs =>
                    cases bs with
                    | nil => simp [hps] at hl4
                    | cons c cs =>
                      cases cs with
                      | nil => simp [hps] at hl4
                      | cons d ds =>
                        cases ds with
                        | nil => rfl
                        | cons _ _ => simp [hps] at hl4
              · cases hps : tp.parts with
                | nil => simp [hps] at hl5
                | cons a as =>
                  cases as with
                  | nil => simp [hps] at hl5
                  | cons b bs =>
                    cases bs with
                    | nil => simp [hps] at hl5
                    | cons c cs =>
                      cases cs with
                      | nil => simp [hps] at hl5
                      | cons d ds =>
                        cases ds with
                        | nil => simp [hps] at hl5
                        | cons e es =>
                          cases es with
                          | nil => rfl
                          | cons _ _ => simp [hps] at hl5
            by_cases hsig : !checkSignatureMatches keyBytes (token.take tp.lastDotPosition)
                (tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD [])
            · have hsigF : checkSignatureMatches keyBytes (token.take tp.lastDotPosition)
                  (tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD []) = false := by
                cases hc : checkSignatureMatches keyBytes (token.take tp.lastDotPosition)
                    (tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD []) <;> simp_all
              simp only [beq_iff_eq] at hsigF
              simp [hsigF] at h
            · have hsigT : checkSignatureMatches keyBytes (token.take tp.lastDotPosition) tp.parts.getLast! = true := by
                rw [← hlastEq]
                cases hc : checkSignatureMatches keyBytes (token.take tp.lastDotPosition)
                    (tp.parts[if tp.parts.length == 5 then 4 else 3]?.getD []) <;> simp_all
              have hbounds := checkSignatureMatches_bounds _ _ _ hsigT
              have hpart := splitTokenIntoParts_payload_sig_partition hsp
              have hspec := splitTokenIntoParts_sound hsp
              exact ⟨tp, rfl, h45, hpart, hbounds.2.1, hsigT, hspec.2.2.2.2.2.2.2.1.symm⟩

theorem createSessionToken_roundtrip
    (keyBytes : List UInt8) (now clientId tokenVersion : Int)
    (hcidLo : longMin ≤ clientId) (hcidHi : clientId ≤ longMax)
    (hverLo : longMin ≤ tokenVersion) (hverHi : tokenVersion ≤ longMax)
    (hexpLo : longMin ≤ now + sessionTokenLifetimeSeconds) (hexpHi : now + sessionTokenLifetimeSeconds ≤ longMax)
    (hlen96 : (v1Bytes ++ [46] ++ intToDecBytes clientId ++ [46] ++ intToDecBytes tokenVersion ++ [46] ++
      intToDecBytes (now + sessionTokenLifetimeSeconds)).length < signaturePayloadMaxLen)
    (hlen256 : (v1Bytes ++ [46] ++ intToDecBytes clientId ++ [46] ++ intToDecBytes tokenVersion ++ [46] ++
      intToDecBytes (now + sessionTokenLifetimeSeconds)).length + 44 ≤ sessionTokenMaximumTextBytes) :
    ∃ tok,
      createSessionToken true keyBytes now clientId tokenVersion = some tok ∧
      tok.length ≤ sessionTokenMaximumTextBytes ∧
      checkSessionToken true true keyBytes tok now = some { clientId := clientId, tokenVersion := tokenVersion } := by
  let payload := v1Bytes ++ [46] ++ intToDecBytes clientId ++ [46] ++ intToDecBytes tokenVersion ++ [46] ++
    intToDecBytes (now + sessionTokenLifetimeSeconds)
  let sig := signPayload keyBytes payload
  have hsig43 : sig.length = signatureBase64UrlLength := signPayload_length_43 keyBytes payload
  have hcreate : createSessionToken true keyBytes now clientId tokenVersion = some (payload ++ [46] ++ sig) := by
    unfold createSessionToken
    have hpay_eq :
        v1Bytes ++ [46] ++ intToDecBytes clientId ++ [46] ++ intToDecBytes tokenVersion ++ [46] ++
          intToDecBytes (now + sessionTokenLifetimeSeconds) = payload := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if (signPayload keyBytes payload).length != signatureBase64UrlLength then none else some (payload ++ [46] ++ signPayload keyBytes payload)) =
      some (payload ++ [46] ++ sig)
    have hbeq : ((signPayload keyBytes payload).length != signatureBase64UrlLength) = false := by
      simp [sig, hsig43]
    simp [hbeq, sig]
  refine ⟨payload ++ [46] ++ sig, hcreate, ?_, ?_⟩
  · simp only [payload, List.length_append, List.length_singleton, hsig43, signatureBase64UrlLength] at hlen256 ⊢
    omega
  · have hno46_dec : ∀ v, longMin ≤ v → v ≤ longMax → (46 : UInt8) ∉ intToDecBytes v := by
      intro v hv1 hv2 hmem
      rcases (intToDecBytes_spec hv1 hv2).1 with ⟨_, digits, _, hdig, hsh, _⟩
      rcases hsh with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · rw [heq] at hmem; have := hdig 46 hmem; revert this; decide
      · rw [heq] at hmem; simp only [List.mem_cons] at hmem
        rcases hmem with h46 | hmem
        · exact absurd h46 (by decide)
        · have := hdig 46 hmem; revert this; decide
      · rw [heq] at hmem; simp only [List.mem_cons] at hmem
        rcases hmem with h46 | hmem
        · exact absurd h46 (by decide)
        · have := hdig 46 hmem; revert this; decide
    have hno46_sig : (46 : UInt8) ∉ sig := by
      intro hmem
      have hurl := signPayload_all_urlBytes keyBytes payload 46 hmem
      revert hurl; decide
    have hno46_v1 : (46 : UInt8) ∉ v1Bytes := by decide
    have hno46_cid := hno46_dec clientId hcidLo hcidHi
    have hno46_ver := hno46_dec tokenVersion hverLo hverHi
    have hno46_exp := hno46_dec (now + sessionTokenLifetimeSeconds) hexpLo hexpHi
    let parts := [v1Bytes, intToDecBytes clientId, intToDecBytes tokenVersion,
      intToDecBytes (now + sessionTokenLifetimeSeconds), sig]
    have hjoin : joinWithByte 46 parts = payload ++ [46] ++ sig := by
      simp [parts, joinWithByte, payload, List.append_assoc]
    have hsplit : splitOnByte 46 (payload ++ [46] ++ sig) = parts := by
      rw [← hjoin]
      apply splitOnByte_joinWithByte 46 parts (by simp [parts])
      intro p hp
      simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hrindex : rindexOfByte 46 (payload ++ [46] ++ sig) = some payload.length := by
      cases hr : rindexOfByte 46 (payload ++ [46] ++ sig) with
      | none =>
        have hnot := (rindexOfByte_spec 46 (payload ++ [46] ++ sig)).1 hr
        exact absurd (by simp : (46 : UInt8) ∈ payload ++ [46] ++ sig) hnot
      | some pos =>
        have hrsp := (rindexOfByte_spec 46 (payload ++ [46] ++ sig)).2 pos hr
        have hlt := hrsp.1
        have hget := hrsp.2.1
        have hgt := hrsp.2.2
        have hpos_le : pos ≤ payload.length := by
          by_cases hbig : payload.length < pos
          · exfalso
            have hk : pos - payload.length = (pos - (payload.length + 1)) + 1 := by omega
            have : (payload ++ [46] ++ sig)[pos]? = sig[pos - (payload.length + 1)]? := by
              rw [List.append_assoc, List.getElem?_append_right (by omega)]
              rw [hk]
              rfl
            rw [this] at hget
            have hmem : (46 : UInt8) ∈ sig := List.mem_of_getElem? hget
            exact hno46_sig hmem
          · omega
        have hpos_ge : payload.length ≤ pos := by
          by_cases hsm : pos < payload.length
          · exfalso
            have h46 : (payload ++ [46] ++ sig)[payload.length]? = some 46 := by
              rw [List.append_assoc, List.getElem?_append_right (by omega)]
              simp
            exact hgt payload.length hsm (by simp) h46
          · omega
        have heq : pos = payload.length := by omega
        subst heq; rfl
    have htp : splitTokenIntoParts (payload ++ [46] ++ sig) sessionTokenPartMaximumCount =
        some { parts := parts, lastDotPosition := payload.length } := by
      unfold splitTokenIntoParts splitToBufferDot
      simp only [List.append_assoc, List.singleton_append] at hsplit hrindex ⊢
      rw [hsplit, hrindex]
      simp [parts, sessionTokenPartMaximumCount]
    have htake : (payload ++ [46] ++ sig).take payload.length = payload := by
      rw [List.append_assoc, List.take_left]
    have hsigOk : checkSignatureMatches keyBytes payload sig = true := by
      unfold checkSignatureMatches
      have hne : payload.isEmpty = false := by simp [payload, v1Bytes]
      have hnotge : ¬ payload.length ≥ signaturePayloadMaxLen := by
        simp only [payload] at hlen96 ⊢; omega
      simp [hne, hnotge, sig, compare_refl]
    have hcidOk := readWholeNumberFromSpan_canonical_roundtrip hcidLo hcidHi
    have hverOk := readWholeNumberFromSpan_canonical_roundtrip hverLo hverHi
    have hexpOk := readWholeNumberFromSpan_canonical_roundtrip hexpLo hexpHi
    have hnotExpired : ¬ (now ≥ now + sessionTokenLifetimeSeconds) := by
      unfold sessionTokenLifetimeSeconds; omega
    have htokNe : (payload ++ [46] ++ sig).isEmpty = false := by simp [payload, v1Bytes]
    have htokLe : ¬ (payload ++ [46] ++ sig).length > sessionTokenMaximumTextBytes := by
      simp only [payload, List.length_append, List.length_singleton, hsig43, signatureBase64UrlLength] at hlen256 ⊢
      omega
    unfold checkSessionToken
    simp only [Bool.not_true, Bool.or_self, htokNe, htokLe, Bool.false_eq_true, ↓reduceIte, htp]
    simp [parts, hsigOk, hexpOk, hnotExpired, hcidOk, hverOk]

theorem createAnonymousSession_format_safe
    (keyBytes anonymousId : List UInt8) (issuedAt : Int) (sess : IssuedAnonymousSession)
    (h : createAnonymousSession true true keyBytes anonymousId issuedAt = some sess) :
    (∀ b ∈ sess.token, isBase64UrlOrDotByte b = true) ∧
    (34 : UInt8) ∉ sess.token ∧ (92 : UInt8) ∉ sess.token ∧
    (59 : UInt8) ∉ sess.token ∧ (13 : UInt8) ∉ sess.token ∧ (10 : UInt8) ∉ sess.token ∧ (0 : UInt8) ∉ sess.token := by
  let expiresAtKey : List UInt8 := [44, 34, 101, 120, 112, 105, 114, 101, 115, 95, 97, 116, 34, 58]
  let payload := anonPayloadPrefix ++ anonymousId ++ anonPayloadMid1 ++ intToDecBytes issuedAt ++
    expiresAtKey ++ intToDecBytes (issuedAt + anonymousSessionLifetimeSeconds) ++ [125]
  unfold createAnonymousSession at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        have htok : ∀ b ∈ canonicalEncodeWith .url payload .unpadded ++ [46] ++ signPayload keyBytes payload,
            isBase64UrlOrDotByte b = true := by
          intro b hb
          simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with (hb | rfl) | hb
          · have hu := canonicalEncodeWith_url_all_urlBytes payload b hb
            unfold isUrlBase64Byte at hu
            unfold isBase64UrlOrDotByte isDigitByte
            simp only [Bool.or_eq_true]
            left
            simpa [isUrlBase64Byte, isDigitByte] using hu
          · decide
          · have hu := signPayload_all_urlBytes keyBytes payload b hb
            unfold isUrlBase64Byte at hu
            unfold isBase64UrlOrDotByte isDigitByte
            simp only [Bool.or_eq_true]
            left
            simpa [isUrlBase64Byte, isDigitByte] using hu
        have hsafe := isBase64UrlOrDotByte_json_and_cookie_safe htok
        exact ⟨htok, hsafe.1, hsafe.2.1, hsafe.2.2.1, hsafe.2.2.2.1, hsafe.2.2.2.2.1, hsafe.2.2.2.2.2.1⟩

/-! ## 5. Conformance Vectors (Curated Adversarial + Bounded Exhaustive) -/

structure StartsWithCase where
  text : List UInt8
  prefixText : List UInt8
  expected : Bool

structure SplitCase where
  token : List UInt8
  bufferCap : Nat
  expectedOk : Bool
  expectedLastDot : Nat
  expectedParts : List (List UInt8)

structure WholeNumberCase where
  span : List UInt8
  expectedOk : Bool
  expectedValue : Int

structure CookieReadCase where
  cookieHeader : List UInt8
  destLen : Nat
  expectedOk : Bool
  expectedToken : List UInt8

structure AuthReadCase where
  authorizationHeader : List UInt8
  destLen : Nat
  expectedOk : Bool
  expectedToken : List UInt8

structure HeaderReadCase where
  cookieHeader : List UInt8
  authorizationHeader : List UInt8
  destLen : Nat
  expectedOk : Bool
  expectedToken : List UInt8

structure CookieWriteCase where
  token : List UInt8
  maxAgeSeconds : Int
  isDevelopment : Bool
  expectedHeader : List UInt8

structure SessionCookieCase where
  token : List UInt8
  isDevelopment : Bool
  expectedHeader : List UInt8

structure ExpiredCookieCase where
  isDevelopment : Bool
  expectedHeader : List UInt8

structure AnonymousBodyCase where
  token : List UInt8
  expectedBody : List UInt8

structure HmacSignatureCase where
  manifest : List UInt8
  receivedSignature : List UInt8
  secret : List UInt8
  expected : Bool

structure SignatureMatchCase where
  key : List UInt8
  payload : List UInt8
  signature : List UInt8
  expected : Bool

structure SessionTokenCase where
  key : List UInt8
  token : List UInt8
  expectedOk : Bool
  expectedClientId : Int
  expectedTokenVersion : Int

def allWordsUpTo (alphabet : List UInt8) : Nat → List (List UInt8)
  | 0 => [[]]
  | k + 1 =>
    let shorter := allWordsUpTo alphabet k
    let exactLen := shorter.filter (fun w => w.length == k)
    shorter ++ exactLen.flatMap (fun w => alphabet.map (fun c => w ++ [c]))

def startsWithVectors : List StartsWithCase :=
  let curated : List (List UInt8 × List UInt8) :=
    [ (bytesOf "", bytesOf "")
    , (bytesOf "Bearer tok", bytesOf "")
    , (bytesOf "", bytesOf "a")
    , (bytesOf "Bea", bytesOf "Bearer ")
    , (bytesOf "Bearer", bytesOf "Bearer ")
    , (bytesOf "Bearer ", bytesOf "Bearer ")
    , (bytesOf "bearer tok", bytesOf "Bearer ")
    , (bytesOf "BEARER tok", bytesOf "Bearer ")
    , (bytesOf "bEaReR tok", bytesOf "Bearer ")
    , (bytesOf "Bearer\ttok", bytesOf "Bearer ")
    , (bytesOf " Bearer tok", bytesOf "Bearer ")
    , (bytesOf "Be@rer tok", bytesOf "Bearer ")
    , (bytesOf "Be[rer tok", bytesOf "Bearer ")
    , (bytesOf "Be{rer tok", bytesOf "Bearer ")
    , (bytesOf "@", bytesOf "`")
    , (bytesOf "`", bytesOf "@")
    , (bytesOf "[", bytesOf "{")
    , (bytesOf "{", bytesOf "[")
    , (bytesOf "Az", bytesOf "aZ")
    , (bytesOf "aZ", bytesOf "Az")
    , ([0, 65], [0, 97])
    , ([0, 65], [1, 97])
    , ([193, 65], [225, 97])
    , ([225, 65], [225, 97])
    , ([255, 122], [255, 90])
    ]
  let smallAlphabet : List UInt8 := [97, 65, 64] -- 'a', 'A', '@'
  let texts := allWordsUpTo smallAlphabet 2 -- 1 + 3 + 9 = 13
  let prefixes := (allWordsUpTo smallAlphabet 2).filter (fun w => w.length == 2) -- 9
  let exhaustive := texts.flatMap (fun t => prefixes.map (fun p => (t, p))) -- 117
  (curated ++ exhaustive).map (fun (t, p) =>
    { text := t, prefixText := p, expected := startsWithIgnoreCase t p })

def splitVectors : List SplitCase :=
  let curated : List (List UInt8 × Nat) :=
    [ (bytesOf "", 5)
    , (bytesOf "abc", 5)
    , (bytesOf ".", 0)
    , (bytesOf ".", 1)
    , (bytesOf ".", 2)
    , (bytesOf "..", 2)
    , (bytesOf "..", 3)
    , (bytesOf ".a", 2)
    , (bytesOf "a.", 2)
    , (bytesOf "a..b", 3)
    , (bytesOf "v1.42.9999999999.sig", 5)
    , (bytesOf "v1.42.7.9999999999.sig", 5)
    , (bytesOf "v1.42.7.9999999999.sig", 4)
    , (bytesOf "v1.42.7.9999999999.sig.extra", 5)
    , (bytesOf "v1.42.7.9999999999.sig.extra", 6)
    , (bytesOf "a.b.c.d.e", 5)
    , (bytesOf "a.b.c.d.e.f", 5)
    , ([97, 0, 98, 46, 99], 5)
    , ([195, 161, 46, 195, 169], 5)
    , (bytesOf "....", 5)
    , (bytesOf ".....", 5)
    , (bytesOf ".....", 6)
    ]
  let smallWords := allWordsUpTo [97, 46] 3 -- 15 words ('a', '.')
  let caps := [0, 1, 2, 3, 4]
  let exhaustive := smallWords.flatMap (fun w => caps.map (fun c => (w, c))) -- 75
  (curated ++ exhaustive).map (fun (tok, cap) =>
    match splitTokenIntoParts tok cap with
    | none => { token := tok, bufferCap := cap, expectedOk := false, expectedLastDot := 0, expectedParts := [] }
    | some r => { token := tok, bufferCap := cap, expectedOk := true, expectedLastDot := r.lastDotPosition, expectedParts := r.parts })

def wholeNumberVectors : List WholeNumberCase :=
  let curated : List (List UInt8) :=
    [ bytesOf ""
    , bytesOf "+"
    , bytesOf "-"
    , bytesOf "0"
    , bytesOf "+0"
    , bytesOf "-0"
    , bytesOf "00"
    , bytesOf "00042"
    , bytesOf "-00042"
    , bytesOf "+00042"
    , bytesOf "++1"
    , bytesOf "--1"
    , bytesOf "+-1"
    , bytesOf " 1"
    , bytesOf "1 "
    , bytesOf "\t1"
    , bytesOf "1\n"
    , bytesOf "+ 1"
    , bytesOf "- 1"
    , bytesOf " "
    , bytesOf "0x10"
    , bytesOf "0X10"
    , bytesOf "0b10"
    , bytesOf "0B10"
    , bytesOf "0o10"
    , bytesOf "0O10"
    , bytesOf "-0x1"
    , bytesOf "+0b1"
    , bytesOf "1a"
    , bytesOf "a1"
    , bytesOf "1_000"
    , bytesOf "1.0"
    , bytesOf "1e2"
    , [49, 0, 50]
    , [128]
    , bytesOf "9223372036854775807"
    , bytesOf "+9223372036854775807"
    , bytesOf "9223372036854775808"
    , bytesOf "-9223372036854775808"
    , bytesOf "-9223372036854775809"
    , bytesOf "0000000000000000000009223372036854775807"
    , bytesOf "-000000000000000000009223372036854775808"
    , bytesOf "99999999999999999999"
    , bytesOf "-99999999999999999999"
    , [11, 49]
    , [12, 49]
    , [13, 49]
    , bytesOf "+9223372036854775808"
    , bytesOf "+000000000000000000009223372036854775807"
    , bytesOf "-000000000000000000009223372036854775809"
    , bytesOf "123" ++ [0]
    ]
  let exhaustive := allWordsUpTo [48, 57, 43, 45, 32, 120] 2 -- '0','9','+','-',' ','x': 1+6+36 = 43
  (curated ++ exhaustive).map (fun s =>
    match readWholeNumberFromSpan s with
    | none => { span := s, expectedOk := false, expectedValue := 0 }
    | some v => { span := s, expectedOk := true, expectedValue := v })

def cookieReadVectors : List CookieReadCase :=
  let curated : List (List UInt8 × Nat) :=
    [ (bytesOf "", 16)
    , (bytesOf ";", 16)
    , (bytesOf ";;;", 16)
    , (bytesOf "auth=", 16)
    , (bytesOf "auth=   ", 16)
    , (bytesOf "  auth=\t\r\n  ", 16)
    , (bytesOf "auth=tok", 16)
    , (bytesOf " auth=tok ", 16)
    , (bytesOf "\tauth=tok\r\n", 16)
    , (bytesOf ";;other=1; auth=tok; theme=dark;", 16)
    , (bytesOf "AUTH=tok", 16)
    , (bytesOf "Auth=tok", 16)
    , (bytesOf "xauth=tok", 16)
    , (bytesOf "auth_id=tok", 16)
    , (bytesOf "auth =tok", 16)
    , (bytesOf "auth= tok ", 16)
    , (bytesOf "auth=; auth=second", 16)
    , (bytesOf "auth=   ; auth=second", 16)
    , (bytesOf "other=1; auth=first; auth=second", 16)
    , (bytesOf "auth=toolong; auth=ok", 5)
    , (bytesOf "auth=abc", 0)
    , (bytesOf "auth=abc", 1)
    , (bytesOf "auth=abc", 2)
    , (bytesOf "auth=abc", 3)
    , (bytesOf "auth=abc", 4)
    , (bytesOf "auth=a b", 16)
    , (bytesOf "auth=a" ++ [0] ++ bytesOf "b", 16)
    , (writeCookieHeader (bytesOf "v1.1.2.sig") 604800 false, 64)
    , (writeCookieHeader (bytesOf "v1.1.2.sig") 604800 true, 64)
    , (createExpiredSessionCookie false, 64)
    -- SESSION_TOKEN_MAXIMUM_TEXT_BYTES = 256 boundary & smuggling cases
    , (bytesOf "auth=" ++ List.replicate 255 97, 256)
    , (bytesOf "auth=" ++ List.replicate 256 97, 256)
    , (bytesOf "auth=" ++ [11] ++ bytesOf "tok" ++ [12], 16)
    , (bytesOf "auth=" ++ [11, 12, 13], 16)
    , (bytesOf "Max-Age=10; auth=tok", 16)
    , (bytesOf "foo=auth=tok", 16)
    , (bytesOf "auth=a=b", 16)
    , (bytesOf "auth=\"tok\"", 16)
    , (bytesOf "auth=tok\r\nX: y", 32)
    ]
  let segs : List (List UInt8) :=
    [ bytesOf ""
    , bytesOf "auth="
    , bytesOf "auth=a"
    , bytesOf "auth=ab"
    , bytesOf "AUTH=a"
    , bytesOf "x=1"
    , bytesOf " "
    ]
  let singles := segs.map (fun s => (s, 2))
  let pairs := segs.flatMap (fun a => segs.map (fun b => (a ++ [59] ++ b, 2))) -- 49
  (curated ++ singles ++ pairs).map (fun (hdr, cap) =>
    match readTokenFromCookie hdr cap with
    | none => { cookieHeader := hdr, destLen := cap, expectedOk := false, expectedToken := [] }
    | some tok => { cookieHeader := hdr, destLen := cap, expectedOk := true, expectedToken := tok })

def authReadVectors : List AuthReadCase :=
  let curated : List (List UInt8 × Nat) :=
    [ (bytesOf "", 16)
    , (bytesOf "Bearer", 16)
    , (bytesOf "Bearer ", 16)
    , (bytesOf "bearer ", 16)
    , (bytesOf "Bearer   ", 16)
    , (bytesOf "Bearer \t\r\n\x0c\x0b", 16)
    , (bytesOf "Bearer tok", 16)
    , (bytesOf "bearer tok", 16)
    , (bytesOf "bEaReR tok", 16)
    , (bytesOf "BEARER  \ttok\n ", 16)
    , (bytesOf "Bearer\ttok", 16)
    , (bytesOf " Bearer tok", 16)
    , (bytesOf "Basic tok", 16)
    , (bytesOf "Bearertok", 16)
    , (bytesOf "Bearer-tok", 16)
    , (bytesOf "Be@rer tok", 16)
    , (bytesOf "Bearer a b", 16)
    , (bytesOf "Bearer abc", 0)
    , (bytesOf "Bearer abc", 1)
    , (bytesOf "Bearer abc", 2)
    , (bytesOf "Bearer abc", 3)
    , (bytesOf "Bearer abc", 4)
    , (bytesOf "Bearer a" ++ [0] ++ bytesOf "b", 16)
    , (bytesOf "Bearer " ++ [225, 226], 16)
    , (bytesOf "Bearer " ++ List.replicate 255 97, 256)
    , (bytesOf "Bearer " ++ List.replicate 256 97, 256)
    , (bytesOf "Bearer  Bearer tok", 32)
    , (bytesOf "Bearer " ++ [0] ++ bytesOf "tok", 16)
    ]
  let schemes := [bytesOf "Bearer", bytesOf "Bearer ", bytesOf "bearer ", bytesOf "Bearer\t", bytesOf " Bear "]
  let bodies := [bytesOf "", bytesOf " ", bytesOf "a", bytesOf "ab", bytesOf " a "]
  let caps := [2, 3]
  let exhaustive := schemes.flatMap (fun s => bodies.flatMap (fun b => caps.map (fun c => (s ++ b, c)))) -- 50
  (curated ++ exhaustive).map (fun (hdr, cap) =>
    match readTokenFromAuthorization hdr cap with
    | none => { authorizationHeader := hdr, destLen := cap, expectedOk := false, expectedToken := [] }
    | some tok => { authorizationHeader := hdr, destLen := cap, expectedOk := true, expectedToken := tok })

def headerReadVectors : List HeaderReadCase :=
  let curated : List (List UInt8 × List UInt8 × Nat) :=
    [ (bytesOf "", bytesOf "", 16)
    , (bytesOf "auth=ck", bytesOf "Bearer au", 16)
    , (bytesOf "other=1", bytesOf "Bearer au", 16)
    , (bytesOf "auth=", bytesOf "Bearer au", 16)
    , (bytesOf "auth=   ", bytesOf "Bearer au", 16)
    , (bytesOf "AUTH=ck", bytesOf "Bearer au", 16)
    , (bytesOf "auth=toolong", bytesOf "Bearer au", 4)
    , (bytesOf "auth=ck", bytesOf "Basic bad", 16)
    , (bytesOf "other=1", bytesOf "Basic bad", 16)
    , (bytesOf "auth=ck", bytesOf "", 2)
    , (bytesOf "auth=ck", bytesOf "Bearer a", 2)
    , (bytesOf "", bytesOf "bearer tok", 4)
    , (bytesOf "", bytesOf "bearer tok", 3)
    ]
  let cookies := [bytesOf "", bytesOf "other=1", bytesOf "auth=", bytesOf "auth=ck", bytesOf "auth=long"]
  let auths := [bytesOf "", bytesOf "Bearer", bytesOf "Bearer au", bytesOf "bearer tok"]
  let caps := [3, 4]
  let exhaustive := cookies.flatMap (fun c => auths.flatMap (fun a => caps.map (fun n => (c, a, n)))) -- 40
  (curated ++ exhaustive).map (fun (c, a, cap) =>
    match readTokenTextFromHeaderValues c a cap with
    | none => { cookieHeader := c, authorizationHeader := a, destLen := cap, expectedOk := false, expectedToken := [] }
    | some tok => { cookieHeader := c, authorizationHeader := a, destLen := cap, expectedOk := true, expectedToken := tok })

def cookieWriteVectors : List CookieWriteCase :=
  let toks := [bytesOf "", bytesOf "abc", bytesOf "v1.42.7.9999999999.sig",
    bytesOf "; Max-Age=0", bytesOf "tok\r\nSet-Cookie: a=b", [116, 0, 107]]
  let ages := [0, 1, -1, 604800, longMax, longMin]
  let devs := [false, true]
  toks.flatMap (fun t => ages.flatMap (fun a => devs.map (fun d =>
    { token := t, maxAgeSeconds := a, isDevelopment := d, expectedHeader := writeCookieHeader t a d })))

def sessionCookieVectors : List SessionCookieCase :=
  let toks := [bytesOf "", bytesOf "abc", bytesOf "v1.42.7.9999999999.sig"]
  let devs := [false, true]
  toks.flatMap (fun t => devs.map (fun d =>
    { token := t, isDevelopment := d, expectedHeader := createSessionCookie t d })) -- 6

def expiredCookieVectors : List ExpiredCookieCase :=
  [false, true].map (fun d =>
    { isDevelopment := d, expectedHeader := createExpiredSessionCookie d }) -- 2

def anonymousBodyVectors : List AnonymousBodyCase :=
  let toks : List (List UInt8) :=
    [ bytesOf ""
    , bytesOf "abc"
    , bytesOf "eyJhbm9ueW1vdXNfaWQiOiJhYmMifQ.AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
    , bytesOf "a_b-c.0123456789"
    , bytesOf "token with space"
    , bytesOf "quote\"and\\slash"
    , bytesOf "A"
    , [10]
    , [13]
    , [0]
    , [0x1f]
    ]
  toks.map (fun t => { token := t, expectedBody := writeAnonymousSessionBody t })

def hmacSignatureVectors : List HmacSignatureCase :=
  let key := bytesOf "unit-test-hmac-secret-0123456789"
  let man := bytesOf "{\"manifest\":true}"
  let validHex := hexEncode (hmacSha256 key man)
  let upperHex := validHex.map fun b => if 97 ≤ b && b ≤ 102 then b - 32 else b
  let flipLast : List UInt8 := validHex.take 63 ++ [if validHex[63]?.getD 48 == 48 then 49 else 48]
  let flipMid : List UInt8 := validHex.take 32 ++ [if validHex[32]?.getD 48 == 48 then 49 else 48] ++ validHex.drop 33
  let nulSecret := bytesOf "a" ++ [0] ++ bytesOf "b"
  let nulHex := hexEncode (hmacSha256 nulSecret man)
  let cases :=
    [ (man, validHex, key)
    , (man, validHex, bytesOf "wrong-secret")
    , (man, upperHex, key)
    , (man, flipLast, key)
    , (man, flipMid, key)
    , (man, validHex.take 63, key)
    , (man, validHex ++ [120], key)
    , (man, [], key)
    , (man, validHex, [])
    , (man, hexEncode (hmacSha256 [] man), [])
    , (man, nulHex, nulSecret)
    , (man, nulHex, bytesOf "a" ++ [0] ++ bytesOf "c")
    , ([], hexEncode (hmacSha256 key []), key)
    ]
  cases.map fun (m, r, s) =>
    { manifest := m, receivedSignature := r, secret := s
    , expected := checkHmacSignatureTextMatches m r s }

def signatureMatchVectors : List SignatureMatchCase :=
  let key := bytesOf "unit-test-signing-key-0123456789"
  let p1 := bytesOf "v1.42.7.9000000000"
  let s1 := signPayload key p1
  let p95 := List.replicate 95 97
  let s95 := signPayload key p95
  let p96 := List.replicate 96 97
  let s96 := signPayload key p96
  let s1Tamper := s1.take 42 ++ [if s1[42]?.getD 65 == 65 then 66 else 65]
  let cases :=
    [ (key, p1, s1)
    , (key, [], signPayload key [])
    , (key, p95, s95)
    , (key, p96, s96)
    , (key, p1, s1Tamper)
    , (key, p1, s1 ++ [65])
    , (key, p1, s1.take 42)
    , (bytesOf "other-key", p1, s1)
    , ([], p1, signPayload [] p1)
    ]
  cases.map fun (k, p, s) =>
    { key := k, payload := p, signature := s
    , expected := checkSignatureMatches k p s }

def sessionVectorEvalNow : Int := 1800000000

def sessionTokenVectors : List SessionTokenCase :=
  let key := bytesOf "unit-test-signing-key-0123456789abcdef"
  let mkTok (p : List UInt8) : List UInt8 := p ++ [46] ++ signPayload key p
  let tok5 := mkTok (bytesOf "v1.42.7.9000000000")
  let tok5Zero := mkTok (bytesOf "v1.42.0.9000000000")
  let tok4Legacy := mkTok (bytesOf "v1.99.9000000000")
  let tokExpired := mkTok (bytesOf "v1.42.7.1700000000")
  let tokNegCid := mkTok (bytesOf "v1.-1.7.9000000000")
  let tokExtra := tok5 ++ bytesOf ".extra"
  let tokTamperSig := tok5.take (tok5.length - 1) ++ [if tok5[tok5.length - 1]?.getD 65 == 65 then 66 else 65]
  let tokTamperPayload := bytesOf "v1.43.7.9000000000." ++ signPayload key (bytesOf "v1.42.7.9000000000")
  let tokWrongVer := mkTok (bytesOf "v2.42.7.9000000000")
  let tokBadCid := mkTok (bytesOf "v1.abc.7.9000000000")
  let tokBadExp := mkTok (bytesOf "v1.42.7.abc")
  let tok95Pay := mkTok (bytesOf "v1.42." ++ List.replicate 78 48 ++ bytesOf ".9000000000") -- payload len 95 (< 96), total 139
  let tok96Pay := mkTok (bytesOf "v1.42." ++ List.replicate 79 48 ++ bytesOf ".9000000000") -- payload len 96 (>= 96 -> rejected)
  let tok256 := bytesOf "v1.42.7.9000000000." ++ List.replicate 237 65 -- len 256, invalid sig
  let tok257 := bytesOf "v1.42.7.9000000000." ++ List.replicate 238 65 -- len 257 (> 256 -> rejected)
  let inputs :=
    [ bytesOf ""
    , bytesOf "v1"
    , bytesOf "v1.42"
    , bytesOf "v1.42.7"
    , tok5
    , tok5Zero
    , tok4Legacy
    , tokExpired
    , tokNegCid
    , tokExtra
    , tokTamperSig
    , tokTamperPayload
    , tokWrongVer
    , tokBadCid
    , tokBadExp
    , tok95Pay
    , tok96Pay
    , tok256
    , tok257
    ]
  inputs.map fun tok =>
    match checkSessionToken true true key tok sessionVectorEvalNow with
    | none => { key := key, token := tok, expectedOk := false, expectedClientId := 0, expectedTokenVersion := 0 }
    | some sess =>
      { key := key, token := tok, expectedOk := true
      , expectedClientId := sess.clientId, expectedTokenVersion := sess.tokenVersion }

def totalVectorCount : Nat :=
  startsWithVectors.length +
  splitVectors.length +
  wholeNumberVectors.length +
  cookieReadVectors.length +
  authReadVectors.length +
  headerReadVectors.length +
  cookieWriteVectors.length +
  sessionCookieVectors.length +
  expiredCookieVectors.length +
  anonymousBodyVectors.length +
  hmacSignatureVectors.length +
  signatureMatchVectors.length +
  sessionTokenVectors.length

/-! ## 6. Generated C3 Conformance Test Suite -/

private def flattenSplitPartsAux (accParts : List (List UInt8)) :
    List SplitCase → List (List UInt8) × List (SplitCase × Nat)
  | [] => (accParts, [])
  | c :: cs =>
    let startIdx := accParts.length
    let (allParts, restCases) := flattenSplitPartsAux (accParts ++ c.expectedParts) cs
    (allParts, (c, startIdx) :: restCases)

private def renderStartsWithCase (c : StartsWithCase) : String :=
  "\t{ .text = " ++ c3Bytes c.text ++ ", .prefix_text = " ++ c3Bytes c.prefixText ++
  ", .expected = " ++ c3Bool c.expected ++ " }"

private def renderSplitCase (p : SplitCase × Nat) : String :=
  let c := p.1
  let startIdx := p.2
  "\t{ .token = " ++ c3Bytes c.token ++
  ", .buffer_capacity = " ++ toString c.bufferCap ++
  ", .expected_ok = " ++ c3Bool c.expectedOk ++
  ", .expected_last_dot_position = " ++ toString c.expectedLastDot ++
  ", .expected_parts_start = " ++ toString startIdx ++
  ", .expected_part_count = " ++ toString c.expectedParts.length ++ " }"

private def renderWholeNumberCase (c : WholeNumberCase) : String :=
  "\t{ .number_span = " ++ c3Bytes c.span ++
  ", .expected_ok = " ++ c3Bool c.expectedOk ++
  ", .expected_value = " ++ c3Long c.expectedValue ++ " }"

private def renderCookieReadCase (c : CookieReadCase) : String :=
  "\t{ .cookie_header = " ++ c3Bytes c.cookieHeader ++
  ", .destination_len = " ++ toString c.destLen ++
  ", .expected_ok = " ++ c3Bool c.expectedOk ++
  ", .expected_token = " ++ c3Bytes c.expectedToken ++ " }"

private def renderAuthReadCase (c : AuthReadCase) : String :=
  "\t{ .authorization_header = " ++ c3Bytes c.authorizationHeader ++
  ", .destination_len = " ++ toString c.destLen ++
  ", .expected_ok = " ++ c3Bool c.expectedOk ++
  ", .expected_token = " ++ c3Bytes c.expectedToken ++ " }"

private def renderHeaderReadCase (c : HeaderReadCase) : String :=
  "\t{ .cookie_header = " ++ c3Bytes c.cookieHeader ++
  ", .authorization_header = " ++ c3Bytes c.authorizationHeader ++
  ", .destination_len = " ++ toString c.destLen ++
  ", .expected_ok = " ++ c3Bool c.expectedOk ++
  ", .expected_token = " ++ c3Bytes c.expectedToken ++ " }"

private def renderCookieWriteCase (c : CookieWriteCase) : String :=
  "\t{ .token = " ++ c3Bytes c.token ++
  ", .maximum_age_seconds = " ++ c3Long c.maxAgeSeconds ++
  ", .is_development = " ++ c3Bool c.isDevelopment ++
  ", .expected_header = " ++ c3Bytes c.expectedHeader ++ " }"

private def renderSessionCookieCase (c : SessionCookieCase) : String :=
  "\t{ .token = " ++ c3Bytes c.token ++
  ", .is_development = " ++ c3Bool c.isDevelopment ++
  ", .expected_header = " ++ c3Bytes c.expectedHeader ++ " }"

private def renderExpiredCookieCase (c : ExpiredCookieCase) : String :=
  "\t{ .is_development = " ++ c3Bool c.isDevelopment ++
  ", .expected_header = " ++ c3Bytes c.expectedHeader ++ " }"

private def renderAnonymousBodyCase (c : AnonymousBodyCase) : String :=
  "\t{ .token = " ++ c3Bytes c.token ++
  ", .expected_body = " ++ c3Bytes c.expectedBody ++ " }"

private def renderHmacSignatureCase (c : HmacSignatureCase) : String :=
  "\t{ .manifest = " ++ c3Bytes c.manifest ++
  ", .received_signature = " ++ c3Bytes c.receivedSignature ++
  ", .secret = " ++ c3Bytes c.secret ++
  ", .expected = " ++ c3Bool c.expected ++ " }"

private def renderSignatureMatchCase (c : SignatureMatchCase) : String :=
  "\t{ .key = " ++ c3Bytes c.key ++
  ", .payload = " ++ c3Bytes c.payload ++
  ", .signature = " ++ c3Bytes c.signature ++
  ", .expected = " ++ c3Bool c.expected ++ " }"

private def renderSessionTokenCase (c : SessionTokenCase) : String :=
  "\t{ .key = " ++ c3Bytes c.key ++
  ", .token = " ++ c3Bytes c.token ++
  ", .expected_ok = " ++ c3Bool c.expectedOk ++
  ", .expected_client_id = " ++ c3Long c.expectedClientId ++
  ", .expected_token_version = " ++ c3Long c.expectedTokenVersion ++ " }"

def generatedC3Source : String :=
  let (flatParts, splitIndexed) := flattenSplitPartsAux [] splitVectors
  String.intercalate "\n"
    [ "module foundation::auth;"
    , "import std::encoding::base64;"
    , "struct LeanTokenTextStartsWithVector"
    , "{"
    , "\tString text;"
    , "\tString prefix_text;"
    , "\tbool expected;"
    , "}"
    , ""
    , "struct LeanTokenTextSplitVector"
    , "{"
    , "\tString token;"
    , "\tsz buffer_capacity;"
    , "\tbool expected_ok;"
    , "\tsz expected_last_dot_position;"
    , "\tsz expected_parts_start;"
    , "\tsz expected_part_count;"
    , "}"
    , ""
    , "struct LeanTokenTextWholeNumberVector"
    , "{"
    , "\tString number_span;"
    , "\tbool expected_ok;"
    , "\tlong expected_value;"
    , "}"
    , ""
    , "struct LeanTokenTextCookieReadVector"
    , "{"
    , "\tString cookie_header;"
    , "\tsz destination_len;"
    , "\tbool expected_ok;"
    , "\tString expected_token;"
    , "}"
    , ""
    , "struct LeanTokenTextAuthReadVector"
    , "{"
    , "\tString authorization_header;"
    , "\tsz destination_len;"
    , "\tbool expected_ok;"
    , "\tString expected_token;"
    , "}"
    , ""
    , "struct LeanTokenTextHeaderReadVector"
    , "{"
    , "\tString cookie_header;"
    , "\tString authorization_header;"
    , "\tsz destination_len;"
    , "\tbool expected_ok;"
    , "\tString expected_token;"
    , "}"
    , ""
    , "struct LeanTokenTextCookieWriteVector"
    , "{"
    , "\tString token;"
    , "\tlong maximum_age_seconds;"
    , "\tbool is_development;"
    , "\tString expected_header;"
    , "}"
    , ""
    , "struct LeanTokenTextSessionCookieVector"
    , "{"
    , "\tString token;"
    , "\tbool is_development;"
    , "\tString expected_header;"
    , "}"
    , ""
    , "struct LeanTokenTextExpiredCookieVector"
    , "{"
    , "\tbool is_development;"
    , "\tString expected_header;"
    , "}"
    , ""
    , "struct LeanTokenTextAnonymousBodyVector"
    , "{"
    , "\tString token;"
    , "\tString expected_body;"
    , "}"
    , ""
    , "struct LeanTokenTextHmacSignatureVector"
    , "{"
    , "\tString manifest;"
    , "\tString received_signature;"
    , "\tString secret;"
    , "\tbool expected;"
    , "}"
    , ""
    , "struct LeanTokenTextSignatureMatchVector"
    , "{"
    , "\tString key;"
    , "\tString payload;"
    , "\tString signature;"
    , "\tbool expected;"
    , "}"
    , ""
    , "struct LeanTokenTextSessionTokenVector"
    , "{"
    , "\tString key;"
    , "\tString token;"
    , "\tbool expected_ok;"
    , "\tlong expected_client_id;"
    , "\tlong expected_token_version;"
    , "}"
    , ""
    , "const LeanTokenTextStartsWithVector[*] LEAN_TOKENTEXT_STARTS_WITH_VECTORS = {"
    , String.intercalate ",\n" (startsWithVectors.map renderStartsWithCase)
    , "};"
    , ""
    , "const String[*] LEAN_TOKENTEXT_SPLIT_PARTS = {"
    , String.intercalate ",\n" (flatParts.map (fun p => "\t" ++ c3Bytes p))
    , "};"
    , ""
    , "const LeanTokenTextSplitVector[*] LEAN_TOKENTEXT_SPLIT_VECTORS = {"
    , String.intercalate ",\n" (splitIndexed.map renderSplitCase)
    , "};"
    , ""
    , "const LeanTokenTextWholeNumberVector[*] LEAN_TOKENTEXT_WHOLE_NUMBER_VECTORS = {"
    , String.intercalate ",\n" (wholeNumberVectors.map renderWholeNumberCase)
    , "};"
    , ""
    , "const LeanTokenTextCookieReadVector[*] LEAN_TOKENTEXT_COOKIE_READ_VECTORS = {"
    , String.intercalate ",\n" (cookieReadVectors.map renderCookieReadCase)
    , "};"
    , ""
    , "const LeanTokenTextAuthReadVector[*] LEAN_TOKENTEXT_AUTH_READ_VECTORS = {"
    , String.intercalate ",\n" (authReadVectors.map renderAuthReadCase)
    , "};"
    , ""
    , "const LeanTokenTextHeaderReadVector[*] LEAN_TOKENTEXT_HEADER_READ_VECTORS = {"
    , String.intercalate ",\n" (headerReadVectors.map renderHeaderReadCase)
    , "};"
    , ""
    , "const LeanTokenTextCookieWriteVector[*] LEAN_TOKENTEXT_COOKIE_WRITE_VECTORS = {"
    , String.intercalate ",\n" (cookieWriteVectors.map renderCookieWriteCase)
    , "};"
    , ""
    , "const LeanTokenTextSessionCookieVector[*] LEAN_TOKENTEXT_SESSION_COOKIE_VECTORS = {"
    , String.intercalate ",\n" (sessionCookieVectors.map renderSessionCookieCase)
    , "};"
    , ""
    , "const LeanTokenTextExpiredCookieVector[*] LEAN_TOKENTEXT_EXPIRED_COOKIE_VECTORS = {"
    , String.intercalate ",\n" (expiredCookieVectors.map renderExpiredCookieCase)
    , "};"
    , ""
    , "const LeanTokenTextAnonymousBodyVector[*] LEAN_TOKENTEXT_ANONYMOUS_BODY_VECTORS = {"
    , String.intercalate ",\n" (anonymousBodyVectors.map renderAnonymousBodyCase)
    , "};"
    , ""
    , "const LeanTokenTextHmacSignatureVector[*] LEAN_TOKENTEXT_HMAC_SIGNATURE_VECTORS = {"
    , String.intercalate ",\n" (hmacSignatureVectors.map renderHmacSignatureCase)
    , "};"
    , ""
    , "const LeanTokenTextSignatureMatchVector[*] LEAN_TOKENTEXT_SIGNATURE_MATCH_VECTORS = {"
    , String.intercalate ",\n" (signatureMatchVectors.map renderSignatureMatchCase)
    , "};"
    , ""
    , "const LeanTokenTextSessionTokenVector[*] LEAN_TOKENTEXT_SESSION_TOKEN_VECTORS = {"
    , String.intercalate ",\n" (sessionTokenVectors.map renderSessionTokenCase)
    , "};"
    , ""
    , "fn void lean_tokentext_checks_starts_with_ignoring_case() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENTEXT_STARTS_WITH_VECTORS)"
    , "\t{"
    , "\t\tbool actual = check_if_the_text_starts_with_ignoring_case(test_case.text, test_case.prefix_text);"
    , "\t\tassert(actual == test_case.expected, \"starts_with_ignoring_case vector %d mismatch\", index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokentext_splits_token_into_parts() @test"
    , "{"
    , "\tString[16] part_buffer;"
    , "\tforeach (index, test_case : LEAN_TOKENTEXT_SPLIT_VECTORS)"
    , "\t{"
    , "\t\tTokenParts? actual_maybe = split_the_token_into_parts(test_case.token, part_buffer[:test_case.buffer_capacity]);"
    , "\t\tif (try TokenParts actual = actual_maybe)"
    , "\t\t{"
    , "\t\t\tassert(test_case.expected_ok, \"split_the_token_into_parts vector %d expected refusal\", index);"
    , "\t\t\tassert(actual.last_dot_position == test_case.expected_last_dot_position, \"split_the_token_into_parts vector %d last_dot_position mismatch\", index);"
    , "\t\t\tassert(actual.parts.len == test_case.expected_part_count, \"split_the_token_into_parts vector %d part count mismatch\", index);"
    , "\t\t\tforeach (part_index, actual_part : actual.parts)"
    , "\t\t\t{"
    , "\t\t\t\tassert(actual_part == LEAN_TOKENTEXT_SPLIT_PARTS[test_case.expected_parts_start + part_index], \"split_the_token_into_parts vector %d part mismatch\", index);"
    , "\t\t\t}"
    , "\t\t}"
    , "\t\telse"
    , "\t\t{"
    , "\t\t\tassert(!test_case.expected_ok, \"split_the_token_into_parts vector %d expected success\", index);"
    , "\t\t}"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokentext_reads_whole_number_from_span() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENTEXT_WHOLE_NUMBER_VECTORS)"
    , "\t{"
    , "\t\tlong actual_value = 0;"
    , "\t\tbool actual_ok = read_the_whole_number_from_the_span(test_case.number_span, &actual_value);"
    , "\t\tassert(actual_ok == test_case.expected_ok, \"read_the_whole_number_from_the_span vector %d ok mismatch\", index);"
    , "\t\tif (actual_ok)"
    , "\t\t{"
    , "\t\t\tassert(actual_value == test_case.expected_value, \"read_the_whole_number_from_the_span vector %d value mismatch\", index);"
    , "\t\t}"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokentext_reads_token_from_cookie() @test"
    , "{"
    , "\tchar[512] destination_buffer;"
    , "\tforeach (index, test_case : LEAN_TOKENTEXT_COOKIE_READ_VECTORS)"
    , "\t{"
    , "\t\tfor (sz k = 0; k < destination_buffer.len; k++) { destination_buffer[k] = 'Z'; }"
    , "\t\tString? actual_maybe = read_the_token_from_the_cookie(test_case.cookie_header, destination_buffer[:test_case.destination_len]);"
    , "\t\tif (try String actual = actual_maybe)"
    , "\t\t{"
    , "\t\t\tassert(test_case.expected_ok, \"read_the_token_from_the_cookie vector %d expected refusal\", index);"
    , "\t\t\tassert(actual == test_case.expected_token, \"read_the_token_from_the_cookie vector %d token mismatch\", index);"
    , "\t\t\tassert(destination_buffer[actual.len] == '\\0', \"read_the_token_from_the_cookie vector %d missing NUL\", index);"
    , "\t\t\tfor (sz k = actual.len + 1; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', \"cookie tail corrupted at %d\", index); }"
    , "\t\t}"
    , "\t\telse"
    , "\t\t{"
    , "\t\t\tassert(!test_case.expected_ok, \"read_the_token_from_the_cookie vector %d expected token\", index);"
    , "\t\t\tfor (sz k = 0; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', \"cookie refusal mutated buffer at %d\", index); }"
    , "\t\t}"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokentext_reads_token_from_authorization() @test"
    , "{"
    , "\tchar[512] destination_buffer;"
    , "\tforeach (index, test_case : LEAN_TOKENTEXT_AUTH_READ_VECTORS)"
    , "\t{"
    , "\t\tfor (sz k = 0; k < destination_buffer.len; k++) { destination_buffer[k] = 'Z'; }"
    , "\t\tString? actual_maybe = read_the_token_from_the_authorization(test_case.authorization_header, destination_buffer[:test_case.destination_len]);"
    , "\t\tif (try String actual = actual_maybe)"
    , "\t\t{"
    , "\t\t\tassert(test_case.expected_ok, \"read_the_token_from_the_authorization vector %d expected refusal\", index);"
    , "\t\t\tassert(actual == test_case.expected_token, \"read_the_token_from_the_authorization vector %d token mismatch\", index);"
    , "\t\t\tassert(destination_buffer[actual.len] == '\\0', \"read_the_token_from_the_authorization vector %d missing NUL\", index);"
    , "\t\t\tfor (sz k = actual.len + 1; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', \"auth tail corrupted at %d\", index); }"
    , "\t\t}"
    , "\t\telse"
    , "\t\t{"
    , "\t\t\tassert(!test_case.expected_ok, \"read_the_token_from_the_authorization vector %d expected token\", index);"
    , "\t\t\tfor (sz k = 0; k < destination_buffer.len; k++) { assert(destination_buffer[k] == 'Z', \"auth refusal mutated buffer at %d\", index); }"
    , "\t\t}"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokentext_reads_token_from_header_values() @test"
    , "{"
    , "\tchar[512] destination_buffer;"
    , "\tforeach (index, test_case : LEAN_TOKENTEXT_HEADER_READ_VECTORS)"
    , "\t{"
    , "\t\tString? actual_maybe = read_the_token_text_from_the_header_values(test_case.cookie_header, test_case.authorization_header, destination_buffer[:test_case.destination_len]);"
    , "\t\tif (try String actual = actual_maybe)"
    , "\t\t{"
    , "\t\t\tassert(test_case.expected_ok, \"read_the_token_text_from_the_header_values vector %d expected refusal\", index);"
    , "\t\t\tassert(actual == test_case.expected_token, \"read_the_token_text_from_the_header_values vector %d token mismatch\", index);"
    , "\t\t}"
    , "\t\telse"
    , "\t\t{"
    , "\t\t\tassert(!test_case.expected_ok, \"read_the_token_text_from_the_header_values vector %d expected token\", index);"
    , "\t\t}"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokentext_writes_cookie_headers() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (index, test_case : LEAN_TOKENTEXT_COOKIE_WRITE_VECTORS)"
    , "\t\t{"
    , "\t\t\tString actual = write_the_cookie_header(test_case.token, test_case.maximum_age_seconds, test_case.is_development);"
    , "\t\t\tassert(actual == test_case.expected_header, \"write_the_cookie_header vector %d mismatch\", index);"
    , "\t\t}"
    , "\t\tforeach (index, test_case : LEAN_TOKENTEXT_SESSION_COOKIE_VECTORS)"
    , "\t\t{"
    , "\t\t\tString actual = create_the_session_cookie(test_case.token, test_case.is_development);"
    , "\t\t\tassert(actual == test_case.expected_header, \"create_the_session_cookie vector %d mismatch\", index);"
    , "\t\t}"
    , "\t\tforeach (index, test_case : LEAN_TOKENTEXT_EXPIRED_COOKIE_VECTORS)"
    , "\t\t{"
    , "\t\t\tString actual = create_the_expired_session_cookie(test_case.is_development);"
    , "\t\t\tassert(actual == test_case.expected_header, \"create_the_expired_session_cookie vector %d mismatch\", index);"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_tokentext_writes_anonymous_session_body() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (index, test_case : LEAN_TOKENTEXT_ANONYMOUS_BODY_VECTORS)"
    , "\t\t{"
    , "\t\t\tIssuedAnonymousSession issued_session = { .token = test_case.token };"
    , "\t\t\tDString body_buffer;"
    , "\t\t\tbody_buffer.tinit();"
    , "\t\t\twrite_the_anonymous_session_body_to_the_buffer(&issued_session, &body_buffer);"
    , "\t\t\tassert(body_buffer.str_view() == test_case.expected_body, \"write_the_anonymous_session_body_to_the_buffer vector %d mismatch\", index);"
    , "\t\t}"
    , "\t\tDString non_empty_buffer;"
    , "\t\tnon_empty_buffer.tinit();"
    , "\t\tnon_empty_buffer.append(\"prefix:\");"
    , "\t\tIssuedAnonymousSession append_session = { .token = \"abc\" };"
    , "\t\twrite_the_anonymous_session_body_to_the_buffer(&append_session, &non_empty_buffer);"
    , "\t\tassert(non_empty_buffer.str_view() == \"prefix:{\\\"token\\\":\\\"abc\\\",\\\"expires_in\\\":300}\", \"anonymous body appends to existing buffer\");"
    , "\t\tDString null_guard_buffer;"
    , "\t\tnull_guard_buffer.tinit();"
    , "\t\twrite_the_anonymous_session_body_to_the_buffer(null, &null_guard_buffer);"
    , "\t\tassert(null_guard_buffer.str_view().len == 0, \"anonymous body null session vector 0 is a no-op\");"
    , "\t\tIssuedAnonymousSession ignored_session = { .token = \"t\" };"
    , "\t\twrite_the_anonymous_session_body_to_the_buffer(&ignored_session, null);"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_tokentext_checks_hmac_signature_text() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (index, test_case : LEAN_TOKENTEXT_HMAC_SIGNATURE_VECTORS)"
    , "\t\t{"
    , "\t\t\tbool actual = check_if_the_hmac_signature_text_matches(test_case.manifest, test_case.received_signature, test_case.secret);"
    , "\t\t\tassert(actual == test_case.expected, \"hmac signature vector %d mismatch\", index);"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_tokentext_checks_signature_matches() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (index, test_case : LEAN_TOKENTEXT_SIGNATURE_MATCH_VECTORS)"
    , "\t\t{"
    , "\t\t\tTokenKeys* tk = create_the_token_keys(test_case.key);"
    , "\t\t\tdefer dispose_the_token_keys(tk);"
    , "\t\t\tbool actual = check_if_the_signature_matches(tk, test_case.payload, test_case.signature);"
    , "\t\t\tassert(actual == test_case.expected, \"signature match vector %d mismatch\", index);"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_tokentext_checks_session_token() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (index, test_case : LEAN_TOKENTEXT_SESSION_TOKEN_VECTORS)"
    , "\t\t{"
    , "\t\t\tTokenKeys* tk = create_the_token_keys(test_case.key);"
    , "\t\t\tdefer dispose_the_token_keys(tk);"
    , "\t\t\tSession actual_sess = { };"
    , "\t\t\tbool actual_ok = check_the_session_token(tk, test_case.token, &actual_sess);"
    , "\t\t\tassert(actual_ok == test_case.expected_ok, \"session token vector %d ok mismatch\", index);"
    , "\t\t\tif (actual_ok)"
    , "\t\t\t{"
    , "\t\t\t\tassert(actual_sess.client_id == test_case.expected_client_id, \"session token vector %d client_id mismatch\", index);"
    , "\t\t\t\tassert(actual_sess.token_version == test_case.expected_token_version, \"session token vector %d version mismatch\", index);"
    , "\t\t\t}"
    , "\t\t}"
    , "\t\tTokenKeys* tk = create_the_token_keys(\"unit-test-signing-key-0123456789abcdef\");"
    , "\t\tdefer dispose_the_token_keys(tk);"
    , "\t\tSession s = { };"
    , "\t\tassert(!check_the_session_token(null, \"v1.1.0.9000000000.sig\", &s), \"null keys refused\");"
    , "\t\tassert(!check_the_session_token(tk, \"v1.1.0.9000000000.sig\", null), \"null out_session refused\");"
    , "\t\tassert(@catch(create_the_session_token(null, 1, 0)), \"create null keys refused\");"
    , "\t\tlong now_sec = get_the_current_time();"
    , "\t\twhile (get_the_current_time() != now_sec) { now_sec = get_the_current_time(); }"
    , "\t\tString p_at = string::tformat(\"v1.42.7.%d\", now_sec);"
    , "\t\tDString sb_at; sb_at.tinit();"
    , "\t\tsign_the_payload_into_the_buffer(tk, p_at, &sb_at);"
    , "\t\tString tok_at = string::tformat(\"%s.%s\", p_at, sb_at.str_view());"
    , "\t\tString p_after = string::tformat(\"v1.42.7.%d\", now_sec + 60L);"
    , "\t\tDString sb_after; sb_after.tinit();"
    , "\t\tsign_the_payload_into_the_buffer(tk, p_after, &sb_after);"
    , "\t\tString tok_after = string::tformat(\"%s.%s\", p_after, sb_after.str_view());"
    , "\t\tif (get_the_current_time() == now_sec)"
    , "\t\t{"
    , "\t\t\tassert(!check_the_session_token(tk, tok_at, &s), \"session token refuses expiry == now\");"
    , "\t\t\tassert(check_the_session_token(tk, tok_after, &s) && s.client_id == 42 && s.token_version == 7, \"session token accepts expiry == now + 60\");"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_tokentext_creates_anonymous_session() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tTokenKeys* tk = create_the_token_keys(\"unit-test-anon-key-0123456789abcdef\");"
    , "\t\tdefer dispose_the_token_keys(tk);"
    , "\t\tIssuedAnonymousSession issued = { };"
    , "\t\tassert(!create_the_anonymous_session(null, &issued), \"create_the_anonymous_session null keys refused\");"
    , "\t\tassert(!create_the_anonymous_session(tk, null), \"create_the_anonymous_session null out refused\");"
    , "\t\tassert(create_the_anonymous_session(tk, &issued), \"create_the_anonymous_session succeeds\");"
    , "\t\tassert(issued.anonymous_id.len == 36, \"anonymous_id UUID len\");"
    , "\t\tassert(issued.expires_at_seconds == issued.issued_at_seconds + 300L, \"expires_at = issued_at + 300\");"
    , "\t\tString[3] parts_buf;"
    , "\t\tTokenParts? tp = split_the_token_into_parts(issued.token, parts_buf[..]);"
    , "\t\tassert(!@catch(tp), \"anonymous token has dot separator\");"
    , "\t\tif (try TokenParts parts = tp)"
    , "\t\t{"
    , "\t\t\tassert(parts.parts.len == 2, \"anonymous token has 2 parts\");"
    , "\t\t\tassert(parts.parts[1].len == SIGNATURE_BASE64URL_LENGTH, \"anonymous signature is 43 base64url chars\");"
    , "\t\t\tchar[]? decoded_payload = base64::tdecode(parts.parts[0], base64::NO_PAD, &base64::URL);"
    , "\t\t\tassert(!@catch(decoded_payload), \"anonymous payload decodes as unpadded base64url\");"
    , "\t\t\tif (try char[] payload = decoded_payload)"
    , "\t\t\t{"
    , "\t\t\t\tString expected_payload = string::tformat(\"{\\\"anonymous_id\\\":\\\"%s\\\",\\\"issued_at\\\":%d,\\\"expires_at\\\":%d}\", issued.anonymous_id, issued.issued_at_seconds, issued.expires_at_seconds);"
    , "\t\t\t\tassert((String)payload == expected_payload, \"anonymous JSON payload matches\");"
    , "\t\t\t\tDString expected_sig; expected_sig.tinit();"
    , "\t\t\t\tsign_the_payload_into_the_buffer(tk, (String)payload, &expected_sig);"
    , "\t\t\t\tassert(parts.parts[1] == expected_sig.str_view(), \"anonymous signature verifies\");"
    , "\t\t\t}"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_tokentext_conformance_test.c3", generatedC3Source)]

end AuthSpec.TokenText
