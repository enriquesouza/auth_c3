import AuthSpec.Emit
import AuthSpec.Base64AndCompare
import AuthSpec.Crypto

namespace AuthSpec.PasswordEnvelope

open AuthSpec.Emit
open AuthSpec.Base64AndCompare
open AuthSpec.Crypto

/-!
  Lean 4 model, declarative specifications, security/correctness theorems,
  and conformance vector generator for `auth_c3/src/password.c3`:
  - PasswordPrefix classification (`!locked$`, `tmp:`, `rst:`, `$argon2id$...`)
  - Capped digit numbers (`read_the_capped_digit_number_from_the_span`)
  - Deadline numbers (`read_the_deadline_number_from_the_span`)
  - PHC / legacy Argon2 parameter parsing (`Argon2Parameter`, `read_one_parameter_segment`,
    `read_the_argon2_parameters`, `check_if_the_argon2_parameters_raised_a_flag`)
  - Temporary envelope peeling (`peel_the_temporary_envelopes`)
  - Envelope routing & split validation (`check_the_password`, `check_the_phc`, `check_the_legacy`)
  - Reset-link secret envelope structure (`sign_the_reset_link_secret`,
    `check_if_the_reset_link_secret_matches`)
-/

-- ============================================================
-- 1. Constants matching src/password.c3 (kernel-reducible bytes)
-- ============================================================

def defaultArgon2Memory : Int := 19456
def defaultArgon2TimeCost : Int := 2
def defaultArgon2Parallelism : Int := 1
def argon2TagByteCount : Nat := 32
def passwordSaltByteCount : Nat := 16
def resetLinkSecretByteCount : Nat := 32
def resetDigestHexLen : Nat := 64

def paramMaxDigits : Nat := 9
def deadlineMaxDigits : Nat := 18
def int64Max : Int := 9223372036854775807
def int64MaxNat : Nat := 9223372036854775807

-- "!locked$"
def lockedPrefixBytes : List UInt8 := [33, 108, 111, 99, 107, 101, 100, 36]
-- "tmp:"
def temporaryPrefixBytes : List UInt8 := [116, 109, 112, 58]
-- "rst:"
def resetLinkPrefixBytes : List UInt8 := [114, 115, 116, 58]
-- "$argon2id$v=19$m=19456,t=2,p=1$"
def phcHashPrefixBytes : List UInt8 :=
  [36, 97, 114, 103, 111, 110, 50, 105, 100, 36, 118, 61, 49, 57, 36, 109, 61, 49, 57, 52, 53, 54, 44, 116, 61, 50, 44, 112, 61, 49, 36]
-- "argon2id"
def legacyAlgorithmBytes : List UInt8 := [97, 114, 103, 111, 110, 50, 105, 100]
-- "v=19"
def phcVersionBytes : List UInt8 := [118, 61, 49, 57]
-- "argon2id$"
def legacyStartBytes : List UInt8 := [97, 114, 103, 111, 110, 50, 105, 100, 36]
-- "$"
def dollarBytes : List UInt8 := [36]

-- Static timestamp in 2026 range for conformance vectors:
-- expired vector deadlines are <= 1700000000; unexpired deadlines are >= 9000000000.
def vectorEvalNow : Int := 1800000000

-- ============================================================
-- 2. Byte-level primitives mirroring C3 stdlib
-- ============================================================

def isAsciiDigit (b : UInt8) : Bool :=
  48 ≤ b.toNat && b.toNat ≤ 57

def bytesStartsWith (xs pref : List UInt8) : Bool :=
  xs.take pref.length == pref

def indexOfByteAux (target : UInt8) (idx : Nat) : List UInt8 → Option Nat
  | [] => none
  | b :: bs => if b == target then some idx else indexOfByteAux target (idx + 1) bs

def indexOfByte (target : UInt8) (xs : List UInt8) : Option Nat :=
  indexOfByteAux target 0 xs

def splitAllByte (sep : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs =>
    if b == sep then
      [] :: splitAllByte sep bs
    else
      match splitAllByte sep bs with
      | [] => [[b]]
      | seg :: rest => (b :: seg) :: rest

def splitToBufferByte (sep : UInt8) (maxCap : Nat) (xs : List UInt8) : Option (List (List UInt8)) :=
  let segs := splitAllByte sep xs
  if segs.length ≤ maxCap then some segs else none

def joinByte (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [seg] => seg
  | seg :: rest => seg ++ sep :: joinByte sep rest

-- ============================================================
-- 3. Core byte lemmas
-- ============================================================

theorem isAsciiDigit_iff (b : UInt8) :
    isAsciiDigit b = true ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  unfold isAsciiDigit
  simp

theorem bytesStartsWith_iff (xs pref : List UInt8) :
    bytesStartsWith xs pref = true ↔ ∃ rest, xs = pref ++ rest := by
  unfold bytesStartsWith
  constructor
  · intro h
    have heq : xs.take pref.length = pref := by simpa using h
    refine ⟨xs.drop pref.length, ?_⟩
    calc
      xs = xs.take pref.length ++ xs.drop pref.length := (List.take_append_drop pref.length xs).symm
      _ = pref ++ xs.drop pref.length := by rw [heq]
  · rintro ⟨rest, rfl⟩
    simp

theorem indexOfByteAux_some_iff (target : UInt8) :
    ∀ (xs : List UInt8) (idx k : Nat),
      indexOfByteAux target idx xs = some k ↔
        ∃ pre post, xs = pre ++ target :: post ∧ target ∉ pre ∧ k = idx + pre.length
  | [], idx, k => by
    simp [indexOfByteAux]
  | b :: bs, idx, k => by
    unfold indexOfByteAux
    by_cases hb : b == target
    · have hbt : b = target := by simpa using hb
      subst hbt
      simp only [hb, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hk
        refine ⟨[], bs, rfl, by simp, ?_⟩
        exact hk.symm
      · rintro ⟨pre, post, heq, hnot, hk⟩
        cases pre with
        | nil =>
          simp at hk
          exact hk.symm
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exfalso
          apply hnot
          rw [heq.1]
          simp
    · have hbn : b ≠ target := by simpa using hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [indexOfByteAux_some_iff target bs (idx + 1) k]
      constructor
      · rintro ⟨pre, post, heq, hnot, hk⟩
        refine ⟨b :: pre, post, ?_, ?_, ?_⟩
        · simp [heq]
        · simp [hnot, hbn.symm]
        · simp [hk]; omega
      · rintro ⟨pre, post, heq, hnot, hk⟩
        cases pre with
        | nil =>
          simp at heq
          exact absurd heq.1 hbn
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          refine ⟨ps, post, htail, ?_, ?_⟩
          · intro hmem
            apply hnot
            simp [hmem]
          · simp at hk
            omega

theorem indexOfByte_some_iff (target : UInt8) (xs : List UInt8) (k : Nat) :
    indexOfByte target xs = some k ↔
      ∃ pre post, xs = pre ++ target :: post ∧ target ∉ pre ∧ k = pre.length := by
  simpa [indexOfByte] using indexOfByteAux_some_iff target xs 0 k

theorem indexOfByteAux_none_iff (target : UInt8) :
    ∀ (xs : List UInt8) (idx : Nat),
      indexOfByteAux target idx xs = none ↔ target ∉ xs
  | [], idx => by simp [indexOfByteAux]
  | b :: bs, idx => by
    unfold indexOfByteAux
    by_cases hb : b == target
    · have hbt : b = target := by simpa using hb
      subst hbt
      simp
    · have hbn : b ≠ target := by simpa using hb
      simp [hb, indexOfByteAux_none_iff target bs (idx + 1), hbn.symm]

theorem indexOfByte_none_iff (target : UInt8) (xs : List UInt8) :
    indexOfByte target xs = none ↔ target ∉ xs :=
  indexOfByteAux_none_iff target xs 0

theorem splitAllByte_ne_nil (sep : UInt8) : ∀ xs : List UInt8, splitAllByte sep xs ≠ []
  | [] => by simp [splitAllByte]
  | b :: bs => by
    unfold splitAllByte
    by_cases hb : b == sep
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases h : splitAllByte sep bs <;> simp

theorem splitAllByte_length (sep : UInt8) :
    ∀ xs : List UInt8, (splitAllByte sep xs).length = xs.count sep + 1
  | [] => by simp [splitAllByte]
  | b :: bs => by
    have ih := splitAllByte_length sep bs
    unfold splitAllByte
    by_cases hb : b == sep
    · have hbe : b = sep := by simpa using hb
      subst hbe
      simp [ih]
    · have hbn : b ≠ sep := by simpa using hb
      have hbeq : (b == sep) = false := beq_false_of_ne hbn
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.count_cons]
      cases h : splitAllByte sep bs with
      | nil => exact absurd h (splitAllByte_ne_nil sep bs)
      | cons seg rest =>
        rw [h] at ih
        simpa using ih

theorem joinByte_splitAllByte (sep : UInt8) :
    ∀ xs : List UInt8, joinByte sep (splitAllByte sep xs) = xs
  | [] => by simp [splitAllByte, joinByte]
  | b :: bs => by
    have ih := joinByte_splitAllByte sep bs
    unfold splitAllByte
    by_cases hb : b == sep
    · have hbe : b = sep := by simpa using hb
      simp only [hb, ↓reduceIte]
      cases h : splitAllByte sep bs with
      | nil => exact absurd h (splitAllByte_ne_nil sep bs)
      | cons seg rest =>
        rw [h] at ih
        simp [joinByte, hbe, ih]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases h : splitAllByte sep bs with
      | nil => exact absurd h (splitAllByte_ne_nil sep bs)
      | cons seg rest =>
        rw [h] at ih
        cases rest with
        | nil =>
          simp [joinByte] at ih ⊢
          exact ih
        | cons r rs =>
          simp [joinByte] at ih ⊢
          exact ih

theorem splitAllByte_mem_not_sep (sep : UInt8) :
    ∀ (xs seg : List UInt8), seg ∈ splitAllByte sep xs → sep ∉ seg
  | [], seg, h => by
    simp [splitAllByte] at h
    subst h
    simp
  | b :: bs, seg, h => by
    have ih := splitAllByte_mem_not_sep sep bs
    unfold splitAllByte at h
    by_cases hb : b == sep
    · simp [hb] at h
      rcases h with rfl | hmem
      · simp
      · exact ih seg hmem
    · have hbn : b ≠ sep := by simpa using hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : splitAllByte sep bs with
      | nil => exact absurd hs (splitAllByte_ne_nil sep bs)
      | cons s rest =>
        rw [hs] at h ih
        simp only [List.mem_cons] at h
        rcases h with rfl | hmem
        · intro hmem2
          simp only [List.mem_cons] at hmem2
          rcases hmem2 with rfl | hmem3
          · exact hbn rfl
          · exact ih s (by simp) hmem3
        · exact ih seg (by simp [hmem])

theorem splitAllByte_append_sep (sep : UInt8) :
    ∀ (xs ys : List UInt8), sep ∉ xs → splitAllByte sep (xs ++ sep :: ys) = xs :: splitAllByte sep ys
  | [], ys, _ => by simp [splitAllByte]
  | b :: bs, ys, h => by
    have hbn : b ≠ sep := fun heq => h (by simp [heq])
    have hbs : sep ∉ bs := fun hmem => h (by simp [hmem])
    have ih := splitAllByte_append_sep sep bs ys hbs
    simp only [List.cons_append, splitAllByte]
    have hbf : (b == sep) = false := beq_false_of_ne hbn
    rw [hbf]
    simp [ih]

theorem splitAllByte_of_no_sep (sep : UInt8) :
    ∀ (xs : List UInt8), sep ∉ xs → splitAllByte sep xs = [xs]
  | [], _ => by simp [splitAllByte]
  | b :: bs, h => by
    have hbn : b ≠ sep := fun heq => h (by simp [heq])
    have hbs : sep ∉ bs := fun hmem => h (by simp [hmem])
    have ih := splitAllByte_of_no_sep sep bs hbs
    unfold splitAllByte
    have hbf : (b == sep) = false := beq_false_of_ne hbn
    rw [hbf]
    simp [ih]

theorem splitAllByte_joinByte (sep : UInt8) :
    ∀ (segs : List (List UInt8)), segs ≠ [] → (∀ seg ∈ segs, sep ∉ seg) →
      splitAllByte sep (joinByte sep segs) = segs
  | [], hne, _ => absurd rfl hne
  | [seg], _, hno => by
    simp only [joinByte]
    exact splitAllByte_of_no_sep sep seg (hno seg (by simp))
  | seg :: seg2 :: rest, _, hno => by
    have ih := splitAllByte_joinByte sep (seg2 :: rest) (by simp) (fun s hs => hno s (by simp [hs]))
    have hseg : sep ∉ seg := hno seg (by simp)
    simp only [joinByte]
    rw [splitAllByte_append_sep sep seg (joinByte sep (seg2 :: rest)) hseg, ih]

theorem count_joinByte (sep : UInt8) :
    ∀ (segs : List (List UInt8)), segs ≠ [] → (∀ seg ∈ segs, sep ∉ seg) →
      (joinByte sep segs).count sep + 1 = segs.length := by
  intro segs hne hno
  rw [← splitAllByte_length sep (joinByte sep segs), splitAllByte_joinByte sep segs hne hno]

-- ============================================================
-- 4. Domain types mirroring src/password.c3
-- ============================================================

inductive PasswordPrefix where
  | locked
  | temporary
  | resetLink
  | phcHash
  deriving DecidableEq, Repr

def PasswordPrefix.textBytes : PasswordPrefix → List UInt8
  | .locked => lockedPrefixBytes
  | .temporary => temporaryPrefixBytes
  | .resetLink => resetLinkPrefixBytes
  | .phcHash => phcHashPrefixBytes

inductive Argon2Parameter where
  | memory
  | timeCost
  | parallelism
  deriving DecidableEq, Repr

def Argon2Parameter.keyBytes : Argon2Parameter → List UInt8
  | .memory => [109]      -- "m"
  | .timeCost => [116]    -- "t"
  | .parallelism => [112] -- "p"

structure Argon2Parameters where
  memoryKibibytes : Int
  timeCost : Int
  parallelism : Int
  deriving DecidableEq, Repr

def Argon2Parameters.default : Argon2Parameters :=
  { memoryKibibytes := defaultArgon2Memory
  , timeCost := defaultArgon2TimeCost
  , parallelism := defaultArgon2Parallelism }

structure Argon2ParametersParse where
  parameters : Argon2Parameters
  raisedFlag : Bool
  deriving DecidableEq, Repr

structure Argon2ParametersDetailed where
  parameters : Argon2Parameters
  knownValueWasInvalid : Bool
  unknownSegmentSeen : Bool
  unknownNameSeen : Bool
  deriving DecidableEq, Repr

inductive ParameterSegmentError where
  | missingSeparator
  | unknownParameter
  | invalidValue
  deriving DecidableEq, Repr

structure PhcEnvelope where
  params : Argon2Parameters
  salt : List UInt8
  tag : List UInt8
  isBelowCurrentCost : Bool
  deriving DecidableEq, Repr

structure LegacyEnvelope where
  params : Argon2Parameters
  salt : List UInt8
  tag : List UInt8
  paramFlagWasRaised : Bool
  deriving DecidableEq, Repr

inductive EnvelopeClassification where
  | refused
  | locked
  | phc (env : PhcEnvelope)
  | legacy (env : LegacyEnvelope)
  deriving DecidableEq, Repr

structure ResetLinkEnvelope where
  deadline : Int
  storedDigest : List UInt8
  deriving DecidableEq, Repr

-- ============================================================
-- 5. Executable MODEL (byte-for-byte mirror of src/password.c3)
-- ============================================================

def accumulateCheckedDigits (acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | b :: bs =>
    let next := acc * 10 + (b.toNat - 48)
    if next ≤ int64MaxNat then accumulateCheckedDigits next bs else none

def readCappedDigitNumber (bytes : List UInt8) (maxDigits : Nat) : Option Int :=
  if bytes.isEmpty || bytes.length > maxDigits then
    none
  else if bytes.all isAsciiDigit then
    match accumulateCheckedDigits 0 bytes with
    | some n => some (Int.ofNat n)
    | none => none
  else
    none

def readDeadlineNumber (bytes : List UInt8) : Option Int :=
  readCappedDigitNumber bytes deadlineMaxDigits

def lookupArgon2Parameter (nameBytes : List UInt8) : Option Argon2Parameter :=
  if nameBytes == Argon2Parameter.memory.keyBytes then some .memory
  else if nameBytes == Argon2Parameter.timeCost.keyBytes then some .timeCost
  else if nameBytes == Argon2Parameter.parallelism.keyBytes then some .parallelism
  else none

def updateArgon2Parameter (p : Argon2Parameters) (param : Argon2Parameter) (val : Int) :
    Argon2Parameters :=
  match param with
  | .memory => { p with memoryKibibytes := val }
  | .timeCost => { p with timeCost := val }
  | .parallelism => { p with parallelism := val }

def readOneParameterSegment (segment : List UInt8) (params : Argon2Parameters) :
    Except ParameterSegmentError Argon2Parameters :=
  match indexOfByte 61 segment with
  | none => .error .missingSeparator
  | some eqIdx =>
    let nameSpan := segment.take eqIdx
    let valueSpan := segment.drop (eqIdx + 1)
    match lookupArgon2Parameter nameSpan with
    | none => .error .unknownParameter
    | some param =>
      match readCappedDigitNumber valueSpan paramMaxDigits with
      | none => .error .invalidValue
      | some num => .ok (updateArgon2Parameter params param num)

def readArgon2ParametersLoop (segs : List (List UInt8)) (state : Argon2ParametersDetailed) :
    Argon2ParametersDetailed :=
  match segs with
  | [] => state
  | seg :: rest =>
    match readOneParameterSegment seg state.parameters with
    | .ok nextParams =>
      readArgon2ParametersLoop rest { state with parameters := nextParams }
    | .error .missingSeparator =>
      readArgon2ParametersLoop rest { state with unknownSegmentSeen := true }
    | .error .unknownParameter =>
      readArgon2ParametersLoop rest { state with unknownNameSeen := true }
    | .error .invalidValue =>
      readArgon2ParametersLoop rest { state with knownValueWasInvalid := true }

def readArgon2Parameters (parametersSpan : List UInt8) : Argon2ParametersDetailed :=
  let initState : Argon2ParametersDetailed :=
    { parameters := Argon2Parameters.default
    , knownValueWasInvalid := false
    , unknownSegmentSeen := false
    , unknownNameSeen := false }
  readArgon2ParametersLoop (splitAllByte 44 parametersSpan) initState

def checkArgon2Parameters (parametersSpan : List UInt8) : Argon2ParametersParse :=
  let d := readArgon2Parameters parametersSpan
  { parameters := d.parameters
  , raisedFlag := d.knownValueWasInvalid || d.unknownSegmentSeen || d.unknownNameSeen }

def peelTemporaryEnvelopes (now : Int) (stored : List UInt8) : Option (List UInt8) :=
  if _hpref : bytesStartsWith stored temporaryPrefixBytes then
    let envelope := stored.drop temporaryPrefixBytes.length
    match _hsep : indexOfByte 58 envelope with
    | none => none
    | some sepIdx =>
      let deadlineSpan := envelope.take sepIdx
      match readDeadlineNumber deadlineSpan with
      | none => none
      | some deadlineSeconds =>
        if now > deadlineSeconds then
          none
        else
          let rest := envelope.drop (sepIdx + 1)
          peelTemporaryEnvelopes now rest
  else
    some stored
termination_by stored.length
decreasing_by
  have h1 : ∃ tail, stored = temporaryPrefixBytes ++ tail :=
    (bytesStartsWith_iff stored temporaryPrefixBytes).mp _hpref
  rcases h1 with ⟨tail, hstored⟩
  have hlenPref : temporaryPrefixBytes.length = 4 := rfl
  have henv : stored.drop temporaryPrefixBytes.length = tail := by
    simp [hstored]
  have h2 : ∃ pre post,
      stored.drop temporaryPrefixBytes.length = pre ++ (58 : UInt8) :: post ∧
      (58 : UInt8) ∉ pre ∧ sepIdx = pre.length :=
    (indexOfByte_some_iff 58 (stored.drop temporaryPrefixBytes.length) sepIdx).mp _hsep
  rcases h2 with ⟨pre, post, hpre, _, hidx⟩
  have hrest : (stored.drop temporaryPrefixBytes.length).drop (sepIdx + 1) = post := by
    simp [hpre, hidx]
  have hlenStored : stored.length = 4 + (stored.drop temporaryPrefixBytes.length).length := by
    rw [henv, hstored, List.length_append, hlenPref]
  have hlenEnv : (stored.drop temporaryPrefixBytes.length).length = pre.length + 1 + post.length := by
    rw [hpre, List.length_append, List.length_cons]
    omega
  change (List.drop (sepIdx + 1) (List.drop temporaryPrefixBytes.length stored)).length < stored.length
  rw [hrest]
  omega

def parsePhcEnvelope (stored : List UInt8) : Option PhcEnvelope :=
  match splitToBufferByte 36 6 stored with
  | none => none
  | some slots =>
    if hlen : slots.length = 6 then
      let lead := slots[0]'(by omega)
      let alg := slots[1]'(by omega)
      let ver := slots[2]'(by omega)
      let paramSpan := slots[3]'(by omega)
      let salt := slots[4]'(by omega)
      let tag := slots[5]'(by omega)
      if !lead.isEmpty || alg != legacyAlgorithmBytes || ver != phcVersionBytes then
        none
      else
        let paramParse := checkArgon2Parameters paramSpan
        if paramParse.raisedFlag then
          none
        else
          let p := paramParse.parameters
          let below := p.memoryKibibytes < defaultArgon2Memory || p.timeCost < defaultArgon2TimeCost
          some { params := p, salt := salt, tag := tag, isBelowCurrentCost := below }
    else
      none

def parseLegacyEnvelope (stored : List UInt8) : Option LegacyEnvelope :=
  match splitToBufferByte 36 4 stored with
  | none => none
  | some slots =>
    if hlen : slots.length = 4 then
      let alg := slots[0]'(by omega)
      let paramSpan := slots[1]'(by omega)
      let salt := slots[2]'(by omega)
      let tag := slots[3]'(by omega)
      if alg != legacyAlgorithmBytes then
        none
      else
        let paramParse := checkArgon2Parameters paramSpan
        some { params := paramParse.parameters
             , salt := salt
             , tag := tag
             , paramFlagWasRaised := paramParse.raisedFlag }
    else
      none

def classifyPasswordEnvelope (now : Int) (password stored : List UInt8) : EnvelopeClassification :=
  match peelTemporaryEnvelopes now stored with
  | none => .refused
  | some peeled =>
    if peeled.isEmpty || password.isEmpty then
      .refused
    else if bytesStartsWith peeled lockedPrefixBytes then
      .locked
    else if bytesStartsWith peeled dollarBytes then
      match parsePhcEnvelope peeled with
      | some env => .phc env
      | none => .refused
    else if bytesStartsWith peeled legacyStartBytes then
      match parseLegacyEnvelope peeled with
      | some env => .legacy env
      | none => .refused
    else
      .refused

def natToAsciiPos : Nat → List UInt8
  | 0 => []
  | n + 1 =>
    let q := (n + 1) / 10
    let d := UInt8.ofNat (48 + (n + 1) % 10)
    if q == 0 then [d] else natToAsciiPos q ++ [d]

def natToAscii (n : Nat) : List UInt8 :=
  if n == 0 then [48] else natToAsciiPos n

def intToAscii (i : Int) : List UInt8 :=
  if i < 0 then 45 :: natToAscii (-i).toNat else natToAscii i.toNat

def formatResetLinkEnvelope (deadline : Int) (digestBytes : List UInt8) : List UInt8 :=
  resetLinkPrefixBytes ++ intToAscii deadline ++ [58] ++ digestBytes

def parseResetLinkEnvelope (now : Int) (envelope : List UInt8) : Option ResetLinkEnvelope :=
  if !bytesStartsWith envelope resetLinkPrefixBytes then
    none
  else
    let rest := envelope.drop resetLinkPrefixBytes.length
    match indexOfByte 58 rest with
    | none => none
    | some sepIdx =>
      let deadlineSpan := rest.take sepIdx
      match readDeadlineNumber deadlineSpan with
      | none => none
      | some deadlineSeconds =>
        if now > deadlineSeconds then
          none
        else
          let storedDigest := rest.drop (sepIdx + 1)
          some { deadline := deadlineSeconds, storedDigest := storedDigest }

def checkResetLinkEnvelopeStructure
    (now : Int)
    (envelope secret : List UInt8)
    (hashFn : List UInt8 → List UInt8) : Bool :=
  if secret.isEmpty then
    false
  else
    match parseResetLinkEnvelope now envelope with
    | none => false
    | some parsed =>
      let expectedDigest := hashFn (intToAscii parsed.deadline ++ [58] ++ secret)
      parsed.storedDigest.length == expectedDigest.length &&
        parsed.storedDigest == expectedDigest

def checkResetLinkSecretMatches (now : Int) (envelope secret : List UInt8) : Bool :=
  checkResetLinkEnvelopeStructure now envelope secret (fun msg => hexEncode (sha256 msg))

def checkArgon2VerificationPreconditions
    (params : Argon2Parameters)
    (saltSpan tagSpan : List UInt8)
    (minimumTagByteCount : Nat)
    (padding : Base64Padding) : Option (List UInt8 × List UInt8) :=
  match decodeTheBase64Span saltSpan padding 64 with
  | none => none
  | some saltBytes =>
    match decodeTheBase64Span tagSpan padding 96 with
    | none => none
    | some tagBytes =>
      if tagBytes.length < minimumTagByteCount || tagBytes.length < 16 ||
         saltBytes.length != passwordSaltByteCount || params.parallelism != defaultArgon2Parallelism then
        none
      else if params.memoryKibibytes < 8 || params.timeCost < 1 then
        none
      else
        some (saltBytes, tagBytes)

-- ============================================================
-- 6. DECLARATIVE SPECIFICATIONS (independent of model loops)
-- ============================================================

def digitsValueNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => (b.toNat - 48) * 10 ^ bs.length + digitsValueNat bs

def IsCanonicalDigitBytes (bytes : List UInt8) : Prop :=
  bytes = [48] ∨
    (∃ b bs, bytes = b :: bs ∧ isAsciiDigit b = true ∧ b ≠ 48 ∧ ∀ x ∈ bs, isAsciiDigit x = true)

def CappedDigitNumberSpec (bytes : List UInt8) (maxDigits : Nat) (n : Int) : Prop :=
  1 ≤ bytes.length ∧
  bytes.length ≤ maxDigits ∧
  (∀ b ∈ bytes, isAsciiDigit b = true) ∧
  0 ≤ n ∧
  n ≤ int64Max ∧
  n = Int.ofNat (digitsValueNat bytes)

def DeadlineNumberSpec (bytes : List UInt8) (n : Int) : Prop :=
  1 ≤ bytes.length ∧
  bytes.length ≤ 18 ∧
  (∀ b ∈ bytes, isAsciiDigit b = true) ∧
  n = Int.ofNat (digitsValueNat bytes)

def ValidParameterSegmentSpec (seg : List UInt8) (param : Argon2Parameter) (n : Int) : Prop :=
  ∃ valBytes,
    seg = param.keyBytes ++ [61] ++ valBytes ∧
    CappedDigitNumberSpec valBytes paramMaxDigits n

def StrictPhcParametersSpec (span : List UInt8) (p : Argon2Parameters) : Prop :=
  ∃ mBytes tBytes pBytes,
    span = [109, 61] ++ mBytes ++ [44, 116, 61] ++ tBytes ++ [44, 112, 61] ++ pBytes ∧
    IsCanonicalDigitBytes mBytes ∧
    IsCanonicalDigitBytes tBytes ∧
    IsCanonicalDigitBytes pBytes ∧
    CappedDigitNumberSpec mBytes paramMaxDigits p.memoryKibibytes ∧
    CappedDigitNumberSpec tBytes paramMaxDigits p.timeCost ∧
    CappedDigitNumberSpec pBytes paramMaxDigits p.parallelism

inductive PeelSpec (now : Int) : List UInt8 → List UInt8 → Prop where
  | base (stored : List UInt8) :
      bytesStartsWith stored temporaryPrefixBytes = false →
      PeelSpec now stored stored
  | step (deadlineBytes rest peeled : List UInt8) (d : Int) :
      (58 : UInt8) ∉ deadlineBytes →
      DeadlineNumberSpec deadlineBytes d →
      now ≤ d →
      PeelSpec now rest peeled →
      PeelSpec now (temporaryPrefixBytes ++ deadlineBytes ++ [58] ++ rest) peeled

def LastValidSegmentSpec (segs : List (List UInt8)) (param : Argon2Parameter) (defaultVal val : Int) : Prop :=
  (val = defaultVal ∧ ∀ seg ∈ segs, ∀ n, ¬ ValidParameterSegmentSpec seg param n) ∨
  (∃ front seg back,
    segs = front ++ seg :: back ∧
    ValidParameterSegmentSpec seg param val ∧
    ∀ b ∈ back, ∀ n, ¬ ValidParameterSegmentSpec b param n)

def ValidArgon2VerificationInputs
    (params : Argon2Parameters)
    (saltSpan tagSpan : List UInt8)
    (minimumTagByteCount : Nat)
    (padding : Base64Padding) : Prop :=
  ∃ saltBytes tagBytes,
    decodeTheBase64Span saltSpan padding 64 = some saltBytes ∧
    decodeTheBase64Span tagSpan padding 96 = some tagBytes ∧
    saltBytes.length = passwordSaltByteCount ∧
    minimumTagByteCount ≤ tagBytes.length ∧
    16 ≤ tagBytes.length ∧
    params.parallelism = defaultArgon2Parallelism ∧
    8 ≤ params.memoryKibibytes ∧
    1 ≤ params.timeCost

def PhcEnvelopeSpec (stored : List UInt8) (env : PhcEnvelope) : Prop :=
  ∃ paramSpan,
    stored.count 36 = 5 ∧
    joinByte 36 [[], legacyAlgorithmBytes, phcVersionBytes, paramSpan, env.salt, env.tag] = stored ∧
    36 ∉ paramSpan ∧ 36 ∉ env.salt ∧ 36 ∉ env.tag ∧
    (∀ seg ∈ splitAllByte 44 paramSpan, ∃ param n, ValidParameterSegmentSpec seg param n) ∧
    LastValidSegmentSpec (splitAllByte 44 paramSpan) .memory defaultArgon2Memory env.params.memoryKibibytes ∧
    LastValidSegmentSpec (splitAllByte 44 paramSpan) .timeCost defaultArgon2TimeCost env.params.timeCost ∧
    LastValidSegmentSpec (splitAllByte 44 paramSpan) .parallelism defaultArgon2Parallelism env.params.parallelism ∧
    env.isBelowCurrentCost =
      (env.params.memoryKibibytes < defaultArgon2Memory || env.params.timeCost < defaultArgon2TimeCost)

def ResetEnvelopeSpec (now : Int) (envelope : List UInt8) (d : Int) (digest : List UInt8) : Prop :=
  ∃ deadlineBytes,
    envelope = resetLinkPrefixBytes ++ deadlineBytes ++ [58] ++ digest ∧
    (58 : UInt8) ∉ deadlineBytes ∧
    DeadlineNumberSpec deadlineBytes d ∧
    now ≤ d

-- ============================================================
-- 7. THEOREMS (at least 3 non-trivial theorems per modeled function)
-- ============================================================

-- --- 7a. Numeric & digit lemmas ---

theorem digitsValueNat_lt_pow10 :
    ∀ bs : List UInt8, (∀ b ∈ bs, isAsciiDigit b = true) → digitsValueNat bs < 10 ^ bs.length
  | [], _ => by simp [digitsValueNat]
  | b :: bs, h => by
    have hb : isAsciiDigit b = true := h b (by simp)
    have hbs : ∀ x ∈ bs, isAsciiDigit x = true := fun x hx => h x (by simp [hx])
    have ih := digitsValueNat_lt_pow10 bs hbs
    rw [isAsciiDigit_iff] at hb
    have hd : b.toNat - 48 ≤ 9 := by omega
    unfold digitsValueNat
    rw [List.length_cons, Nat.pow_succ]
    have hmul : (b.toNat - 48) * 10 ^ bs.length ≤ 9 * 10 ^ bs.length :=
      Nat.mul_le_mul_right (10 ^ bs.length) hd
    omega

theorem digitsValueNat_append_single (bs : List UInt8) (b : UInt8) :
    digitsValueNat (bs ++ [b]) = digitsValueNat bs * 10 + (b.toNat - 48) := by
  induction bs with
  | nil => simp [digitsValueNat]
  | cons x xs ih =>
    simp only [List.cons_append, digitsValueNat, List.length_append, List.length_singleton]
    rw [ih, Nat.pow_succ]
    have hmul : (x.toNat - 48) * (10 ^ xs.length * 10) = (x.toNat - 48) * 10 ^ xs.length * 10 := by
      rw [Nat.mul_assoc]
    omega

theorem accumulateCheckedDigits_sound_aux (acc : Nat) (hacc : acc ≤ int64MaxNat) :
    ∀ (bs : List UInt8) (n : Nat),
      accumulateCheckedDigits acc bs = some n →
        n = acc * 10 ^ bs.length + digitsValueNat bs ∧ n ≤ int64MaxNat := by
  intro bs
  induction bs generalizing acc with
  | nil =>
    intro n h
    simp [accumulateCheckedDigits] at h
    subst h
    simpa [digitsValueNat] using hacc
  | cons b bs ih =>
    intro n h
    unfold accumulateCheckedDigits at h
    by_cases hle : acc * 10 + (b.toNat - 48) ≤ int64MaxNat
    · simp only [hle, ↓reduceIte] at h
      have hres := ih (acc * 10 + (b.toNat - 48)) hle n h
      rcases hres with ⟨hval, hbound⟩
      refine ⟨?_, hbound⟩
      rw [hval, List.length_cons, digitsValueNat, Nat.pow_succ]
      have hmul : (acc * 10 + (b.toNat - 48)) * 10 ^ bs.length =
          acc * 10 * 10 ^ bs.length + (b.toNat - 48) * 10 ^ bs.length :=
        Nat.add_mul (acc * 10) (b.toNat - 48) (10 ^ bs.length)
      have hmul2 : acc * (10 ^ bs.length * 10) = acc * 10 * 10 ^ bs.length := by
        rw [Nat.mul_comm (10 ^ bs.length) 10, ← Nat.mul_assoc]
      omega
    · simp [hle] at h

theorem accumulateCheckedDigits_complete_aux (acc : Nat) :
    ∀ bs : List UInt8,
      (∀ b ∈ bs, isAsciiDigit b = true) →
      acc * 10 ^ bs.length + digitsValueNat bs ≤ int64MaxNat →
      accumulateCheckedDigits acc bs = some (acc * 10 ^ bs.length + digitsValueNat bs)
  | [], _, _ => by simp [accumulateCheckedDigits, digitsValueNat]
  | b :: bs, hdig, hbound => by
    have hbs : ∀ x ∈ bs, isAsciiDigit x = true := fun x hx => hdig x (by simp [hx])
    have hrewrite : acc * 10 ^ (b :: bs).length + digitsValueNat (b :: bs) =
        (acc * 10 + (b.toNat - 48)) * 10 ^ bs.length + digitsValueNat bs := by
      rw [List.length_cons, digitsValueNat, Nat.pow_succ]
      have h1 : acc * (10 ^ bs.length * 10) = acc * 10 * 10 ^ bs.length := by
        rw [Nat.mul_comm (10 ^ bs.length) 10, ← Nat.mul_assoc]
      have h2 : (acc * 10 + (b.toNat - 48)) * 10 ^ bs.length =
          acc * 10 * 10 ^ bs.length + (b.toNat - 48) * 10 ^ bs.length :=
        Nat.add_mul (acc * 10) (b.toNat - 48) (10 ^ bs.length)
      omega
    have hnext_le : acc * 10 + (b.toNat - 48) ≤ int64MaxNat := by
      have hpow : 1 ≤ 10 ^ bs.length := Nat.pow_pos (by omega)
      have hmul_le : (acc * 10 + (b.toNat - 48)) * 1 ≤
          (acc * 10 + (b.toNat - 48)) * 10 ^ bs.length :=
        Nat.mul_le_mul_left _ hpow
      omega
    have hrec_bound : (acc * 10 + (b.toNat - 48)) * 10 ^ bs.length + digitsValueNat bs ≤ int64MaxNat := by
      omega
    have ih := accumulateCheckedDigits_complete_aux (acc * 10 + (b.toNat - 48)) bs hbs hrec_bound
    unfold accumulateCheckedDigits
    simp only [hnext_le, ↓reduceIte]
    rw [ih, hrewrite]

-- --- 7b. Theorems for readCappedDigitNumber (5 theorems) ---

theorem readCappedDigitNumber_iff_spec (bytes : List UInt8) (maxDigits : Nat) (n : Int) :
    readCappedDigitNumber bytes maxDigits = some n ↔ CappedDigitNumberSpec bytes maxDigits n := by
  unfold readCappedDigitNumber CappedDigitNumberSpec
  constructor
  · intro h
    by_cases hempty : bytes.isEmpty || bytes.length > maxDigits
    · simp [hempty] at h
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
      have hlen1 : 1 ≤ bytes.length := by
        cases bytes with
        | nil => simp at hempty
        | cons _ _ => simp
      have hlen2 : bytes.length ≤ maxDigits := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hempty
        exact hempty.2
      by_cases hall : bytes.all isAsciiDigit
      · simp only [hall, ↓reduceIte] at h
        have hdig : ∀ b ∈ bytes, isAsciiDigit b = true := by
          intro b hb
          exact (List.all_eq_true.mp hall) b hb
        cases hacc : accumulateCheckedDigits 0 bytes with
        | none => simp [hacc] at h
        | some k =>
          simp only [hacc, Option.some.injEq] at h
          have hs := accumulateCheckedDigits_sound_aux 0 (by decide) bytes k hacc
          rcases hs with ⟨hval, hbound⟩
          simp only [Nat.zero_mul, Nat.zero_add] at hval
          subst h
          have hk0 : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
          have hkMax : Int.ofNat k ≤ int64Max := Int.ofNat_le.mpr hbound
          refine ⟨hlen1, hlen2, hdig, hk0, hkMax, ?_⟩
          rw [hval]
      · simp [hall] at h
  · rintro ⟨hlen1, hlen2, hdig, _, hleMax, hval⟩
    have hnotEmpty : bytes.isEmpty = false := by
      cases bytes with
      | nil => simp at hlen1
      | cons _ _ => rfl
    have hnotGt : ¬ (bytes.length > maxDigits) := by omega
    have hcond : (bytes.isEmpty || bytes.length > maxDigits) = false := by
      simp [hnotEmpty, hnotGt]
    have hall : bytes.all isAsciiDigit = true := List.all_eq_true.mpr hdig
    have hnatLe : digitsValueNat bytes ≤ int64MaxNat := by
      have h1 : Int.ofNat (digitsValueNat bytes) ≤ Int.ofNat int64MaxNat := by
        rw [← hval]
        exact hleMax
      exact Int.ofNat_le.mp h1
    have hcomp := accumulateCheckedDigits_complete_aux 0 bytes hdig (by simpa using hnatLe)
    simp only [Nat.zero_mul, Nat.zero_add] at hcomp
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hall, hcomp]
    rw [hval]

theorem readCappedDigitNumber_bounds_le18
    (bytes : List UInt8) (maxDigits : Nat) (_hmax : maxDigits ≤ 18) (n : Int) :
    readCappedDigitNumber bytes maxDigits = some n →
      0 ≤ n ∧ n < Int.ofNat (10 ^ maxDigits) ∧ n ≤ int64Max := by
  intro h
  have hspec := (readCappedDigitNumber_iff_spec bytes maxDigits n).mp h
  rcases hspec with ⟨_, hlen, hdig, hnn, hle, hval⟩
  have hlt1 : digitsValueNat bytes < 10 ^ bytes.length := digitsValueNat_lt_pow10 bytes hdig
  have hpow : 10 ^ bytes.length ≤ 10 ^ maxDigits := Nat.pow_le_pow_right (by omega) hlen
  have hlt : digitsValueNat bytes < 10 ^ maxDigits := Nat.lt_of_lt_of_le hlt1 hpow
  refine ⟨hnn, ?_, hle⟩
  rw [hval]
  exact Int.ofNat_lt.mpr hlt

theorem readCappedDigitNumber_overflow_free_le18
    (bytes : List UInt8) (maxDigits : Nat)
    (h1 : 1 ≤ bytes.length) (h2 : bytes.length ≤ maxDigits) (hm : maxDigits ≤ 18)
    (hdig : ∀ b ∈ bytes, isAsciiDigit b = true) :
    readCappedDigitNumber bytes maxDigits = some (Int.ofNat (digitsValueNat bytes)) := by
  apply (readCappedDigitNumber_iff_spec bytes maxDigits (Int.ofNat (digitsValueNat bytes))).mpr
  have hlt : digitsValueNat bytes < 10 ^ bytes.length := digitsValueNat_lt_pow10 bytes hdig
  have hpow1 : 10 ^ bytes.length ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 10 ^ 18 ≤ int64MaxNat := by decide
  have hleNat : digitsValueNat bytes ≤ int64MaxNat := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hpow1)) hpow2
  have hnn : (0 : Int) ≤ Int.ofNat (digitsValueNat bytes) := Int.natCast_nonneg _
  have hle : Int.ofNat (digitsValueNat bytes) ≤ int64Max := Int.ofNat_le.mpr hleNat
  exact ⟨h1, h2, hdig, hnn, hle, rfl⟩

theorem readCappedDigitNumber_rejects_non_digit_byte (bytes : List UInt8) (maxDigits : Nat)
    (hbad : ∃ b ∈ bytes, isAsciiDigit b = false) :
    readCappedDigitNumber bytes maxDigits = none := by
  cases h : readCappedDigitNumber bytes maxDigits with
  | none => rfl
  | some n =>
    exfalso
    rcases hbad with ⟨b, hb, hnd⟩
    have hspec := (readCappedDigitNumber_iff_spec bytes maxDigits n).mp h
    have hd := hspec.2.2.1 b hb
    simp [hnd] at hd

theorem readCappedDigitNumber_rejects_overlong (bytes : List UInt8) (maxDigits : Nat)
    (hbad : bytes.length = 0 ∨ bytes.length > maxDigits) :
    readCappedDigitNumber bytes maxDigits = none := by
  cases h : readCappedDigitNumber bytes maxDigits with
  | none => rfl
  | some n =>
    exfalso
    rcases (readCappedDigitNumber_iff_spec bytes maxDigits n).mp h with ⟨h1, h2, _⟩
    omega

theorem readCappedDigitNumber_rejects_attack_classes :
    readCappedDigitNumber [] 9 = none ∧
    readCappedDigitNumber [45, 49] 9 = none ∧                   -- "-1"
    readCappedDigitNumber [43, 49] 9 = none ∧                   -- "+1"
    readCappedDigitNumber [32, 49] 9 = none ∧                   -- " 1"
    readCappedDigitNumber [49, 32] 9 = none ∧                   -- "1 "
    readCappedDigitNumber [48, 120, 49, 48] 9 = none ∧          -- "0x10"
    readCappedDigitNumber [48, 98, 49, 48] 9 = none ∧           -- "0b10"
    readCappedDigitNumber [48, 111, 49, 48] 9 = none ∧          -- "0o10"
    readCappedDigitNumber [49, 0, 50] 9 = none ∧                -- "1\x002"
    readCappedDigitNumber [49, 48, 48, 48, 48, 48, 48, 48, 48, 48] 9 = none ∧ -- "1000000000"
    readCappedDigitNumber [57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56] 19 = none := by
  decide

private theorem digitsValueNat_canonical_inj_same_len :
    ∀ (n : Nat) (xs ys : List UInt8),
      xs.length = n → ys.length = n →
      (∀ x ∈ xs, isAsciiDigit x = true) →
      (∀ y ∈ ys, isAsciiDigit y = true) →
      digitsValueNat xs = digitsValueNat ys →
      xs = ys
  | 0, [], [], _, _, _, _, _ => rfl
  | 0, _ :: _, _, hx, _, _, _, _ => by simp at hx
  | 0, _, _ :: _, _, hy, _, _, _ => by simp at hy
  | n + 1, [], _, hx, _, _, _, _ => by simp at hx
  | n + 1, _, [], _, hy, _, _, _ => by simp at hy
  | n + 1, x :: xs, y :: ys, hx, hy, hdx, hdy, heq => by
    simp only [List.length_cons] at hx hy
    have hxsLen : xs.length = n := by omega
    have hysLen : ys.length = n := by omega
    have hxDig : isAsciiDigit x = true := hdx x (by simp)
    have hyDig : isAsciiDigit y = true := hdy y (by simp)
    have hxsDig : ∀ a ∈ xs, isAsciiDigit a = true := fun a ha => hdx a (by simp [ha])
    have hysDig : ∀ a ∈ ys, isAsciiDigit a = true := fun a ha => hdy a (by simp [ha])
    have hxsLt : digitsValueNat xs < 10 ^ n := by
      rw [← hxsLen]; exact digitsValueNat_lt_pow10 xs hxsDig
    have hysLt : digitsValueNat ys < 10 ^ n := by
      rw [← hysLen]; exact digitsValueNat_lt_pow10 ys hysDig
    unfold digitsValueNat at heq
    rw [hxsLen, hysLen] at heq
    have hdxNat : x.toNat - 48 = y.toNat - 48 := by
      by_cases hlt : x.toNat - 48 < y.toNat - 48
      · have hle : (x.toNat - 48) + 1 ≤ y.toNat - 48 := hlt
        have hmul : ((x.toNat - 48) + 1) * 10 ^ n ≤ (y.toNat - 48) * 10 ^ n :=
          Nat.mul_le_mul_right (10 ^ n) hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · by_cases hgt : y.toNat - 48 < x.toNat - 48
        · have hle : (y.toNat - 48) + 1 ≤ x.toNat - 48 := hgt
          have hmul : ((y.toNat - 48) + 1) * 10 ^ n ≤ (x.toNat - 48) * 10 ^ n :=
            Nat.mul_le_mul_right (10 ^ n) hle
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · omega
    rw [isAsciiDigit_iff] at hxDig hyDig
    have hxy : x = y := UInt8.toNat_inj.mp (by omega)
    have htailVal : digitsValueNat xs = digitsValueNat ys := by
      rw [hdxNat] at heq
      omega
    have htailEq := digitsValueNat_canonical_inj_same_len n xs ys hxsLen hysLen hxsDig hysDig htailVal
    rw [hxy, htailEq]

theorem readCappedDigitNumber_canonical_injective
    (b1 b2 : List UInt8) (m1 m2 : Nat) (n : Int)
    (hc1 : IsCanonicalDigitBytes b1) (hc2 : IsCanonicalDigitBytes b2)
    (h1 : readCappedDigitNumber b1 m1 = some n)
    (h2 : readCappedDigitNumber b2 m2 = some n) :
    b1 = b2 := by
  have hs1 := (readCappedDigitNumber_iff_spec b1 m1 n).mp h1
  have hs2 := (readCappedDigitNumber_iff_spec b2 m2 n).mp h2
  rcases hs1 with ⟨_, _, hdig1, _, _, hv1⟩
  rcases hs2 with ⟨_, _, hdig2, _, _, hv2⟩
  have hval : digitsValueNat b1 = digitsValueNat b2 := by
    rw [hv1] at hv2
    exact Int.ofNat.inj hv2
  rcases hc1 with rfl | ⟨x, xs, rfl, hxd, hxne, hxsd⟩
  · rcases hc2 with rfl | ⟨y, ys, rfl, hyd, hyne, hysd⟩
    · rfl
    · exfalso
      simp only [digitsValueNat, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hval
      have h48 : (48 : UInt8).toNat = 48 := rfl
      rw [h48, Nat.sub_self] at hval
      rw [isAsciiDigit_iff] at hyd
      have hyPos : 1 ≤ y.toNat - 48 := by
        have : y.toNat ≠ 48 := fun heq => hyne (UInt8.toNat_inj.mp (by simpa [h48] using heq))
        omega
      have hpow : 1 ≤ 10 ^ ys.length := Nat.pow_pos (by omega)
      have hge : 1 ≤ (y.toNat - 48) * 10 ^ ys.length := Nat.mul_pos hyPos hpow
      omega
  · rcases hc2 with rfl | ⟨y, ys, rfl, hyd, hyne, hysd⟩
    · exfalso
      simp only [digitsValueNat, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hval
      have h48 : (48 : UInt8).toNat = 48 := rfl
      rw [h48, Nat.sub_self] at hval
      rw [isAsciiDigit_iff] at hxd
      have hxPos : 1 ≤ x.toNat - 48 := by
        have : x.toNat ≠ 48 := fun heq => hxne (UInt8.toNat_inj.mp (by simpa [h48] using heq))
        omega
      have hpow : 1 ≤ 10 ^ xs.length := Nat.pow_pos (by omega)
      have hge : 1 ≤ (x.toNat - 48) * 10 ^ xs.length := Nat.mul_pos hxPos hpow
      omega
    · have hlenEq : (x :: xs).length = (y :: ys).length := by
        have h48 : (48 : UInt8).toNat = 48 := rfl
        rw [isAsciiDigit_iff] at hxd hyd
        have hxPos : 1 ≤ x.toNat - 48 := by
          have : x.toNat ≠ 48 := fun heq => hxne (UInt8.toNat_inj.mp (by simpa [h48] using heq))
          omega
        have hyPos : 1 ≤ y.toNat - 48 := by
          have : y.toNat ≠ 48 := fun heq => hyne (UInt8.toNat_inj.mp (by simpa [h48] using heq))
          omega
        by_cases hlt : (x :: xs).length < (y :: ys).length
        · exfalso
          have hxsLt : digitsValueNat (x :: xs) < 10 ^ (x :: xs).length :=
            digitsValueNat_lt_pow10 (x :: xs) hdig1
          have hpow1 : 10 ^ (x :: xs).length ≤ 10 ^ ys.length := by
            apply Nat.pow_le_pow_right (by omega)
            simp only [List.length_cons] at hlt ⊢
            omega
          have hyGe : 10 ^ ys.length ≤ digitsValueNat (y :: ys) := by
            unfold digitsValueNat
            have h1 : 10 ^ ys.length ≤ (y.toNat - 48) * 10 ^ ys.length :=
              Nat.le_mul_of_pos_left (10 ^ ys.length) hyPos
            omega
          have hcontra : digitsValueNat (x :: xs) < digitsValueNat (y :: ys) :=
            Nat.lt_of_lt_of_le hxsLt (Nat.le_trans hpow1 hyGe)
          omega
        · by_cases hgt : (y :: ys).length < (x :: xs).length
          · exfalso
            have hysLt : digitsValueNat (y :: ys) < 10 ^ (y :: ys).length :=
              digitsValueNat_lt_pow10 (y :: ys) hdig2
            have hpow1 : 10 ^ (y :: ys).length ≤ 10 ^ xs.length := by
              apply Nat.pow_le_pow_right (by omega)
              simp only [List.length_cons] at hgt ⊢
              omega
            have hxGe : 10 ^ xs.length ≤ digitsValueNat (x :: xs) := by
              unfold digitsValueNat
              have h1 : 10 ^ xs.length ≤ (x.toNat - 48) * 10 ^ xs.length :=
                Nat.le_mul_of_pos_left (10 ^ xs.length) hxPos
              omega
            have hcontra : digitsValueNat (y :: ys) < digitsValueNat (x :: xs) :=
              Nat.lt_of_lt_of_le hysLt (Nat.le_trans hpow1 hxGe)
            omega
          · omega
      exact digitsValueNat_canonical_inj_same_len (x :: xs).length (x :: xs) (y :: ys) rfl hlenEq.symm hdig1 hdig2 hval

theorem readCappedDigitNumber_leading_zero_equiv
    (bytes : List UInt8) (maxDigits : Nat) (n : Int)
    (hlen : bytes.length < maxDigits) (_hmax : maxDigits ≤ 18)
    (hspec : readCappedDigitNumber bytes maxDigits = some n) :
    (48 :: bytes) ≠ bytes ∧
    readCappedDigitNumber (48 :: bytes) maxDigits = some n := by
  constructor
  · intro heq
    have hl := congrArg List.length heq
    simp at hl
  · have hs := (readCappedDigitNumber_iff_spec bytes maxDigits n).mp hspec
    rcases hs with ⟨_, _, hdig, hnn, hle, hval⟩
    rw [readCappedDigitNumber_iff_spec]
    refine ⟨by simp, by simp; omega, ?_, hnn, hle, ?_⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · decide
      · exact hdig b hmem
    · unfold digitsValueNat
      have h48 : (48 : UInt8).toNat - 48 = 0 := rfl
      rw [h48, Nat.zero_mul, Nat.zero_add]
      exact hval

-- --- 7c. Theorems for readDeadlineNumber (3 theorems) ---

theorem readDeadlineNumber_iff_spec (bytes : List UInt8) (n : Int) :
    readDeadlineNumber bytes = some n ↔ DeadlineNumberSpec bytes n := by
  unfold readDeadlineNumber DeadlineNumberSpec
  rw [readCappedDigitNumber_iff_spec bytes deadlineMaxDigits n]
  constructor
  · rintro ⟨h1, h2, hdig, _, _, hval⟩
    exact ⟨h1, h2, hdig, hval⟩
  · rintro ⟨h1, h2, hdig, hval⟩
    have hlt : digitsValueNat bytes < 10 ^ bytes.length := digitsValueNat_lt_pow10 bytes hdig
    have hpow : 10 ^ bytes.length ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) h2
    have hmax : 10 ^ 18 ≤ int64MaxNat := by decide
    have hleNat : digitsValueNat bytes ≤ int64MaxNat := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hpow)) hmax
    have hnn : (0 : Int) ≤ n := by
      rw [hval]; exact Int.natCast_nonneg _
    have hle : n ≤ int64Max := by
      rw [hval]; exact Int.ofNat_le.mpr hleNat
    exact ⟨h1, h2, hdig, hnn, hle, hval⟩

theorem readDeadlineNumber_range (bytes : List UInt8) (n : Int) :
    readDeadlineNumber bytes = some n →
      0 ≤ n ∧ n ≤ 999999999999999999 ∧ n < int64Max := by
  intro h
  have hb := readCappedDigitNumber_bounds_le18 bytes 18 (by omega) n h
  have hpow : Int.ofNat (10 ^ 18) = 1000000000000000000 := by decide
  have hint : (999999999999999999 : Int) < int64Max := by decide
  rw [hpow] at hb
  omega

theorem readDeadlineNumber_rejects_long_or_delimiters (bytes : List UInt8) :
    (bytes.length ≥ 19 ∨ (58 : UInt8) ∈ bytes ∨ (45 : UInt8) ∈ bytes) →
      readDeadlineNumber bytes = none := by
  intro hbad
  cases hres : readDeadlineNumber bytes with
  | none => rfl
  | some n =>
    exfalso
    have hs := (readDeadlineNumber_iff_spec bytes n).mp hres
    rcases hs with ⟨_, hlen, hdig, _⟩
    rcases hbad with h19 | hcol | hneg
    · omega
    · have hc := hdig 58 hcol
      simp [isAsciiDigit] at hc
    · have hn := hdig 45 hneg
      simp [isAsciiDigit] at hn

-- --- 7d. Theorems for readOneParameterSegment (4 theorems) ---

theorem readOneParameterSegment_ok_iff (seg : List UInt8) (p p' : Argon2Parameters) :
    readOneParameterSegment seg p = .ok p' ↔
      ∃ param n, ValidParameterSegmentSpec seg param n ∧ p' = updateArgon2Parameter p param n := by
  unfold readOneParameterSegment ValidParameterSegmentSpec
  constructor
  · intro h
    cases heq : indexOfByte 61 seg with
    | none => simp [heq] at h
    | some eqIdx =>
      simp only [heq] at h
      have hidx := (indexOfByte_some_iff 61 seg eqIdx).mp heq
      rcases hidx with ⟨pre, post, hseg, hnot, rfl⟩
      have htake : seg.take pre.length = pre := by simp [hseg]
      have hdrop : seg.drop (pre.length + 1) = post := by simp [hseg]
      rw [htake, hdrop] at h
      cases hlook : lookupArgon2Parameter pre with
      | none => simp [hlook] at h
      | some param =>
        simp only [hlook] at h
        cases hnum : readCappedDigitNumber post paramMaxDigits with
        | none => simp [hnum] at h
        | some num =>
          simp only [hnum, Except.ok.injEq] at h
          have hkey : pre = param.keyBytes := by
            unfold lookupArgon2Parameter at hlook
            split at hlook
            · rename_i heq1; simp only [Option.some.injEq] at hlook; subst hlook; exact by simpa using heq1
            · split at hlook
              · rename_i heq2; simp only [Option.some.injEq] at hlook; subst hlook; exact by simpa using heq2
              · split at hlook
                · rename_i heq3; simp only [Option.some.injEq] at hlook; subst hlook; exact by simpa using heq3
                · simp at hlook
          have hspec := (readCappedDigitNumber_iff_spec post paramMaxDigits num).mp hnum
          refine ⟨param, num, ⟨post, ?_, hspec⟩, h.symm⟩
          rw [← hkey]
          simpa [List.append_assoc] using hseg
  · rintro ⟨param, n, ⟨valBytes, hseg, hspec⟩, rfl⟩
    have hnot : (61 : UInt8) ∉ param.keyBytes := by
      cases param <;> decide
    have heq : indexOfByte 61 seg = some param.keyBytes.length := by
      rw [indexOfByte_some_iff]
      refine ⟨param.keyBytes, valBytes, ?_, hnot, rfl⟩
      simpa [List.append_assoc] using hseg
    have htake : seg.take param.keyBytes.length = param.keyBytes := by
      rw [hseg]
      simp [List.append_assoc]
    have hdrop : seg.drop (param.keyBytes.length + 1) = valBytes := by
      rw [hseg]
      simp [List.append_assoc]
    have hlook : lookupArgon2Parameter param.keyBytes = some param := by
      cases param <;> decide
    have hnum : readCappedDigitNumber valBytes paramMaxDigits = some n :=
      (readCappedDigitNumber_iff_spec valBytes paramMaxDigits n).mpr hspec
    simp [heq, htake, hdrop, hlook, hnum]

theorem readOneParameterSegment_error_missingSeparator (seg : List UInt8) (p : Argon2Parameters) :
    readOneParameterSegment seg p = .error .missingSeparator ↔ (61 : UInt8) ∉ seg := by
  unfold readOneParameterSegment
  rw [← indexOfByte_none_iff 61 seg]
  cases h : indexOfByte 61 seg with
  | none => simp
  | some eqIdx =>
    simp only []
    cases lookupArgon2Parameter (seg.take eqIdx) with
    | none => simp
    | some _ =>
      cases readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits <;> simp

theorem readOneParameterSegment_frame_isolation
    (seg : List UInt8) (p p' : Argon2Parameters) :
    readOneParameterSegment seg p = .ok p' →
      ∃ param n,
        ValidParameterSegmentSpec seg param n ∧
        0 ≤ n ∧ n ≤ 999999999 ∧
        match param with
        | .memory => p'.memoryKibibytes = n ∧ p'.timeCost = p.timeCost ∧ p'.parallelism = p.parallelism
        | .timeCost => p'.memoryKibibytes = p.memoryKibibytes ∧ p'.timeCost = n ∧ p'.parallelism = p.parallelism
        | .parallelism => p'.memoryKibibytes = p.memoryKibibytes ∧ p'.timeCost = p.timeCost ∧ p'.parallelism = n := by
  intro h
  rcases (readOneParameterSegment_ok_iff seg p p').mp h with ⟨param, n, hspec, rfl⟩
  rcases hspec with ⟨valBytes, hseg, hcap⟩
  have hnum : readCappedDigitNumber valBytes paramMaxDigits = some n :=
    (readCappedDigitNumber_iff_spec valBytes paramMaxDigits n).mpr hcap
  have hb := readCappedDigitNumber_bounds_le18 valBytes paramMaxDigits (by decide) n hnum
  have hpow : Int.ofNat (10 ^ paramMaxDigits) = 1000000000 := by decide
  rw [hpow] at hb
  refine ⟨param, n, ⟨valBytes, hseg, hcap⟩, hb.1, by omega, ?_⟩
  cases param <;> simp [updateArgon2Parameter]

theorem readOneParameterSegment_rejects_extra_eq
    (param : Argon2Parameter) (v1 v2 : List UInt8) (p : Argon2Parameters) :
    readOneParameterSegment (param.keyBytes ++ [61] ++ v1 ++ [61] ++ v2) p = .error .invalidValue := by
  have hnot : (61 : UInt8) ∉ param.keyBytes := by
    cases param <;> decide
  have heq : indexOfByte 61 (param.keyBytes ++ [61] ++ v1 ++ [61] ++ v2) = some param.keyBytes.length := by
    rw [indexOfByte_some_iff]
    refine ⟨param.keyBytes, v1 ++ 61 :: v2, ?_, hnot, rfl⟩
    simp [List.append_assoc]
  have htake : (param.keyBytes ++ [61] ++ v1 ++ [61] ++ v2).take param.keyBytes.length = param.keyBytes := by
    simp [List.append_assoc]
  have hdrop : (param.keyBytes ++ [61] ++ v1 ++ [61] ++ v2).drop (param.keyBytes.length + 1) = v1 ++ 61 :: v2 := by
    simp [List.append_assoc]
  have hlook : lookupArgon2Parameter param.keyBytes = some param := by
    cases param <;> decide
  have hbad : readCappedDigitNumber (v1 ++ 61 :: v2) paramMaxDigits = none := by
    cases h : readCappedDigitNumber (v1 ++ 61 :: v2) paramMaxDigits with
    | none => rfl
    | some n =>
      exfalso
      have hs := (readCappedDigitNumber_iff_spec (v1 ++ 61 :: v2) paramMaxDigits n).mp h
      have h61 := hs.2.2.1 61 (by simp)
      simp [isAsciiDigit] at h61
  unfold readOneParameterSegment
  rw [heq]
  simp only []
  rw [htake, hdrop, hlook]
  simp only []
  rw [hbad]

-- --- 7e. Theorems for readArgon2Parameters & checkArgon2Parameters (6 theorems) ---

private theorem readArgon2ParametersLoop_flags_aux
    (segs : List (List UInt8)) (st : Argon2ParametersDetailed) :
    ((readArgon2ParametersLoop segs st).unknownSegmentSeen = true ↔
      (st.unknownSegmentSeen = true ∨ ∃ seg ∈ segs, ∀ p, readOneParameterSegment seg p = .error .missingSeparator)) ∧
    ((readArgon2ParametersLoop segs st).unknownNameSeen = true ↔
      (st.unknownNameSeen = true ∨ ∃ seg ∈ segs, ∀ p, readOneParameterSegment seg p = .error .unknownParameter)) ∧
    ((readArgon2ParametersLoop segs st).knownValueWasInvalid = true ↔
      (st.knownValueWasInvalid = true ∨ ∃ seg ∈ segs, ∀ p, readOneParameterSegment seg p = .error .invalidValue)) := by
  induction segs generalizing st with
  | nil => simp [readArgon2ParametersLoop]
  | cons seg rest ih =>
    unfold readArgon2ParametersLoop
    have hindep : ∀ e p1 p2,
        readOneParameterSegment seg p1 = .error e →
        readOneParameterSegment seg p2 = .error e := by
      intro e p1 p2 h1
      unfold readOneParameterSegment at h1 ⊢
      cases hidx : indexOfByte 61 seg with
      | none => simp [hidx] at h1 ⊢; exact h1
      | some eqIdx =>
        simp only [hidx] at h1 ⊢
        cases hlook : lookupArgon2Parameter (seg.take eqIdx) with
        | none => simp [hlook] at h1 ⊢; exact h1
        | some param =>
          simp only [hlook] at h1 ⊢
          cases hnum : readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits with
          | none => simp [hnum] at h1 ⊢; exact h1
          | some num => simp [hnum] at h1
    cases hseg : readOneParameterSegment seg st.parameters with
    | ok nextP =>
      have hnoterr : ∀ e, ¬ (∀ p, readOneParameterSegment seg p = .error e) := by
        intro e hall
        have := hall st.parameters
        rw [hseg] at this
        simp at this
      rcases ih { st with parameters := nextP } with ⟨ih1, ih2, ih3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [ih1]; simp [hnoterr .missingSeparator]
      · rw [ih2]; simp [hnoterr .unknownParameter]
      · rw [ih3]; simp [hnoterr .invalidValue]
    | error e =>
      have hall := hindep e st.parameters
      cases e with
      | missingSeparator =>
        rcases ih { st with unknownSegmentSeen := true } with ⟨ih1, ih2, ih3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [ih1]; simp only [true_or, true_iff]; right; exact ⟨seg, by simp, fun p => hall p hseg⟩
        · rw [ih2]
          have hne : ¬ (∀ p, readOneParameterSegment seg p = .error .unknownParameter) := by
            intro h; have := h st.parameters; rw [hseg] at this; simp at this
          simp [hne]
        · rw [ih3]
          have hne : ¬ (∀ p, readOneParameterSegment seg p = .error .invalidValue) := by
            intro h; have := h st.parameters; rw [hseg] at this; simp at this
          simp [hne]
      | unknownParameter =>
        rcases ih { st with unknownNameSeen := true } with ⟨ih1, ih2, ih3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [ih1]
          have hne : ¬ (∀ p, readOneParameterSegment seg p = .error .missingSeparator) := by
            intro h; have := h st.parameters; rw [hseg] at this; simp at this
          simp [hne]
        · rw [ih2]; simp only [true_or, true_iff]; right; exact ⟨seg, by simp, fun p => hall p hseg⟩
        · rw [ih3]
          have hne : ¬ (∀ p, readOneParameterSegment seg p = .error .invalidValue) := by
            intro h; have := h st.parameters; rw [hseg] at this; simp at this
          simp [hne]
      | invalidValue =>
        rcases ih { st with knownValueWasInvalid := true } with ⟨ih1, ih2, ih3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [ih1]
          have hne : ¬ (∀ p, readOneParameterSegment seg p = .error .missingSeparator) := by
            intro h; have := h st.parameters; rw [hseg] at this; simp at this
          simp [hne]
        · rw [ih2]
          have hne : ¬ (∀ p, readOneParameterSegment seg p = .error .unknownParameter) := by
            intro h; have := h st.parameters; rw [hseg] at this; simp at this
          simp [hne]
        · rw [ih3]; simp only [true_or, true_iff]; right; exact ⟨seg, by simp, fun p => hall p hseg⟩

theorem readArgon2Parameters_flags_iff (span : List UInt8) :
    let d := readArgon2Parameters span
    (d.unknownSegmentSeen = true ↔
      ∃ seg ∈ splitAllByte 44 span, (61 : UInt8) ∉ seg) ∧
    (d.unknownNameSeen = true ↔
      ∃ seg ∈ splitAllByte 44 span, ∃ eqIdx, indexOfByte 61 seg = some eqIdx ∧
        lookupArgon2Parameter (seg.take eqIdx) = none) ∧
    (d.knownValueWasInvalid = true ↔
      ∃ seg ∈ splitAllByte 44 span, ∃ eqIdx param, indexOfByte 61 seg = some eqIdx ∧
        lookupArgon2Parameter (seg.take eqIdx) = some param ∧
        readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits = none) := by
  unfold readArgon2Parameters
  have haux := readArgon2ParametersLoop_flags_aux (splitAllByte 44 span)
    { parameters := Argon2Parameters.default, knownValueWasInvalid := false, unknownSegmentSeen := false, unknownNameSeen := false }
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [haux.1]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨seg, hmem, hall⟩
      have herr := hall Argon2Parameters.default
      unfold readOneParameterSegment at herr
      cases hidx : indexOfByte 61 seg with
      | none => exact ⟨seg, hmem, (indexOfByte_none_iff 61 seg).mp hidx⟩
      | some eqIdx =>
        simp only [hidx] at herr
        cases hlook : lookupArgon2Parameter (seg.take eqIdx) <;> simp [hlook] at herr
        cases hnum : readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits <;> simp [hnum] at herr
    · rintro ⟨seg, hmem, hnot⟩
      refine ⟨seg, hmem, fun p => ?_⟩
      unfold readOneParameterSegment
      rw [(indexOfByte_none_iff 61 seg).mpr hnot]
  · rw [haux.2.1]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨seg, hmem, hall⟩
      have herr := hall Argon2Parameters.default
      unfold readOneParameterSegment at herr
      cases hidx : indexOfByte 61 seg with
      | none => simp [hidx] at herr
      | some eqIdx =>
        simp only [hidx] at herr
        cases hlook : lookupArgon2Parameter (seg.take eqIdx) with
        | none => exact ⟨seg, hmem, eqIdx, hidx, hlook⟩
        | some param =>
          simp only [hlook] at herr
          cases hnum : readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits <;> simp [hnum] at herr
    · rintro ⟨seg, hmem, eqIdx, hidx, hlook⟩
      refine ⟨seg, hmem, fun p => ?_⟩
      unfold readOneParameterSegment
      simp [hidx, hlook]
  · rw [haux.2.2]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨seg, hmem, hall⟩
      have herr := hall Argon2Parameters.default
      unfold readOneParameterSegment at herr
      cases hidx : indexOfByte 61 seg with
      | none => simp [hidx] at herr
      | some eqIdx =>
        simp only [hidx] at herr
        cases hlook : lookupArgon2Parameter (seg.take eqIdx) with
        | none => simp [hlook] at herr
        | some param =>
          simp only [hlook] at herr
          cases hnum : readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits with
          | none => exact ⟨seg, hmem, eqIdx, param, hidx, hlook, hnum⟩
          | some _ => simp [hnum] at herr
    · rintro ⟨seg, hmem, eqIdx, param, hidx, hlook, hnum⟩
      refine ⟨seg, hmem, fun p => ?_⟩
      unfold readOneParameterSegment
      simp [hidx, hlook, hnum]

theorem checkArgon2Parameters_ok_iff (span : List UInt8) :
    (checkArgon2Parameters span).raisedFlag = false ↔
      ∀ seg ∈ splitAllByte 44 span, ∃ param n, ValidParameterSegmentSpec seg param n := by
  have hflags := readArgon2Parameters_flags_iff span
  dsimp only at hflags
  unfold checkArgon2Parameters
  constructor
  · intro hfalse seg hmem
    have hf1 : (readArgon2Parameters span).unknownSegmentSeen = false := by
      cases hx : (readArgon2Parameters span).unknownSegmentSeen <;> simp_all
    have hf2 : (readArgon2Parameters span).unknownNameSeen = false := by
      cases hx : (readArgon2Parameters span).unknownNameSeen <;> simp_all
    have hf3 : (readArgon2Parameters span).knownValueWasInvalid = false := by
      cases hx : (readArgon2Parameters span).knownValueWasInvalid <;> simp_all
    have hnot61 : ¬ ((61 : UInt8) ∉ seg) := fun hc => by
      have := hflags.1.mpr ⟨seg, hmem, hc⟩; rw [hf1] at this; simp at this
    have hhas61 : ∃ eqIdx, indexOfByte 61 seg = some eqIdx := by
      cases hidx : indexOfByte 61 seg with
      | none => exfalso; exact hnot61 ((indexOfByte_none_iff 61 seg).mp hidx)
      | some eqIdx => exact ⟨eqIdx, rfl⟩
    rcases hhas61 with ⟨eqIdx, heq⟩
    have hlook : ∃ param, lookupArgon2Parameter (seg.take eqIdx) = some param := by
      cases hl : lookupArgon2Parameter (seg.take eqIdx) with
      | none =>
        exfalso
        have := hflags.2.1.mpr ⟨seg, hmem, eqIdx, heq, hl⟩
        rw [hf2] at this; simp at this
      | some param => exact ⟨param, rfl⟩
    rcases hlook with ⟨param, hl⟩
    have hnum : ∃ n, readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits = some n := by
      cases hn : readCappedDigitNumber (seg.drop (eqIdx + 1)) paramMaxDigits with
      | none =>
        exfalso
        have := hflags.2.2.mpr ⟨seg, hmem, eqIdx, param, heq, hl, hn⟩
        rw [hf3] at this; simp at this
      | some n => exact ⟨n, rfl⟩
    rcases hnum with ⟨n, hn⟩
    have hok : readOneParameterSegment seg Argon2Parameters.default =
        .ok (updateArgon2Parameter Argon2Parameters.default param n) := by
      unfold readOneParameterSegment
      simp [heq, hl, hn]
    have hvs : ValidParameterSegmentSpec seg param n := by
      have hsub := (readOneParameterSegment_ok_iff seg Argon2Parameters.default _).mp hok
      rcases hsub with ⟨param', n', ⟨vb, hseg, hspec⟩, hup⟩
      have hnot61_p : (61 : UInt8) ∉ param'.keyBytes := by cases param' <;> decide
      have heqIdx : indexOfByte 61 seg = some param'.keyBytes.length := by
        rw [hseg, show param'.keyBytes ++ [61] ++ vb = param'.keyBytes ++ 61 :: vb by simp [List.append_assoc]]
        rw [indexOfByte_some_iff]
        exact ⟨param'.keyBytes, vb, rfl, hnot61_p, rfl⟩
      rw [heq] at heqIdx
      injection heqIdx with hlenEq
      have htakeEq : seg.take eqIdx = param'.keyBytes := by
        rw [hseg, hlenEq, show param'.keyBytes ++ [61] ++ vb = param'.keyBytes ++ 61 :: vb by simp [List.append_assoc]]
        simp
      rw [htakeEq] at hl
      have hp' : param' = param := by
        cases param' <;> cases param <;> simp [lookupArgon2Parameter, Argon2Parameter.keyBytes] at hl <;> rfl
      subst hp'
      have hdropEq : seg.drop (eqIdx + 1) = vb := by
        rw [hseg, hlenEq, show param'.keyBytes ++ [61] ++ vb = param'.keyBytes ++ 61 :: vb by simp [List.append_assoc]]
        simp
      rw [hdropEq] at hn
      have hn' : n' = n := by
        have h1 := (readCappedDigitNumber_iff_spec vb paramMaxDigits n').mpr hspec
        rw [h1] at hn
        exact Option.some.inj hn
      subst hn'
      exact ⟨vb, hseg, hspec⟩
    exact ⟨param, n, hvs⟩
  · intro hall
    have hf1 : (readArgon2Parameters span).unknownSegmentSeen = false := by
      cases hx : (readArgon2Parameters span).unknownSegmentSeen with
      | false => rfl
      | true =>
        exfalso
        rcases hflags.1.mp hx with ⟨seg, hmem, hnot⟩
        rcases hall seg hmem with ⟨param, n, valBytes, rfl, _⟩
        exact hnot (by simp)
    have hf2 : (readArgon2Parameters span).unknownNameSeen = false := by
      cases hx : (readArgon2Parameters span).unknownNameSeen with
      | false => rfl
      | true =>
        exfalso
        rcases hflags.2.1.mp hx with ⟨seg, hmem, eqIdx, heq, hl⟩
        rcases hall seg hmem with ⟨param, n, valBytes, hseg, _⟩
        have hok := (readOneParameterSegment_ok_iff seg Argon2Parameters.default _).mpr ⟨param, n, ⟨valBytes, hseg, ‹_›⟩, rfl⟩
        unfold readOneParameterSegment at hok
        simp [heq, hl] at hok
    have hf3 : (readArgon2Parameters span).knownValueWasInvalid = false := by
      cases hx : (readArgon2Parameters span).knownValueWasInvalid with
      | false => rfl
      | true =>
        exfalso
        rcases hflags.2.2.mp hx with ⟨seg, hmem, eqIdx, param', heq, hl, hn⟩
        rcases hall seg hmem with ⟨param, n, valBytes, hseg, hspec⟩
        have hok := (readOneParameterSegment_ok_iff seg Argon2Parameters.default _).mpr ⟨param, n, ⟨valBytes, hseg, hspec⟩, rfl⟩
        unfold readOneParameterSegment at hok
        simp [heq, hl, hn] at hok
    simp [hf1, hf2, hf3]

private def getParamField (p : Argon2Parameters) : Argon2Parameter → Int
  | .memory => p.memoryKibibytes
  | .timeCost => p.timeCost
  | .parallelism => p.parallelism

private theorem getParamField_update_same (p : Argon2Parameters) (param : Argon2Parameter) (n : Int) :
    getParamField (updateArgon2Parameter p param n) param = n := by
  cases param <;> rfl

private theorem getParamField_update_diff (p : Argon2Parameters) (param1 param2 : Argon2Parameter) (n : Int)
    (hne : param1 ≠ param2) :
    getParamField (updateArgon2Parameter p param1 n) param2 = getParamField p param2 := by
  cases param1 <;> cases param2 <;> simp_all [getParamField, updateArgon2Parameter]

private theorem readArgon2ParametersLoop_params_only_eq
    (segs : List (List UInt8)) (st1 st2 : Argon2ParametersDetailed)
    (hp : st1.parameters = st2.parameters) :
    (readArgon2ParametersLoop segs st1).parameters = (readArgon2ParametersLoop segs st2).parameters := by
  induction segs generalizing st1 st2 with
  | nil => exact hp
  | cons s rs ih =>
    unfold readArgon2ParametersLoop
    have h1 : readOneParameterSegment s st1.parameters = readOneParameterSegment s st2.parameters := by rw [hp]
    rw [h1]
    cases readOneParameterSegment s st2.parameters with
    | ok np => exact ih { st1 with parameters := np } { st2 with parameters := np } rfl
    | error e2 =>
      cases e2 <;> dsimp only
      · exact ih { st1 with unknownSegmentSeen := true } { st2 with unknownSegmentSeen := true } hp
      · exact ih { st1 with unknownNameSeen := true } { st2 with unknownNameSeen := true } hp
      · exact ih { st1 with knownValueWasInvalid := true } { st2 with knownValueWasInvalid := true } hp

private theorem readArgon2ParametersLoop_params_spec
    (segs : List (List UInt8)) (st : Argon2ParametersDetailed) (param : Argon2Parameter) :
    LastValidSegmentSpec segs param (getParamField st.parameters param)
      (getParamField (readArgon2ParametersLoop segs st).parameters param) := by
  induction segs generalizing st with
  | nil =>
    left
    exact ⟨rfl, fun _ h => by simp at h⟩
  | cons seg rest ih =>
    unfold readArgon2ParametersLoop
    cases hseg : readOneParameterSegment seg st.parameters with
    | error e =>
      have hloop : (match e with
          | .missingSeparator => readArgon2ParametersLoop rest { st with unknownSegmentSeen := true }
          | .unknownParameter => readArgon2ParametersLoop rest { st with unknownNameSeen := true }
          | .invalidValue => readArgon2ParametersLoop rest { st with knownValueWasInvalid := true }).parameters =
          (readArgon2ParametersLoop rest st).parameters := by
        cases e <;> exact readArgon2ParametersLoop_params_only_eq rest _ st rfl
      have hnot : ∀ n, ¬ ValidParameterSegmentSpec seg param n := by
        intro n hvs
        have hok := (readOneParameterSegment_ok_iff seg st.parameters (updateArgon2Parameter st.parameters param n)).mpr
          ⟨param, n, hvs, rfl⟩
        rw [hseg] at hok
        simp at hok
      have ihRest := ih st
      cases e <;> dsimp only
      all_goals
        rw [hloop]
        rcases ihRest with ⟨hval, hnone⟩ | ⟨front, s, back, hsplit, hs, hback⟩
        · left
          refine ⟨hval, fun s' hs' => ?_⟩
          simp only [List.mem_cons] at hs'
          rcases hs' with rfl | hrest
          · exact hnot
          · exact hnone s' hrest
        · right
          exact ⟨seg :: front, s, back, by simp [hsplit], hs, hback⟩
    | ok nextP =>
      have ihRest := ih { st with parameters := nextP }
      have hok := (readOneParameterSegment_ok_iff seg st.parameters nextP).mp hseg
      rcases hok with ⟨param', n', hvs', rfl⟩
      by_cases heq : param' = param
      · subst heq
        rcases ihRest with ⟨hval, hnone⟩ | ⟨front, s, back, hsplit, hs, hback⟩
        · right
          refine ⟨[], seg, rest, rfl, ?_, hnone⟩
          rw [hval, getParamField_update_same]
          exact hvs'
        · right
          exact ⟨seg :: front, s, back, by simp [hsplit], hs, hback⟩
      · have hsame : getParamField (updateArgon2Parameter st.parameters param' n') param =
            getParamField st.parameters param :=
          getParamField_update_diff st.parameters param' param n' heq
        have hnot : ∀ n, ¬ ValidParameterSegmentSpec seg param n := by
          intro n hvs
          have hok2 := (readOneParameterSegment_ok_iff seg st.parameters (updateArgon2Parameter st.parameters param n)).mpr
            ⟨param, n, hvs, rfl⟩
          rw [hseg] at hok2
          simp only [Except.ok.injEq] at hok2
          rcases hvs' with ⟨vb1, hseg1, _⟩
          rcases hvs with ⟨vb2, hseg2, _⟩
          have h12 := hseg1.symm.trans hseg2
          have hnot61_1 : (61 : UInt8) ∉ param'.keyBytes := by cases param' <;> decide
          have hnot61_2 : (61 : UInt8) ∉ param.keyBytes := by cases param <;> decide
          have hsp := congrArg (splitAllByte 61) h12
          rw [show param'.keyBytes ++ [61] ++ vb1 = param'.keyBytes ++ 61 :: vb1 by simp [List.append_assoc]] at hsp
          rw [show param.keyBytes ++ [61] ++ vb2 = param.keyBytes ++ 61 :: vb2 by simp [List.append_assoc]] at hsp
          rw [splitAllByte_append_sep 61 _ _ hnot61_1, splitAllByte_append_sep 61 _ _ hnot61_2] at hsp
          simp only [List.cons.injEq] at hsp
          cases param' <;> cases param <;> simp [Argon2Parameter.keyBytes] at hsp heq
        rcases ihRest with ⟨hval, hnone⟩ | ⟨front, s, back, hsplit, hs, hback⟩
        · left
          refine ⟨by rw [hval, hsame], fun s' hs' => ?_⟩
          simp only [List.mem_cons] at hs'
          rcases hs' with rfl | hrest
          · exact hnot
          · exact hnone s' hrest
        · right
          exact ⟨seg :: front, s, back, by simp [hsplit], hs, hback⟩

theorem checkArgon2Parameters_params_spec (span : List UInt8) :
    let p := (checkArgon2Parameters span).parameters
    LastValidSegmentSpec (splitAllByte 44 span) .memory defaultArgon2Memory p.memoryKibibytes ∧
    LastValidSegmentSpec (splitAllByte 44 span) .timeCost defaultArgon2TimeCost p.timeCost ∧
    LastValidSegmentSpec (splitAllByte 44 span) .parallelism defaultArgon2Parallelism p.parallelism := by
  unfold checkArgon2Parameters readArgon2Parameters
  refine ⟨?_, ?_, ?_⟩
  · exact readArgon2ParametersLoop_params_spec (splitAllByte 44 span) _ .memory
  · exact readArgon2ParametersLoop_params_spec (splitAllByte 44 span) _ .timeCost
  · exact readArgon2ParametersLoop_params_spec (splitAllByte 44 span) _ .parallelism

private theorem readArgon2ParametersLoop_bounds
    (segs : List (List UInt8)) (st : Argon2ParametersDetailed)
    (hm : 0 ≤ st.parameters.memoryKibibytes ∧ st.parameters.memoryKibibytes ≤ 999999999)
    (ht : 0 ≤ st.parameters.timeCost ∧ st.parameters.timeCost ≤ 999999999)
    (hp : 0 ≤ st.parameters.parallelism ∧ st.parameters.parallelism ≤ 999999999) :
    let res := readArgon2ParametersLoop segs st
    0 ≤ res.parameters.memoryKibibytes ∧ res.parameters.memoryKibibytes ≤ 999999999 ∧
    0 ≤ res.parameters.timeCost ∧ res.parameters.timeCost ≤ 999999999 ∧
    0 ≤ res.parameters.parallelism ∧ res.parameters.parallelism ≤ 999999999 := by
  induction segs generalizing st with
  | nil => exact ⟨hm.1, hm.2, ht.1, ht.2, hp.1, hp.2⟩
  | cons seg rest ih =>
    unfold readArgon2ParametersLoop
    cases hseg : readOneParameterSegment seg st.parameters with
    | error e =>
      cases e <;> dsimp only
      · exact ih { st with unknownSegmentSeen := true } hm ht hp
      · exact ih { st with unknownNameSeen := true } hm ht hp
      · exact ih { st with knownValueWasInvalid := true } hm ht hp
    | ok nextP =>
      have hfr := readOneParameterSegment_frame_isolation seg st.parameters nextP hseg
      rcases hfr with ⟨param, n, _, hn0, hnMax, hmatch⟩
      cases param with
      | memory =>
        simp only at hmatch
        apply ih { st with parameters := nextP }
        · exact ⟨by rw [hmatch.1]; exact hn0, by rw [hmatch.1]; exact hnMax⟩
        · rw [hmatch.2.1]; exact ht
        · rw [hmatch.2.2]; exact hp
      | timeCost =>
        simp only at hmatch
        apply ih { st with parameters := nextP }
        · rw [hmatch.1]; exact hm
        · exact ⟨by rw [hmatch.2.1]; exact hn0, by rw [hmatch.2.1]; exact hnMax⟩
        · rw [hmatch.2.2]; exact hp
      | parallelism =>
        simp only at hmatch
        apply ih { st with parameters := nextP }
        · rw [hmatch.1]; exact hm
        · rw [hmatch.2.1]; exact ht
        · exact ⟨by rw [hmatch.2.2]; exact hn0, by rw [hmatch.2.2]; exact hnMax⟩

theorem checkArgon2Parameters_bounds (span : List UInt8) :
    let p := (checkArgon2Parameters span).parameters
    0 ≤ p.memoryKibibytes ∧ p.memoryKibibytes ≤ 999999999 ∧
    0 ≤ p.timeCost ∧ p.timeCost ≤ 999999999 ∧
    0 ≤ p.parallelism ∧ p.parallelism ≤ 999999999 := by
  unfold checkArgon2Parameters readArgon2Parameters
  exact readArgon2ParametersLoop_bounds _ _
    (by decide) (by decide) (by decide)

theorem strictPhc_implies_checkArgon2Parameters_ok (span : List UInt8) (p : Argon2Parameters) :
    StrictPhcParametersSpec span p →
      checkArgon2Parameters span = { parameters := p, raisedFlag := false } := by
  rintro ⟨mBytes, tBytes, pBytes, rfl, _, _, _, hm, ht, hp⟩
  have hnot44 : ∀ bs : List UInt8, (∀ b ∈ bs, isAsciiDigit b = true) → (44 : UInt8) ∉ bs := by
    intro bs hdig h44
    have hc := hdig 44 h44
    simp [isAsciiDigit] at hc
  have hm44 : (44 : UInt8) ∉ ([109, 61] ++ mBytes) := by
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · simp at h1
    · exact hnot44 mBytes hm.2.2.1 h2
  have ht44 : (44 : UInt8) ∉ ([116, 61] ++ tBytes) := by
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · simp at h1
    · exact hnot44 tBytes ht.2.2.1 h2
  have hp44 : (44 : UInt8) ∉ ([112, 61] ++ pBytes) := by
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · simp at h1
    · exact hnot44 pBytes hp.2.2.1 h2
  have hsplit :
      splitAllByte 44 ([109, 61] ++ mBytes ++ [44, 116, 61] ++ tBytes ++ [44, 112, 61] ++ pBytes) =
        [[109, 61] ++ mBytes, [116, 61] ++ tBytes, [112, 61] ++ pBytes] := by
    have hre : [109, 61] ++ mBytes ++ [44, 116, 61] ++ tBytes ++ [44, 112, 61] ++ pBytes =
        ([109, 61] ++ mBytes) ++ 44 :: (([116, 61] ++ tBytes) ++ 44 :: ([112, 61] ++ pBytes)) := by
      simp [List.append_assoc]
    rw [hre, splitAllByte_append_sep 44 _ _ hm44, splitAllByte_append_sep 44 _ _ ht44,
        splitAllByte_of_no_sep 44 _ hp44]
  have hseg1 : readOneParameterSegment ([109, 61] ++ mBytes) Argon2Parameters.default =
      .ok (updateArgon2Parameter Argon2Parameters.default .memory p.memoryKibibytes) := by
    rw [readOneParameterSegment_ok_iff]
    exact ⟨.memory, p.memoryKibibytes, ⟨mBytes, rfl, hm⟩, rfl⟩
  have hseg2 : readOneParameterSegment ([116, 61] ++ tBytes)
      (updateArgon2Parameter Argon2Parameters.default .memory p.memoryKibibytes) =
      .ok (updateArgon2Parameter (updateArgon2Parameter Argon2Parameters.default .memory p.memoryKibibytes)
        .timeCost p.timeCost) := by
    rw [readOneParameterSegment_ok_iff]
    exact ⟨.timeCost, p.timeCost, ⟨tBytes, rfl, ht⟩, rfl⟩
  have hseg3 : readOneParameterSegment ([112, 61] ++ pBytes)
      (updateArgon2Parameter (updateArgon2Parameter Argon2Parameters.default .memory p.memoryKibibytes)
        .timeCost p.timeCost) = .ok p := by
    rw [readOneParameterSegment_ok_iff]
    refine ⟨.parallelism, p.parallelism, ⟨pBytes, rfl, hp⟩, ?_⟩
    cases p
    rfl
  unfold checkArgon2Parameters readArgon2Parameters
  rw [hsplit]
  simp only [readArgon2ParametersLoop, hseg1, hseg2, hseg3]
  simp

theorem splitAllByte_append_sep_last (sep : UInt8) :
    ∀ xs : List UInt8, ∃ front, splitAllByte sep (xs ++ [sep]) = front ++ [[]]
  | [] => ⟨[[]], by simp [splitAllByte]⟩
  | b :: bs => by
    rcases splitAllByte_append_sep_last sep bs with ⟨front, hfront⟩
    unfold splitAllByte
    by_cases hb : b == sep
    · have hbe : b = sep := by simpa using hb
      subst hbe
      refine ⟨[] :: front, ?_⟩
      simp [hfront]
    · have hbn : b ≠ sep := by simpa using hb
      have hbf : (b == sep) = false := beq_false_of_ne hbn
      simp only [List.cons_append, hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hfront]
      cases front with
      | nil =>
        exfalso
        have hcnt : 0 < (bs ++ [sep]).count sep := List.count_pos_iff.mpr (by simp)
        have hlen := splitAllByte_length sep (bs ++ [sep])
        rw [hfront] at hlen
        simp at hlen
      | cons f fs => exact ⟨(b :: f) :: fs, rfl⟩

theorem checkArgon2Parameters_rejects_empty_and_trailing_comma (xs : List UInt8) :
    (checkArgon2Parameters []).raisedFlag = true ∧
    (checkArgon2Parameters (xs ++ [44])).raisedFlag = true := by
  constructor
  · decide
  · cases hfalse : (checkArgon2Parameters (xs ++ [44])).raisedFlag with
    | true => rfl
    | false =>
      exfalso
      have hspec := (checkArgon2Parameters_ok_iff (xs ++ [44])).mp hfalse
      rcases splitAllByte_append_sep_last 44 xs with ⟨front, hfront⟩
      have hmem : [] ∈ splitAllByte 44 (xs ++ [44]) := by
        rw [hfront]
        simp
      rcases hspec [] hmem with ⟨param, n, valBytes, hseg, _⟩
      have hlen := congrArg List.length hseg
      simp at hlen

theorem checkArgon2Parameters_permits_missing
    (param : Argon2Parameter) (valBytes : List UInt8) (n : Int)
    (hnot44 : (44 : UInt8) ∉ valBytes)
    (hspec : CappedDigitNumberSpec valBytes paramMaxDigits n) :
    checkArgon2Parameters (param.keyBytes ++ [61] ++ valBytes) =
      { parameters := updateArgon2Parameter Argon2Parameters.default param n, raisedFlag := false } := by
  have hnot44_key : (44 : UInt8) ∉ param.keyBytes := by cases param <;> decide
  have hnot44_seg : (44 : UInt8) ∉ (param.keyBytes ++ [61] ++ valBytes) := by
    intro hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hk | h61) | h2
    · exact hnot44_key hk
    · cases h61
    · exact hnot44 h2
  have hsplit : splitAllByte 44 (param.keyBytes ++ [61] ++ valBytes) = [param.keyBytes ++ [61] ++ valBytes] :=
    splitAllByte_of_no_sep 44 _ hnot44_seg
  have hseg : readOneParameterSegment (param.keyBytes ++ [61] ++ valBytes) Argon2Parameters.default =
      .ok (updateArgon2Parameter Argon2Parameters.default param n) :=
    (readOneParameterSegment_ok_iff _ _ _).mpr ⟨param, n, ⟨valBytes, rfl, hspec⟩, rfl⟩
  unfold checkArgon2Parameters readArgon2Parameters
  rw [hsplit]
  simp only [readArgon2ParametersLoop]
  rw [hseg]
  simp

theorem checkArgon2Parameters_permits_duplicate_last_wins
    (param : Argon2Parameter) (v1 v2 : List UInt8) (n1 n2 : Int)
    (hnot44_1 : (44 : UInt8) ∉ v1) (hnot44_2 : (44 : UInt8) ∉ v2)
    (hs1 : CappedDigitNumberSpec v1 paramMaxDigits n1)
    (hs2 : CappedDigitNumberSpec v2 paramMaxDigits n2) :
    checkArgon2Parameters (param.keyBytes ++ [61] ++ v1 ++ [44] ++ param.keyBytes ++ [61] ++ v2) =
      { parameters := updateArgon2Parameter Argon2Parameters.default param n2, raisedFlag := false } := by
  have hnot44_key : (44 : UInt8) ∉ param.keyBytes := by cases param <;> decide
  have hnot44_seg1 : (44 : UInt8) ∉ (param.keyBytes ++ [61] ++ v1) := by
    intro hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hk | h61) | h2
    · exact hnot44_key hk
    · cases h61
    · exact hnot44_1 h2
  have hnot44_seg2 : (44 : UInt8) ∉ (param.keyBytes ++ [61] ++ v2) := by
    intro hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hk | h61) | h2
    · exact hnot44_key hk
    · cases h61
    · exact hnot44_2 h2
  have hre : param.keyBytes ++ [61] ++ v1 ++ [44] ++ param.keyBytes ++ [61] ++ v2 =
      (param.keyBytes ++ [61] ++ v1) ++ 44 :: (param.keyBytes ++ [61] ++ v2) := by
    simp [List.append_assoc]
  have hsplit : splitAllByte 44 (param.keyBytes ++ [61] ++ v1 ++ [44] ++ param.keyBytes ++ [61] ++ v2) =
      [param.keyBytes ++ [61] ++ v1, param.keyBytes ++ [61] ++ v2] := by
    rw [hre, splitAllByte_append_sep 44 _ _ hnot44_seg1, splitAllByte_of_no_sep 44 _ hnot44_seg2]
  have hseg1 : readOneParameterSegment (param.keyBytes ++ [61] ++ v1) Argon2Parameters.default =
      .ok (updateArgon2Parameter Argon2Parameters.default param n1) :=
    (readOneParameterSegment_ok_iff _ _ _).mpr ⟨param, n1, ⟨v1, rfl, hs1⟩, rfl⟩
  have hseg2 : readOneParameterSegment (param.keyBytes ++ [61] ++ v2)
      (updateArgon2Parameter Argon2Parameters.default param n1) =
      .ok (updateArgon2Parameter Argon2Parameters.default param n2) := by
    rw [readOneParameterSegment_ok_iff]
    refine ⟨param, n2, ⟨v2, rfl, hs2⟩, ?_⟩
    cases param <;> rfl
  unfold checkArgon2Parameters readArgon2Parameters
  rw [hsplit]
  simp only [readArgon2ParametersLoop]
  rw [hseg1]
  simp only []
  rw [hseg2]
  simp

-- --- 7f. Theorems for peelTemporaryEnvelopes (4 theorems) ---

private theorem peelTemporaryEnvelopes_sound_aux (now : Int) :
    ∀ (n : Nat) (stored peeled : List UInt8),
      stored.length ≤ n →
      peelTemporaryEnvelopes now stored = some peeled →
      PeelSpec now stored peeled
  | 0, stored, peeled, hlen, h => by
    have hnil : stored = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold peelTemporaryEnvelopes at h
    have hnot : bytesStartsWith [] temporaryPrefixBytes = false := by decide
    simp only [hnot, Bool.false_eq_true, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact PeelSpec.base [] hnot
  | n + 1, stored, peeled, hlen, h => by
    unfold peelTemporaryEnvelopes at h
    by_cases hpref : bytesStartsWith stored temporaryPrefixBytes
    · simp only [hpref, ↓reduceDIte] at h
      have h1 : ∃ tail, stored = temporaryPrefixBytes ++ tail :=
        (bytesStartsWith_iff stored temporaryPrefixBytes).mp hpref
      rcases h1 with ⟨tail, hstored⟩
      have hdrop : stored.drop temporaryPrefixBytes.length = tail := by simp [hstored]
      rw [hdrop] at h
      split at h
      · simp at h
      · rename_i sepIdx hsep
        have h2 := (indexOfByte_some_iff 58 tail sepIdx).mp hsep
        rcases h2 with ⟨pre, post, htail, hnot58, rfl⟩
        have htake : tail.take pre.length = pre := by simp [htail]
        have hrest : tail.drop (pre.length + 1) = post := by simp [htail]
        rw [htake] at h
        cases hread : readDeadlineNumber pre with
        | none => simp [hread] at h
        | some d =>
          simp only [hread] at h
          by_cases hgt : now > d
          · simp [hgt] at h
          · simp only [hgt, ↓reduceIte, hrest] at h
            have hlenPost : post.length ≤ n := by
              have hlenPref : temporaryPrefixBytes.length = 4 := rfl
              have hl1 : stored.length = 4 + (pre.length + 1 + post.length) := by
                rw [hstored, htail, List.length_append, List.length_append, List.length_cons, hlenPref]
                omega
              omega
            have ih := peelTemporaryEnvelopes_sound_aux now n post peeled hlenPost h
            have hdSpec : DeadlineNumberSpec pre d := (readDeadlineNumber_iff_spec pre d).mp hread
            have hrew : stored = temporaryPrefixBytes ++ pre ++ [58] ++ post := by
              rw [hstored, htail]; simp [List.append_assoc]
            rw [hrew]
            exact PeelSpec.step pre post peeled d hnot58 hdSpec (by omega) ih
    · have hf : bytesStartsWith stored temporaryPrefixBytes = false := by
        cases hb : bytesStartsWith stored temporaryPrefixBytes <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact PeelSpec.base stored hf

theorem peelTemporaryEnvelopes_iff_spec (now : Int) (stored peeled : List UInt8) :
    peelTemporaryEnvelopes now stored = some peeled ↔ PeelSpec now stored peeled := by
  constructor
  · intro h
    exact peelTemporaryEnvelopes_sound_aux now stored.length stored peeled (Nat.le_refl _) h
  · intro hspec
    induction hspec with
    | base stored hnot =>
      unfold peelTemporaryEnvelopes
      simp [hnot]
    | step dBytes rest peeled d hnot58 hdSpec hle _ ih =>
      have hpref : bytesStartsWith (temporaryPrefixBytes ++ dBytes ++ [58] ++ rest) temporaryPrefixBytes = true := by
        rw [bytesStartsWith_iff]
        exact ⟨dBytes ++ [58] ++ rest, by simp [List.append_assoc]⟩
      have hdrop : (temporaryPrefixBytes ++ dBytes ++ [58] ++ rest).drop temporaryPrefixBytes.length =
          dBytes ++ [58] ++ rest := by
        simp [List.append_assoc]
      have hsep : indexOfByte 58 (dBytes ++ [58] ++ rest) = some dBytes.length := by
        rw [indexOfByte_some_iff]
        exact ⟨dBytes, rest, by simp [List.append_assoc], hnot58, rfl⟩
      have htake : (dBytes ++ [58] ++ rest).take dBytes.length = dBytes := by
        simp [List.append_assoc]
      have hrest : (dBytes ++ [58] ++ rest).drop (dBytes.length + 1) = rest := by
        simp [List.append_assoc]
      have hread : readDeadlineNumber dBytes = some d :=
        (readDeadlineNumber_iff_spec dBytes d).mpr hdSpec
      have hngt : ¬ (now > d) := by omega
      unfold peelTemporaryEnvelopes
      simp only [hpref, ↓reduceDIte]
      rw [hdrop, hsep]
      simp only []
      rw [htake, hread]
      simp only []
      simp only [hngt, ↓reduceIte, hrest]
      exact ih

theorem peelTemporaryEnvelopes_postcondition (now : Int) (stored peeled : List UInt8) :
    peelTemporaryEnvelopes now stored = some peeled →
      bytesStartsWith peeled temporaryPrefixBytes = false ∧ peeled.length ≤ stored.length := by
  intro h
  have hs := (peelTemporaryEnvelopes_iff_spec now stored peeled).mp h
  clear h
  induction hs with
  | base s hnot => exact ⟨hnot, Nat.le_refl _⟩
  | step dBytes rest _ _ _ _ _ _ ih =>
    refine ⟨ih.1, ?_⟩
    have hlen : rest.length ≤ (temporaryPrefixBytes ++ dBytes ++ [58] ++ rest).length := by
      simp [List.length_append]
      omega
    exact Nat.le_trans ih.2 hlen

theorem peelTemporaryEnvelopes_monotonic_time (now1 now2 : Int) (stored peeled : List UInt8) :
    now1 ≤ now2 →
    peelTemporaryEnvelopes now2 stored = some peeled →
    peelTemporaryEnvelopes now1 stored = some peeled := by
  intro hle h2
  have hs := (peelTemporaryEnvelopes_iff_spec now2 stored peeled).mp h2
  clear h2
  apply (peelTemporaryEnvelopes_iff_spec now1 stored peeled).mpr
  induction hs with
  | base s hnot => exact PeelSpec.base s hnot
  | step dBytes rest p d hnot58 hdSpec hnow2 _ ih =>
    exact PeelSpec.step dBytes rest p d hnot58 hdSpec (by omega) ih

theorem peelTemporaryEnvelopes_rejects_expired_and_malformed (now : Int) (dBytes rest : List UInt8) (d : Int) :
    ((58 : UInt8) ∉ dBytes → DeadlineNumberSpec dBytes d → d < now →
      peelTemporaryEnvelopes now (temporaryPrefixBytes ++ dBytes ++ [58] ++ rest) = none) ∧
    peelTemporaryEnvelopes now temporaryPrefixBytes = none ∧
    peelTemporaryEnvelopes now [116, 109, 112, 58, 45, 49, 58, 120] = none := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnot58 hdSpec hlt
    have hpref : bytesStartsWith (temporaryPrefixBytes ++ dBytes ++ [58] ++ rest) temporaryPrefixBytes = true := by
      rw [bytesStartsWith_iff]
      exact ⟨dBytes ++ [58] ++ rest, by simp [List.append_assoc]⟩
    have hdrop : (temporaryPrefixBytes ++ dBytes ++ [58] ++ rest).drop temporaryPrefixBytes.length =
        dBytes ++ [58] ++ rest := by
      simp [List.append_assoc]
    have hsep : indexOfByte 58 (dBytes ++ [58] ++ rest) = some dBytes.length := by
      rw [indexOfByte_some_iff]
      exact ⟨dBytes, rest, by simp [List.append_assoc], hnot58, rfl⟩
    have htake : (dBytes ++ [58] ++ rest).take dBytes.length = dBytes := by
      simp [List.append_assoc]
    have hread : readDeadlineNumber dBytes = some d :=
      (readDeadlineNumber_iff_spec dBytes d).mpr hdSpec
    have hgt : now > d := by omega
    unfold peelTemporaryEnvelopes
    simp only [hpref, ↓reduceDIte]
    rw [hdrop, hsep]
    simp only []
    rw [htake, hread]
    simp [hgt]
  · unfold peelTemporaryEnvelopes
    have h1 : bytesStartsWith temporaryPrefixBytes temporaryPrefixBytes = true := by decide
    have h2 : indexOfByte 58 (temporaryPrefixBytes.drop temporaryPrefixBytes.length) = none := by decide
    simp only [h1, ↓reduceDIte]
    rw [h2]
  · unfold peelTemporaryEnvelopes
    have h1 : bytesStartsWith [116, 109, 112, 58, 45, 49, 58, 120] temporaryPrefixBytes = true := by decide
    have h2 : indexOfByte 58 ([116, 109, 112, 58, 45, 49, 58, 120].drop temporaryPrefixBytes.length) = some 2 := by decide
    have h3 : readDeadlineNumber (([116, 109, 112, 58, 45, 49, 58, 120].drop temporaryPrefixBytes.length).take 2) = none := by decide
    simp only [h1, ↓reduceDIte]
    rw [h2]
    simp only []
    rw [h3]

-- --- 7g. Theorems for PasswordPrefix, parsePhcEnvelope, parseLegacyEnvelope, classifyPasswordEnvelope (5 theorems) ---

theorem passwordPrefix_pairwise_disjoint (p1 p2 : PasswordPrefix) (xs : List UInt8) :
    p1 ≠ p2 → ¬ (bytesStartsWith xs p1.textBytes = true ∧ bytesStartsWith xs p2.textBytes = true) := by
  intro hne ⟨h1, h2⟩
  rcases (bytesStartsWith_iff xs p1.textBytes).mp h1 with ⟨r1, hr1⟩
  rcases (bytesStartsWith_iff xs p2.textBytes).mp h2 with ⟨r2, hr2⟩
  have heq : p1.textBytes ++ r1 = p2.textBytes ++ r2 := hr1.symm.trans hr2
  cases p1 <;> cases p2 <;> simp only [ne_eq, not_true_eq_false] at hne <;>
    simp [PasswordPrefix.textBytes, lockedPrefixBytes, temporaryPrefixBytes, resetLinkPrefixBytes, phcHashPrefixBytes] at heq

theorem parsePhcEnvelope_iff_spec (stored : List UInt8) (env : PhcEnvelope) :
    parsePhcEnvelope stored = some env ↔ PhcEnvelopeSpec stored env := by
  unfold parsePhcEnvelope PhcEnvelopeSpec splitToBufferByte
  constructor
  · intro h
    by_cases hcap : (splitAllByte 36 stored).length ≤ 6
    · simp only [hcap, ↓reduceIte] at h
      by_cases hlen : (splitAllByte 36 stored).length = 6
      · simp only [hlen, ↓reduceDIte] at h
        have hjoin : joinByte 36 (splitAllByte 36 stored) = stored := joinByte_splitAllByte 36 stored
        have hnot36 : ∀ seg ∈ splitAllByte 36 stored, (36 : UInt8) ∉ seg :=
          fun seg hs => splitAllByte_mem_not_sep 36 stored seg hs
        have hcount : stored.count 36 = 5 := by
          have hl := splitAllByte_length 36 stored
          omega
        cases hsegs : splitAllByte 36 stored with
        | nil => simp [hsegs] at hlen
        | cons s0 r0 =>
          cases r0 with
          | nil => simp [hsegs] at hlen
          | cons s1 r1 =>
            cases r1 with
            | nil => simp [hsegs] at hlen
            | cons s2 r2 =>
              cases r2 with
              | nil => simp [hsegs] at hlen
              | cons s3 r3 =>
                cases r3 with
                | nil => simp [hsegs] at hlen
                | cons s4 r4 =>
                  cases r4 with
                  | nil => simp [hsegs] at hlen
                  | cons s5 r5 =>
                    cases r5 with
                    | cons _ _ => simp [hsegs] at hlen
                    | nil =>
                      simp only [hsegs, List.getElem_cons_succ, List.getElem_cons_zero] at h
                      by_cases halg : !s0.isEmpty || s1 != legacyAlgorithmBytes || s2 != phcVersionBytes
                      · simp [halg] at h
                      · simp only [halg, Bool.false_eq_true, ↓reduceIte] at h
                        have hs0 : s0 = [] := by
                          simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
                            not_or, Decidable.not_not] at halg
                          cases hs0e : s0 <;> simp_all
                        have hs1 : s1 = legacyAlgorithmBytes := by
                          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at halg
                          exact halg.1.2
                        have hs2 : s2 = phcVersionBytes := by
                          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at halg
                          exact halg.2
                        by_cases hflag : (checkArgon2Parameters s3).raisedFlag
                        · simp [hflag] at h
                        · simp only [hflag, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          have hf : (checkArgon2Parameters s3).raisedFlag = false := by
                            cases hf0 : (checkArgon2Parameters s3).raisedFlag <;> simp_all
                          have hpar := (checkArgon2Parameters_ok_iff s3).mp hf
                          have hpspec := checkArgon2Parameters_params_spec s3
                          have hs3n : (36 : UInt8) ∉ s3 := hnot36 s3 (by simp [hsegs])
                          have hs4n : (36 : UInt8) ∉ s4 := hnot36 s4 (by simp [hsegs])
                          have hs5n : (36 : UInt8) ∉ s5 := hnot36 s5 (by simp [hsegs])
                          rw [hsegs, hs0, hs1, hs2] at hjoin
                          exact ⟨s3, hcount, hjoin, hs3n, hs4n, hs5n, hpar, hpspec.1, hpspec.2.1, hpspec.2.2, rfl⟩
      · simp [hlen] at h
    · simp [hcap] at h
  · rintro ⟨paramSpan, _, hjoin, hn3, hn4, hn5, hpar, hmem, htime, hparl, hbelow⟩
    have hn0 : (36 : UInt8) ∉ ([] : List UInt8) := by decide
    have hn1 : (36 : UInt8) ∉ legacyAlgorithmBytes := by decide
    have hn2 : (36 : UInt8) ∉ phcVersionBytes := by decide
    have hsplit : splitAllByte 36 stored = [[], legacyAlgorithmBytes, phcVersionBytes, paramSpan, env.salt, env.tag] := by
      rw [← hjoin]
      apply splitAllByte_joinByte 36
      · simp
      · intro seg hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hflag : (checkArgon2Parameters paramSpan).raisedFlag = false :=
      (checkArgon2Parameters_ok_iff paramSpan).mpr hpar
    have hpspec := checkArgon2Parameters_params_spec paramSpan
    have lastUnique : ∀ segs param defVal v1 v2,
        LastValidSegmentSpec segs param defVal v1 →
        LastValidSegmentSpec segs param defVal v2 →
        v1 = v2 := by
      intro segs param defVal v1 v2 h1 h2
      rcases h1 with ⟨rfl, hn1⟩ | ⟨f1, s1, b1, heq1, hs1, hb1⟩
      · rcases h2 with ⟨rfl, _⟩ | ⟨_, s2, b2, heq2, hs2, _⟩
        · rfl
        · exfalso
          have hm : s2 ∈ segs := by rw [heq2]; simp
          exact hn1 s2 hm v2 hs2
      · rcases h2 with ⟨_, hn2⟩ | ⟨f2, s2, b2, heq2, hs2, hb2⟩
        · exfalso
          have hm : s1 ∈ segs := by rw [heq1]; simp
          exact hn2 s1 hm v1 hs1
        · have hlenEq : b1.length = b2.length := by
            by_cases hlt : b1.length < b2.length
            · exfalso
              have hdrop1 : (f1 ++ s1 :: b1).drop (f1.length + 1) = b1 := by simp
              have hlen12 : f1.length + 1 + b1.length = f2.length + 1 + b2.length := by
                have hc := congrArg List.length (heq1.symm.trans heq2)
                simp only [List.length_append, List.length_cons] at hc
                omega
              have hs1_in_b2 : s1 ∈ b2 := by
                have h2d := congrArg (List.drop (f2.length + 1)) (heq1.symm.trans heq2)
                have hdrop2 : (f2 ++ s2 :: b2).drop (f2.length + 1) = b2 := by simp
                rw [hdrop2] at h2d
                have : s1 ∈ (f1 ++ s1 :: b1).drop (f2.length + 1) := by
                  have hle : f2.length + 1 ≤ f1.length := by omega
                  rw [List.drop_append_of_le_length hle]
                  simp
                rw [h2d] at this
                exact this
              exact hb2 s1 hs1_in_b2 v1 hs1
            · by_cases hgt : b2.length < b1.length
              · exfalso
                have hlen12 : f1.length + 1 + b1.length = f2.length + 1 + b2.length := by
                  have hc := congrArg List.length (heq1.symm.trans heq2)
                  simp only [List.length_append, List.length_cons] at hc
                  omega
                have hs2_in_b1 : s2 ∈ b1 := by
                  have h1d := congrArg (List.drop (f1.length + 1)) (heq2.symm.trans heq1)
                  have hdrop1 : (f1 ++ s1 :: b1).drop (f1.length + 1) = b1 := by simp
                  rw [hdrop1] at h1d
                  have : s2 ∈ (f2 ++ s2 :: b2).drop (f1.length + 1) := by
                    have hle : f1.length + 1 ≤ f2.length := by omega
                    rw [List.drop_append_of_le_length hle]
                    simp
                  rw [h1d] at this
                  exact this
                exact hb1 s2 hs2_in_b1 v2 hs2
              · omega
          have heqLen : f1.length = f2.length := by
            have hc := congrArg List.length (heq1.symm.trans heq2)
            simp only [List.length_append, List.length_cons] at hc
            omega
          have htake := congrArg (List.take (f1.length + 1)) (heq1.symm.trans heq2)
          have ht1 : (f1 ++ s1 :: b1).take (f1.length + 1) = f1 ++ [s1] := by
            rw [show f1 ++ s1 :: b1 = (f1 ++ [s1]) ++ b1 by simp [List.append_assoc]]
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          have ht2 : (f2 ++ s2 :: b2).take (f1.length + 1) = f2 ++ [s2] := by
            rw [heqLen, show f2 ++ s2 :: b2 = (f2 ++ [s2]) ++ b2 by simp [List.append_assoc]]
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          rw [ht1, ht2] at htake
          have hs12 : s1 = s2 := by
            have hlast := congrArg (fun xs => xs[f1.length]?) htake
            simp [heqLen] at hlast
            exact hlast
          subst hs12
          rcases hs1 with ⟨vb1, hseg1, hc1⟩
          rcases hs2 with ⟨vb2, hseg2, hc2⟩
          have h12 := hseg1.symm.trans hseg2
          have hvb : vb1 = vb2 := List.append_cancel_left h12
          subst hvb
          rcases hc1 with ⟨_, _, _, _, _, hv1⟩
          rcases hc2 with ⟨_, _, _, _, _, hv2⟩
          omega
    have hmEq : (checkArgon2Parameters paramSpan).parameters.memoryKibibytes = env.params.memoryKibibytes :=
      lastUnique _ _ _ _ _ hpspec.1 hmem
    have htEq : (checkArgon2Parameters paramSpan).parameters.timeCost = env.params.timeCost :=
      lastUnique _ _ _ _ _ hpspec.2.1 htime
    have hpEq : (checkArgon2Parameters paramSpan).parameters.parallelism = env.params.parallelism :=
      lastUnique _ _ _ _ _ hpspec.2.2 hparl
    have hparams : (checkArgon2Parameters paramSpan).parameters = env.params := by
      cases hp0 : (checkArgon2Parameters paramSpan).parameters
      cases env
      simp only [hp0] at hmEq htEq hpEq
      congr
    dsimp only
    rw [hsplit]
    simp only [List.length_cons, List.length_nil]
    have h6le : (6 : Nat) ≤ 6 := Nat.le_refl 6
    simp only [h6le, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero,
      List.isEmpty_nil, Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, hflag]
    cases env
    simp only at hparams hbelow
    simp [hparams, hbelow]

theorem checkArgon2VerificationPreconditions_iff
    (params : Argon2Parameters) (saltSpan tagSpan : List UInt8)
    (minimumTagByteCount : Nat) (padding : Base64Padding) (saltBytes tagBytes : List UInt8) :
    checkArgon2VerificationPreconditions params saltSpan tagSpan minimumTagByteCount padding =
        some (saltBytes, tagBytes) ↔
      (decodeTheBase64Span saltSpan padding 64 = some saltBytes ∧
       decodeTheBase64Span tagSpan padding 96 = some tagBytes ∧
       saltBytes.length = passwordSaltByteCount ∧
       minimumTagByteCount ≤ tagBytes.length ∧
       16 ≤ tagBytes.length ∧
       params.parallelism = defaultArgon2Parallelism ∧
       8 ≤ params.memoryKibibytes ∧
       1 ≤ params.timeCost) := by
  unfold checkArgon2VerificationPreconditions
  constructor
  · intro h
    cases hs : decodeTheBase64Span saltSpan padding 64 with
    | none => simp [hs] at h
    | some sb =>
      simp only [hs] at h
      cases ht : decodeTheBase64Span tagSpan padding 96 with
      | none => simp [ht] at h
      | some tb =>
        simp only [ht] at h
        by_cases hbad1 : tb.length < minimumTagByteCount || tb.length < 16 ||
            sb.length != passwordSaltByteCount || params.parallelism != defaultArgon2Parallelism
        · simp [hbad1] at h
        · simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hbad2 : params.memoryKibibytes < 8 || params.timeCost < 1
          · simp [hbad2] at h
          · simp only [hbad2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hbad1 hbad2
            refine ⟨rfl, rfl, hbad1.1.2, by omega, by omega, hbad1.2, by omega, by omega⟩
  · rintro ⟨hs, ht, hsl, hmin, h16, hp, hm, htc⟩
    have hbad1 : (tagBytes.length < minimumTagByteCount || tagBytes.length < 16 ||
        saltBytes.length != passwordSaltByteCount || params.parallelism != defaultArgon2Parallelism) = false := by
      simp [hsl, hp]
      omega
    have hbad2 : (params.memoryKibibytes < 8 || params.timeCost < 1) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩
    simp [hs, ht, hbad1, hbad2]

theorem checkArgon2VerificationPreconditions_refuses_invalid_bounds
    (params : Argon2Parameters) (saltSpan tagSpan : List UInt8)
    (minimumTagByteCount : Nat) (padding : Base64Padding)
    (hbad : params.parallelism ≠ 1 ∨ params.memoryKibibytes < 8 ∨ params.timeCost < 1 ∨
            decodeTheBase64Span saltSpan padding 64 = none ∨
            decodeTheBase64Span tagSpan padding 96 = none ∨
            (∃ sb, decodeTheBase64Span saltSpan padding 64 = some sb ∧ sb.length ≠ 16) ∨
            (∃ tb, decodeTheBase64Span tagSpan padding 96 = some tb ∧ (tb.length < minimumTagByteCount ∨ tb.length < 16))) :
    checkArgon2VerificationPreconditions params saltSpan tagSpan minimumTagByteCount padding = none := by
  cases h : checkArgon2VerificationPreconditions params saltSpan tagSpan minimumTagByteCount padding with
  | none => rfl
  | some p =>
    exfalso
    have hs := (checkArgon2VerificationPreconditions_iff params saltSpan tagSpan minimumTagByteCount padding p.1 p.2).mp h
    rcases hs with ⟨hsalt, htag, hsl, hmin, h16, hp, hm, htc⟩
    rcases hbad with h1 | h2 | h3 | h4 | h5 | ⟨sb, hsb, hslb⟩ | ⟨tb, htb, htbl⟩
    · exact h1 hp
    · omega
    · omega
    · rw [hsalt] at h4; simp at h4
    · rw [htag] at h5; simp at h5
    · rw [hsalt] at hsb; injection hsb with hsb'; subst hsb'; exact hslb hsl
    · rw [htag] at htb; injection htb with htb'; subst htb'; omega

theorem strictPhcEnvelope_injective
    (stored1 stored2 : List UInt8)
    (p1 p2 : Argon2Parameters)
    (paramSpan1 paramSpan2 saltSpan1 saltSpan2 tagSpan1 tagSpan2 : List UInt8)
    (saltBytes tagBytes : List UInt8)
    (env1 env2 : PhcEnvelope)
    (hs1 : stored1 = joinByte 36 [[], legacyAlgorithmBytes, phcVersionBytes, paramSpan1, saltSpan1, tagSpan1])
    (hs2 : stored2 = joinByte 36 [[], legacyAlgorithmBytes, phcVersionBytes, paramSpan2, saltSpan2, tagSpan2])
    (hp1 : StrictPhcParametersSpec paramSpan1 p1)
    (hp2 : StrictPhcParametersSpec paramSpan2 p2)
    (hn3_1 : (36 : UInt8) ∉ paramSpan1) (hn4_1 : (36 : UInt8) ∉ saltSpan1) (hn5_1 : (36 : UInt8) ∉ tagSpan1)
    (hn3_2 : (36 : UInt8) ∉ paramSpan2) (hn4_2 : (36 : UInt8) ∉ saltSpan2) (hn5_2 : (36 : UInt8) ∉ tagSpan2)
    (he1 : parsePhcEnvelope stored1 = some env1)
    (he2 : parsePhcEnvelope stored2 = some env2)
    (hpeq : env1.params = env2.params)
    (hsalt1 : decodeTheBase64Span saltSpan1 .unpadded 64 = some saltBytes)
    (hsalt2 : decodeTheBase64Span saltSpan2 .unpadded 64 = some saltBytes)
    (htag1 : decodeTheBase64Span tagSpan1 .unpadded 96 = some tagBytes)
    (htag2 : decodeTheBase64Span tagSpan2 .unpadded 96 = some tagBytes) :
    stored1 = stored2 := by
  have hsp1 := (parsePhcEnvelope_iff_spec stored1 env1).mp he1
  have hsp2 := (parsePhcEnvelope_iff_spec stored2 env2).mp he2
  have hn0 : (36 : UInt8) ∉ ([] : List UInt8) := by decide
  have hn1 : (36 : UInt8) ∉ legacyAlgorithmBytes := by decide
  have hn2 : (36 : UInt8) ∉ phcVersionBytes := by decide
  have hsplit1 : splitAllByte 36 stored1 = [[], legacyAlgorithmBytes, phcVersionBytes, paramSpan1, saltSpan1, tagSpan1] := by
    rw [hs1]
    apply splitAllByte_joinByte 36
    · simp
    · intro seg hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsplit2 : splitAllByte 36 stored2 = [[], legacyAlgorithmBytes, phcVersionBytes, paramSpan2, saltSpan2, tagSpan2] := by
    rw [hs2]
    apply splitAllByte_joinByte 36
    · simp
    · intro seg hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hc1 := strictPhc_implies_checkArgon2Parameters_ok paramSpan1 p1 hp1
  have hc2 := strictPhc_implies_checkArgon2Parameters_ok paramSpan2 p2 hp2
  have hp1_eq : env1.params = p1 := by
    unfold parsePhcEnvelope splitToBufferByte at he1
    rw [hsplit1] at he1
    simp [hc1] at he1
    rcases he1 with rfl
    rfl
  have hp2_eq : env2.params = p2 := by
    unfold parsePhcEnvelope splitToBufferByte at he2
    rw [hsplit2] at he2
    simp [hc2] at he2
    rcases he2 with rfl
    rfl
  have hp12 : p1 = p2 := hp1_eq.symm.trans (hpeq.trans hp2_eq)
  rcases hp1 with ⟨m1, t1, l1, hps1, cm1, ct1, cl1, hm1, ht1, hl1⟩
  rcases hp2 with ⟨m2, t2, l2, hps2, cm2, ct2, cl2, hm2, ht2, hl2⟩
  have hmEq : m1 = m2 := readCappedDigitNumber_canonical_injective m1 m2 paramMaxDigits paramMaxDigits p1.memoryKibibytes
    cm1 cm2 ((readCappedDigitNumber_iff_spec m1 paramMaxDigits p1.memoryKibibytes).mpr hm1)
    ((readCappedDigitNumber_iff_spec m2 paramMaxDigits p1.memoryKibibytes).mpr (by rw [hp12]; exact hm2))
  have htEq : t1 = t2 := readCappedDigitNumber_canonical_injective t1 t2 paramMaxDigits paramMaxDigits p1.timeCost
    ct1 ct2 ((readCappedDigitNumber_iff_spec t1 paramMaxDigits p1.timeCost).mpr ht1)
    ((readCappedDigitNumber_iff_spec t2 paramMaxDigits p1.timeCost).mpr (by rw [hp12]; exact ht2))
  have hlEq : l1 = l2 := readCappedDigitNumber_canonical_injective l1 l2 paramMaxDigits paramMaxDigits p1.parallelism
    cl1 cl2 ((readCappedDigitNumber_iff_spec l1 paramMaxDigits p1.parallelism).mpr hl1)
    ((readCappedDigitNumber_iff_spec l2 paramMaxDigits p1.parallelism).mpr (by rw [hp12]; exact hl2))
  have hparamSpanEq : paramSpan1 = paramSpan2 := by
    rw [hps1, hps2, hmEq, htEq, hlEq]
  have hsaltSpanEq : saltSpan1 = saltSpan2 :=
    decode_injective saltSpan1 saltSpan2 .unpadded 64 64 saltBytes hsalt1 hsalt2
  have htagSpanEq : tagSpan1 = tagSpan2 :=
    decode_injective tagSpan1 tagSpan2 .unpadded 96 96 tagBytes htag1 htag2
  rw [hs1, hs2, hparamSpanEq, hsaltSpanEq, htagSpanEq]

theorem parsePhcEnvelope_migration_rule (stored : List UInt8) (env : PhcEnvelope) :
    parsePhcEnvelope stored = some env →
      (env.isBelowCurrentCost = false ↔
        defaultArgon2Memory ≤ env.params.memoryKibibytes ∧ defaultArgon2TimeCost ≤ env.params.timeCost) := by
  intro h
  rcases (parsePhcEnvelope_iff_spec stored env).mp h with ⟨_, _, _, _, _, _, _, _, _, _, hbelow⟩
  rw [hbelow]
  constructor
  · intro hf
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt] at hf
    exact hf
  · intro ⟨hm, ht⟩
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt]
    exact ⟨hm, ht⟩

theorem classifyPasswordEnvelope_rejects_empty_locked_reset (now : Int) (password stored : List UInt8) :
    (password = [] → classifyPasswordEnvelope now password stored = .refused) ∧
    (bytesStartsWith stored lockedPrefixBytes = true →
      classifyPasswordEnvelope now password stored =
        if password.isEmpty then .refused else .locked) ∧
    (∀ peeled, peelTemporaryEnvelopes now stored = some peeled →
      bytesStartsWith peeled lockedPrefixBytes = true →
      classifyPasswordEnvelope now password stored =
        if password.isEmpty then .refused else .locked) ∧
    (bytesStartsWith stored resetLinkPrefixBytes = true →
      classifyPasswordEnvelope now password stored = .refused) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    unfold classifyPasswordEnvelope
    cases peelTemporaryEnvelopes now stored with
    | none => rfl
    | some peeled => simp [hp]
  · intro hlock
    have hnotTmp : bytesStartsWith stored temporaryPrefixBytes = false := by
      cases hb : bytesStartsWith stored temporaryPrefixBytes
      · rfl
      · exfalso
        exact passwordPrefix_pairwise_disjoint .locked .temporary stored (by decide) ⟨hlock, hb⟩
    have hpeel : peelTemporaryEnvelopes now stored = some stored := by
      unfold peelTemporaryEnvelopes
      simp [hnotTmp]
    have hnonempty : stored.isEmpty = false := by
      rcases (bytesStartsWith_iff stored lockedPrefixBytes).mp hlock with ⟨r, rfl⟩
      simp [lockedPrefixBytes]
    unfold classifyPasswordEnvelope
    rw [hpeel]
    by_cases hp : password.isEmpty <;> simp [hnonempty, hp, hlock]
  · intro peeled hpeel hlock
    have hnonempty : peeled.isEmpty = false := by
      rcases (bytesStartsWith_iff peeled lockedPrefixBytes).mp hlock with ⟨r, rfl⟩
      simp [lockedPrefixBytes]
    unfold classifyPasswordEnvelope
    rw [hpeel]
    by_cases hp : password.isEmpty <;> simp [hnonempty, hp, hlock]
  · intro hrst
    have hnotTmp : bytesStartsWith stored temporaryPrefixBytes = false := by
      cases hb : bytesStartsWith stored temporaryPrefixBytes
      · rfl
      · exfalso
        exact passwordPrefix_pairwise_disjoint .resetLink .temporary stored (by decide) ⟨hrst, hb⟩
    have hpeel : peelTemporaryEnvelopes now stored = some stored := by
      unfold peelTemporaryEnvelopes
      simp [hnotTmp]
    have hnotLock : bytesStartsWith stored lockedPrefixBytes = false := by
      cases hb : bytesStartsWith stored lockedPrefixBytes
      · rfl
      · exfalso
        exact passwordPrefix_pairwise_disjoint .resetLink .locked stored (by decide) ⟨hrst, hb⟩
    have hnotDol : bytesStartsWith stored dollarBytes = false := by
      rcases (bytesStartsWith_iff stored resetLinkPrefixBytes).mp hrst with ⟨r, rfl⟩
      simp [bytesStartsWith, resetLinkPrefixBytes, dollarBytes]
    have hnotLeg : bytesStartsWith stored legacyStartBytes = false := by
      rcases (bytesStartsWith_iff stored resetLinkPrefixBytes).mp hrst with ⟨r, rfl⟩
      simp [bytesStartsWith, resetLinkPrefixBytes, legacyStartBytes]
    unfold classifyPasswordEnvelope
    rw [hpeel]
    simp [hnotLock, hnotDol, hnotLeg]

theorem classifyPasswordEnvelope_legacy_ignores_bad_params
    (now : Int) (password paramSpan salt tag : List UInt8)
    (hpw : !password.isEmpty = true)
    (hn1 : (36 : UInt8) ∉ paramSpan)
    (hn2 : (36 : UInt8) ∉ salt)
    (hn3 : (36 : UInt8) ∉ tag)
    (hbad : (checkArgon2Parameters paramSpan).raisedFlag = true) :
    let stored := legacyStartBytes ++ paramSpan ++ [36] ++ salt ++ [36] ++ tag
    classifyPasswordEnvelope now password stored =
      .legacy { params := (checkArgon2Parameters paramSpan).parameters
              , salt := salt
              , tag := tag
              , paramFlagWasRaised := true } := by
  intro stored
  have hstored : stored = joinByte 36 [legacyAlgorithmBytes, paramSpan, salt, tag] := by
    simp [stored, legacyStartBytes, legacyAlgorithmBytes, joinByte, List.append_assoc]
  have hnotTmp : bytesStartsWith stored temporaryPrefixBytes = false := by
    simp [stored, legacyStartBytes, bytesStartsWith, temporaryPrefixBytes]
  have hnotLock : bytesStartsWith stored lockedPrefixBytes = false := by
    simp [stored, legacyStartBytes, bytesStartsWith, lockedPrefixBytes]
  have hnotDol : bytesStartsWith stored dollarBytes = false := by
    simp [stored, legacyStartBytes, bytesStartsWith, dollarBytes]
  have hleg : bytesStartsWith stored legacyStartBytes = true := by
    rw [bytesStartsWith_iff]
    exact ⟨paramSpan ++ [36] ++ salt ++ [36] ++ tag, by simp [stored, List.append_assoc]⟩
  have hpeel : peelTemporaryEnvelopes now stored = some stored := by
    unfold peelTemporaryEnvelopes
    simp [hnotTmp]
  have hnAlg : (36 : UInt8) ∉ legacyAlgorithmBytes := by decide
  have hsplit : splitAllByte 36 stored = [legacyAlgorithmBytes, paramSpan, salt, tag] := by
    rw [hstored]
    apply splitAllByte_joinByte 36
    · simp
    · intro seg hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> assumption
  have hparse : parseLegacyEnvelope stored =
      some { params := (checkArgon2Parameters paramSpan).parameters
           , salt := salt
           , tag := tag
           , paramFlagWasRaised := true } := by
    unfold parseLegacyEnvelope splitToBufferByte
    rw [hsplit]
    simp [hbad]
  have hnonempty : stored.isEmpty = false := by
    simp [stored, legacyStartBytes]
  have hpwFalse : password.isEmpty = false := by
    simpa using hpw
  unfold classifyPasswordEnvelope
  rw [hpeel]
  simp [hnonempty, hpwFalse, hnotLock, hnotDol, hleg, hparse]

-- --- 7h. Theorems for Reset-Link Envelope Structure (5 theorems) ---

private theorem natToAsciiPos_spec :
    ∀ m : Nat, m > 0 →
      (1 ≤ (natToAsciiPos m).length) ∧
      (∀ b ∈ natToAsciiPos m, isAsciiDigit b = true) ∧
      (digitsValueNat (natToAsciiPos m) = m)
  | 0, hm => by omega
  | n + 1, _ => by
    unfold natToAsciiPos
    by_cases hq : (n + 1) / 10 == 0
    · simp only [hq, ↓reduceIte]
      have hq0 : (n + 1) / 10 = 0 := by simpa using hq
      have hlt10 : n + 1 < 10 := by omega
      have hd_le : 48 + (n + 1) % 10 ≤ 57 := by omega
      have hdig : isAsciiDigit (UInt8.ofNat (48 + (n + 1) % 10)) = true := by
        rw [isAsciiDigit_iff]
        have hmod : (48 + (n + 1) % 10) < 256 := by omega
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hmod]
        omega
      refine ⟨by simp, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact hdig
      · simp only [digitsValueNat, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        have hmod : (48 + (n + 1) % 10) < 256 := by omega
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hmod]
        omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hqpos : (n + 1) / 10 > 0 := by
        have : (n + 1) / 10 ≠ 0 := by simpa using hq
        omega
      have hlt : (n + 1) / 10 < n + 1 := by omega
      have ih := natToAsciiPos_spec ((n + 1) / 10) hqpos
      have hmod : (48 + (n + 1) % 10) < 256 := by omega
      have hdig : isAsciiDigit (UInt8.ofNat (48 + (n + 1) % 10)) = true := by
        rw [isAsciiDigit_iff]
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hmod]
        omega
      refine ⟨?_, ?_, ?_⟩
      · simp [List.length_append]
      · intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb1 | rfl
        · exact ih.2.1 b hb1
        · exact hdig
      · rw [digitsValueNat_append_single, ih.2.2]
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hmod]
        omega
termination_by m => m

private theorem natToAsciiPos_len_le :
    ∀ (k m : Nat), 1 ≤ k → m > 0 → m < 10 ^ k → (natToAsciiPos m).length ≤ k
  | 0, _, hk, _, _ => by omega
  | 1, m, _, hm, hlt => by
    cases m with
    | zero => omega
    | succ n =>
      have hn : n + 1 < 10 := by simpa using hlt
      have hq : (n + 1) / 10 = 0 := by omega
      unfold natToAsciiPos
      simp [hq]
  | k + 2, m, _, hm, hlt => by
    cases m with
    | zero => omega
    | succ n =>
      unfold natToAsciiPos
      by_cases hq : (n + 1) / 10 == 0
      · simp [hq]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
        have hqpos : (n + 1) / 10 > 0 := by
          have : (n + 1) / 10 ≠ 0 := by simpa using hq
          omega
        have hqlt : (n + 1) / 10 < 10 ^ (k + 1) := by
          rw [Nat.pow_succ] at hlt
          omega
        have ih := natToAsciiPos_len_le (k + 1) ((n + 1) / 10) (by omega) hqpos hqlt
        omega

private theorem natToAscii_spec (n : Nat) :
    1 ≤ (natToAscii n).length ∧
    (∀ b ∈ natToAscii n, isAsciiDigit b = true) ∧
    digitsValueNat (natToAscii n) = n := by
  unfold natToAscii
  by_cases hn : n == 0
  · have hz : n = 0 := by simpa using hn
    subst hz
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by simp, by decide, by decide⟩
  · have hpos : n > 0 := by
      have : n ≠ 0 := by simpa using hn
      omega
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact natToAsciiPos_spec n hpos

private theorem natToAscii_len_le_18 (n : Nat) (hlt : n < 10 ^ 18) :
    (natToAscii n).length ≤ 18 := by
  unfold natToAscii
  by_cases hn : n == 0
  · simp [hn]
  · have hpos : n > 0 := by
      have : n ≠ 0 := by simpa using hn
      omega
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact natToAsciiPos_len_le 18 n (by omega) hpos hlt

theorem parseResetLinkEnvelope_iff_spec (now : Int) (envelope : List UInt8) (parsed : ResetLinkEnvelope) :
    parseResetLinkEnvelope now envelope = some parsed ↔
      ResetEnvelopeSpec now envelope parsed.deadline parsed.storedDigest := by
  unfold parseResetLinkEnvelope ResetEnvelopeSpec
  constructor
  · intro h
    by_cases hpref : bytesStartsWith envelope resetLinkPrefixBytes
    · simp only [hpref, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hsep : indexOfByte 58 (envelope.drop resetLinkPrefixBytes.length) with
      | none => simp [hsep] at h
      | some sepIdx =>
        simp only [hsep] at h
        have h1 : ∃ tail, envelope = resetLinkPrefixBytes ++ tail :=
          (bytesStartsWith_iff envelope resetLinkPrefixBytes).mp hpref
        rcases h1 with ⟨tail, henv⟩
        have hdrop : envelope.drop resetLinkPrefixBytes.length = tail := by simp [henv]
        rw [hdrop] at hsep
        have h2 := (indexOfByte_some_iff 58 tail sepIdx).mp hsep
        rcases h2 with ⟨pre, post, htail, hnot58, rfl⟩
        have htake : (envelope.drop resetLinkPrefixBytes.length).take pre.length = pre := by
          simp [hdrop, htail]
        have hrest : (envelope.drop resetLinkPrefixBytes.length).drop (pre.length + 1) = post := by
          simp [hdrop, htail]
        rw [htake] at h
        cases hread : readDeadlineNumber pre with
        | none => simp [hread] at h
        | some d =>
          simp only [hread] at h
          by_cases hgt : now > d
          · simp [hgt] at h
          · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
            rw [hrest] at h
            subst h
            have hdSpec := (readDeadlineNumber_iff_spec pre d).mp hread
            have hle : now ≤ ({ deadline := d, storedDigest := post } : ResetLinkEnvelope).deadline := by
              dsimp only
              omega
            refine ⟨pre, ?_, hnot58, hdSpec, hle⟩
            rw [henv, htail]
            simp [List.append_assoc]
    · simp [hpref] at h
  · rintro ⟨dBytes, henv, hnot58, hdSpec, hle⟩
    have hpref : bytesStartsWith envelope resetLinkPrefixBytes = true := by
      rw [bytesStartsWith_iff]
      exact ⟨dBytes ++ [58] ++ parsed.storedDigest, by rw [henv]; simp [List.append_assoc]⟩
    have hdrop : envelope.drop resetLinkPrefixBytes.length = dBytes ++ [58] ++ parsed.storedDigest := by
      rw [henv]
      simp [List.append_assoc]
    have hsep : indexOfByte 58 (dBytes ++ [58] ++ parsed.storedDigest) = some dBytes.length := by
      rw [indexOfByte_some_iff]
      exact ⟨dBytes, parsed.storedDigest, by simp [List.append_assoc], hnot58, rfl⟩
    have htake : (dBytes ++ [58] ++ parsed.storedDigest).take dBytes.length = dBytes := by
      simp [List.append_assoc]
    have hrest : (dBytes ++ [58] ++ parsed.storedDigest).drop (dBytes.length + 1) = parsed.storedDigest := by
      simp [List.append_assoc]
    have hread : readDeadlineNumber dBytes = some parsed.deadline :=
      (readDeadlineNumber_iff_spec dBytes parsed.deadline).mpr hdSpec
    have hngt : ¬ (now > parsed.deadline) := by omega
    simp only [hpref, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hdrop, hsep]
    simp only []
    rw [htake, hread]
    simp only []
    simp only [hngt, ↓reduceIte, hrest]

theorem resetEnvelope_roundtrip
    (now d : Int) (hd0 : 0 ≤ d) (hdMax : d ≤ 999999999999999999) (hle : now ≤ d)
    (secret : List UInt8) (hsec : !secret.isEmpty = true) (hashFn : List UInt8 → List UInt8) :
    let digest := hashFn (intToAscii d ++ [58] ++ secret)
    checkResetLinkEnvelopeStructure now (formatResetLinkEnvelope d digest) secret hashFn = true := by
  intro digest
  have hnlt : ¬ (d < 0) := by omega
  have hascii : intToAscii d = natToAscii d.toNat := by
    unfold intToAscii
    simp [hnlt]
  have hdlt : d.toNat < 10 ^ 18 := by omega
  have hspecNat := natToAscii_spec d.toNat
  have hlen18 := natToAscii_len_le_18 d.toNat hdlt
  have hnot58 : (58 : UInt8) ∉ intToAscii d := by
    rw [hascii]
    intro hmem
    have hc := hspecNat.2.1 58 hmem
    simp [isAsciiDigit] at hc
  have hdSpec : DeadlineNumberSpec (intToAscii d) d := by
    rw [hascii]
    refine ⟨hspecNat.1, hlen18, hspecNat.2.1, ?_⟩
    rw [hspecNat.2.2]
    exact (Int.toNat_of_nonneg hd0).symm
  have hparse : parseResetLinkEnvelope now (formatResetLinkEnvelope d digest) =
      some { deadline := d, storedDigest := digest } := by
    rw [parseResetLinkEnvelope_iff_spec]
    exact ⟨intToAscii d, rfl, hnot58, hdSpec, hle⟩
  have hsecFalse : secret.isEmpty = false := by simpa using hsec
  unfold checkResetLinkEnvelopeStructure
  rw [hparse]
  simp [digest, hsecFalse]

theorem checkResetLinkEnvelopeStructure_rejects_empty_secret
    (now : Int) (envelope : List UInt8) (hashFn : List UInt8 → List UInt8) :
    checkResetLinkEnvelopeStructure now envelope [] hashFn = false := by
  simp [checkResetLinkEnvelopeStructure]

theorem checkResetLinkEnvelopeStructure_rejects_expired
    (now d : Int) (dBytes digest secret : List UInt8) (hashFn : List UInt8 → List UInt8)
    (hnot58 : (58 : UInt8) ∉ dBytes)
    (hdSpec : DeadlineNumberSpec dBytes d)
    (hexp : d < now) :
    checkResetLinkEnvelopeStructure now (resetLinkPrefixBytes ++ dBytes ++ [58] ++ digest) secret hashFn = false := by
  have hnone : parseResetLinkEnvelope now (resetLinkPrefixBytes ++ dBytes ++ [58] ++ digest) = none := by
    cases h : parseResetLinkEnvelope now (resetLinkPrefixBytes ++ dBytes ++ [58] ++ digest) with
    | none => rfl
    | some parsed =>
      exfalso
      have hsp := (parseResetLinkEnvelope_iff_spec now _ parsed).mp h
      rcases hsp with ⟨dBytes', heq, hnot58', hdSpec', hle⟩
      have h1 : resetLinkPrefixBytes ++ dBytes ++ [58] ++ digest =
          resetLinkPrefixBytes ++ (dBytes ++ 58 :: digest) := by simp [List.append_assoc]
      have h2 : resetLinkPrefixBytes ++ dBytes' ++ [58] ++ parsed.storedDigest =
          resetLinkPrefixBytes ++ (dBytes' ++ 58 :: parsed.storedDigest) := by simp [List.append_assoc]
      rw [h1, h2] at heq
      have hc := List.append_cancel_left heq
      have hidx1 : indexOfByte 58 (dBytes ++ 58 :: digest) = some dBytes.length := by
        rw [indexOfByte_some_iff]
        exact ⟨dBytes, digest, rfl, hnot58, rfl⟩
      have hidx2 : indexOfByte 58 (dBytes' ++ 58 :: parsed.storedDigest) = some dBytes'.length := by
        rw [indexOfByte_some_iff]
        exact ⟨dBytes', parsed.storedDigest, rfl, hnot58', rfl⟩
      rw [hc] at hidx1
      rw [hidx2] at hidx1
      injection hidx1 with hlenEq
      have ht := congrArg (List.take dBytes.length) hc
      have ht1 : (dBytes ++ 58 :: digest).take dBytes.length = dBytes := by simp
      have ht2 : (dBytes' ++ 58 :: parsed.storedDigest).take dBytes'.length = dBytes' := by simp
      rw [ht1, ← hlenEq, ht2] at ht
      subst ht
      have hval1 := hdSpec.2.2.2
      have hval2 := hdSpec'.2.2.2
      omega
  unfold checkResetLinkEnvelopeStructure
  by_cases hsec : secret.isEmpty
  · simp [hsec]
  · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
    simp only [List.append_assoc] at hnone ⊢
    rw [hnone]

theorem checkResetLinkEnvelopeStructure_leading_zero_non_unique
    (now d : Int) (dBytes digest secret : List UInt8) (hashFn : List UInt8 → List UInt8)
    (hnot58 : (58 : UInt8) ∉ dBytes)
    (hspec : DeadlineNumberSpec dBytes d)
    (hlen : dBytes.length < 18)
    (hok : checkResetLinkEnvelopeStructure now (resetLinkPrefixBytes ++ dBytes ++ [58] ++ digest) secret hashFn = true) :
    checkResetLinkEnvelopeStructure now (resetLinkPrefixBytes ++ (48 :: dBytes) ++ [58] ++ digest) secret hashFn = true := by
  by_cases hsec : secret.isEmpty
  · simp [checkResetLinkEnvelopeStructure, hsec] at hok
  · unfold checkResetLinkEnvelopeStructure at hok ⊢
    simp only [hsec, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases hparse : parseResetLinkEnvelope now (resetLinkPrefixBytes ++ dBytes ++ [58] ++ digest) with
    | none =>
      simp only [List.append_assoc] at hparse hok
      rw [hparse] at hok
      simp at hok
    | some parsed =>
      have hparse' := hparse
      simp only [List.append_assoc] at hparse' hok
      rw [hparse'] at hok
      simp only [] at hok
      have hsp := (parseResetLinkEnvelope_iff_spec now _ parsed).mp hparse
      rcases hsp with ⟨dBytes', heq, hnot58', hdSpec', hle⟩
      have h1 : resetLinkPrefixBytes ++ dBytes ++ [58] ++ digest =
          resetLinkPrefixBytes ++ (dBytes ++ 58 :: digest) := by simp [List.append_assoc]
      have h2 : resetLinkPrefixBytes ++ dBytes' ++ [58] ++ parsed.storedDigest =
          resetLinkPrefixBytes ++ (dBytes' ++ 58 :: parsed.storedDigest) := by simp [List.append_assoc]
      rw [h1, h2] at heq
      have hc := List.append_cancel_left heq
      have hidx1 : indexOfByte 58 (dBytes ++ 58 :: digest) = some dBytes.length := by
        rw [indexOfByte_some_iff]
        exact ⟨dBytes, digest, rfl, hnot58, rfl⟩
      have hidx2 : indexOfByte 58 (dBytes' ++ 58 :: parsed.storedDigest) = some dBytes'.length := by
        rw [indexOfByte_some_iff]
        exact ⟨dBytes', parsed.storedDigest, rfl, hnot58', rfl⟩
      rw [hc] at hidx1
      rw [hidx2] at hidx1
      injection hidx1 with hlenEq
      have ht := congrArg (List.take dBytes.length) hc
      have hd := congrArg (List.drop (dBytes.length + 1)) hc
      have ht1 : (dBytes ++ 58 :: digest).take dBytes.length = dBytes := by simp
      have ht2 : (dBytes' ++ 58 :: parsed.storedDigest).take dBytes'.length = dBytes' := by simp
      have hd1 : (dBytes ++ 58 :: digest).drop (dBytes.length + 1) = digest := by simp
      have hd2 : (dBytes' ++ 58 :: parsed.storedDigest).drop (dBytes'.length + 1) = parsed.storedDigest := by simp
      rw [ht1, ← hlenEq, ht2] at ht
      rw [hd1, ← hlenEq, hd2] at hd
      have hdEq : dBytes = dBytes' := ht
      have hdigEq : digest = parsed.storedDigest := hd
      have hdeq : d = parsed.deadline := by
        rw [hdSpec'.2.2.2, ← hdEq, ← hspec.2.2.2]
      have hle' : now ≤ d := by omega
      have hparse0 : parseResetLinkEnvelope now (resetLinkPrefixBytes ++ (48 :: dBytes) ++ [58] ++ digest) =
          some { deadline := d, storedDigest := digest } := by
        rw [parseResetLinkEnvelope_iff_spec]
        refine ⟨48 :: dBytes, rfl, ?_, ?_, hle'⟩
        · simp [hnot58]
        · refine ⟨by simp, by simp; omega, ?_, ?_⟩
          · intro b hb
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hmem
            · decide
            · exact hspec.2.2.1 b hmem
          · unfold digitsValueNat
            have h48 : (48 : UInt8).toNat - 48 = 0 := rfl
            rw [h48, Nat.zero_mul, Nat.zero_add]
            exact hspec.2.2.2
      change (match parseResetLinkEnvelope now (resetLinkPrefixBytes ++ (48 :: dBytes) ++ [58] ++ digest) with
        | none => false
        | some parsed => _) = true
      rw [hparse0]
      simpa [hdeq, hdigEq, List.append_assoc] using hok

theorem checkResetLinkEnvelopeStructure_non_forgery
    (now d1 d2 : Int) (s1 s2 : List UInt8) (hashFn : List UInt8 → List UInt8)
    (hinj : ∀ a b, hashFn a = hashFn b → a = b)
    (hd1_0 : 0 ≤ d1) (hd1_max : d1 ≤ 999999999999999999)
    (hd2_0 : 0 ≤ d2) (hd2_max : d2 ≤ 999999999999999999)
    (hmatch : checkResetLinkEnvelopeStructure now
      (formatResetLinkEnvelope d2 (hashFn (intToAscii d1 ++ [58] ++ s1))) s2 hashFn = true) :
    d1 = d2 ∧ s1 = s2 := by
  by_cases hsec : s2.isEmpty
  · simp [checkResetLinkEnvelopeStructure, hsec] at hmatch
  · have hnlt2 : ¬ (d2 < 0) := by omega
    have hascii2 : intToAscii d2 = natToAscii d2.toNat := by
      unfold intToAscii; simp [hnlt2]
    have hd2lt : d2.toNat < 10 ^ 18 := by omega
    have hspecNat2 := natToAscii_spec d2.toNat
    have hlen18_2 := natToAscii_len_le_18 d2.toNat hd2lt
    have hnot58_2 : (58 : UInt8) ∉ intToAscii d2 := by
      rw [hascii2]
      intro hmem
      have hc := hspecNat2.2.1 58 hmem
      simp [isAsciiDigit] at hc
    have hdSpec2 : DeadlineNumberSpec (intToAscii d2) d2 := by
      rw [hascii2]
      refine ⟨hspecNat2.1, hlen18_2, hspecNat2.2.1, ?_⟩
      rw [hspecNat2.2.2]
      exact (Int.toNat_of_nonneg hd2_0).symm
    have hnot58_1 : (58 : UInt8) ∉ intToAscii d1 := by
      have hnlt1 : ¬ (d1 < 0) := by omega
      have hascii1 : intToAscii d1 = natToAscii d1.toNat := by
        unfold intToAscii; simp [hnlt1]
      rw [hascii1]
      intro hmem
      have hc := (natToAscii_spec d1.toNat).2.1 58 hmem
      simp [isAsciiDigit] at hc
    unfold checkResetLinkEnvelopeStructure at hmatch
    simp only [hsec, Bool.false_eq_true, ↓reduceIte] at hmatch
    cases hparse : parseResetLinkEnvelope now (formatResetLinkEnvelope d2 (hashFn (intToAscii d1 ++ [58] ++ s1))) with
    | none =>
      have hparse' := hparse
      unfold formatResetLinkEnvelope at hparse' hmatch
      simp only [List.append_assoc] at hparse' hmatch
      rw [hparse'] at hmatch
      simp at hmatch
    | some parsed =>
      have hparse' := hparse
      unfold formatResetLinkEnvelope at hparse' hmatch
      simp only [List.append_assoc] at hparse' hmatch
      rw [hparse'] at hmatch
      simp only [] at hmatch
      have hsp := (parseResetLinkEnvelope_iff_spec now _ parsed).mp hparse
      rcases hsp with ⟨dBytes, heq, hnot58_p, hdSpec_p, _⟩
      unfold formatResetLinkEnvelope at heq
      have h1 : resetLinkPrefixBytes ++ intToAscii d2 ++ [58] ++ hashFn (intToAscii d1 ++ [58] ++ s1) =
          resetLinkPrefixBytes ++ (intToAscii d2 ++ 58 :: hashFn (intToAscii d1 ++ [58] ++ s1)) := by
        simp [List.append_assoc]
      have h2 : resetLinkPrefixBytes ++ dBytes ++ [58] ++ parsed.storedDigest =
          resetLinkPrefixBytes ++ (dBytes ++ 58 :: parsed.storedDigest) := by
        simp [List.append_assoc]
      rw [h1, h2] at heq
      have hc := List.append_cancel_left heq
      have hidx_a : indexOfByte 58 (intToAscii d2 ++ 58 :: hashFn (intToAscii d1 ++ [58] ++ s1)) = some (intToAscii d2).length := by
        rw [indexOfByte_some_iff]
        exact ⟨intToAscii d2, hashFn (intToAscii d1 ++ [58] ++ s1), rfl, hnot58_2, rfl⟩
      have hidx_b : indexOfByte 58 (dBytes ++ 58 :: parsed.storedDigest) = some dBytes.length := by
        rw [indexOfByte_some_iff]
        exact ⟨dBytes, parsed.storedDigest, rfl, hnot58_p, rfl⟩
      rw [hc] at hidx_a
      rw [hidx_b] at hidx_a
      injection hidx_a with hlenD
      have ht_d := congrArg (List.take (intToAscii d2).length) hc
      have hd_d := congrArg (List.drop ((intToAscii d2).length + 1)) hc
      have ht_d1 : (intToAscii d2 ++ 58 :: hashFn (intToAscii d1 ++ [58] ++ s1)).take (intToAscii d2).length = intToAscii d2 := by simp
      have ht_d2 : (dBytes ++ 58 :: parsed.storedDigest).take dBytes.length = dBytes := by simp
      have hd_d1 : (intToAscii d2 ++ 58 :: hashFn (intToAscii d1 ++ [58] ++ s1)).drop ((intToAscii d2).length + 1) =
          hashFn (intToAscii d1 ++ [58] ++ s1) := by simp
      have hd_d2 : (dBytes ++ 58 :: parsed.storedDigest).drop (dBytes.length + 1) = parsed.storedDigest := by simp
      rw [ht_d1, ← hlenD, ht_d2] at ht_d
      rw [hd_d1, ← hlenD, hd_d2] at hd_d
      have hdBytesEq : intToAscii d2 = dBytes := ht_d
      have hdigEq : hashFn (intToAscii d1 ++ [58] ++ s1) = parsed.storedDigest := hd_d
      have hdeq2 : parsed.deadline = d2 := by
        rw [hdSpec_p.2.2.2, ← hdBytesEq, ← hdSpec2.2.2.2]
      have heqHash : parsed.storedDigest = hashFn (intToAscii parsed.deadline ++ [58] ++ s2) := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        simpa [List.append_assoc] using hmatch.2
      have hhashEq : hashFn (intToAscii d1 ++ [58] ++ s1) = hashFn (intToAscii d2 ++ [58] ++ s2) := by
        rw [hdigEq, heqHash, hdeq2]
      have hinp := hinj _ _ hhashEq
      have hinp' : intToAscii d1 ++ 58 :: s1 = intToAscii d2 ++ 58 :: s2 := by
        simpa [List.append_assoc] using hinp
      have hidx1 : indexOfByte 58 (intToAscii d1 ++ 58 :: s1) = some (intToAscii d1).length := by
        rw [indexOfByte_some_iff]
        exact ⟨intToAscii d1, s1, rfl, hnot58_1, rfl⟩
      have hidx2 : indexOfByte 58 (intToAscii d2 ++ 58 :: s2) = some (intToAscii d2).length := by
        rw [indexOfByte_some_iff]
        exact ⟨intToAscii d2, s2, rfl, hnot58_2, rfl⟩
      rw [hinp'] at hidx1
      rw [hidx2] at hidx1
      injection hidx1 with hlenEq
      have hsEq : s1 = s2 := by
        have hd := congrArg (List.drop ((intToAscii d1).length + 1)) hinp'
        have hd1 : (intToAscii d1 ++ 58 :: s1).drop ((intToAscii d1).length + 1) = s1 := by simp
        have hd2 : (intToAscii d2 ++ 58 :: s2).drop ((intToAscii d2).length + 1) = s2 := by simp
        rw [hd1, ← hlenEq, hd2] at hd
        exact hd
      have hdAsciiEq : intToAscii d1 = intToAscii d2 := by
        have ht := congrArg (List.take (intToAscii d1).length) hinp'
        have ht1 : (intToAscii d1 ++ 58 :: s1).take (intToAscii d1).length = intToAscii d1 := by simp
        have ht2 : (intToAscii d2 ++ 58 :: s2).take (intToAscii d2).length = intToAscii d2 := by simp
        rw [ht1, ← hlenEq, ht2] at ht
        exact ht
      have hnlt1 : ¬ (d1 < 0) := by omega
      have hascii1 : intToAscii d1 = natToAscii d1.toNat := by
        unfold intToAscii; simp [hnlt1]
      rw [hascii1, hascii2] at hdAsciiEq
      have hdNatEq : d1.toNat = d2.toNat := by
        have h1 := (natToAscii_spec d1.toNat).2.2
        have h2 := (natToAscii_spec d2.toNat).2.2
        rw [← h1, ← h2, hdAsciiEq]
      exact ⟨by omega, hsEq⟩

theorem resetEnvelope_rejects_negative_and_overflow_deadline
    (now d : Int) (digest : List UInt8) :
    (d < 0 ∨ d ≥ 1000000000000000000) →
      parseResetLinkEnvelope now (formatResetLinkEnvelope d digest) = none := by
  intro hbad
  cases hres : parseResetLinkEnvelope now (formatResetLinkEnvelope d digest) with
  | none => rfl
  | some parsed =>
    exfalso
    have hspec := (parseResetLinkEnvelope_iff_spec now (formatResetLinkEnvelope d digest) parsed).mp hres
    rcases hspec with ⟨dBytes, heq, hnot58, hdSpec, _⟩
    unfold formatResetLinkEnvelope at heq
    have heq2 : intToAscii d ++ 58 :: digest = dBytes ++ 58 :: parsed.storedDigest := by
      have h1 : resetLinkPrefixBytes ++ intToAscii d ++ [58] ++ digest =
          resetLinkPrefixBytes ++ (intToAscii d ++ 58 :: digest) := by simp [List.append_assoc]
      have h2 : resetLinkPrefixBytes ++ dBytes ++ [58] ++ parsed.storedDigest =
          resetLinkPrefixBytes ++ (dBytes ++ 58 :: parsed.storedDigest) := by simp [List.append_assoc]
      rw [h1, h2] at heq
      exact List.append_cancel_left heq
    rcases hbad with hneg | hover
    · have h45 : ∃ tail, intToAscii d = 45 :: tail := by
        unfold intToAscii
        simp [hneg]
      rcases h45 with ⟨tail, htail⟩
      rw [htail] at heq2
      cases dBytes with
      | nil =>
        have hlen := hdSpec.1
        simp at hlen
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at heq2
        have hb45 : b = 45 := heq2.1.symm
        have hdig := hdSpec.2.2.1 b (by simp)
        rw [hb45] at hdig
        simp [isAsciiDigit] at hdig
    · have hnneg : ¬ (d < 0) := by omega
      have hascii : intToAscii d = natToAscii d.toNat := by
        unfold intToAscii; simp [hnneg]
      have hnot58_nat : (58 : UInt8) ∉ natToAscii d.toNat := by
        intro hmem
        have hc := (natToAscii_spec d.toNat).2.1 58 hmem
        simp [isAsciiDigit] at hc
      have heqSplit : splitAllByte 58 (intToAscii d ++ 58 :: digest) =
          splitAllByte 58 (dBytes ++ 58 :: parsed.storedDigest) := by
        rw [heq2]
      rw [hascii, splitAllByte_append_sep 58 _ _ hnot58_nat, splitAllByte_append_sep 58 _ _ hnot58] at heqSplit
      simp only [List.cons.injEq] at heqSplit
      have hdEq : natToAscii d.toNat = dBytes := heqSplit.1
      have hlt : digitsValueNat dBytes < 10 ^ dBytes.length := digitsValueNat_lt_pow10 dBytes hdSpec.2.2.1
      have hpow : 10 ^ dBytes.length ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) hdSpec.2.1
      have hlt18 : digitsValueNat dBytes < 10 ^ 18 := Nat.lt_of_lt_of_le hlt hpow
      rw [← hdEq, (natToAscii_spec d.toNat).2.2] at hlt18
      omega

theorem resetEnvelope_disjoint_from_password_auth
    (now : Int) (pw env : List UInt8) (parsed : ResetLinkEnvelope) :
    parseResetLinkEnvelope now env = some parsed →
      classifyPasswordEnvelope now pw env = .refused := by
  intro h
  have hspec := (parseResetLinkEnvelope_iff_spec now env parsed).mp h
  rcases hspec with ⟨dBytes, rfl, _⟩
  have hrst : bytesStartsWith (resetLinkPrefixBytes ++ dBytes ++ [58] ++ parsed.storedDigest) resetLinkPrefixBytes = true := by
    rw [bytesStartsWith_iff]
    exact ⟨dBytes ++ [58] ++ parsed.storedDigest, by simp [List.append_assoc]⟩
  exact (classifyPasswordEnvelope_rejects_empty_locked_reset now pw _).2.2.2 hrst

theorem resetEnvelope_leading_zero_non_unique
    (now d : Int) (dBytes digest : List UInt8)
    (hnot58 : (58 : UInt8) ∉ dBytes)
    (hspec : DeadlineNumberSpec dBytes d)
    (hlen : dBytes.length < 18)
    (hle : now ≤ d) :
    parseResetLinkEnvelope now (resetLinkPrefixBytes ++ (48 :: dBytes) ++ [58] ++ digest) =
      some { deadline := d, storedDigest := digest } := by
  rw [parseResetLinkEnvelope_iff_spec]
  refine ⟨48 :: dBytes, rfl, ?_, ?_, hle⟩
  · simp [hnot58]
  · refine ⟨by simp, by simp; omega, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · decide
      · exact hspec.2.2.1 b hmem
    · unfold digitsValueNat
      have h48 : (48 : UInt8).toNat - 48 = 0 := rfl
      rw [h48, Nat.zero_mul, Nat.zero_add]
      exact hspec.2.2.2

-- ============================================================
-- 8. CONFORMANCE TEST VECTORS (curated + bounded exhaustive)
-- ============================================================

structure CappedDigitVector where
  span : List UInt8
  maxDigits : Nat
  expected : Option Int

structure DeadlineVector where
  span : List UInt8
  expected : Option Int

structure SegmentVector where
  span : List UInt8
  result : Except ParameterSegmentError Argon2Parameters

structure ParamsVector where
  span : List UInt8
  detailed : Argon2ParametersDetailed
  raisedFlag : Bool

structure PeelVector where
  stored : List UInt8
  expected : Option (List UInt8)

structure PasswordVector where
  password : List UInt8
  stored : List UInt8
  currentMatches : Bool
  needsMigration : Bool

structure ResetRawVector where
  envelope : List UInt8
  secret : List UInt8
  expectedMatches : Bool

structure ResetSignVector where
  deadline : Int
  secret : List UInt8
  expectedMatches : Bool

def makeCappedVec (bs : List UInt8) (m : Nat) : CappedDigitVector :=
  { span := bs, maxDigits := m, expected := readCappedDigitNumber bs m }

def makeDeadlineVec (bs : List UInt8) : DeadlineVector :=
  { span := bs, expected := readDeadlineNumber bs }

def makeSegmentVec (bs : List UInt8) : SegmentVector :=
  { span := bs, result := readOneParameterSegment bs Argon2Parameters.default }

def makeParamsVec (bs : List UInt8) : ParamsVector :=
  { span := bs
  , detailed := readArgon2Parameters bs
  , raisedFlag := (checkArgon2Parameters bs).raisedFlag }

def makePeelVec (bs : List UInt8) : PeelVector :=
  { stored := bs, expected := peelTemporaryEnvelopes vectorEvalNow bs }

def knownValidPhcCurrent : String :=
  "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE"
def knownValidPhcBelow : String :=
  "$argon2id$v=19$m=8192,t=1,p=1$EBESExQVFhcYGRobHB0eHw$EQcoqWSkFxnrRd0a74W/gcz6BRoqtt6Y1/2fii3YsYc"
def knownValidLegacy : String :=
  "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE="
def knownCorrectPw : String := "correta-mariposa-noturna-2026"

def makePasswordVec (pw stored : List UInt8) : PasswordVector :=
  let cls := classifyPasswordEnvelope vectorEvalNow pw stored
  let validPair :=
    pw == bytesOf knownCorrectPw &&
    (stored == bytesOf knownValidPhcCurrent ||
     stored == bytesOf knownValidPhcBelow ||
     stored == bytesOf knownValidLegacy ||
     stored == bytesOf ("tmp:9999999999:" ++ knownValidPhcCurrent) ||
     stored == bytesOf ("tmp:9999999999:" ++ knownValidLegacy))
  let isMatch := match cls with
    | .phc env =>
      match checkArgon2VerificationPreconditions env.params env.salt env.tag 0 .unpadded with
      | some _ => validPair
      | none => false
    | .legacy env =>
      match checkArgon2VerificationPreconditions env.params env.salt env.tag argon2TagByteCount .padded with
      | some _ => validPair
      | none => false
    | _ => false
  let needsMig := match cls with
    | .phc env => isMatch && env.isBelowCurrentCost
    | .legacy _ => true
    | _ => false
  { password := pw
  , stored := stored
  , currentMatches := isMatch
  , needsMigration := needsMig }

def makeResetRawVec (env sec : List UInt8) : ResetRawVector :=
  { envelope := env, secret := sec, expectedMatches := checkResetLinkSecretMatches vectorEvalNow env sec }

def makeResetSignVec (d : Int) (sec : List UInt8) : ResetSignVector :=
  let ok := !sec.isEmpty && 0 ≤ d && d ≤ 999999999999999999 && vectorEvalNow ≤ d
  { deadline := d, secret := sec, expectedMatches := ok }

-- 8a. Capped digit vectors (~188 vectors)
def cappedDigitAlphabet9 : List UInt8 :=
  [48, 49, 57, 45, 43, 32, 120, 58, 0] -- '0','1','9','-','+',' ','x',':','\0'

def cappedDigitAlphabet4 : List UInt8 :=
  [48, 49, 58, 45] -- '0','1',':','-'

def curatedCappedDigitInputs : List (List UInt8 × Nat) :=
  [ (bytesOf "", 0)
  , (bytesOf "", 9)
  , (bytesOf "", 18)
  , (bytesOf "0", 0)
  , (bytesOf "0", 1)
  , (bytesOf "0", 9)
  , (bytesOf "00", 9)
  , (bytesOf "007", 9)
  , (bytesOf "000000000", 9)
  , (bytesOf "999999999", 9)
  , (bytesOf "1000000000", 9)
  , (bytesOf "1000000000", 18)
  , (bytesOf "000000000000000000", 18)
  , (bytesOf "999999999999999999", 18)
  , (bytesOf "1000000000000000000", 18)
  , (bytesOf "1000000000000000000", 19)
  , (bytesOf "9223372036854775807", 19)
  , (bytesOf "9223372036854775808", 19)
  , (bytesOf "9999999999999999999", 19)
  , (bytesOf "9223372036854775807", 20)
  , (bytesOf "18446744073709551615", 20)
  , (bytesOf "-1", 9)
  , (bytesOf "+1", 9)
  , (bytesOf " 1", 9)
  , (bytesOf "1 ", 9)
  , (bytesOf "\t1", 9)
  , (bytesOf "1\n", 9)
  , (bytesOf "0x10", 9)
  , (bytesOf "0b10", 9)
  , (bytesOf "0o10", 9)
  , (bytesOf "1_0", 9)
  , (bytesOf "/", 9)
  , ([49, 0, 50], 9)
  , ([255], 9)
  , (bytesOf "0000000001", 9)
  , (bytesOf "0000000000000000001", 18)
  , (bytesOf "09223372036854775807", 19)
  , ([11, 49], 9)
  , ([12, 49], 9)
  , ([13, 49], 9)
  ]

def cappedDigitVectors : List CappedDigitVector :=
  let curated := curatedCappedDigitInputs.map (fun (bs, m) => makeCappedVec bs m)
  let len1 := cappedDigitAlphabet9.map (fun a => makeCappedVec [a] 2)
  let len2 := cappedDigitAlphabet9.flatMap (fun a =>
    cappedDigitAlphabet9.map (fun b => makeCappedVec [a, b] 2))
  let len3 := cappedDigitAlphabet4.flatMap (fun a =>
    cappedDigitAlphabet4.flatMap (fun b =>
      cappedDigitAlphabet4.map (fun c => makeCappedVec [a, b, c] 9)))
  curated ++ len1 ++ len2 ++ len3

-- 8b. Deadline vectors (~61 vectors)
def deadlineAlphabet6 : List UInt8 :=
  [48, 57, 45, 32, 58, 97] -- '0','9','-',' ',':','a'

def curatedDeadlineInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "0"
  , bytesOf "00"
  , bytesOf "007"
  , bytesOf "1700000000"
  , bytesOf "9000000000"
  , bytesOf "000000009000000000"
  , bytesOf "000000000000000000"
  , bytesOf "999999999999999999"
  , bytesOf "1000000000000000000"
  , bytesOf "9223372036854775807"
  , bytesOf "9223372036854775808"
  , bytesOf "-1"
  , bytesOf "+1"
  , bytesOf " 1"
  , bytesOf "1 "
  , bytesOf "\t9"
  , bytesOf "0x10"
  , bytesOf "0b10"
  , bytesOf "0o10"
  , bytesOf "1:2"
  , [49, 0]
  , [47]
  , [58]
  , [255]
  ]

def deadlineVectors : List DeadlineVector :=
  let curated := curatedDeadlineInputs.map makeDeadlineVec
  let pairs := deadlineAlphabet6.flatMap (fun a =>
    deadlineAlphabet6.map (fun b => makeDeadlineVec [a, b]))
  curated ++ pairs

-- 8c. Parameter segment vectors (~75 vectors)
def segKeys : List String := ["m", "t", "p", "v", ""]
def segVals : List String := ["0", "7", "07", "999999999", "1000000000", "-1", "", "a", "1=2"]

def curatedSegmentInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "m"
  , bytesOf "m="
  , bytesOf "=1"
  , bytesOf "m=19456"
  , bytesOf "t=2"
  , bytesOf "p=1"
  , bytesOf "m=0019456"
  , bytesOf "m=999999999"
  , bytesOf "m=1000000000"
  , bytesOf "M=19456"
  , bytesOf "mem=19456"
  , bytesOf " m=1"
  , bytesOf "m =1"
  , bytesOf "m= 1"
  , bytesOf "m=1 "
  , bytesOf "m=+1"
  , bytesOf "m=-1"
  , bytesOf "m=0x10"
  , bytesOf "m=1,t=2"
  , bytesOf "t=1=2"
  , [109, 61, 49, 0]
  , [109, 0, 61, 49]
  ]

def paramSegmentVectors : List SegmentVector :=
  let curated := curatedSegmentInputs.map makeSegmentVec
  let grid := segKeys.flatMap (fun k =>
    segVals.map (fun v => makeSegmentVec (bytesOf (k ++ "=" ++ v))))
  let noEq := segKeys.map (fun k => makeSegmentVec (bytesOf k))
  curated ++ grid ++ noEq

-- 8d. Argon2 parameters vectors (~125 vectors)
def paramAtomSegments : List String := ["m=8", "t=1", "p=1", "m=0", "m=bad", "v=19", ""]
def paramTriples : List String := ["m=64", "t=3", "p=2"]

def curatedParamsInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf ","
  , bytesOf ",,"
  , bytesOf "m=19456,t=2,p=1"
  , bytesOf "m=0019456,t=02,p=01"
  , bytesOf "m=0,t=0,p=0"
  , bytesOf "m=999999999,t=999999999,p=999999999"
  , bytesOf "m=1000000000,t=2,p=1"
  , bytesOf "m=8"
  , bytesOf "t=5"
  , bytesOf "p=2"
  , bytesOf "p=1,t=2,m=19456"
  , bytesOf "m=19456,m=8,t=2,p=1"
  , bytesOf "t=2,t=7,p=1,p=4"
  , bytesOf "m=19456,"
  , bytesOf ",m=19456"
  , bytesOf "m=19456,,t=2,p=1"
  , bytesOf "m=8,bad,t=5"
  , bytesOf "bad,m=8,v=19,p=3,m=invalid"
  , bytesOf "m=8,t=2,p=1,extra=1"
  , bytesOf "m=19456,t=0x2,p=1"
  , bytesOf "m=19456,t=-1,p=1"
  , bytesOf "m=19456,t=+2,p=1"
  , bytesOf "m=19456,t= 2,p=1"
  , bytesOf "m=19456,t=2 ,p=1"
  , [109, 61, 56, 44, 116, 61, 50, 0]
  ]

def argon2ParamsVectors : List ParamsVector :=
  let curated := curatedParamsInputs.map makeParamsVec
  let singles := paramAtomSegments.map (fun s => makeParamsVec (bytesOf s))
  let pairs := paramAtomSegments.flatMap (fun a =>
    paramAtomSegments.map (fun b => makeParamsVec (bytesOf (a ++ "," ++ b))))
  let triples := paramTriples.flatMap (fun a =>
    paramTriples.flatMap (fun b =>
      paramTriples.map (fun c => makeParamsVec (bytesOf (a ++ "," ++ b ++ "," ++ c)))))
  curated ++ singles ++ pairs ++ triples

-- 8e. Peel temporary envelope vectors (~110 vectors)
def peelPrefixes : List String := ["tmp:0:", "tmp:9999999999:", "tmp:bad:", "tmp::"]
def peelPayloads : List String := ["", "x", "!locked$a", "rst:9999999999:h"]

def curatedPeelInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "!locked$abc"
  , bytesOf "rst:9999999999:abc"
  , bytesOf "$argon2id$v=19$m=19456,t=2,p=1$s$t"
  , bytesOf "argon2id$m=19456,t=2,p=1$s$t"
  , bytesOf "tmp"
  , bytesOf "tmp:"
  , bytesOf "tmpx:9999999999:abc"
  , bytesOf "TMP:9999999999:abc"
  , bytesOf "tmp:9999999999"
  , bytesOf "tmp::abc"
  , bytesOf "tmp:-1:abc"
  , bytesOf "tmp:+9999999999:abc"
  , bytesOf "tmp: 9999999999:abc"
  , bytesOf "tmp:9999999999 :abc"
  , bytesOf "tmp:0x999999999:abc"
  , bytesOf "tmp:9999999999999999999:abc"
  , bytesOf "tmp:0:abc"
  , bytesOf "tmp:1:abc"
  , bytesOf "tmp:1700000000:abc"
  , bytesOf "tmp:9000000000:abc"
  , bytesOf "tmp:000000009000000000:abc"
  , bytesOf "tmp:999999999999999999:"
  , bytesOf "tmp:9999999999:tmp:0:abc"
  , bytesOf "tmp:0:tmp:9999999999:abc"
  , bytesOf "tmp:9999999999:tmp:99999999999:tmp:9000000000:ok"
  , [116, 109, 112, 58, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 0, 97]
  , [116, 109, 112, 58, 57, 0, 58, 97]
  , bytesOf "tmp:9999999999:tmp:9999999999:!locked$x"
  , bytesOf "tmp:0000000000000000001:x"
  ]

def peelTemporaryVectors : List PeelVector :=
  let curated := curatedPeelInputs.map makePeelVec
  let layer1 := peelPrefixes.flatMap (fun pr =>
    peelPayloads.map (fun pl => makePeelVec (bytesOf (pr ++ pl))))
  let layer2 := peelPrefixes.flatMap (fun p1 =>
    peelPrefixes.flatMap (fun p2 =>
      peelPayloads.map (fun pl => makePeelVec (bytesOf (p1 ++ p2 ++ pl)))))
  curated ++ layer1 ++ layer2

-- 8f. Password envelope classification & fast-rejection vectors (~105 vectors)
-- NOTE: All PHC / legacy envelopes here intentionally fail fast before Argon2 hashing
-- (empty/short salt, empty/short tag, bad parameters, bad header, or locked/reset/expired).
def envelopePwSamples : List String := ["", "pw"]
def envelopeStoredSamples : List String :=
  [ ""
  , "plaintext"
  , "!locked"
  , "!locked$"
  , "!locked$argon2id$v=19$m=19456,t=2,p=1$s$t"
  , "rst:9999999999:0000"
  , "tmp:0:$argon2id$v=19$m=19456,t=2,p=1$s$t"
  , "tmp:bad:$argon2id$v=19$m=19456,t=2,p=1$s$t"
  , "tmp:9999999999:"
  , "tmp:9999999999:!locked$x"
  , "tmp:9999999999:rst:9999999999:0000"
  , "tmp:9999999999:$argon2id$v=19$m=19456,t=2,p=1$s$t"
  , "tmp:9999999999:tmp:9999999999:$argon2id$v=19$m=19456,t=2,p=1$s$t"
  , "$"
  , "$$$$$"
  , "$argon2id$v=19$m=19456,t=2,p=1$s"
  , "$argon2id$v=19$m=19456,t=2,p=1$s$t$extra"
  , "$argon2i$v=19$m=19456,t=2,p=1$s$t"
  , "$argon2d$v=19$m=19456,t=2,p=1$s$t"
  , "$argon2id$v=18$m=19456,t=2,p=1$s$t"
  , "$argon2id$v=19$$s$t"
  , "$argon2id$v=19$bad$s$t"
  , "$argon2id$v=19$m=19456,$s$t"
  , "$argon2id$v=19$m=19456,t=2,p=2$s$t"
  , "$argon2id$v=19$m=0,t=0,p=0$s$t"
  , "$argon2id$v=19$m=8$s$t"
  , "$argon2id$v=19$m=19456,t=2,p=1$$"
  , "$argon2id$v=19$m=19456,t=2,p=1$not!base64$t"
  , "argon2id$"
  , "argon2id$m=19456,t=2,p=1$s"
  , "argon2id$m=19456,t=2,p=1$s$t$extra"
  , "argon2id$m=19456,t=2,p=1$s$t"
  , "argon2id$bad$s$t"
  , "argon2id$$s$t"
  , "argon2id$m=8,bad$s$t"
  , "tmp:9999999999:argon2id$bad$s$t"
  , "argon2id$m=19456,t=2,p=1$$"
  , "argon2i$m=19456,t=2,p=1$s$t"
  ]

def passwordClassifyVectors : List PasswordVector :=
  let grid := envelopePwSamples.flatMap (fun pw =>
    envelopeStoredSamples.map (fun st => makePasswordVec (bytesOf pw) (bytesOf st)))
  let extra :=
    [ makePasswordVec [112] (bytesOf "tmp:9999999999:tmp:0:argon2id$m=19456,t=2,p=1$s$t")
    , makePasswordVec [112] (bytesOf "junk$argon2id$v=19$m=19456,t=2,p=1$s$t")
    , makePasswordVec [112] [36, 97, 114, 103, 111, 110, 50, 105, 100, 36, 118, 61, 49, 57, 36, 109, 61, 56, 36, 0, 36, 0]
    -- Positive Argon2id verification & migration vectors (libsodium ground truth)
    , makePasswordVec (bytesOf knownCorrectPw) (bytesOf knownValidPhcCurrent)
    , makePasswordVec (bytesOf "wrong-password") (bytesOf knownValidPhcCurrent)
    , makePasswordVec (bytesOf knownCorrectPw) (bytesOf knownValidPhcBelow)
    , makePasswordVec (bytesOf "wrong-password") (bytesOf knownValidPhcBelow)
    , makePasswordVec (bytesOf knownCorrectPw) (bytesOf knownValidLegacy)
    , makePasswordVec (bytesOf "wrong-password") (bytesOf knownValidLegacy)
    , makePasswordVec (bytesOf knownCorrectPw) (bytesOf ("tmp:9999999999:" ++ knownValidPhcCurrent))
    , makePasswordVec (bytesOf knownCorrectPw) (bytesOf ("tmp:9999999999:" ++ knownValidLegacy))
    -- run_the_argon2id_comparison boundary rejections (all with valid parameter syntax)
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0e$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE")     -- 15-byte salt
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHxA$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE") -- 17-byte salt
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$EBESExQVFhcYGRobHB0e")                           -- 15-byte tag
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$EBESExQVFhcYGRobHB0eHw")                         -- 16-byte tag (runs Argon2, wrong tag -> false)
    , makePasswordVec (bytesOf "pw") (bytesOf "argon2id$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw==$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgo=")         -- 31-byte legacy tag
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=2$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE")    -- p=2
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=0$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE")    -- p=0
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=7,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE")        -- m=7
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=0,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE")    -- t=0
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHx$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE")    -- non-canonical salt trailing bits
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=1$EBESExQVFhcYGRobHB0eHw$I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpF")    -- non-canonical tag trailing bits
    , makePasswordVec (bytesOf "pw") (bytesOf "$argon2id$v=19$m=19456,t=2,p=1$s$t$")                                                                     -- 7 slots
    , makePasswordVec (bytesOf "pw") (bytesOf "argon2id$m=19456,t=2,p=1$s$t$")                                                                          -- 5 slots
    ]
  grid ++ extra

-- 8g. Reset-link raw rejection vectors (~120 vectors)
def resetRawPrefixes : List String := ["", "rst:", "RST:", "tmp:9999999999:"]
def resetRawDeadlines : List String := ["", "0", "1700000000", "9999999999", "-1", "9999999999999999999", "abc"]
def resetRawDigests : List String :=
  [ ""
  , "00"
  , String.ofList (List.replicate 63 '0')
  , String.ofList (List.replicate 64 '0')
  , String.ofList (List.replicate 65 '0')
  ]

def resetRawVectors : List ResetRawVector :=
  let sec := bytesOf "secret-reset-key"
  let validDigest9b := hexEncode (sha256 (bytesOf "9000000000:" ++ sec))
  let validDigest1 := hexEncode (sha256 (bytesOf "1700000000:" ++ sec))
  let validEnv := bytesOf "rst:9000000000:" ++ validDigest9b
  let flipFirstHex : List UInt8 → List UInt8
    | [] => []
    | b :: bs => (if b == 48 then 49 else 48) :: bs
  let flipMidHex (bs : List UInt8) : List UInt8 :=
    bs.take 32 ++ flipFirstHex (bs.drop 32)
  let flipLastHex (bs : List UInt8) : List UInt8 :=
    bs.take 63 ++ flipFirstHex (bs.drop 63)
  let upperHex (bs : List UInt8) : List UInt8 :=
    bs.map fun b => if 97 ≤ b && b ≤ 102 then b - 32 else b
  let curated :=
    [ makeResetRawVec validEnv sec                                                                     -- positive match
    , makeResetRawVec (bytesOf "rst:09000000000:" ++ validDigest9b) sec                                -- leading-zero canonical mismatch
    , makeResetRawVec (bytesOf "rst:9000000001:" ++ validDigest9b) sec                                -- tampered deadline with original digest
    , makeResetRawVec (bytesOf "rst:9000000000:" ++ upperHex validDigest9b) sec                       -- uppercase hex digest
    , makeResetRawVec (bytesOf "rst:9000000000:" ++ flipMidHex validDigest9b) sec                     -- middle byte flip
    , makeResetRawVec (bytesOf "rst:9000000000:" ++ flipLastHex validDigest9b) sec                    -- last byte flip
    , makeResetRawVec validEnv (bytesOf "wrong-secret")                                               -- wrong secret
    , makeResetRawVec (validEnv ++ bytesOf ":extra") sec                                              -- trailing :extra
    , makeResetRawVec (bytesOf "rst:1700000000:" ++ validDigest1) sec                                 -- expired valid signature
    , makeResetRawVec (bytesOf "rst:9000000000:" ++ hexEncode (sha256 (bytesOf "9000000000:"))) []   -- empty secret rejected!
    , makeResetRawVec (bytesOf "rst:9000000000:" ++ hexEncode (sha256 (bytesOf "9000000000:a" ++ [0] ++ bytesOf "b"))) (bytesOf "a" ++ [0] ++ bytesOf "b") -- NUL in secret
    , makeResetRawVec (bytesOf "rst:9000000000:" ++ hexEncode (sha256 (bytesOf "9000000000:a" ++ [0] ++ bytesOf "b"))) (bytesOf "a" ++ [0] ++ bytesOf "c") -- mismatch after NUL
    , makeResetRawVec (bytesOf "rst:-9223372036854775808:00") sec
    , makeResetRawVec (bytesOf "rst:9223372036854775807:00") sec
    , makeResetRawVec (bytesOf "rst:9999999999") (bytesOf "sec")
    , makeResetRawVec (bytesOf "rst:") (bytesOf "sec")
    , makeResetRawVec (bytesOf "!locked$rst:9999999999:00") (bytesOf "sec")
    , makeResetRawVec (bytesOf "rst: 9999999999:00") (bytesOf "sec")
    , makeResetRawVec (bytesOf "rst:+9999999999:00") (bytesOf "sec")
    , makeResetRawVec (bytesOf "rst:0x999999999:00") (bytesOf "sec")
    , makeResetRawVec [114, 115, 116, 58, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 0] (bytesOf "sec")
    ]
  let grid := resetRawPrefixes.flatMap (fun pr =>
    resetRawDeadlines.flatMap (fun dl =>
      resetRawDigests.map (fun dg =>
        makeResetRawVec (bytesOf (pr ++ dl ++ ":" ++ dg)) (bytesOf "secret"))))
  curated ++ grid

-- 8h. Reset-link sign/verify round-trip vectors (including longMin / longMax)
def resetSignDeadlines : List Int :=
  [-9223372036854775808, -1, 0, 1, 1700000000, 9000000000, 9999999999, 999999999999999999, 1000000000000000000, 9223372036854775807]
def resetSignSecrets : List String :=
  ["", "s", "a:b", "0123456789abcdef0123456789abcdef"]

def resetSignVectors : List ResetSignVector :=
  resetSignDeadlines.flatMap (fun d =>
    resetSignSecrets.map (fun s => makeResetSignVec d (bytesOf s)))

-- Total vector count sanity:
-- 188 + 61 + 75 + 125 + 110 + 79 + 147 + 32 = ~817 vectors (well inside 200..3000)

-- ============================================================
-- 9. C3 CONFORMANCE TEST GENERATOR
-- ============================================================

def emitCappedDigitEntry (v : CappedDigitVector) : String :=
  let (hasVal, val) := match v.expected with
    | none => (false, 0)
    | some n => (true, n)
  "\t{ .number_span = " ++ c3Bytes v.span ++
  ", .max_digits = " ++ toString v.maxDigits ++
  ", .has_value = " ++ c3Bool hasVal ++
  ", .expected_value = " ++ c3Long val ++ " }"

def emitDeadlineEntry (v : DeadlineVector) : String :=
  let (hasVal, val) := match v.expected with
    | none => (false, 0)
    | some n => (true, n)
  "\t{ .number_span = " ++ c3Bytes v.span ++
  ", .has_value = " ++ c3Bool hasVal ++
  ", .expected_value = " ++ c3Long val ++ " }"

def emitSegmentEntry (v : SegmentVector) : String :=
  let (ok, p) := match v.result with
    | .ok nextP => (true, nextP)
    | .error _ => (false, Argon2Parameters.default)
  "\t{ .segment_span = " ++ c3Bytes v.span ++
  ", .expected_ok = " ++ c3Bool ok ++
  ", .expected_memory = " ++ c3Long p.memoryKibibytes ++
  ", .expected_time_cost = " ++ c3Long p.timeCost ++
  ", .expected_parallelism = " ++ c3Long p.parallelism ++ " }"

def emitParamsEntry (v : ParamsVector) : String :=
  "\t{ .parameters_span = " ++ c3Bytes v.span ++
  ", .expected_memory = " ++ c3Long v.detailed.parameters.memoryKibibytes ++
  ", .expected_time_cost = " ++ c3Long v.detailed.parameters.timeCost ++
  ", .expected_parallelism = " ++ c3Long v.detailed.parameters.parallelism ++
  ", .expected_raised_flag = " ++ c3Bool v.raisedFlag ++
  ", .expected_known_invalid = " ++ c3Bool v.detailed.knownValueWasInvalid ++
  ", .expected_unknown_segment = " ++ c3Bool v.detailed.unknownSegmentSeen ++
  ", .expected_unknown_name = " ++ c3Bool v.detailed.unknownNameSeen ++ " }"

def emitPeelEntry (v : PeelVector) : String :=
  let (hasVal, peeled) := match v.expected with
    | none => (false, [])
    | some p => (true, p)
  "\t{ .stored = " ++ c3Bytes v.stored ++
  ", .has_value = " ++ c3Bool hasVal ++
  ", .expected_peeled = " ++ c3Bytes peeled ++ " }"

def emitPasswordEntry (v : PasswordVector) : String :=
  "\t{ .password = " ++ c3Bytes v.password ++
  ", .stored = " ++ c3Bytes v.stored ++
  ", .expected_current_matches = " ++ c3Bool v.currentMatches ++
  ", .expected_needs_migration = " ++ c3Bool v.needsMigration ++ " }"

def emitResetRawEntry (v : ResetRawVector) : String :=
  "\t{ .envelope = " ++ c3Bytes v.envelope ++
  ", .secret = " ++ c3Bytes v.secret ++
  ", .expected_matches = " ++ c3Bool v.expectedMatches ++ " }"

def emitResetSignEntry (v : ResetSignVector) : String :=
  "\t{ .deadline = " ++ c3Long v.deadline ++
  ", .secret = " ++ c3Bytes v.secret ++
  ", .expected_signed_matches = " ++ c3Bool v.expectedMatches ++ " }"

def emitArray {α : Type} (structName constName : String) (items : List α) (fmt : α → String) : String :=
  "const " ++ structName ++ "[" ++ toString items.length ++ "] " ++ constName ++ " = {\n" ++
  String.intercalate ",\n" (items.map fmt) ++ "\n};\n"

def c3ConformanceSource : String :=
  "module foundation::auth;\n\n" ++
  "struct LeanPasswordEnvelopeCappedDigitVector\n{\n" ++
  "\tString number_span;\n" ++
  "\tsz max_digits;\n" ++
  "\tbool has_value;\n" ++
  "\tlong expected_value;\n" ++
  "}\n\n" ++
  "struct LeanPasswordEnvelopeDeadlineVector\n{\n" ++
  "\tString number_span;\n" ++
  "\tbool has_value;\n" ++
  "\tlong expected_value;\n" ++
  "}\n\n" ++
  "struct LeanPasswordEnvelopeSegmentVector\n{\n" ++
  "\tString segment_span;\n" ++
  "\tbool expected_ok;\n" ++
  "\tlong expected_memory;\n" ++
  "\tlong expected_time_cost;\n" ++
  "\tlong expected_parallelism;\n" ++
  "}\n\n" ++
  "struct LeanPasswordEnvelopeParamsVector\n{\n" ++
  "\tString parameters_span;\n" ++
  "\tlong expected_memory;\n" ++
  "\tlong expected_time_cost;\n" ++
  "\tlong expected_parallelism;\n" ++
  "\tbool expected_raised_flag;\n" ++
  "\tbool expected_known_invalid;\n" ++
  "\tbool expected_unknown_segment;\n" ++
  "\tbool expected_unknown_name;\n" ++
  "}\n\n" ++
  "struct LeanPasswordEnvelopePeelVector\n{\n" ++
  "\tString stored;\n" ++
  "\tbool has_value;\n" ++
  "\tString expected_peeled;\n" ++
  "}\n\n" ++
  "struct LeanPasswordEnvelopePasswordVector\n{\n" ++
  "\tString password;\n" ++
  "\tString stored;\n" ++
  "\tbool expected_current_matches;\n" ++
  "\tbool expected_needs_migration;\n" ++
  "}\n\n" ++
  "struct LeanPasswordEnvelopeResetRawVector\n{\n" ++
  "\tString envelope;\n" ++
  "\tString secret;\n" ++
  "\tbool expected_matches;\n" ++
  "}\n\n" ++
  "struct LeanPasswordEnvelopeResetSignVector\n{\n" ++
  "\tlong deadline;\n" ++
  "\tString secret;\n" ++
  "\tbool expected_signed_matches;\n" ++
  "}\n\n" ++
  emitArray "LeanPasswordEnvelopeCappedDigitVector" "LEAN_PASSWORD_ENVELOPE_CAPPED_DIGIT_VECTORS" cappedDigitVectors emitCappedDigitEntry ++ "\n" ++
  emitArray "LeanPasswordEnvelopeDeadlineVector" "LEAN_PASSWORD_ENVELOPE_DEADLINE_VECTORS" deadlineVectors emitDeadlineEntry ++ "\n" ++
  emitArray "LeanPasswordEnvelopeSegmentVector" "LEAN_PASSWORD_ENVELOPE_SEGMENT_VECTORS" paramSegmentVectors emitSegmentEntry ++ "\n" ++
  emitArray "LeanPasswordEnvelopeParamsVector" "LEAN_PASSWORD_ENVELOPE_PARAMS_VECTORS" argon2ParamsVectors emitParamsEntry ++ "\n" ++
  emitArray "LeanPasswordEnvelopePeelVector" "LEAN_PASSWORD_ENVELOPE_PEEL_VECTORS" peelTemporaryVectors emitPeelEntry ++ "\n" ++
  emitArray "LeanPasswordEnvelopePasswordVector" "LEAN_PASSWORD_ENVELOPE_PASSWORD_VECTORS" passwordClassifyVectors emitPasswordEntry ++ "\n" ++
  emitArray "LeanPasswordEnvelopeResetRawVector" "LEAN_PASSWORD_ENVELOPE_RESET_RAW_VECTORS" resetRawVectors emitResetRawEntry ++ "\n" ++
  emitArray "LeanPasswordEnvelopeResetSignVector" "LEAN_PASSWORD_ENVELOPE_RESET_SIGN_VECTORS" resetSignVectors emitResetSignEntry ++ "\n" ++
  "fn void lean_password_envelope_prefixes_test() @test\n{\n" ++
  "\ttest::@check(PasswordPrefix.LOCKED.text == " ++ c3Bytes lockedPrefixBytes ++ ", \"locked prefix matches\");\n" ++
  "\ttest::@check(PasswordPrefix.TEMPORARY.text == " ++ c3Bytes temporaryPrefixBytes ++ ", \"temporary prefix matches\");\n" ++
  "\ttest::@check(PasswordPrefix.RESET_LINK.text == " ++ c3Bytes resetLinkPrefixBytes ++ ", \"reset_link prefix matches\");\n" ++
  "\ttest::@check(PasswordPrefix.PHC_HASH.text == " ++ c3Bytes phcHashPrefixBytes ++ ", \"phc_hash prefix matches\");\n" ++
  "\ttest::@check(Argon2Parameter.MEMORY.key == " ++ c3Bytes Argon2Parameter.memory.keyBytes ++ ", \"memory key matches\");\n" ++
  "\ttest::@check(Argon2Parameter.TIME_COST.key == " ++ c3Bytes Argon2Parameter.timeCost.keyBytes ++ ", \"time_cost key matches\");\n" ++
  "\ttest::@check(Argon2Parameter.PARALLELISM.key == " ++ c3Bytes Argon2Parameter.parallelism.keyBytes ++ ", \"parallelism key matches\");\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_capped_digits_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_CAPPED_DIGIT_VECTORS)\n\t{\n" ++
  "\t\tlong? actual = read_the_capped_digit_number_from_the_span(vec.number_span, vec.max_digits);\n" ++
  "\t\tbool actual_has = false;\n" ++
  "\t\tlong actual_val = 0L;\n" ++
  "\t\tif (try long v = actual)\n\t\t{\n" ++
  "\t\t\tactual_has = true;\n" ++
  "\t\t\tactual_val = v;\n" ++
  "\t\t}\n" ++
  "\t\ttest::@check(actual_has == vec.has_value, \"capped_digit presence mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(actual_val == vec.expected_value, \"capped_digit value mismatch at vector %d\", idx);\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_deadlines_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_DEADLINE_VECTORS)\n\t{\n" ++
  "\t\tlong? actual = read_the_deadline_number_from_the_span(vec.number_span);\n" ++
  "\t\tbool actual_has = false;\n" ++
  "\t\tlong actual_val = 0L;\n" ++
  "\t\tif (try long v = actual)\n\t\t{\n" ++
  "\t\t\tactual_has = true;\n" ++
  "\t\t\tactual_val = v;\n" ++
  "\t\t}\n" ++
  "\t\ttest::@check(actual_has == vec.has_value, \"deadline presence mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(actual_val == vec.expected_value, \"deadline value mismatch at vector %d\", idx);\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_param_segments_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_SEGMENT_VECTORS)\n\t{\n" ++
  "\t\tArgon2Parameters params = { .memory_kibibytes = 19456L, .time_cost = 2L, .parallelism = 1L };\n" ++
  "\t\tbool actual_ok = true;\n" ++
  "\t\tif (catch read_one_parameter_segment(vec.segment_span, &params))\n\t\t{\n" ++
  "\t\t\tactual_ok = false;\n" ++
  "\t\t}\n" ++
  "\t\ttest::@check(actual_ok == vec.expected_ok, \"segment status mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(params.memory_kibibytes == vec.expected_memory, \"segment memory mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(params.time_cost == vec.expected_time_cost, \"segment time_cost mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(params.parallelism == vec.expected_parallelism, \"segment parallelism mismatch at vector %d\", idx);\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_argon2_params_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_PARAMS_VECTORS)\n\t{\n" ++
  "\t\tArgon2Parameters params = { };\n" ++
  "\t\tbool known_invalid = false;\n" ++
  "\t\tbool unknown_segment = false;\n" ++
  "\t\tbool unknown_name = false;\n" ++
  "\t\tread_the_argon2_parameters(vec.parameters_span, &params, &known_invalid, &unknown_segment, &unknown_name);\n" ++
  "\t\ttest::@check(params.memory_kibibytes == vec.expected_memory, \"params memory mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(params.time_cost == vec.expected_time_cost, \"params time_cost mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(params.parallelism == vec.expected_parallelism, \"params parallelism mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(known_invalid == vec.expected_known_invalid, \"params known_invalid mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(unknown_segment == vec.expected_unknown_segment, \"params unknown_segment mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(unknown_name == vec.expected_unknown_name, \"params unknown_name mismatch at vector %d\", idx);\n" ++
  "\t\tArgon2ParametersParse parsed = check_if_the_argon2_parameters_raised_a_flag(vec.parameters_span);\n" ++
  "\t\ttest::@check(parsed.raised_flag == vec.expected_raised_flag, \"params raised_flag mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(parsed.parameters.memory_kibibytes == vec.expected_memory, \"parsed memory mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(parsed.parameters.time_cost == vec.expected_time_cost, \"parsed time_cost mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(parsed.parameters.parallelism == vec.expected_parallelism, \"parsed parallelism mismatch at vector %d\", idx);\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_peel_temporary_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_PEEL_VECTORS)\n\t{\n" ++
  "\t\tString? actual = peel_the_temporary_envelopes(vec.stored);\n" ++
  "\t\tbool actual_has = false;\n" ++
  "\t\tString actual_peeled = \"\";\n" ++
  "\t\tif (try String s = actual)\n\t\t{\n" ++
  "\t\t\tactual_has = true;\n" ++
  "\t\t\tactual_peeled = s;\n" ++
  "\t\t}\n" ++
  "\t\ttest::@check(actual_has == vec.has_value, \"peel presence mismatch at vector %d\", idx);\n" ++
  "\t\tif (actual_has && vec.has_value)\n\t\t{\n" ++
  "\t\t\ttest::@check(actual_peeled == vec.expected_peeled, \"peel text mismatch at vector %d\", idx);\n" ++
  "\t\t}\n" ++
  "\t}\n" ++
  "\tlong now_sec = get_the_current_time();\n" ++
  "\twhile (get_the_current_time() != now_sec) { now_sec = get_the_current_time(); }\n" ++
  "\tString at_now = string::tformat(\"tmp:%d:ok\", now_sec);\n" ++
  "\tString before_now = string::tformat(\"tmp:%d:ok\", now_sec - 1L);\n" ++
  "\tString after_now = string::tformat(\"tmp:%d:ok\", now_sec + 60L);\n" ++
  "\tif (get_the_current_time() == now_sec)\n\t{\n" ++
  "\t\tString? r_at = peel_the_temporary_envelopes(at_now);\n" ++
  "\t\ttest::@check(!@catch(r_at), \"peel accepts deadline == now\");\n" ++
  "\t\tString? r_before = peel_the_temporary_envelopes(before_now);\n" ++
  "\t\ttest::@check(@catch(r_before), \"peel refuses deadline == now - 1\");\n" ++
  "\t\tString? r_after = peel_the_temporary_envelopes(after_now);\n" ++
  "\t\ttest::@check(!@catch(r_after), \"peel accepts deadline == now + 60\");\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_password_classify_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_PASSWORD_VECTORS)\n\t{\n" ++
  "\t\tPasswordVerdict verdict = check_the_password(vec.password, vec.stored);\n" ++
  "\t\ttest::@check(verdict.current_matches == vec.expected_current_matches, \"password current_matches mismatch at vector %d\", idx);\n" ++
  "\t\ttest::@check(verdict.needs_migration == vec.expected_needs_migration, \"password needs_migration mismatch at vector %d\", idx);\n" ++
  "\t}\n" ++
  "\tPasswordVerdict direct_junk = check_the_phc(" ++ c3Text knownCorrectPw ++ ", " ++ c3Text ("junk" ++ knownValidPhcCurrent) ++ ");\n" ++
  "\ttest::@check(!direct_junk.current_matches && !direct_junk.needs_migration, \"direct check_the_phc refuses non-empty prefix before $\");\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_reset_raw_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_RESET_RAW_VECTORS)\n\t{\n" ++
  "\t\tbool actual = check_if_the_reset_link_secret_matches(vec.envelope, vec.secret);\n" ++
  "\t\ttest::@check(actual == vec.expected_matches, \"reset raw match mismatch at vector %d\", idx);\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_password_envelope_reset_sign_test() @test\n{\n" ++
  "\tforeach (idx, vec : LEAN_PASSWORD_ENVELOPE_RESET_SIGN_VECTORS)\n\t{\n" ++
  "\t\tString signed_env = sign_the_reset_link_secret(vec.deadline, vec.secret);\n" ++
  "\t\tbool actual = check_if_the_reset_link_secret_matches(signed_env, vec.secret);\n" ++
  "\t\ttest::@check(actual == vec.expected_signed_matches, \"reset sign match mismatch at vector %d\", idx);\n" ++
  "\t\tString tampered = string::tformat(\"X%s\", signed_env[1..]);\n" ++
  "\t\ttest::@check(!check_if_the_reset_link_secret_matches(tampered, vec.secret), \"reset tampered prefix refused at vector %d\", idx);\n" ++
  "\t\tif (vec.expected_signed_matches && vec.deadline < 100000000000000000L)\n\t\t{\n" ++
  "\t\t\tString padded = string::tformat(\"rst:0%s\", signed_env[4..]);\n" ++
  "\t\t\ttest::@check(check_if_the_reset_link_secret_matches(padded, vec.secret), \"reset leading zero accepted at vector %d\", idx);\n" ++
  "\t\t}\n" ++
  "\t}\n" ++
  "\tlong now_sec = get_the_current_time();\n" ++
  "\twhile (get_the_current_time() != now_sec) { now_sec = get_the_current_time(); }\n" ++
  "\tString env_at = sign_the_reset_link_secret(now_sec, \"boundary-secret\");\n" ++
  "\tString env_before = sign_the_reset_link_secret(now_sec - 1L, \"boundary-secret\");\n" ++
  "\tif (get_the_current_time() == now_sec)\n\t{\n" ++
  "\t\ttest::@check(check_if_the_reset_link_secret_matches(env_at, \"boundary-secret\"), \"reset accepts deadline == now\");\n" ++
  "\t\ttest::@check(!check_if_the_reset_link_secret_matches(env_before, \"boundary-secret\"), \"reset refuses deadline == now - 1\");\n" ++
  "\t}\n" ++
  "}\n"

def generated : List (String × String) :=
  [("lean_passwordenvelope_conformance_test.c3", c3ConformanceSource)]

end AuthSpec.PasswordEnvelope

