import AuthSpec.Emit

namespace AuthSpec.Base64AndCompare

open AuthSpec.Emit

/-!
  # Base64AndCompare

  Lean 4 model, declarative RFC 4648 / constant-time equality specification,
  correctness & security proofs, and conformance vector generator for:
  - `decode_the_base64_span` (`src/password.c3` + `std::encoding::base64`)
  - `compare_the_bytes_in_constant_time` (`src/password.c3` + `std::crypto::safe_compare`)
-/

/-! ## 1. Bit-level & UInt8 helper lemmas -/

theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  simpa using congrArg UInt8.ofNat h

theorem u8_or_eq_zero (a b : UInt8) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  have h1 : (a ||| b) = 0 ↔ (a ||| b).toBitVec = 0#8 :=
    ⟨fun h => by simp [h], fun h => UInt8.eq_of_toBitVec_eq h⟩
  rw [h1, UInt8.toBitVec_or, BitVec.or_eq_zero_iff]
  exact ⟨fun ⟨ha, hb⟩ => ⟨UInt8.eq_of_toBitVec_eq ha, UInt8.eq_of_toBitVec_eq hb⟩,
         fun ⟨ha, hb⟩ => ⟨by simp [ha], by simp [hb]⟩⟩

theorem u8_xor_eq_zero (a b : UInt8) : (a ^^^ b) = 0 ↔ a = b := by
  have h1 : (a ^^^ b) = 0 ↔ (a ^^^ b).toBitVec = 0#8 :=
    ⟨fun h => by simp [h], fun h => UInt8.eq_of_toBitVec_eq h⟩
  rw [h1, UInt8.toBitVec_xor, BitVec.xor_eq_zero_iff]
  exact ⟨UInt8.eq_of_toBitVec_eq, fun h => by simp [h]⟩

/-! ## 2. Executable Model: `compare_the_bytes_in_constant_time` -/

def safeCompareAux : List UInt8 → List UInt8 → UInt8 → UInt8
  | [], [], acc => acc
  | a :: as, b :: bs, acc => safeCompareAux as bs (acc ||| (a ^^^ b))
  | _, _, _ => 1

def compareTheBytesInConstantTime (left right : List UInt8) : Bool :=
  if left.length != right.length then false
  else safeCompareAux left right 0 == 0

/-! ## 3. Declarative Spec & Proofs: `compare_the_bytes_in_constant_time` -/

def compareSpec (left right : List UInt8) : Bool :=
  decide (left = right)

theorem safeCompareAux_nonzero_preserved (as bs : List UInt8) (acc : UInt8) (h : acc ≠ 0) :
    safeCompareAux as bs acc ≠ 0 := by
  induction as generalizing bs acc with
  | nil =>
    cases bs with
    | nil => exact h
    | cons _ _ => simp [safeCompareAux]
  | cons a as ih =>
    cases bs with
    | nil => simp [safeCompareAux]
    | cons b bs =>
      simp only [safeCompareAux]
      apply ih
      intro h0
      rw [u8_or_eq_zero] at h0
      exact h h0.1

theorem safeCompareAux_zero_iff (left right : List UInt8) (hlen : left.length = right.length) :
    safeCompareAux left right 0 = 0 ↔ left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp [safeCompareAux]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases right with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlen' : as.length = bs.length := by omega
      simp only [safeCompareAux]
      constructor
      · intro h
        have hne : (0 ||| (a ^^^ b)) = 0 := by
          by_cases hc : (0 ||| (a ^^^ b)) = 0
          · exact hc
          · exact absurd h (safeCompareAux_nonzero_preserved as bs (0 ||| (a ^^^ b)) hc)
        have hxor : (a ^^^ b) = 0 := by
          rw [u8_or_eq_zero] at hne
          exact hne.2
        have hab : a = b := (u8_xor_eq_zero a b).mp hxor
        have hrest : safeCompareAux as bs 0 = 0 := by
          simpa [hab, UInt8.xor_self] using h
        have has : as = bs := (ih bs hlen').mp hrest
        simp [hab, has]
      · intro h
        injection h with hab has
        subst hab; subst has
        have hzero : (0 : UInt8) ||| (a ^^^ a) = 0 := by simp [UInt8.xor_self]
        rw [hzero]
        exact (ih as hlen').mpr rfl

theorem compare_eq_iff (left right : List UInt8) :
    compareTheBytesInConstantTime left right = true ↔ left = right := by
  unfold compareTheBytesInConstantTime
  by_cases hlen : left.length = right.length
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    exact safeCompareAux_zero_iff left right hlen
  · have hne : (left.length != right.length) = true := bne_iff_ne.mpr hlen
    simp only [hne, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro heq
    subst heq
    exact hlen rfl

theorem compare_spec_eq (left right : List UInt8) :
    compareTheBytesInConstantTime left right = compareSpec left right := by
  unfold compareSpec
  by_cases h : left = right
  · have htrue := (compare_eq_iff left right).mpr h
    rw [htrue]
    simp [h]
  · have hfalse : compareTheBytesInConstantTime left right = false := by
      cases hc : compareTheBytesInConstantTime left right
      · simp_all
      · exact absurd ((compare_eq_iff left right).mp hc) h
    simp [h, hfalse]

theorem compare_refl (bs : List UInt8) :
    compareTheBytesInConstantTime bs bs = true :=
  (compare_eq_iff bs bs).mpr rfl

theorem compare_symm (left right : List UInt8) :
    compareTheBytesInConstantTime left right = compareTheBytesInConstantTime right left := by
  rw [compare_spec_eq, compare_spec_eq]
  unfold compareSpec
  by_cases h : left = right
  · subst h; simp
  · have h' : right ≠ left := fun heq => h heq.symm
    simp [h, h']

theorem compare_length_mismatch (left right : List UInt8) (h : left.length ≠ right.length) :
    compareTheBytesInConstantTime left right = false := by
  unfold compareTheBytesInConstantTime
  simp [bne_iff_ne.mpr h]

theorem compare_diff_at_index (left right : List UInt8)
    (hdiff : ∃ i : Nat, left[i]? ≠ right[i]?) :
    compareTheBytesInConstantTime left right = false := by
  cases hc : compareTheBytesInConstantTime left right
  · simp_all
  · have heq := (compare_eq_iff left right).mp hc
    subst heq
    rcases hdiff with ⟨i, hi⟩
    exact absurd rfl hi

theorem compare_after_nul (prefixBytes a b : List UInt8) :
    compareTheBytesInConstantTime (prefixBytes ++ [0] ++ a) (prefixBytes ++ [0] ++ b) =
      compareTheBytesInConstantTime a b := by
  rw [compare_spec_eq, compare_spec_eq]
  unfold compareSpec
  by_cases h : a = b
  · subst h; simp
  · have hneq : prefixBytes ++ [0] ++ a ≠ prefixBytes ++ [0] ++ b := by
      intro heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h1 := List.append_cancel_left heq
      injection h1 with _ h2
      exact h h2
    simp [h]

def safeCompareTrace : List UInt8 → List UInt8 → UInt8 → Nat → (UInt8 × List Nat)
  | [], [], acc, _ => (acc, [])
  | a :: as, b :: bs, acc, idx =>
    let rest := safeCompareTrace as bs (acc ||| (a ^^^ b)) (idx + 1)
    (rest.1, idx :: rest.2)
  | _, _, _, _ => (1, [])

def safeCompareSteps (left right : List UInt8) (acc : UInt8) : (UInt8 × Nat) :=
  let tr := safeCompareTrace left right acc 0
  (tr.1, tr.2.length)

private theorem list_range_succ_eq_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, ih, List.cons_append]
    congr 1
    rw [← ih, List.range_succ, List.map_append, List.map_singleton]

private theorem safeCompareTrace_visits_shifted (left right : List UInt8) (acc : UInt8) (k : Nat)
    (hlen : left.length = right.length) :
    (safeCompareTrace left right acc k).2 = (List.range left.length).map (· + k) := by
  induction left generalizing right acc k with
  | nil =>
    cases right with
    | nil => simp [safeCompareTrace]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases right with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlen' : as.length = bs.length := by omega
      simp only [safeCompareTrace, List.length_cons, list_range_succ_eq_cons, List.map_cons]
      have hih := ih bs (acc ||| (a ^^^ b)) (k + 1) hlen'
      rw [hih]
      simp only [List.map_map, Function.comp_def]
      congr 1
      · omega
      · apply List.map_congr_left
        intro x _
        omega

theorem safeCompareTrace_fst_eq (left right : List UInt8) (acc : UInt8) (k : Nat)
    (hlen : left.length = right.length) :
    (safeCompareTrace left right acc k).1 = safeCompareAux left right acc := by
  induction left generalizing right acc k with
  | nil =>
    cases right with
    | nil => simp [safeCompareTrace, safeCompareAux]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases right with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlen' : as.length = bs.length := by omega
      simp only [safeCompareTrace, safeCompareAux]
      exact ih bs (acc ||| (a ^^^ b)) (k + 1) hlen'

theorem safeCompareTrace_visits_all (left right : List UInt8) (acc : UInt8)
    (hlen : left.length = right.length) :
    (safeCompareTrace left right acc 0).2 = List.range left.length := by
  rw [safeCompareTrace_visits_shifted left right acc 0 hlen]
  simp

theorem safeCompareTrace_mem_iff (left right : List UInt8) (acc : UInt8)
    (hlen : left.length = right.length) (i : Nat) :
    i ∈ (safeCompareTrace left right acc 0).2 ↔ i < left.length := by
  rw [safeCompareTrace_visits_all left right acc hlen, List.mem_range]

theorem safeCompareSteps_eq_length (left right : List UInt8) (acc : UInt8)
    (hlen : left.length = right.length) :
    (safeCompareSteps left right acc).2 = left.length := by
  unfold safeCompareSteps
  dsimp only
  rw [safeCompareTrace_visits_all left right acc hlen, List.length_range]

theorem safeCompareTrace_non_short_circuiting
    (l1 r1 l2 r2 : List UInt8) (hl1 : l1.length = r1.length) (hl2 : l2.length = r2.length)
    (hsame : l1.length = l2.length) :
    (safeCompareTrace l1 r1 0 0).2 = (safeCompareTrace l2 r2 0 0).2 ∧
    (safeCompareSteps l1 r1 0).2 = (safeCompareSteps l2 r2 0).2 := by
  rw [safeCompareTrace_visits_all l1 r1 0 hl1, safeCompareTrace_visits_all l2 r2 0 hl2]
  rw [safeCompareSteps_eq_length l1 r1 0 hl1, safeCompareSteps_eq_length l2 r2 0 hl2]
  exact ⟨by rw [hsame], hsame⟩

/-! ## 4. Executable Model: `decode_the_base64_span` -/

inductive Base64Padding where
  | unpadded
  | padded
  deriving DecidableEq, Repr

def Base64Padding.padChar : Base64Padding → UInt8
  | .unpadded => 0
  | .padded   => 61

def standardReverse (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b - 65
  else if 97 ≤ b && b ≤ 122 then b - 71
  else if 48 ≤ b && b ≤ 57 then b + 4
  else if b == 43 then 62
  else if b == 47 then 63
  else 0xFF

def standardEncode (v : UInt8) : UInt8 :=
  let v6 := v &&& 0x3F
  if v6 < 26 then v6 + 65
  else if v6 < 52 then v6 + 71
  else if v6 < 62 then v6 - 4
  else if v6 == 62 then 43
  else 47

def isStdBase64Byte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 43 || b == 47

inductive Base64Alphabet where
  | standard
  | url
  deriving DecidableEq, Repr

def urlReverse (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b - 65
  else if 97 ≤ b && b ≤ 122 then b - 71
  else if 48 ≤ b && b ≤ 57 then b + 4
  else if b == 45 then 62
  else if b == 95 then 63
  else 0xFF

def urlEncode (v : UInt8) : UInt8 :=
  let v6 := v &&& 0x3F
  if v6 < 26 then v6 + 65
  else if v6 < 52 then v6 + 71
  else if v6 < 62 then v6 - 4
  else if v6 == 62 then 45
  else 95

def isUrlBase64Byte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 45 || b == 95

def alphabetEncode : Base64Alphabet → UInt8 → UInt8
  | .standard => standardEncode
  | .url => urlEncode

def encodeLen (n : Nat) (padding : Base64Padding) : Nat :=
  match padding with
  | .padded => ((n + 2) / 3) * 4
  | .unpadded =>
    let trailing := n % 3
    (n / 3) * 4 + (trailing * 4 + 2) / 3

def decodeLen (n : Nat) (padding : Base64Padding) : Option Nat :=
  let dn := (n / 4) * 3
  let trailing := n % 4
  match padding with
  | .padded =>
    if trailing != 0 then none else some dn
  | .unpadded =>
    if trailing == 1 then none else some (dn + (trailing * 3) / 4)

def decodeBlock4 (b0 b1 b2 b3 : UInt8) : Option (List UInt8) :=
  let c0 := standardReverse b0
  let c1 := standardReverse b1
  let c2 := standardReverse b2
  let c3 := standardReverse b3
  if c0 == 0xFF || c1 == 0xFF || c2 == 0xFF || c3 == 0xFF then none
  else
    let group : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    some [((group >>> 16) &&& 0xFF).toUInt8, ((group >>> 8) &&& 0xFF).toUInt8, (group &&& 0xFF).toUInt8]

def decodeBlocks4 : List UInt8 → Option (List UInt8)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match decodeBlock4 b0 b1 b2 b3, decodeBlocks4 rest with
    | some out, some restOut => some (out ++ restOut)
    | _, _ => none
  | _ => none

def decodeInto (src : List UInt8) (padding : Base64Padding) (dstLen : Nat) : Option (List UInt8) :=
  if src.isEmpty then some []
  else
    match decodeLen src.length padding with
    | none => none
    | some dn =>
      if dstLen < dn then none
      else
        match padding with
        | .unpadded =>
          let trailing := src.length % 4
          let prefixLen := src.length - trailing
          let src4 := src.take prefixLen
          let tail := src.drop prefixLen
          match decodeBlocks4 src4 with
          | none => none
          | some prefixBytes =>
            if trailing == 0 then some prefixBytes
            else
              match tail with
              | [s0, s1] =>
                let c0 := standardReverse s0
                let c1 := standardReverse s1
                if c0 == 0xFF || c1 == 0xFF then none
                else
                  let group : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12)
                  some (prefixBytes ++ [((group >>> 16) &&& 0xFF).toUInt8])
              | [s0, s1, s2] =>
                let c0 := standardReverse s0
                let c1 := standardReverse s1
                let c2 := standardReverse s2
                if c0 == 0xFF || c1 == 0xFF || c2 == 0xFF then none
                else
                  let group : UInt32 :=
                    (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6)
                  some (prefixBytes ++ [((group >>> 16) &&& 0xFF).toUInt8, ((group >>> 8) &&& 0xFF).toUInt8])
              | _ => none
        | .padded =>
          let lastByte := src[src.length - 1]?.getD 0
          let src4 := if lastByte == 61 then src.take (src.length - 4) else src
          match decodeBlocks4 src4 with
          | none => none
          | some prefixBytes =>
            if lastByte != 61 then
              match src.drop (src.length - 4) with
              | [s0, s1, _, _] =>
                let c0 := standardReverse s0
                let c1 := standardReverse s1
                if c0 == 0xFF || c1 == 0xFF then none else some prefixBytes
              | _ => none
            else
              match src.drop (src.length - 4) with
              | [s0, s1, s2, s3] =>
                let c0 := standardReverse s0
                let c1 := standardReverse s1
                if c0 == 0xFF || c1 == 0xFF then none
                else if s2 == 61 then
                  if s3 != 61 then none
                  else
                    let group : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12)
                    some (prefixBytes ++ [((group >>> 16) &&& 0xFF).toUInt8])
                else if s3 == 61 then
                  let c2 := standardReverse s2
                  if c2 == 0xFF then none
                  else
                    let group : UInt32 :=
                      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6)
                    some (prefixBytes ++ [((group >>> 16) &&& 0xFF).toUInt8, ((group >>> 8) &&& 0xFF).toUInt8])
                else none
              | _ => none

def decodeTheBase64Span (fieldSpan : List UInt8) (padding : Base64Padding) (dstLen : Nat) : Option (List UInt8) :=
  match decodeLen fieldSpan.length padding with
  | none => none
  | some expectedLen =>
    if expectedLen > dstLen then none
    else
      match decodeInto fieldSpan padding dstLen with
      | none => none
      | some decodedBytes =>
        if fieldSpan.length > 0 then
          match padding with
          | .padded =>
            if fieldSpan[fieldSpan.length - 1]?.getD 0 == 61 then
              if fieldSpan[fieldSpan.length - 2]?.getD 0 == 61 then
                if (standardReverse (fieldSpan[fieldSpan.length - 3]?.getD 0) &&& 0x0F) != 0 then none
                else some decodedBytes
              else
                if (standardReverse (fieldSpan[fieldSpan.length - 2]?.getD 0) &&& 0x03) != 0 then none
                else some decodedBytes
            else some decodedBytes
          | .unpadded =>
            let remainder := fieldSpan.length % 4
            if remainder == 2 then
              if (standardReverse (fieldSpan[fieldSpan.length - 1]?.getD 0) &&& 0x0F) != 0 then none
              else some decodedBytes
            else if remainder == 3 then
              if (standardReverse (fieldSpan[fieldSpan.length - 1]?.getD 0) &&& 0x03) != 0 then none
              else some decodedBytes
            else some decodedBytes
        else some decodedBytes

/-! ## 5. Declarative Spec: RFC 4648 Canonical Base64 -/

def canonicalEncode (bytes : List UInt8) (padding : Base64Padding) : List UInt8 :=
  match bytes with
  | [] => []
  | [b0] =>
    let e0 := standardEncode (b0 >>> 2)
    let e1 := standardEncode ((b0 &&& 0x03) <<< 4)
    match padding with
    | .padded   => [e0, e1, 61, 61]
    | .unpadded => [e0, e1]
  | [b0, b1] =>
    let e0 := standardEncode (b0 >>> 2)
    let e1 := standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))
    let e2 := standardEncode ((b1 &&& 0x0F) <<< 2)
    match padding with
    | .padded   => [e0, e1, e2, 61]
    | .unpadded => [e0, e1, e2]
  | b0 :: b1 :: b2 :: rest =>
    let e0 := standardEncode (b0 >>> 2)
    let e1 := standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))
    let e2 := standardEncode (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6))
    let e3 := standardEncode (b2 &&& 0x3F)
    e0 :: e1 :: e2 :: e3 :: canonicalEncode rest padding

def canonicalEncodeWith (alpha : Base64Alphabet) (bytes : List UInt8) (padding : Base64Padding) : List UInt8 :=
  match bytes with
  | [] => []
  | [b0] =>
    let e0 := alphabetEncode alpha (b0 >>> 2)
    let e1 := alphabetEncode alpha ((b0 &&& 0x03) <<< 4)
    match padding with
    | .padded   => [e0, e1, 61, 61]
    | .unpadded => [e0, e1]
  | [b0, b1] =>
    let e0 := alphabetEncode alpha (b0 >>> 2)
    let e1 := alphabetEncode alpha (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))
    let e2 := alphabetEncode alpha ((b1 &&& 0x0F) <<< 2)
    match padding with
    | .padded   => [e0, e1, e2, 61]
    | .unpadded => [e0, e1, e2]
  | b0 :: b1 :: b2 :: rest =>
    let e0 := alphabetEncode alpha (b0 >>> 2)
    let e1 := alphabetEncode alpha (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))
    let e2 := alphabetEncode alpha (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6))
    let e3 := alphabetEncode alpha (b2 &&& 0x3F)
    e0 :: e1 :: e2 :: e3 :: canonicalEncodeWith alpha rest padding

def isCanonicalBase64 (s : List UInt8) (padding : Base64Padding) : Bool :=
  match padding with
  | .unpadded =>
    s.length % 4 != 1 &&
    s.all isStdBase64Byte &&
    (if s.length % 4 == 2 then
      (standardReverse (s[s.length - 1]?.getD 0) &&& 0x0F) == 0
    else if s.length % 4 == 3 then
      (standardReverse (s[s.length - 1]?.getD 0) &&& 0x03) == 0
    else true)
  | .padded =>
    s.length % 4 == 0 &&
    (if s.length == 0 then true
    else
      (s.take (s.length - 2)).all isStdBase64Byte &&
      (let c3 := s[s.length - 2]?.getD 0
       let c4 := s[s.length - 1]?.getD 0
       if c4 == 61 then
         if c3 == 61 then
           (standardReverse (s[s.length - 3]?.getD 0) &&& 0x0F) == 0
         else
           isStdBase64Byte c3 && (standardReverse c3 &&& 0x03) == 0
       else
         isStdBase64Byte c3 && isStdBase64Byte c4))

def hasSufficientDestination (s : List UInt8) (padding : Base64Padding) (dstLen : Nat) : Bool :=
  match decodeLen s.length padding with
  | some expectedLen => expectedLen ≤ dstLen
  | none => false

/-! ## 6. Alphabet & Bit-Packing Roundtrip Lemmas -/

theorem standardReverse_eq_iff_isStd (b : UInt8) :
    (standardReverse b != 0xFF) = isStdBase64Byte b := by
  unfold standardReverse isStdBase64Byte
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  by_cases h1 : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hb1 : (65 ≤ b && b ≤ 90) = true := by simp [UInt8.le_iff_toNat_le, h1.1, h1.2]
    have hlt : (b - 65).toNat < 255 := by
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simpa using h1.1))]
      simp only [UInt8.reduceToNat]; omega
    have hne : (b - 65 != 0xFF) = true := bne_iff_ne.mpr (fun heq => by rw [heq] at hlt; simp at hlt)
    simp [hb1, hne]
  · have hb1 : (65 ≤ b && b ≤ 90) = false := by simp [UInt8.le_iff_toNat_le]; omega
    by_cases h2 : 97 ≤ b.toNat ∧ b.toNat ≤ 122
    · have hb2 : (97 ≤ b && b ≤ 122) = true := by simp [UInt8.le_iff_toNat_le, h2.1, h2.2]
      have hlt : (b - 71).toNat < 255 := by
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat]; omega))]
        simp only [UInt8.reduceToNat]; omega
      have hne : (b - 71 != 0xFF) = true := bne_iff_ne.mpr (fun heq => by rw [heq] at hlt; simp at hlt)
      simp [hb1, hb2, hne]
    · have hb2 : (97 ≤ b && b ≤ 122) = false := by simp [UInt8.le_iff_toNat_le]; omega
      by_cases h3 : 48 ≤ b.toNat ∧ b.toNat ≤ 57
      · have hb3 : (48 ≤ b && b ≤ 57) = true := by simp [UInt8.le_iff_toNat_le, h3.1, h3.2]
        have hlt : (b + 4).toNat < 255 := by rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
        have hne : (b + 4 != 0xFF) = true := bne_iff_ne.mpr (fun heq => by rw [heq] at hlt; simp at hlt)
        simp [hb1, hb2, hb3, hne]
      · have hb3 : (48 ≤ b && b ≤ 57) = false := by simp [UInt8.le_iff_toNat_le]; omega
        by_cases h4 : b = 43
        · subst h4; decide
        · by_cases h5 : b = 47
          · subst h5; decide
          · have hb4 : (b == 43) = false := beq_false_of_ne h4
            have hb5 : (b == 47) = false := beq_false_of_ne h5
            simp [hb1, hb2, hb3, hb4, hb5]

theorem standardReverse_lt_64_of_isStd (b : UInt8) (h : isStdBase64Byte b = true) :
    (standardReverse b).toNat < 64 := by
  unfold standardReverse
  unfold isStdBase64Byte at h
  by_cases h1 : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hb1 : (65 ≤ b && b ≤ 90) = true := by simp [UInt8.le_iff_toNat_le, h1.1, h1.2]
    simp only [hb1, ↓reduceIte]
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simpa using h1.1))]
    simp only [UInt8.reduceToNat]; omega
  · have hb1 : (65 ≤ b && b ≤ 90) = false := by simp [UInt8.le_iff_toNat_le]; omega
    by_cases h2 : 97 ≤ b.toNat ∧ b.toNat ≤ 122
    · have hb2 : (97 ≤ b && b ≤ 122) = true := by simp [UInt8.le_iff_toNat_le, h2.1, h2.2]
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, hb2]
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat]; omega))]
      simp only [UInt8.reduceToNat]; omega
    · have hb2 : (97 ≤ b && b ≤ 122) = false := by simp [UInt8.le_iff_toNat_le]; omega
      by_cases h3 : 48 ≤ b.toNat ∧ b.toNat ≤ 57
      · have hb3 : (48 ≤ b && b ≤ 57) = true := by simp [UInt8.le_iff_toNat_le, h3.1, h3.2]
        simp only [hb1, Bool.false_eq_true, ↓reduceIte, hb2, hb3]
        rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
      · have hb3 : (48 ≤ b && b ≤ 57) = false := by simp [UInt8.le_iff_toNat_le]; omega
        simp only [hb1, hb2, hb3, Bool.false_or] at h
        by_cases h4 : b = 43
        · subst h4; decide
        · by_cases h5 : b = 47
          · subst h5; decide
          · simp [beq_false_of_ne h4, beq_false_of_ne h5] at h

theorem standardReverse_standardEncode (v : UInt8) (hv : v.toNat < 64) :
    standardReverse (standardEncode v) = v := by
  unfold standardEncode
  have hv6 : v &&& 0x3F = v := by
    apply u8_eq_of_toNat
    simp only [UInt8.toNat_and]
    have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
    rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hv6]
  unfold standardReverse
  by_cases h1 : v.toNat < 26
  · have hc1 : v < 26 := UInt8.lt_iff_toNat_lt.mpr (by simpa using h1)
    simp only [hc1, ↓reduceIte]
    have hadd : (v + 65).toNat = v.toNat + 65 := by rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
    have hr : (65 ≤ v + 65 && v + 65 ≤ 90) = true := by simp [UInt8.le_iff_toNat_le, hadd]; omega
    simp only [hr, ↓reduceIte]
    apply u8_eq_of_toNat
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat, hadd]; omega)), hadd]
    simp only [UInt8.reduceToNat]; omega
  · have hc1 : ¬(v < 26) := fun h => h1 (by simpa [UInt8.lt_iff_toNat_lt] using h)
    simp only [hc1, ↓reduceIte]
    by_cases h2 : v.toNat < 52
    · have hc2 : v < 52 := UInt8.lt_iff_toNat_lt.mpr (by simpa using h2)
      simp only [hc2, ↓reduceIte]
      have hadd : (v + 71).toNat = v.toNat + 71 := by rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
      have hr1 : (65 ≤ v + 71 && v + 71 ≤ 90) = false := by simp [UInt8.le_iff_toNat_le, hadd]; omega
      have hr2 : (97 ≤ v + 71 && v + 71 ≤ 122) = true := by simp [UInt8.le_iff_toNat_le, hadd]; omega
      simp only [hr1, Bool.false_eq_true, ↓reduceIte, hr2]
      apply u8_eq_of_toNat
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat, hadd]; omega)), hadd]
      simp only [UInt8.reduceToNat]; omega
    · have hc2 : ¬(v < 52) := fun h => h2 (by simpa [UInt8.lt_iff_toNat_lt] using h)
      simp only [hc2, ↓reduceIte]
      by_cases h3 : v.toNat < 62
      · have hc3 : v < 62 := UInt8.lt_iff_toNat_lt.mpr (by simpa using h3)
        simp only [hc3, ↓reduceIte]
        have hsub : (v - 4).toNat = v.toNat - 4 := by
          rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat]; omega))]
          simp only [UInt8.reduceToNat]
        have hr1 : (65 ≤ v - 4 && v - 4 ≤ 90) = false := by simp [UInt8.le_iff_toNat_le, hsub]; omega
        have hr2 : (97 ≤ v - 4 && v - 4 ≤ 122) = false := by simp [UInt8.le_iff_toNat_le, hsub]; omega
        have hr3 : (48 ≤ v - 4 && v - 4 ≤ 57) = true := by simp [UInt8.le_iff_toNat_le, hsub]; omega
        simp only [hr1, Bool.false_eq_true, ↓reduceIte, hr2, hr3]
        apply u8_eq_of_toNat
        rw [UInt8.toNat_add, hsub]
        simp only [UInt8.reduceToNat]; omega
      · have hc3 : ¬(v < 62) := fun h => h3 (by simpa [UInt8.lt_iff_toNat_lt] using h)
        simp only [hc3, ↓reduceIte]
        have hor : v.toNat = 62 ∨ v.toNat = 63 := by omega
        rcases hor with hv62 | hv63
        · have hv' : v = 62 := u8_eq_of_toNat (by simpa using hv62)
          subst hv'; decide
        · have hv' : v = 63 := u8_eq_of_toNat (by simpa using hv63)
          subst hv'; decide

theorem isStd_standardEncode (v : UInt8) :
    isStdBase64Byte (standardEncode v) = true := by
  have hv6 : (v &&& 0x3F).toNat < 64 := by
    simp only [UInt8.toNat_and]
    have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
    rw [h63, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hrev := standardReverse_standardEncode (v &&& 0x3F) hv6
  have henc : standardEncode (v &&& 0x3F) = standardEncode v := by
    unfold standardEncode
    have hmask : (v &&& 0x3F) &&& 0x3F = v &&& 0x3F := by
      apply u8_eq_of_toNat
      simp only [UInt8.toNat_and]
      have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
      rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    simp [hmask]
  rw [← henc, ← standardReverse_eq_iff_isStd, hrev]
  have hne : (v &&& 0x3F) ≠ 0xFF := by
    intro heq
    rw [heq] at hv6
    simp at hv6
  exact bne_iff_ne.mpr hne

theorem urlReverse_eq_iff_isUrl (b : UInt8) :
    (urlReverse b != 0xFF) = isUrlBase64Byte b := by
  unfold urlReverse isUrlBase64Byte
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  by_cases h1 : 65 ≤ b && b ≤ 90
  · simp only [h1, ↓reduceIte, Bool.true_or, bne_iff_ne, ne_eq]
    have hlt : b.toNat ≤ 90 := by simpa [UInt8.le_iff_toNat_le] using (Bool.and_eq_true _ _ |>.mp h1).2
    have hge : 65 ≤ b.toNat := by simpa [UInt8.le_iff_toNat_le] using (Bool.and_eq_true _ _ |>.mp h1).1
    intro heq
    have hsub : (b - 65).toNat = 255 := by simpa using congrArg UInt8.toNat heq
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simpa using hge))] at hsub
    simp only [UInt8.reduceToNat] at hsub; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    by_cases h2 : 97 ≤ b && b ≤ 122
    · simp only [h2, ↓reduceIte, Bool.true_or, bne_iff_ne, ne_eq]
      have hlt : b.toNat ≤ 122 := by simpa [UInt8.le_iff_toNat_le] using (Bool.and_eq_true _ _ |>.mp h2).2
      have hge : 97 ≤ b.toNat := by simpa [UInt8.le_iff_toNat_le] using (Bool.and_eq_true _ _ |>.mp h2).1
      have hge71 : 71 ≤ b.toNat := by omega
      intro heq
      have hsub : (b - 71).toNat = 255 := by simpa using congrArg UInt8.toNat heq
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simpa using hge71))] at hsub
      simp only [UInt8.reduceToNat] at hsub; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      by_cases h3 : 48 ≤ b && b ≤ 57
      · simp only [h3, ↓reduceIte, Bool.true_or, bne_iff_ne, ne_eq]
        have hlt : b.toNat ≤ 57 := by simpa [UInt8.le_iff_toNat_le] using (Bool.and_eq_true _ _ |>.mp h3).2
        intro heq
        have hadd : (b + 4).toNat = 255 := by simpa using congrArg UInt8.toNat heq
        rw [UInt8.toNat_add] at hadd; simp only [UInt8.reduceToNat] at hadd; omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        by_cases h4 : b = 45
        · subst h4; decide
        · by_cases h5 : b = 95
          · subst h5; decide
          · simp [beq_false_of_ne h4, beq_false_of_ne h5]

theorem urlReverse_urlEncode (v : UInt8) (hv : v.toNat < 64) :
    urlReverse (urlEncode v) = v := by
  unfold urlEncode
  have hv6 : v &&& 0x3F = v := by
    apply u8_eq_of_toNat
    simp only [UInt8.toNat_and]
    have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
    rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hv6]
  unfold urlReverse
  by_cases h1 : v.toNat < 26
  · have hc1 : v < 26 := UInt8.lt_iff_toNat_lt.mpr (by simpa using h1)
    simp only [hc1, ↓reduceIte]
    have hadd : (v + 65).toNat = v.toNat + 65 := by rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
    have hr : (65 ≤ v + 65 && v + 65 ≤ 90) = true := by simp [UInt8.le_iff_toNat_le, hadd]; omega
    simp only [hr, ↓reduceIte]
    apply u8_eq_of_toNat
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat, hadd]; omega)), hadd]
    simp only [UInt8.reduceToNat]; omega
  · have hc1 : ¬(v < 26) := fun h => h1 (by simpa [UInt8.lt_iff_toNat_lt] using h)
    simp only [hc1, ↓reduceIte]
    by_cases h2 : v.toNat < 52
    · have hc2 : v < 52 := UInt8.lt_iff_toNat_lt.mpr (by simpa using h2)
      simp only [hc2, ↓reduceIte]
      have hadd : (v + 71).toNat = v.toNat + 71 := by rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
      have hr1 : (65 ≤ v + 71 && v + 71 ≤ 90) = false := by simp [UInt8.le_iff_toNat_le, hadd]; omega
      have hr2 : (97 ≤ v + 71 && v + 71 ≤ 122) = true := by simp [UInt8.le_iff_toNat_le, hadd]; omega
      simp only [hr1, Bool.false_eq_true, ↓reduceIte, hr2]
      apply u8_eq_of_toNat
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat, hadd]; omega)), hadd]
      simp only [UInt8.reduceToNat]; omega
    · have hc2 : ¬(v < 52) := fun h => h2 (by simpa [UInt8.lt_iff_toNat_lt] using h)
      simp only [hc2, ↓reduceIte]
      by_cases h3 : v.toNat < 62
      · have hc3 : v < 62 := UInt8.lt_iff_toNat_lt.mpr (by simpa using h3)
        simp only [hc3, ↓reduceIte]
        have hsub : (v - 4).toNat = v.toNat - 4 := by
          rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat]; omega))]
          simp only [UInt8.reduceToNat]
        have hr1 : (65 ≤ v - 4 && v - 4 ≤ 90) = false := by simp [UInt8.le_iff_toNat_le, hsub]; omega
        have hr2 : (97 ≤ v - 4 && v - 4 ≤ 122) = false := by simp [UInt8.le_iff_toNat_le, hsub]; omega
        have hr3 : (48 ≤ v - 4 && v - 4 ≤ 57) = true := by simp [UInt8.le_iff_toNat_le, hsub]; omega
        simp only [hr1, Bool.false_eq_true, ↓reduceIte, hr2, hr3]
        apply u8_eq_of_toNat
        rw [UInt8.toNat_add, hsub]
        simp only [UInt8.reduceToNat]; omega
      · have hc3 : ¬(v < 62) := fun h => h3 (by simpa [UInt8.lt_iff_toNat_lt] using h)
        simp only [hc3, ↓reduceIte]
        have hor : v.toNat = 62 ∨ v.toNat = 63 := by omega
        rcases hor with hv62 | hv63
        · have hv' : v = 62 := u8_eq_of_toNat (by simpa using hv62)
          subst hv'; decide
        · have hv' : v = 63 := u8_eq_of_toNat (by simpa using hv63)
          subst hv'; decide

theorem isUrl_urlEncode (v : UInt8) :
    isUrlBase64Byte (urlEncode v) = true := by
  have hv6 : (v &&& 0x3F).toNat < 64 := by
    simp only [UInt8.toNat_and]
    have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
    rw [h63, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hrev := urlReverse_urlEncode (v &&& 0x3F) hv6
  have henc : urlEncode (v &&& 0x3F) = urlEncode v := by
    unfold urlEncode
    have hmask : (v &&& 0x3F) &&& 0x3F = v &&& 0x3F := by
      apply u8_eq_of_toNat
      simp only [UInt8.toNat_and]
      have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
      rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    simp [hmask]
  rw [← henc, ← urlReverse_eq_iff_isUrl, hrev]
  have hne : (v &&& 0x3F) ≠ 0xFF := by
    intro heq
    rw [heq] at hv6
    simp at hv6
  exact bne_iff_ne.mpr hne

theorem canonicalEncodeWith_standard_eq (bytes : List UInt8) (padding : Base64Padding) :
    canonicalEncodeWith .standard bytes padding = canonicalEncode bytes padding := by
  match bytes with
  | [] => simp [canonicalEncodeWith, canonicalEncode]
  | [b0] => simp [canonicalEncodeWith, canonicalEncode, alphabetEncode]
  | [b0, b1] => simp [canonicalEncodeWith, canonicalEncode, alphabetEncode]
  | b0 :: b1 :: b2 :: rest =>
    simp [canonicalEncodeWith, canonicalEncode, alphabetEncode, canonicalEncodeWith_standard_eq rest padding]
termination_by bytes.length

theorem canonicalEncodeWith_length (alpha : Base64Alphabet) (bytes : List UInt8) (padding : Base64Padding) :
    (canonicalEncodeWith alpha bytes padding).length = encodeLen bytes.length padding := by
  match bytes with
  | [] => cases padding <;> simp [canonicalEncodeWith, encodeLen]
  | [b0] => cases padding <;> simp [canonicalEncodeWith, encodeLen]
  | [b0, b1] => cases padding <;> simp [canonicalEncodeWith, encodeLen]
  | b0 :: b1 :: b2 :: rest =>
    have ih := canonicalEncodeWith_length alpha rest padding
    cases padding <;> simp only [canonicalEncodeWith, List.length_cons, ih, encodeLen] <;> omega
termination_by bytes.length

theorem encodeLen_32_noPad : encodeLen 32 .unpadded = 43 := by decide

theorem canonicalEncodeWith_url_32_length (bytes : List UInt8) (h32 : bytes.length = 32) :
    (canonicalEncodeWith .url bytes .unpadded).length = 43 := by
  rw [canonicalEncodeWith_length, h32]
  exact encodeLen_32_noPad

theorem canonicalEncodeWith_url_all_urlBytes (bytes : List UInt8) :
    ∀ b ∈ canonicalEncodeWith .url bytes .unpadded, isUrlBase64Byte b = true := by
  match bytes with
  | [] => simp [canonicalEncodeWith]
  | [b0] =>
    intro b hb
    simp only [canonicalEncodeWith, alphabetEncode, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact isUrl_urlEncode _
  | [b0, b1] =>
    intro b hb
    simp only [canonicalEncodeWith, alphabetEncode, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact isUrl_urlEncode _
  | b0 :: b1 :: b2 :: rest =>
    intro b hb
    simp only [canonicalEncodeWith, alphabetEncode, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | hrest
    · exact isUrl_urlEncode _
    · exact isUrl_urlEncode _
    · exact isUrl_urlEncode _
    · exact isUrl_urlEncode _
    · exact canonicalEncodeWith_url_all_urlBytes rest b hrest
termination_by bytes.length

theorem isUrlBase64Byte_safe_for_cookie_and_json (b : UInt8) (h : isUrlBase64Byte b = true) :
    b ≠ 34 ∧ b ≠ 92 ∧ b ≠ 59 ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 0 ∧ b ≠ 61 ∧ 32 ≤ b.toNat := by
  unfold isUrlBase64Byte at h
  have hlt : b.toNat < 256 := UInt8.toNat_lt b
  rcases Bool.or_eq_true _ _ |>.mp h with h1234 | h95
  · rcases Bool.or_eq_true _ _ |>.mp h1234 with h123 | h45
    · rcases Bool.or_eq_true _ _ |>.mp h123 with h12 | h3
      · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
        · have := (Bool.and_eq_true _ _).mp h1
          have ha : 65 ≤ b.toNat := by simpa [UInt8.le_iff_toNat_le] using this.1
          have hb : b.toNat ≤ 90 := by simpa [UInt8.le_iff_toNat_le] using this.2
          refine ⟨fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at hb,
                  fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at ha,
                  fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at ha,
                  fun heq => by subst heq; simp at ha, by omega⟩
        · have := (Bool.and_eq_true _ _).mp h2
          have ha : 97 ≤ b.toNat := by simpa [UInt8.le_iff_toNat_le] using this.1
          have hb : b.toNat ≤ 122 := by simpa [UInt8.le_iff_toNat_le] using this.2
          refine ⟨fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at ha,
                  fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at ha,
                  fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at ha,
                  fun heq => by subst heq; simp at ha, by omega⟩
      · have := (Bool.and_eq_true _ _).mp h3
        have ha : 48 ≤ b.toNat := by simpa [UInt8.le_iff_toNat_le] using this.1
        have hb : b.toNat ≤ 57 := by simpa [UInt8.le_iff_toNat_le] using this.2
        refine ⟨fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at hb,
                fun heq => by subst heq; simp at hb, fun heq => by subst heq; simp at ha,
                fun heq => by subst heq; simp at ha, fun heq => by subst heq; simp at ha,
                fun heq => by subst heq; simp at hb, by omega⟩
    · have h45' : b = 45 := by simpa using h45
      subst h45'; decide
  · have h95' : b = 95 := by simpa using h95
    subst h95'; decide

theorem standardEncode_standardReverse (b : UInt8) (h : isStdBase64Byte b = true) :
    standardEncode (standardReverse b) = b := by
  unfold standardReverse isStdBase64Byte at *
  by_cases h1 : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hb1 : (65 ≤ b && b ≤ 90) = true := by simp [UInt8.le_iff_toNat_le, h1.1, h1.2]
    simp only [hb1, ↓reduceIte]
    have hsub : (b - 65).toNat = b.toNat - 65 := by
      rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simpa using h1.1))]
      simp only [UInt8.reduceToNat]
    have hmask : (b - 65) &&& 0x3F = b - 65 := by
      apply u8_eq_of_toNat
      simp only [UInt8.toNat_and]
      have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
      rw [h63, Nat.and_two_pow_sub_one_eq_mod, hsub, Nat.mod_eq_of_lt (by omega)]
    unfold standardEncode
    have hc1 : b - 65 < 26 := UInt8.lt_iff_toNat_lt.mpr (by simp only [UInt8.reduceToNat, hsub]; omega)
    rw [hmask]; simp only [hc1, ↓reduceIte]
    apply u8_eq_of_toNat
    rw [UInt8.toNat_add, hsub]; simp only [UInt8.reduceToNat]; omega
  · have hb1 : (65 ≤ b && b ≤ 90) = false := by simp [UInt8.le_iff_toNat_le]; omega
    by_cases h2 : 97 ≤ b.toNat ∧ b.toNat ≤ 122
    · have hb2 : (97 ≤ b && b ≤ 122) = true := by simp [UInt8.le_iff_toNat_le, h2.1, h2.2]
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, hb2]
      have hsub : (b - 71).toNat = b.toNat - 71 := by
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat]; omega))]
        simp only [UInt8.reduceToNat]
      have hmask : (b - 71) &&& 0x3F = b - 71 := by
        apply u8_eq_of_toNat
        simp only [UInt8.toNat_and]
        have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod, hsub, Nat.mod_eq_of_lt (by omega)]
      unfold standardEncode
      have hc1 : ¬(b - 71 < 26) := fun hc => by
        have := UInt8.lt_iff_toNat_lt.mp hc
        simp only [UInt8.reduceToNat, hsub] at this; omega
      have hc2 : b - 71 < 52 := UInt8.lt_iff_toNat_lt.mpr (by simp only [UInt8.reduceToNat, hsub]; omega)
      rw [hmask]; simp only [hc1, ↓reduceIte, hc2]
      apply u8_eq_of_toNat
      rw [UInt8.toNat_add, hsub]; simp only [UInt8.reduceToNat]; omega
    · have hb2 : (97 ≤ b && b ≤ 122) = false := by simp [UInt8.le_iff_toNat_le]; omega
      by_cases h3 : 48 ≤ b.toNat ∧ b.toNat ≤ 57
      · have hb3 : (48 ≤ b && b ≤ 57) = true := by simp [UInt8.le_iff_toNat_le, h3.1, h3.2]
        simp only [hb1, Bool.false_eq_true, ↓reduceIte, hb2, hb3]
        have hadd : (b + 4).toNat = b.toNat + 4 := by rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
        have hmask : (b + 4) &&& 0x3F = b + 4 := by
          apply u8_eq_of_toNat
          simp only [UInt8.toNat_and]
          have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
          rw [h63, Nat.and_two_pow_sub_one_eq_mod, hadd, Nat.mod_eq_of_lt (by omega)]
        unfold standardEncode
        have hc1 : ¬(b + 4 < 26) := fun hc => by
          have := UInt8.lt_iff_toNat_lt.mp hc
          simp only [UInt8.reduceToNat, hadd] at this; omega
        have hc2 : ¬(b + 4 < 52) := fun hc => by
          have := UInt8.lt_iff_toNat_lt.mp hc
          simp only [UInt8.reduceToNat, hadd] at this; omega
        have hc3 : b + 4 < 62 := UInt8.lt_iff_toNat_lt.mpr (by simp only [UInt8.reduceToNat, hadd]; omega)
        rw [hmask]; simp only [hc1, ↓reduceIte, hc2, hc3]
        apply u8_eq_of_toNat
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simp only [UInt8.reduceToNat, hadd]; omega)), hadd]
        simp only [UInt8.reduceToNat]; omega
      · have hb3 : (48 ≤ b && b ≤ 57) = false := by simp [UInt8.le_iff_toNat_le]; omega
        simp only [hb1, hb2, hb3, Bool.false_or] at h
        by_cases h4 : b = 43
        · subst h4; decide
        · by_cases h5 : b = 47
          · subst h5; decide
          · simp [beq_false_of_ne h4, beq_false_of_ne h5] at h

theorem eq_61_not_isStd : isStdBase64Byte 61 = false := by decide

theorem eq_61_reverse : standardReverse 61 = 0xFF := by decide

private theorem shift_and_encode_lt64_0 (b : UInt8) : (b >>> 2).toNat < 64 := by
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  simp only [UInt8.toNat_shiftRight]
  have h2 : (UInt8.toNat 2 % 8) = 2 := by decide
  rw [h2, Nat.shiftRight_eq_div_pow]
  omega

private theorem shift_and_encode_lt64_1 (b0 b1 : UInt8) :
    (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toNat < 64 := by
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  have hb1 : b1.toNat < 256 := UInt8.toNat_lt b1
  simp only [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.toNat_shiftRight]
  have h3 : UInt8.toNat 3 = 2 ^ 2 - 1 := by decide
  have h4 : UInt8.toNat 4 % 8 = 4 := by decide
  rw [h3, h4, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change ((b0.toNat % 2 ^ 2 * 2 ^ 4) % 2 ^ 8 ||| b1.toNat / 2 ^ 4) < 2 ^ 6
  exact Nat.or_lt_two_pow (by omega) (by omega)

private theorem shift_and_encode_lt64_1_only (b0 : UInt8) :
    ((b0 &&& 0x03) <<< 4).toNat < 64 := by
  have h := shift_and_encode_lt64_1 b0 0
  have hz : (0 : UInt8) >>> 4 = 0 := by decide
  simpa [hz] using h

private theorem shift_and_encode_lt64_2 (b1 b2 : UInt8) :
    (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)).toNat < 64 := by
  have hb1 : b1.toNat < 256 := UInt8.toNat_lt b1
  have hb2 : b2.toNat < 256 := UInt8.toNat_lt b2
  simp only [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.toNat_shiftRight]
  have h15 : UInt8.toNat 15 = 2 ^ 4 - 1 := by decide
  have h2 : UInt8.toNat 2 % 8 = 2 := by decide
  have h6 : UInt8.toNat 6 % 8 = 6 := by decide
  rw [h15, h2, h6, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change ((b1.toNat % 2 ^ 4 * 2 ^ 2) % 2 ^ 8 ||| b2.toNat / 2 ^ 6) < 2 ^ 6
  exact Nat.or_lt_two_pow (by omega) (by omega)

private theorem shift_and_encode_lt64_2_only (b1 : UInt8) :
    ((b1 &&& 0x0F) <<< 2).toNat < 64 := by
  have h := shift_and_encode_lt64_2 b1 0
  have hz : (0 : UInt8) >>> 6 = 0 := by decide
  simpa [hz] using h

private theorem shift_and_encode_lt64_3 (b2 : UInt8) : (b2 &&& 0x3F).toNat < 64 := by
  simp only [UInt8.toNat_and]
  have h63 : UInt8.toNat 0x3F = 2 ^ 6 - 1 := by decide
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem roundtrip_3_byte0 (b0 b1 b2 : UInt8) (c3 : UInt8) (hc3 : c3.toNat < 64) :
    let c0 := b0 >>> 2
    let c1 := ((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)
    let c2 := ((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)
    let g : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    ((g >>> 16) &&& 0xFF).toUInt8 = b0 := by
  apply u8_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt8.toNat_or,
    UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.toNat_shiftRight]
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h16 : (UInt32.toNat 16 % 32) = 16 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h2 : (UInt8.toNat 2 % 8) = 2 := by decide
  have h4 : (UInt8.toNat 4 % 8) = 4 := by decide
  have h6u : (UInt8.toNat 6 % 8) = 6 := by decide
  have h3 : UInt8.toNat 3 = 2 ^ 2 - 1 := by decide
  have h15 : UInt8.toNat 15 = 2 ^ 4 - 1 := by decide
  rw [h18, h12, h6, h16, h255, h2, h4, h6u, h3, h15]
  have hb0 : b0.toNat < 2 ^ 8 := UInt8.toNat_lt b0
  have hb1 : b1.toNat < 2 ^ 8 := UInt8.toNat_lt b1
  have hb2 : b2.toNat < 2 ^ 8 := UInt8.toNat_lt b2
  have hb1_hi : ∀ k, 8 ≤ k → b1.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hk))
  have hb2_hi : ∀ k, 8 ≤ k → b2.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by decide) hk))
  have hc3_hi : ∀ k, 6 ≤ k → c3.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c3.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  by_cases hi : i < 8
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft] <;>
      simp [hb1_hi, hb2_hi, hc3_hi]
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
    have hlt : b0.toNat < 2 ^ i := Nat.lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

private theorem roundtrip_3_byte1 (b0 b1 b2 : UInt8) (c3 : UInt8) (hc3 : c3.toNat < 64) :
    let c0 := b0 >>> 2
    let c1 := ((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)
    let c2 := ((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)
    let g : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    ((g >>> 8) &&& 0xFF).toUInt8 = b1 := by
  apply u8_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt8.toNat_or,
    UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.toNat_shiftRight]
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h8 : (UInt32.toNat 8 % 32) = 8 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h2 : (UInt8.toNat 2 % 8) = 2 := by decide
  have h4 : (UInt8.toNat 4 % 8) = 4 := by decide
  have h6u : (UInt8.toNat 6 % 8) = 6 := by decide
  have h3 : UInt8.toNat 3 = 2 ^ 2 - 1 := by decide
  have h15 : UInt8.toNat 15 = 2 ^ 4 - 1 := by decide
  rw [h18, h12, h6, h8, h255, h2, h4, h6u, h3, h15]
  have hb1 : b1.toNat < 2 ^ 8 := UInt8.toNat_lt b1
  have hb2 : b2.toNat < 2 ^ 8 := UInt8.toNat_lt b2
  have hb2_hi : ∀ k, 8 ≤ k → b2.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by decide) hk))
  have hc3_hi : ∀ k, 6 ≤ k → c3.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c3.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  by_cases hi : i < 8
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft] <;>
      simp [hb2_hi, hc3_hi]
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
    have hlt : b1.toNat < 2 ^ i := Nat.lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

private theorem roundtrip_3_byte2 (b0 b1 b2 : UInt8) :
    let c0 := b0 >>> 2
    let c1 := ((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)
    let c2 := ((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)
    let c3 := b2 &&& 0x3F
    let g : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    (g &&& 0xFF).toUInt8 = b2 := by
  apply u8_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.toNat_shiftRight]
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h2 : (UInt8.toNat 2 % 8) = 2 := by decide
  have h4 : (UInt8.toNat 4 % 8) = 4 := by decide
  have h6u : (UInt8.toNat 6 % 8) = 6 := by decide
  have h3 : UInt8.toNat 3 = 2 ^ 2 - 1 := by decide
  have h15 : UInt8.toNat 15 = 2 ^ 4 - 1 := by decide
  have h63 : UInt8.toNat 63 = 2 ^ 6 - 1 := by decide
  rw [h18, h12, h6, h255, h2, h4, h6u, h3, h15, h63]
  have hb2 : b2.toNat < 2 ^ 8 := UInt8.toNat_lt b2
  by_cases hi : i < 8
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft] <;>
      simp
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
    have hlt : b2.toNat < 2 ^ i := Nat.lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

private theorem pack_unpack_c0 (c0 c1 c2 c3 : UInt8)
    (h0 : c0.toNat < 64) (h1 : c1.toNat < 64) (h2 : c2.toNat < 64) (h3 : c3.toNat < 64) :
    let g : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    (((g >>> 16) &&& 0xFF).toUInt8 >>> 2) = c0 := by
  have hc0_hi : ∀ k, 6 ≤ k → c0.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c0.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc1_hi : ∀ k, 6 ≤ k → c1.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c1.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc2_hi : ∀ k, 6 ≤ k → c2.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c2.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc3_hi : ∀ k, 6 ≤ k → c3.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c3.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h16 : (UInt32.toNat 16 % 32) = 16 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h2 : (UInt8.toNat 2 % 8) = 2 := by decide
  apply u8_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
  simp only [UInt8.toNat_shiftRight, UInt32.toNat_toUInt8, UInt32.toNat_and,
    UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  rw [h18, h12, h6, h16, h255, h2]
  by_cases hi : i < 6
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft] <;>
      simp [hc1_hi, hc2_hi, hc3_hi]
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, hc0_hi i (by omega)]
    simp [show ¬(2 + i < 8) by omega]

private theorem pack_unpack_c1 (c0 c1 c2 c3 : UInt8)
    (_h0 : c0.toNat < 64) (h1 : c1.toNat < 64) (h2 : c2.toNat < 64) (h3 : c3.toNat < 64) :
    let g : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    let b0 := ((g >>> 16) &&& 0xFF).toUInt8
    let b1 := ((g >>> 8) &&& 0xFF).toUInt8
    (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) = c1 := by
  have hc1_hi : ∀ k, 6 ≤ k → c1.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c1.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc2_hi : ∀ k, 6 ≤ k → c2.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c2.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc3_hi : ∀ k, 6 ≤ k → c3.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c3.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h16 : (UInt32.toNat 16 % 32) = 16 := by decide
  have h8 : (UInt32.toNat 8 % 32) = 8 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h4 : (UInt8.toNat 4 % 8) = 4 := by decide
  have h3 : UInt8.toNat 3 = 2 ^ 2 - 1 := by decide
  apply u8_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
  simp only [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.toNat_shiftRight,
    UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  rw [h18, h12, h6, h16, h8, h255, h4, h3]
  by_cases hi : i < 6
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft] <;>
      simp [hc2_hi, hc3_hi]
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hc1_hi i (by omega)]
    by_cases hi8 : i < 8
    · have : i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl <;> simp [hc1_hi]
    · simp [hi8, show ¬(4 + i < 8) by omega]

private theorem pack_unpack_c2 (c0 c1 c2 c3 : UInt8)
    (_h0 : c0.toNat < 64) (h1 : c1.toNat < 64) (h2 : c2.toNat < 64) (h3 : c3.toNat < 64) :
    let g : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    let b1 := ((g >>> 8) &&& 0xFF).toUInt8
    let b2 := (g &&& 0xFF).toUInt8
    (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)) = c2 := by
  have hc1_hi : ∀ k, 6 ≤ k → c1.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c1.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc2_hi : ∀ k, 6 ≤ k → c2.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c2.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc3_hi : ∀ k, 6 ≤ k → c3.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c3.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h8 : (UInt32.toNat 8 % 32) = 8 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h2 : (UInt8.toNat 2 % 8) = 2 := by decide
  have h6u : (UInt8.toNat 6 % 8) = 6 := by decide
  have h15 : UInt8.toNat 15 = 2 ^ 4 - 1 := by decide
  apply u8_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
  simp only [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt8.toNat_shiftRight,
    UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  rw [h18, h12, h6, h8, h255, h2, h6u, h15]
  by_cases hi : i < 6
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft] <;>
      simp [hc3_hi]
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hc2_hi i (by omega)]
    by_cases hi8 : i < 8
    · have : i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl <;> simp [hc2_hi]
    · simp [hi8, show ¬(6 + i < 8) by omega]

private theorem pack_unpack_c3 (c0 c1 c2 c3 : UInt8)
    (_h0 : c0.toNat < 64) (_h1 : c1.toNat < 64) (_h2 : c2.toNat < 64) (h3 : c3.toNat < 64) :
    let g : UInt32 :=
      (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6) ||| c3.toUInt32
    let b2 := (g &&& 0xFF).toUInt8
    (b2 &&& 0x3F) = c3 := by
  have hc3_hi : ∀ k, 6 ≤ k → c3.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c3.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h63 : UInt8.toNat 63 = 2 ^ 6 - 1 := by decide
  apply u8_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
  simp only [UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_and,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  rw [h18, h12, h6, h255, h63]
  by_cases hi : i < 6
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_or, Nat.testBit_shiftLeft] <;>
      simp
  · by_cases hi8 : i < 8
    · have : i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl <;>
        simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
          Nat.testBit_or, Nat.testBit_shiftLeft] <;>
        simp [hc3_hi]
    · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        hi8, hi, decide_false, Bool.false_and]
      have hc3_lt : c3.toNat < 2 ^ i := Nat.lt_of_lt_of_le (by omega : c3.toNat < 2 ^ 6)
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hc3_lt]

private theorem pack_unpack_2chars (c0 c1 : UInt8)
    (h0 : c0.toNat < 64) (h1 : c1.toNat < 64) (hpad : (c1 &&& 0x0F) = 0) :
    let g : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12)
    let b0 := ((g >>> 16) &&& 0xFF).toUInt8
    b0 >>> 2 = c0 ∧ ((b0 &&& 0x03) <<< 4) = c1 := by
  have hc1_lo : ∀ k, k < 4 → c1.toNat.testBit k = false := by
    intro k hk
    have hcon := congrArg (fun x : UInt8 => x.toNat.testBit k) hpad
    simp only [UInt8.toNat_and, UInt8.reduceToNat] at hcon
    have h15 : (15 : Nat) = 2 ^ 4 - 1 := by decide
    rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and] at hcon
    simpa using hcon
  have hpack := pack_unpack_c0 c0 c1 0 0 h0 h1 (by decide) (by decide)
  refine ⟨by simpa using hpack, ?_⟩
  apply u8_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h16 : (UInt32.toNat 16 % 32) = 16 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h4 : (UInt8.toNat 4 % 8) = 4 := by decide
  have h3 : UInt8.toNat 3 = 2 ^ 2 - 1 := by decide
  have hc0_hi : ∀ k, 6 ≤ k → c0.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c0.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc1_hi : ∀ k, 6 ≤ k → c1.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c1.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  simp only [UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt32.toNat_toUInt8,
    UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32]
  rw [h18, h12, h16, h255, h4, h3]
  by_cases hi : i < 6
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_or] <;>
      simp [hc1_lo]
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, hc1_hi i (by omega)]
    by_cases hi8 : i < 8
    · have : i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl <;> simp
    · simp [hi8]

private theorem pack_unpack_3chars (c0 c1 c2 : UInt8)
    (h0 : c0.toNat < 64) (h1 : c1.toNat < 64) (h2 : c2.toNat < 64) (hpad : (c2 &&& 0x03) = 0) :
    let g : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6)
    let b0 := ((g >>> 16) &&& 0xFF).toUInt8
    let b1 := ((g >>> 8) &&& 0xFF).toUInt8
    b0 >>> 2 = c0 ∧
    (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) = c1 ∧
    ((b1 &&& 0x0F) <<< 2) = c2 := by
  have hc2_lo : ∀ k, k < 2 → c2.toNat.testBit k = false := by
    intro k hk
    have hcon := congrArg (fun x : UInt8 => x.toNat.testBit k) hpad
    simp only [UInt8.toNat_and, UInt8.reduceToNat] at hcon
    have h3 : (3 : Nat) = 2 ^ 2 - 1 := by decide
    rw [h3, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and] at hcon
    simpa using hcon
  have hpack0 := pack_unpack_c0 c0 c1 c2 0 h0 h1 h2 (by decide)
  have hpack1 := pack_unpack_c1 c0 c1 c2 0 h0 h1 h2 (by decide)
  refine ⟨by simpa using hpack0, by simpa using hpack1, ?_⟩
  apply u8_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
  have h18 : (UInt32.toNat 18 % 32) = 18 := by decide
  have h12 : (UInt32.toNat 12 % 32) = 12 := by decide
  have h6 : (UInt32.toNat 6 % 32) = 6 := by decide
  have h8 : (UInt32.toNat 8 % 32) = 8 := by decide
  have h255 : UInt32.toNat 255 = 2 ^ 8 - 1 := by decide
  have h2 : (UInt8.toNat 2 % 8) = 2 := by decide
  have h15 : UInt8.toNat 15 = 2 ^ 4 - 1 := by decide
  have hc0_hi : ∀ k, 6 ≤ k → c0.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c0.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc1_hi : ∀ k, 6 ≤ k → c1.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c1.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  have hc2_hi : ∀ k, 6 ≤ k → c2.toNat.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c2.toNat < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk))
  simp only [UInt8.toNat_shiftLeft, UInt8.toNat_and, UInt32.toNat_toUInt8,
    UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32]
  rw [h18, h12, h6, h8, h255, h2, h15]
  by_cases hi : i < 6
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_or] <;>
      simp [hc2_lo]
  · simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, hc2_hi i (by omega)]
    by_cases hi8 : i < 8
    · have : i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl <;> simp
    · simp [hi8]

private theorem pad_zero_of_byte1 (b0 : UInt8) :
    (((b0 &&& 0x03) <<< 4) &&& 0x0F) = 0 := by
  apply u8_eq_of_toNat
  simp only [UInt8.toNat_and, UInt8.toNat_shiftLeft]
  have h3 : UInt8.toNat 3 = 3 := by decide
  have h4 : UInt8.toNat 4 % 8 = 4 := by decide
  have h15 : UInt8.toNat 15 = 2 ^ 4 - 1 := by decide
  rw [h3, h4, h15, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  simp only [UInt8.reduceToNat]
  omega

private theorem pad_zero_of_byte2 (b1 : UInt8) :
    (((b1 &&& 0x0F) <<< 2) &&& 0x03) = 0 := by
  apply u8_eq_of_toNat
  simp only [UInt8.toNat_and, UInt8.toNat_shiftLeft]
  have h15 : UInt8.toNat 15 = 15 := by decide
  have h2 : UInt8.toNat 2 % 8 = 2 := by decide
  have h3 : UInt8.toNat 3 = 2 ^ 2 - 1 := by decide
  rw [h15, h2, h3, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  simp only [UInt8.reduceToNat]
  omega

/-! ## 7. Bridge to Structural 4-Char Canonical Decoder -/

def decodeCanonical4 : List UInt8 → Base64Padding → Option (List UInt8)
  | [], _ => some []
  | [b0, b1], .unpadded =>
    let c0 := standardReverse b0
    let c1 := standardReverse b1
    if c0 == 0xFF || c1 == 0xFF || (c1 &&& 0x0F) != 0 then none
    else
      let g : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12)
      some [((g >>> 16) &&& 0xFF).toUInt8]
  | [b0, b1, b2], .unpadded =>
    let c0 := standardReverse b0
    let c1 := standardReverse b1
    let c2 := standardReverse b2
    if c0 == 0xFF || c1 == 0xFF || c2 == 0xFF || (c2 &&& 0x03) != 0 then none
    else
      let g : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6)
      some [((g >>> 16) &&& 0xFF).toUInt8, ((g >>> 8) &&& 0xFF).toUInt8]
  | [b0, b1, 61, 61], .padded =>
    let c0 := standardReverse b0
    let c1 := standardReverse b1
    if c0 == 0xFF || c1 == 0xFF || (c1 &&& 0x0F) != 0 then none
    else
      let g : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12)
      some [((g >>> 16) &&& 0xFF).toUInt8]
  | [b0, b1, b2, 61], .padded =>
    let c0 := standardReverse b0
    let c1 := standardReverse b1
    let c2 := standardReverse b2
    if c0 == 0xFF || c1 == 0xFF || c2 == 0xFF || (c2 &&& 0x03) != 0 then none
    else
      let g : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6)
      some [((g >>> 16) &&& 0xFF).toUInt8, ((g >>> 8) &&& 0xFF).toUInt8]
  | b0 :: b1 :: b2 :: b3 :: rest, padding =>
    match decodeBlock4 b0 b1 b2 b3, decodeCanonical4 rest padding with
    | some out, some restOut => some (out ++ restOut)
    | _, _ => none
  | _, _ => none

private theorem decodeCanonical4_padded_tail1 (t0 t1 t2 : UInt8) (ht2 : t2 ≠ 61) :
    decodeCanonical4 [t0, t1, t2, 61] .padded =
      let c0 := standardReverse t0
      let c1 := standardReverse t1
      let c2 := standardReverse t2
      if c0 == 0xFF || c1 == 0xFF || c2 == 0xFF || (c2 &&& 0x03) != 0 then none
      else
        let g : UInt32 := (c0.toUInt32 <<< 18) ||| (c1.toUInt32 <<< 12) ||| (c2.toUInt32 <<< 6)
        some [((g >>> 16) &&& 0xFF).toUInt8, ((g >>> 8) &&& 0xFF).toUInt8] := by
  unfold decodeCanonical4
  split
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · rename_i b0 b1 b2 heq _; injection heq with h0 h'; injection h' with h1 h''; injection h'' with h2 _; subst h0; subst h1; subst h2; rfl
  · rename_i b0 b1 b2 b3 rest heq _ hnot; injection heq with h0 h'; injection h' with h1 h''; injection h'' with h2 h'''; injection h''' with h3 hrest; subst h0; subst h1; subst h2; subst h3; subst hrest; exact absurd rfl (hnot rfl rfl)
  · simp_all

private theorem decodeBlocks4_append_exact (xs ys : List UInt8) (hx : xs.length % 4 = 0) :
    decodeBlocks4 (xs ++ ys) =
      match decodeBlocks4 xs, decodeBlocks4 ys with
      | some a, some b => some (a ++ b)
      | _, _ => none := by
  match xs with
  | [] =>
    cases h : decodeBlocks4 ys <;> simp [decodeBlocks4, h]
  | [ _ ] | [ _, _ ] | [ _, _, _ ] => simp at hx
  | b0 :: b1 :: b2 :: b3 :: rest =>
    simp only [List.length_cons] at hx
    have hx' : rest.length % 4 = 0 := by omega
    have ih := decodeBlocks4_append_exact rest ys hx'
    simp only [List.cons_append, decodeBlocks4, ih]
    cases h1 : decodeBlock4 b0 b1 b2 b3
    · simp
    · cases h2 : decodeBlocks4 rest
      · simp
      · cases h3 : decodeBlocks4 ys <;> simp [List.append_assoc]

private theorem decodeCanonical4_append_blocks4 (xs tail : List UInt8) (hx : xs.length % 4 = 0)
    (p : Base64Padding)
    (ht : (p = .unpadded ∧ (tail.length = 0 ∨ tail.length = 2 ∨ tail.length = 3)) ∨
          (p = .padded ∧ tail.length = 4)) :
    decodeCanonical4 (xs ++ tail) p =
      match decodeBlocks4 xs, decodeCanonical4 tail p with
      | some a, some b => some (a ++ b)
      | _, _ => none := by
  match xs with
  | [] =>
    cases h : decodeCanonical4 tail p <;> simp [decodeBlocks4, h]
  | [ _ ] | [ _, _ ] | [ _, _, _ ] => simp at hx
  | b0 :: b1 :: b2 :: b3 :: rest =>
    simp only [List.length_cons] at hx
    have hx' : rest.length % 4 = 0 := by omega
    have ih := decodeCanonical4_append_blocks4 rest tail hx' p ht
    have hstep : decodeCanonical4 (b0 :: b1 :: b2 :: b3 :: (rest ++ tail)) p =
        match decodeBlock4 b0 b1 b2 b3, decodeCanonical4 (rest ++ tail) p with
        | some out, some restOut => some (out ++ restOut)
        | _, _ => none := by
      cases p with
      | unpadded =>
        cases hrt : rest ++ tail <;> simp [decodeCanonical4]
      | padded =>
        have hnonempty : rest ++ tail ≠ [] := by
          rcases ht with ⟨habs, _⟩ | ⟨_, ht4⟩
          · cases habs
          · intro hnil
            have hlen := congrArg List.length hnil
            rw [List.length_append, List.length_nil, ht4] at hlen
            omega
        cases hrt : rest ++ tail with
        | nil => exact absurd hrt hnonempty
        | cons z zs => simp [decodeCanonical4]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, hstep, ih]
    simp only [decodeBlocks4]
    cases h1 : decodeBlock4 b0 b1 b2 b3
    · simp
    · cases h2 : decodeBlocks4 rest
      · simp
      · cases h3 : decodeCanonical4 tail p <;> simp [List.append_assoc]

private theorem drop_take_last4 (s : List UInt8) (h : s.length ≥ 4) :
    s.take (s.length - 4) ++ s.drop (s.length - 4) = s ∧
    (s.drop (s.length - 4)).length = 4 := by
  refine ⟨List.take_append_drop _ _, ?_⟩
  simp [List.length_drop]
  omega

private theorem getElem_tail_of_drop4 (s : List UInt8) (t0 t1 t2 t3 : UInt8)
    (hdrop : s.drop (s.length - 4) = [t0, t1, t2, t3]) (h4 : s.length ≥ 4) :
    s[s.length - 1]? = some t3 ∧
    s[s.length - 2]? = some t2 ∧
    s[s.length - 3]? = some t1 := by
  have h1 : s[s.length - 1]? = (s.drop (s.length - 4))[3]? := by
    rw [List.getElem?_drop]; congr 1; omega
  have h2 : s[s.length - 2]? = (s.drop (s.length - 4))[2]? := by
    rw [List.getElem?_drop]; congr 1; omega
  have h3 : s[s.length - 3]? = (s.drop (s.length - 4))[1]? := by
    rw [List.getElem?_drop]; congr 1; omega
  rw [hdrop] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

private theorem getElem_tail_of_drop_tail (s : List UInt8) (p : Nat)
    (t : List UInt8) (hdrop : s.drop p = t) (k : Nat) :
    s[p + k]? = t[k]? := by
  rw [← hdrop, List.getElem?_drop]

theorem decodeTheBase64Span_eq (s : List UInt8) (padding : Base64Padding) (dstLen : Nat) :
    decodeTheBase64Span s padding dstLen =
      if hasSufficientDestination s padding dstLen then decodeCanonical4 s padding else none := by
  unfold decodeTheBase64Span hasSufficientDestination
  cases hlen : decodeLen s.length padding with
  | none =>
    simp only
    unfold decodeLen at hlen
    cases padding with
    | padded =>
      have hmod : s.length % 4 ≠ 0 := by
        by_cases hm : s.length % 4 = 0
        · simp [hm] at hlen
        · exact hm
      have hnone : decodeCanonical4 s .padded = none := by
        suffices ∀ n (l : List UInt8), l.length = n → l.length % 4 ≠ 0 → decodeCanonical4 l .padded = none from
          this s.length s rfl hmod
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro l hl hmod'
          match l with
          | [] => simp at hmod'
          | [_] | [_, _] | [_, _, _] => simp [decodeCanonical4]
          | b0 :: b1 :: b2 :: b3 :: rest =>
            cases rest with
            | nil => simp at hmod'
            | cons r0 rs =>
              have hlen_lt : (r0 :: rs).length < n := by simp [← hl]
              have hmod_r : (r0 :: rs).length % 4 ≠ 0 := by
                simp only [List.length_cons] at hmod' ⊢; omega
              have ih' := ih (r0 :: rs).length hlen_lt (r0 :: rs) rfl hmod_r
              simp [decodeCanonical4, ih']
      simp
    | unpadded =>
      have hmod : s.length % 4 = 1 := by
        by_cases hm : s.length % 4 = 1
        · exact hm
        · simp [hm] at hlen
      have hnone : decodeCanonical4 s .unpadded = none := by
        suffices ∀ n (l : List UInt8), l.length = n → l.length % 4 = 1 → decodeCanonical4 l .unpadded = none from
          this s.length s rfl hmod
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro l hl hmod'
          match l with
          | [] => simp at hmod'
          | [_] => simp [decodeCanonical4]
          | [_, _] | [_, _, _] => simp at hmod'
          | b0 :: b1 :: b2 :: b3 :: rest =>
            have hlen_lt : rest.length < n := by simp [← hl]; omega
            have hmod_r : rest.length % 4 = 1 := by
              simp only [List.length_cons] at hmod' ⊢; omega
            have ih' := ih rest.length hlen_lt rest rfl hmod_r
            simp [decodeCanonical4, ih']
      simp
  | some expectedLen =>
    by_cases hdst : expectedLen ≤ dstLen
    · have hnot : ¬(expectedLen > dstLen) := by omega
      have hnot_lt : ¬(dstLen < expectedLen) := by omega
      simp only [hnot, ↓reduceIte, decide_eq_true_eq, hdst]
      unfold decodeInto
      by_cases hnil : s = []
      · subst hnil
        simp [decodeCanonical4]
      · have hpos : 0 < s.length := by cases s <;> simp_all
        have hisEmpty : s.isEmpty = false := by
          cases s with
          | nil => exact absurd rfl hnil
          | cons _ _ => rfl
        simp only [hisEmpty, Bool.false_eq_true, ↓reduceIte, hlen, hnot_lt, hpos]
        cases padding with
        | unpadded =>
          have hm1 : s.length % 4 ≠ 1 := by
            unfold decodeLen at hlen
            by_cases hm : s.length % 4 = 1
            · simp [hm] at hlen
            · exact hm
          let tr := s.length % 4
          let plen := s.length - tr
          have hplen_mod : (s.take plen).length % 4 = 0 := by
            simp [List.length_take]; omega
          have htake_drop : s.take plen ++ s.drop plen = s := List.take_append_drop plen s
          have htr_cases : tr = 0 ∨ tr = 2 ∨ tr = 3 := by omega
          have htail_len : (s.drop plen).length = tr := by
            simp [List.length_drop]; omega
          have hcanon := decodeCanonical4_append_blocks4 (s.take plen) (s.drop plen) hplen_mod .unpadded
            (Or.inl ⟨rfl, by omega⟩)
          rw [htake_drop] at hcanon
          rw [hcanon]
          rcases htr_cases with htr0 | htr2 | htr3
          · have hdrop_nil : s.drop plen = [] := by
              rw [← List.length_eq_zero_iff, htail_len, htr0]
            have htake_all : s.take plen = s := by
              have hplen_eq : plen = s.length := by simp [plen, tr, htr0]
              rw [hplen_eq, List.take_length]
            have hrem2 : (s.length % 4 == 2) = false := by
              have : s.length % 4 = 0 := htr0; simp [this]
            have hrem3 : (s.length % 4 == 3) = false := by
              have : s.length % 4 = 0 := htr0; simp [this]
            rw [hdrop_nil, htake_all]
            simp only [tr] at htr0
            simp only [htr0, beq_self_eq_true, ↓reduceIte, decodeCanonical4]
            cases decodeBlocks4 s <;> simp
          · have hdrop2 : ∃ t0 t1, s.drop plen = [t0, t1] := by
              have hlen2 : (s.drop plen).length = 2 := htail_len.trans htr2
              cases hd : s.drop plen with
              | nil => simp [hd] at hlen2
              | cons t0 r1 =>
                cases r1 with
                | nil => simp [hd] at hlen2
                | cons t1 r2 =>
                  cases r2 with
                  | nil => exact ⟨t0, t1, rfl⟩
                  | cons _ _ => simp [hd] at hlen2
            rcases hdrop2 with ⟨t0, t1, hdrop2⟩
            have hlast : s[s.length - 1]? = some t1 := by
              have hp1 : plen + 1 = s.length - 1 := by simp [plen, tr]; omega
              rw [← hp1, getElem_tail_of_drop_tail s plen [t0, t1] hdrop2 1]
              rfl
            have htr2b : (s.length % 4 == 0) = false := by
              have : s.length % 4 = 2 := htr2; simp [this]
            have hrem2 : (s.length % 4 == 2) = true := by
              have : s.length % 4 = 2 := htr2; simp [this]
            rw [hdrop2]
            simp only [tr, plen] at htr2 ⊢
            simp only [htr2b, Bool.false_eq_true, ↓reduceIte, decodeCanonical4, hrem2, hlast,
              Option.getD_some]
            cases decodeBlocks4 (s.take (s.length - s.length % 4)) with
            | none => simp
            | some pb =>
              by_cases hc : (standardReverse t0 == 0xFF || standardReverse t1 == 0xFF) = true
              · simp only [hc, Bool.true_or, ↓reduceIte]
              · have hcf := Bool.eq_false_iff.mpr hc
                simp only [hcf, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                by_cases hp : ((standardReverse t1 &&& 0x0F) != 0) = true <;> simp [hp]
          · have hdrop3 : ∃ t0 t1 t2, s.drop plen = [t0, t1, t2] := by
              have hlen3 : (s.drop plen).length = 3 := htail_len.trans htr3
              cases hd : s.drop plen with
              | nil => simp [hd] at hlen3
              | cons t0 r1 =>
                cases r1 with
                | nil => simp [hd] at hlen3
                | cons t1 r2 =>
                  cases r2 with
                  | nil => simp [hd] at hlen3
                  | cons t2 r3 =>
                    cases r3 with
                    | nil => exact ⟨t0, t1, t2, rfl⟩
                    | cons _ _ => simp [hd] at hlen3
            rcases hdrop3 with ⟨t0, t1, t2, hdrop3⟩
            have hlast : s[s.length - 1]? = some t2 := by
              have hp2 : plen + 2 = s.length - 1 := by simp [plen, tr]; omega
              rw [← hp2, getElem_tail_of_drop_tail s plen [t0, t1, t2] hdrop3 2]
              rfl
            have htr3b : (s.length % 4 == 0) = false := by
              have : s.length % 4 = 3 := htr3; simp [this]
            have hrem2 : (s.length % 4 == 2) = false := by
              have : s.length % 4 = 3 := htr3; simp [this]
            have hrem3 : (s.length % 4 == 3) = true := by
              have : s.length % 4 = 3 := htr3; simp [this]
            rw [hdrop3]
            simp only [tr, plen] at htr3 ⊢
            simp only [htr3b, Bool.false_eq_true, ↓reduceIte, decodeCanonical4, hrem2, hrem3,
              hlast, Option.getD_some]
            cases decodeBlocks4 (s.take (s.length - s.length % 4)) with
            | none => simp
            | some pb =>
              by_cases hc : (standardReverse t0 == 0xFF || standardReverse t1 == 0xFF || standardReverse t2 == 0xFF) = true
              · simp only [hc, Bool.true_or, ↓reduceIte]
              · have hcf := Bool.eq_false_iff.mpr hc
                simp only [hcf, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                by_cases hp : ((standardReverse t2 &&& 0x03) != 0) = true <;> simp [hp]
        | padded =>
          have hm0 : s.length % 4 = 0 := by
            unfold decodeLen at hlen
            by_cases hm : s.length % 4 = 0
            · exact hm
            · simp [hm] at hlen
          have hge4 : s.length ≥ 4 := by omega
          have hdrop4_len : (s.drop (s.length - 4)).length = 4 := (drop_take_last4 s hge4).2
          have hdrop4 : ∃ t0 t1 t2 t3, s.drop (s.length - 4) = [t0, t1, t2, t3] := by
            cases hd : s.drop (s.length - 4) with
            | nil => simp [hd] at hdrop4_len
            | cons t0 r1 =>
              cases r1 with
              | nil => simp [hd] at hdrop4_len
              | cons t1 r2 =>
                cases r2 with
                | nil => simp [hd] at hdrop4_len
                | cons t2 r3 =>
                  cases r3 with
                  | nil => simp [hd] at hdrop4_len
                  | cons t3 r4 =>
                    cases r4 with
                    | nil => exact ⟨t0, t1, t2, t3, rfl⟩
                    | cons _ _ => simp [hd] at hdrop4_len
          rcases hdrop4 with ⟨t0, t1, t2, t3, hdrop4⟩
          have hidx := getElem_tail_of_drop4 s t0 t1 t2 t3 hdrop4 hge4
          have htake_mod : (s.take (s.length - 4)).length % 4 = 0 := by
            simp [List.length_take]; omega
          have htake_drop : s.take (s.length - 4) ++ [t0, t1, t2, t3] = s := by
            rw [← hdrop4]; exact List.take_append_drop _ _
          have hcanon := decodeCanonical4_append_blocks4 (s.take (s.length - 4)) [t0, t1, t2, t3]
            htake_mod .padded (Or.inr ⟨rfl, rfl⟩)
          rw [htake_drop] at hcanon
          have hsplit : decodeBlocks4 s =
              match decodeBlocks4 (s.take (s.length - 4)), decodeBlock4 t0 t1 t2 t3 with
              | some a, some b => some (a ++ b)
              | _, _ => none := by
            have hdb := decodeBlocks4_append_exact (s.take (s.length - 4)) [t0, t1, t2, t3] htake_mod
            rw [htake_drop] at hdb
            rw [hdb]
            cases decodeBlocks4 (s.take (s.length - 4)) with
            | none => simp
            | some a =>
              have hdb4 : decodeBlocks4 [t0, t1, t2, t3] = decodeBlock4 t0 t1 t2 t3 := by
                simp [decodeBlocks4]; cases decodeBlock4 t0 t1 t2 t3 <;> simp
              rw [hdb4]
          rw [hidx.1]
          simp only [Option.getD_some]
          by_cases ht3 : t3 = 61
          · subst ht3
            simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
              hdrop4, hidx.2.1, hidx.2.2, Option.getD_some]
            rw [hcanon]
            cases decodeBlocks4 (s.take (s.length - 4)) with
            | none => simp
            | some pb =>
              by_cases hc01 : (standardReverse t0 == 0xFF || standardReverse t1 == 0xFF) = true
              · cases ht2b : (t2 == 61)
                · have ht2ne : t2 ≠ 61 := fun heq => by subst heq; simp at ht2b
                  rw [decodeCanonical4_padded_tail1 t0 t1 t2 ht2ne]
                  simp [hc01]
                · have ht2eq : t2 = 61 := beq_iff_eq.mp ht2b
                  subst ht2eq
                  simp [decodeCanonical4, hc01]
              · have hc01_f := Bool.eq_false_iff.mpr hc01
                simp only [hc01_f, Bool.false_eq_true, ↓reduceIte]
                by_cases ht2 : t2 = 61
                · subst ht2
                  simp only [beq_self_eq_true, ↓reduceIte, decodeCanonical4, hc01_f]
                  by_cases hp : ((standardReverse t1 &&& 0x0F) != 0) = true <;> simp [hp]
                · have ht2b : (t2 == 61) = false := beq_false_of_ne ht2
                  simp only [ht2b, Bool.false_eq_true, ↓reduceIte, decodeCanonical4, hc01_f]
                  by_cases hc2 : (standardReverse t2 == 0xFF) = true
                  · simp [hc2]
                  · have hc2_f := Bool.eq_false_iff.mpr hc2
                    simp only [hc2_f, Bool.false_eq_true, ↓reduceIte]
                    by_cases hp : ((standardReverse t2 &&& 0x03) != 0) = true <;> simp [hp]
          · have ht3b : (t3 == 61) = false := beq_false_of_ne ht3
            have ht3ne : (t3 != 61) = true := bne_iff_ne.mpr ht3
            simp only [ht3b, Bool.false_eq_true, ↓reduceIte, ht3ne, hdrop4]
            rw [hsplit, hcanon]
            cases decodeBlocks4 (s.take (s.length - 4)) with
            | none => simp
            | some pb =>
              have hblock : decodeCanonical4 [t0, t1, t2, t3] .padded = decodeBlock4 t0 t1 t2 t3 := by
                simp [decodeCanonical4, ht3]
                cases decodeBlock4 t0 t1 t2 t3 <;> simp
              rw [hblock]
              cases hb4 : decodeBlock4 t0 t1 t2 t3 with
              | none => simp
              | some out4 =>
                unfold decodeBlock4 at hb4
                have hne : (standardReverse t0 == 0xFF || standardReverse t1 == 0xFF ||
                    standardReverse t2 == 0xFF || standardReverse t3 == 0xFF) = false := by
                  by_cases hc : (standardReverse t0 == 0xFF || standardReverse t1 == 0xFF ||
                      standardReverse t2 == 0xFF || standardReverse t3 == 0xFF) = true
                  · simp [hc] at hb4
                  · exact Bool.eq_false_iff.mpr hc
                simp only [Bool.or_eq_false_iff] at hne
                simp [hne.1.1.1, hne.1.1.2]
    · have hgt : expectedLen > dstLen := by omega
      simp [hgt, hdst]

/-! ## 8. Soundness, Completeness, Injectivity, and Attack Rejection Theorems -/

theorem decodeCanonical4_canonicalEncode (bs : List UInt8) (padding : Base64Padding) :
    decodeCanonical4 (canonicalEncode bs padding) padding = some bs := by
  match bs with
  | [] => simp [canonicalEncode, decodeCanonical4]
  | [b0] =>
    have h0 := shift_and_encode_lt64_0 b0
    have h1 := shift_and_encode_lt64_1_only b0
    have hr0 := standardReverse_standardEncode (b0 >>> 2) h0
    have hr1 := standardReverse_standardEncode ((b0 &&& 0x03) <<< 4) h1
    have hne0 : (b0 >>> 2 == 0xFF) = false := by
      have : (b0 >>> 2).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hne1 : (((b0 &&& 0x03) <<< 4) == 0xFF) = false := by
      have : ((b0 &&& 0x03) <<< 4).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hpad := pad_zero_of_byte1 b0
    have hbyte : (((((b0 >>> 2).toUInt32 <<< 18) ||| (((b0 &&& 0x03) <<< 4).toUInt32 <<< 12)) >>> 16) &&& 0xFF).toUInt8 = b0 := by
      have hrb := roundtrip_3_byte0 b0 0 0 0 (by decide)
      have hz : (0 : UInt8) >>> 4 = 0 := by decide
      simpa [hz] using hrb
    cases padding <;>
      simp only [canonicalEncode, decodeCanonical4, hr0, hr1, hne0, hne1, hpad, hbyte,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  | [b0, b1] =>
    have h0 := shift_and_encode_lt64_0 b0
    have h1 := shift_and_encode_lt64_1 b0 b1
    have h2 := shift_and_encode_lt64_2_only b1
    have hr0 := standardReverse_standardEncode (b0 >>> 2) h0
    have hr1 := standardReverse_standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) h1
    have hr2 := standardReverse_standardEncode ((b1 &&& 0x0F) <<< 2) h2
    have hne0 : (b0 >>> 2 == 0xFF) = false := by
      have : (b0 >>> 2).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hne1 : ((((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) == 0xFF) = false := by
      have : (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hne2 : (((b1 &&& 0x0F) <<< 2) == 0xFF) = false := by
      have : ((b1 &&& 0x0F) <<< 2).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hpad := pad_zero_of_byte2 b1
    have hbyte0 : (((((b0 >>> 2).toUInt32 <<< 18) ||| ((((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toUInt32 <<< 12) |||
        (((b1 &&& 0x0F) <<< 2).toUInt32 <<< 6)) >>> 16) &&& 0xFF).toUInt8 = b0 := by
      have hrb := roundtrip_3_byte0 b0 b1 0 0 (by decide)
      have hz : (0 : UInt8) >>> 6 = 0 := by decide
      simpa [hz] using hrb
    have hbyte1 : (((((b0 >>> 2).toUInt32 <<< 18) ||| ((((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toUInt32 <<< 12) |||
        (((b1 &&& 0x0F) <<< 2).toUInt32 <<< 6)) >>> 8) &&& 0xFF).toUInt8 = b1 := by
      have hrb := roundtrip_3_byte1 b0 b1 0 0 (by decide)
      have hz : (0 : UInt8) >>> 6 = 0 := by decide
      simpa [hz] using hrb
    have hnot61 : standardEncode ((b1 &&& 0x0F) <<< 2) ≠ 61 := by
      intro heq
      have := isStd_standardEncode ((b1 &&& 0x0F) <<< 2)
      rw [heq, eq_61_not_isStd] at this
      simp at this
    cases padding <;>
      simp only [canonicalEncode, decodeCanonical4, hr0, hr1, hr2, hne0, hne1, hne2, hpad,
        hbyte0, hbyte1, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  | b0 :: b1 :: b2 :: rest =>
    have h0 := shift_and_encode_lt64_0 b0
    have h1 := shift_and_encode_lt64_1 b0 b1
    have h2 := shift_and_encode_lt64_2 b1 b2
    have h3 := shift_and_encode_lt64_3 b2
    have hr0 := standardReverse_standardEncode (b0 >>> 2) h0
    have hr1 := standardReverse_standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) h1
    have hr2 := standardReverse_standardEncode (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)) h2
    have hr3 := standardReverse_standardEncode (b2 &&& 0x3F) h3
    have hne0 : (b0 >>> 2 == 0xFF) = false := by
      have : (b0 >>> 2).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hne1 : ((((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) == 0xFF) = false := by
      have : (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hne2 : ((((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)) == 0xFF) = false := by
      have : (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hne3 : ((b2 &&& 0x3F) == 0xFF) = false := by
      have : (b2 &&& 0x3F).toNat < 255 := by omega
      exact beq_false_of_ne (fun h => by simp [h] at this)
    have hb0 := roundtrip_3_byte0 b0 b1 b2 (b2 &&& 0x3F) h3
    have hb1 := roundtrip_3_byte1 b0 b1 b2 (b2 &&& 0x3F) h3
    have hb2 := roundtrip_3_byte2 b0 b1 b2
    have hblock : decodeBlock4
        (standardEncode (b0 >>> 2))
        (standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)))
        (standardEncode (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)))
        (standardEncode (b2 &&& 0x3F)) = some [b0, b1, b2] := by
      simp only [decodeBlock4, hr0, hr1, hr2, hr3, hne0, hne1, hne2, hne3,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, hb0, hb1, hb2]
    have hnot61 : standardEncode (b2 &&& 0x3F) ≠ 61 := by
      intro heq
      have := isStd_standardEncode (b2 &&& 0x3F)
      rw [heq, eq_61_not_isStd] at this
      simp at this
    have ih := decodeCanonical4_canonicalEncode rest padding
    cases hrest : canonicalEncode rest padding with
    | nil =>
      have hnil : rest = [] := by
        cases rest
        · simp_all
        · rename_i r1 rs1
          cases rs1
          · simp [canonicalEncode] at hrest; cases padding <;> simp at hrest
          · rename_i r2 rs2
            cases rs2 <;> simp [canonicalEncode] at hrest
            cases padding <;> simp at hrest
      subst hnil
      cases padding <;> simp [canonicalEncode, decodeCanonical4, hblock, hnot61]
    | cons r0 rs =>
      have hstep : decodeCanonical4
          (standardEncode (b0 >>> 2) ::
           standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) ::
           standardEncode (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)) ::
           standardEncode (b2 &&& 0x3F) :: r0 :: rs) padding =
          match decodeBlock4 (standardEncode (b0 >>> 2))
                  (standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)))
                  (standardEncode (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)))
                  (standardEncode (b2 &&& 0x3F)),
                decodeCanonical4 (r0 :: rs) padding with
          | some out, some restOut => some (out ++ restOut)
          | _, _ => none := by
        cases padding <;> simp [decodeCanonical4]
      simp only [canonicalEncode, hrest, hstep]
      rw [← hrest, hblock, ih]
      simp

theorem canonicalEncode_length (bs : List UInt8) (padding : Base64Padding) :
    decodeLen (canonicalEncode bs padding).length padding =
      some (match padding with
        | .padded => ((canonicalEncode bs .padded).length / 4) * 3
        | .unpadded => bs.length) := by
  match bs with
  | [] => cases padding <;> simp [canonicalEncode, decodeLen]
  | [b0] => cases padding <;> simp [canonicalEncode, decodeLen]
  | [b0, b1] => cases padding <;> simp [canonicalEncode, decodeLen]
  | b0 :: b1 :: b2 :: rest =>
    have ih := canonicalEncode_length rest padding
    cases padding with
    | padded =>
      simp only [canonicalEncode, List.length_cons, decodeLen] at ih ⊢
      have hm4 : ((canonicalEncode rest .padded).length + 4) % 4 = (canonicalEncode rest .padded).length % 4 := by omega
      have hd4 : ((canonicalEncode rest .padded).length + 4) / 4 = (canonicalEncode rest .padded).length / 4 + 1 := by omega
      simp only [hm4, hd4]
      have hrem0 : (canonicalEncode rest .padded).length % 4 = 0 := by
        by_cases hm : (canonicalEncode rest .padded).length % 4 = 0
        · exact hm
        · have hne : ((canonicalEncode rest .padded).length % 4 != 0) = true := bne_iff_ne.mpr hm
          simp [hne] at ih
      simp only [hrem0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    | unpadded =>
      simp only [canonicalEncode, List.length_cons, decodeLen] at ih ⊢
      have hm4 : ((canonicalEncode rest .unpadded).length + 4) % 4 = (canonicalEncode rest .unpadded).length % 4 := by omega
      have hd4 : ((canonicalEncode rest .unpadded).length + 4) / 4 = (canonicalEncode rest .unpadded).length / 4 + 1 := by omega
      simp only [hm4, hd4]
      have hrem1 : ((canonicalEncode rest .unpadded).length % 4 == 1) = false := by
        by_cases hm : (canonicalEncode rest .unpadded).length % 4 = 1
        · simp [hm] at ih
        · exact beq_false_of_ne hm
      simp only [hrem1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ih ⊢
      have hrem_lt : (canonicalEncode rest .unpadded).length % 4 < 4 := Nat.mod_lt _ (by decide)
      have hrem_cases : (canonicalEncode rest .unpadded).length % 4 = 0 ∨
          (canonicalEncode rest .unpadded).length % 4 = 2 ∨
          (canonicalEncode rest .unpadded).length % 4 = 3 := by
        have : (canonicalEncode rest .unpadded).length % 4 ≠ 1 := by
          intro h1; simp [h1] at hrem1
        omega
      rcases hrem_cases with hrem0 | hrem2 | hrem3
      · simp [hrem0] at ih ⊢; omega
      · simp [hrem2] at ih ⊢; omega
      · simp [hrem3] at ih ⊢; omega

theorem decodeCanonical4_sound (s : List UInt8) (padding : Base64Padding) (bs : List UInt8)
    (h : decodeCanonical4 s padding = some bs) :
    canonicalEncode bs padding = s := by
  suffices ∀ n (l : List UInt8) (out : List UInt8), l.length = n →
      decodeCanonical4 l padding = some out → canonicalEncode out padding = l from
    this s.length s bs rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l out hl hdec
    match l with
    | [] =>
      simp [decodeCanonical4] at hdec
      subst hdec
      simp [canonicalEncode]
    | [_] => simp [decodeCanonical4] at hdec
    | [b0, b1] =>
      cases padding with
      | padded => simp [decodeCanonical4] at hdec
      | unpadded =>
        simp only [decodeCanonical4] at hdec
        by_cases hbad : (standardReverse b0 == 0xFF || standardReverse b1 == 0xFF ||
            (standardReverse b1 &&& 0x0F) != 0) = true
        · simp [hbad] at hdec
        · have hok := Bool.eq_false_iff.mpr hbad
          simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
          subst hdec
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hok
          have hs0 : isStdBase64Byte b0 = true := by
            rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1
          have hs1 : isStdBase64Byte b1 = true := by
            rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.2
          have hp := pack_unpack_2chars (standardReverse b0) (standardReverse b1)
            (standardReverse_lt_64_of_isStd b0 hs0)
            (standardReverse_lt_64_of_isStd b1 hs1) hok.2
          simp only [canonicalEncode, hp.1, hp.2,
            standardEncode_standardReverse b0 hs0, standardEncode_standardReverse b1 hs1]
    | [b0, b1, b2] =>
      cases padding with
      | padded => simp [decodeCanonical4] at hdec
      | unpadded =>
        simp only [decodeCanonical4] at hdec
        by_cases hbad : (standardReverse b0 == 0xFF || standardReverse b1 == 0xFF ||
            standardReverse b2 == 0xFF || (standardReverse b2 &&& 0x03) != 0) = true
        · simp [hbad] at hdec
        · have hok := Bool.eq_false_iff.mpr hbad
          simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
          subst hdec
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hok
          have hs0 : isStdBase64Byte b0 = true := by
            rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1.1
          have hs1 : isStdBase64Byte b1 = true := by
            rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1.2
          have hs2 : isStdBase64Byte b2 = true := by
            rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.2
          have hp := pack_unpack_3chars (standardReverse b0) (standardReverse b1) (standardReverse b2)
            (standardReverse_lt_64_of_isStd b0 hs0)
            (standardReverse_lt_64_of_isStd b1 hs1)
            (standardReverse_lt_64_of_isStd b2 hs2) hok.2
          simp only [canonicalEncode, hp.1, hp.2.1, hp.2.2,
            standardEncode_standardReverse b0 hs0,
            standardEncode_standardReverse b1 hs1,
            standardEncode_standardReverse b2 hs2]
    | b0 :: b1 :: b2 :: b3 :: rest =>
      by_cases hpad2 : padding = .padded ∧ rest = [] ∧ b2 = 61 ∧ b3 = 61
      · rcases hpad2 with ⟨rfl, rfl, rfl, rfl⟩
        simp only [decodeCanonical4] at hdec
        by_cases hbad : (standardReverse b0 == 0xFF || standardReverse b1 == 0xFF ||
            (standardReverse b1 &&& 0x0F) != 0) = true
        · simp [hbad] at hdec
        · have hok := Bool.eq_false_iff.mpr hbad
          simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
          subst hdec
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hok
          have hs0 : isStdBase64Byte b0 = true := by
            rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1
          have hs1 : isStdBase64Byte b1 = true := by
            rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.2
          have hp := pack_unpack_2chars (standardReverse b0) (standardReverse b1)
            (standardReverse_lt_64_of_isStd b0 hs0)
            (standardReverse_lt_64_of_isStd b1 hs1) hok.2
          simp only [canonicalEncode, hp.1, hp.2,
            standardEncode_standardReverse b0 hs0, standardEncode_standardReverse b1 hs1]
      · by_cases hpad1 : padding = .padded ∧ rest = [] ∧ b2 ≠ 61 ∧ b3 = 61
        · rcases hpad1 with ⟨rfl, rfl, hb2ne, rfl⟩
          simp only [decodeCanonical4] at hdec
          by_cases hbad : (standardReverse b0 == 0xFF || standardReverse b1 == 0xFF ||
              standardReverse b2 == 0xFF || (standardReverse b2 &&& 0x03) != 0) = true
          · simp [hbad] at hdec
          · have hok := Bool.eq_false_iff.mpr hbad
            simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
            subst hdec
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hok
            have hs0 : isStdBase64Byte b0 = true := by
              rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1.1
            have hs1 : isStdBase64Byte b1 = true := by
              rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1.2
            have hs2 : isStdBase64Byte b2 = true := by
              rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.2
            have hp := pack_unpack_3chars (standardReverse b0) (standardReverse b1) (standardReverse b2)
              (standardReverse_lt_64_of_isStd b0 hs0)
              (standardReverse_lt_64_of_isStd b1 hs1)
              (standardReverse_lt_64_of_isStd b2 hs2) hok.2
            simp only [canonicalEncode, hp.1, hp.2.1, hp.2.2,
              standardEncode_standardReverse b0 hs0,
              standardEncode_standardReverse b1 hs1,
              standardEncode_standardReverse b2 hs2]
        · have hstep : decodeCanonical4 (b0 :: b1 :: b2 :: b3 :: rest) padding =
              match decodeBlock4 b0 b1 b2 b3, decodeCanonical4 rest padding with
              | some o1, some o2 => some (o1 ++ o2)
              | _, _ => none := by
            cases padding with
            | unpadded => cases rest <;> simp [decodeCanonical4]
            | padded =>
              cases rest with
              | nil =>
                by_cases hb3 : b3 = 61
                · subst hb3
                  by_cases hb2 : b2 = 61
                  · exact absurd ⟨rfl, rfl, hb2, rfl⟩ hpad2
                  · exact absurd ⟨rfl, rfl, hb2, rfl⟩ hpad1
                · simp [decodeCanonical4, hb3]
              | cons r0 rs => simp [decodeCanonical4]
          rw [hstep] at hdec
          cases h1 : decodeBlock4 b0 b1 b2 b3 with
          | none => simp [h1] at hdec
          | some o1 =>
            cases h2 : decodeCanonical4 rest padding with
            | none => simp [h1, h2] at hdec
            | some o2 =>
              simp only [h1, h2, Option.some.injEq] at hdec
              subst hdec
              unfold decodeBlock4 at h1
              by_cases hbad : (standardReverse b0 == 0xFF || standardReverse b1 == 0xFF ||
                  standardReverse b2 == 0xFF || standardReverse b3 == 0xFF) = true
              · simp [hbad] at h1
              · have hok := Bool.eq_false_iff.mpr hbad
                simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1
                subst h1
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hok
                have hs0 : isStdBase64Byte b0 = true := by
                  rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1.1
                have hs1 : isStdBase64Byte b1 = true := by
                  rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.1.2
                have hs2 : isStdBase64Byte b2 = true := by
                  rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.1.2
                have hs3 : isStdBase64Byte b3 = true := by
                  rw [← standardReverse_eq_iff_isStd]; exact bne_iff_ne.mpr hok.2
                have hlt0 := standardReverse_lt_64_of_isStd b0 hs0
                have hlt1 := standardReverse_lt_64_of_isStd b1 hs1
                have hlt2 := standardReverse_lt_64_of_isStd b2 hs2
                have hlt3 := standardReverse_lt_64_of_isStd b3 hs3
                have hp0 := pack_unpack_c0 (standardReverse b0) (standardReverse b1)
                  (standardReverse b2) (standardReverse b3) hlt0 hlt1 hlt2 hlt3
                have hp1 := pack_unpack_c1 (standardReverse b0) (standardReverse b1)
                  (standardReverse b2) (standardReverse b3) hlt0 hlt1 hlt2 hlt3
                have hp2 := pack_unpack_c2 (standardReverse b0) (standardReverse b1)
                  (standardReverse b2) (standardReverse b3) hlt0 hlt1 hlt2 hlt3
                have hp3 := pack_unpack_c3 (standardReverse b0) (standardReverse b1)
                  (standardReverse b2) (standardReverse b3) hlt0 hlt1 hlt2 hlt3
                have ih' := ih rest.length (by simp only [← hl, List.length_cons]; omega) rest o2 rfl h2
                simp only [canonicalEncode, List.cons_append, List.nil_append, hp0, hp1, hp2, hp3,
                  standardEncode_standardReverse b0 hs0,
                  standardEncode_standardReverse b1 hs1,
                  standardEncode_standardReverse b2 hs2,
                  standardEncode_standardReverse b3 hs3, ih']

private theorem canonicalEncode_isCanonical (bs : List UInt8) (padding : Base64Padding) :
    isCanonicalBase64 (canonicalEncode bs padding) padding = true := by
  match bs with
  | [] => cases padding <;> simp [canonicalEncode, isCanonicalBase64]
  | [b0] =>
    have h0 := isStd_standardEncode (b0 >>> 2)
    have h1 := isStd_standardEncode ((b0 &&& 0x03) <<< 4)
    have hr1 := standardReverse_standardEncode ((b0 &&& 0x03) <<< 4) (shift_and_encode_lt64_1_only b0)
    have hpad := pad_zero_of_byte1 b0
    cases padding <;> simp [canonicalEncode, isCanonicalBase64, h0, h1, hr1, hpad]
  | [b0, b1] =>
    have h0 := isStd_standardEncode (b0 >>> 2)
    have h1 := isStd_standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))
    have h2 := isStd_standardEncode ((b1 &&& 0x0F) <<< 2)
    have hr2 := standardReverse_standardEncode ((b1 &&& 0x0F) <<< 2) (shift_and_encode_lt64_2_only b1)
    have hpad := pad_zero_of_byte2 b1
    have hne : standardEncode ((b1 &&& 0x0F) <<< 2) ≠ 61 := by
      intro heq; rw [heq, eq_61_not_isStd] at h2; simp at h2
    cases padding <;> simp [canonicalEncode, isCanonicalBase64, h0, h1, h2, hr2, hpad, hne]
  | b0 :: b1 :: b2 :: rest =>
    have ih := canonicalEncode_isCanonical rest padding
    have h0 := isStd_standardEncode (b0 >>> 2)
    have h1 := isStd_standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))
    have h2 := isStd_standardEncode (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6))
    have h3 := isStd_standardEncode (b2 &&& 0x3F)
    cases padding with
    | unpadded =>
      have hrest_len : (canonicalEncode rest .unpadded).length % 4 ≠ 1 := by
        unfold isCanonicalBase64 at ih
        simp only [Bool.and_eq_true, bne_iff_ne] at ih
        exact ih.1.1
      cases hrest : canonicalEncode rest .unpadded with
      | nil =>
        simp only [canonicalEncode, hrest]
        simp [isCanonicalBase64, h0, h1, h2, h3]
      | cons r0 rs =>
        rw [hrest] at ih hrest_len
        have hidx : (canonicalEncode (b0 :: b1 :: b2 :: rest) .unpadded)[((r0 :: rs).length + 4) - 1]? =
            (r0 :: rs)[(r0 :: rs).length - 1]? := by
          have hk : (r0 :: rs).length + 4 - 1 = ((r0 :: rs).length - 1) + 4 := by
            simp only [List.length_cons]; omega
          simp only [canonicalEncode, hrest, hk]
          rfl
        have hlen_eq : (canonicalEncode (b0 :: b1 :: b2 :: rest) .unpadded).length = (r0 :: rs).length + 4 := by
          simp [canonicalEncode, hrest]
        unfold isCanonicalBase64 at ih ⊢
        simp only [Bool.and_eq_true] at ih ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [hlen_eq, bne_iff_ne]; omega
        · simp [canonicalEncode, hrest, h0, h1, h2, h3, ih.1.2]
        · have hm4 : (canonicalEncode (b0 :: b1 :: b2 :: rest) .unpadded).length % 4 = (r0 :: rs).length % 4 := by
            rw [hlen_eq]; omega
          rw [hm4, hlen_eq, hidx]
          exact ih.2
    | padded =>
      cases hrest : canonicalEncode rest .padded with
      | nil =>
        have hne3 : standardEncode (b2 &&& 0x3F) ≠ 61 := by
          intro heq; rw [heq, eq_61_not_isStd] at h3; simp at h3
        simp [canonicalEncode, hrest, isCanonicalBase64, h0, h1, h2, h3, hne3]
      | cons r0 rs =>
        rw [hrest] at ih
        unfold isCanonicalBase64 at ih
        simp only [Bool.and_eq_true] at ih
        have hlen_ge4 : (r0 :: rs).length ≥ 4 := by
          have hmod4 : (r0 :: rs).length % 4 = 0 := beq_iff_eq.mp ih.1
          simp only [List.length_cons] at hmod4 ⊢; omega
        have hnz_r : ((r0 :: rs).length == 0) = false := rfl
        have ih_rest := ih.2
        simp only [hnz_r, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ih_rest
        have hlen_eq : (canonicalEncode (b0 :: b1 :: b2 :: rest) .padded).length = (r0 :: rs).length + 4 := by
          simp [canonicalEncode, hrest]
        have htake : (canonicalEncode (b0 :: b1 :: b2 :: rest) .padded).take ((r0 :: rs).length + 4 - 2) =
            [standardEncode (b0 >>> 2), standardEncode (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)),
             standardEncode (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)), standardEncode (b2 &&& 0x3F)] ++
            (r0 :: rs).take ((r0 :: rs).length - 2) := by
          have hk : (r0 :: rs).length + 4 - 2 = ((r0 :: rs).length - 2) + 4 := by omega
          simp only [canonicalEncode, hrest, hk]
          rfl
        have hidx1 : (canonicalEncode (b0 :: b1 :: b2 :: rest) .padded)[(r0 :: rs).length + 4 - 1]? =
            (r0 :: rs)[(r0 :: rs).length - 1]? := by
          have hk : (r0 :: rs).length + 4 - 1 = ((r0 :: rs).length - 1) + 4 := by omega
          simp only [canonicalEncode, hrest, hk]
          rfl
        have hidx2 : (canonicalEncode (b0 :: b1 :: b2 :: rest) .padded)[(r0 :: rs).length + 4 - 2]? =
            (r0 :: rs)[(r0 :: rs).length - 2]? := by
          have hk : (r0 :: rs).length + 4 - 2 = ((r0 :: rs).length - 2) + 4 := by omega
          simp only [canonicalEncode, hrest, hk]
          rfl
        have hidx3 : (canonicalEncode (b0 :: b1 :: b2 :: rest) .padded)[(r0 :: rs).length + 4 - 3]? =
            (r0 :: rs)[(r0 :: rs).length - 3]? := by
          have hk : (r0 :: rs).length + 4 - 3 = ((r0 :: rs).length - 3) + 4 := by omega
          simp only [canonicalEncode, hrest, hk]
          rfl
        unfold isCanonicalBase64
        have hnz_b : ((r0 :: rs).length + 4 == 0) = false := by simp
        simp only [hlen_eq, hnz_b, Bool.false_eq_true, ↓reduceIte]
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨beq_iff_eq.mpr (by have hmod4 := beq_iff_eq.mp ih.1; omega), ?_, ?_⟩
        · rw [htake, List.all_append]
          simp only [List.all_cons, List.all_nil, Bool.and_true, h0, h1, h2, h3, ih_rest.1]
        · rw [hidx1, hidx2, hidx3]
          exact ih_rest.2

private theorem isCanonicalBase64_decodeCanonical4_isSome (s : List UInt8) (padding : Base64Padding)
    (h : isCanonicalBase64 s padding = true) :
    (decodeCanonical4 s padding).isSome = true := by
  suffices ∀ n (l : List UInt8), l.length = n → isCanonicalBase64 l padding = true →
      (decodeCanonical4 l padding).isSome = true from
    this s.length s rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hl hcan
    match l with
    | [] => simp [decodeCanonical4]
    | [_] =>
      cases padding <;> simp [isCanonicalBase64] at hcan
    | [b0, b1] =>
      cases padding with
      | padded => simp [isCanonicalBase64] at hcan
      | unpadded =>
        simp only [isCanonicalBase64, List.length_cons, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hcan
        have hs0 := hcan.1.2.1
        have hs1 := hcan.1.2.2
        have hpad : (standardReverse b1 &&& 0x0F == 0) = true := by simpa using hcan.2
        have hr0 : (standardReverse b0 == 0xFF) = false := by
          have := standardReverse_eq_iff_isStd b0; rw [hs0] at this; simpa using this
        have hr1 : (standardReverse b1 == 0xFF) = false := by
          have := standardReverse_eq_iff_isStd b1; rw [hs1] at this; simpa using this
        have hpad' : ((standardReverse b1 &&& 0x0F) != 0) = false := by
          simp only [bne_eq_false_iff_eq]; exact beq_iff_eq.mp hpad
        simp [decodeCanonical4, hr0, hr1, hpad']
    | [b0, b1, b2] =>
      cases padding with
      | padded => simp [isCanonicalBase64] at hcan
      | unpadded =>
        simp only [isCanonicalBase64, List.length_cons, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hcan
        have hs0 := hcan.1.2.1
        have hs1 := hcan.1.2.2.1
        have hs2 := hcan.1.2.2.2
        have hpad : (standardReverse b2 &&& 0x03 == 0) = true := by simpa using hcan.2
        have hr0 : (standardReverse b0 == 0xFF) = false := by
          have := standardReverse_eq_iff_isStd b0; rw [hs0] at this; simpa using this
        have hr1 : (standardReverse b1 == 0xFF) = false := by
          have := standardReverse_eq_iff_isStd b1; rw [hs1] at this; simpa using this
        have hr2 : (standardReverse b2 == 0xFF) = false := by
          have := standardReverse_eq_iff_isStd b2; rw [hs2] at this; simpa using this
        have hpad' : ((standardReverse b2 &&& 0x03) != 0) = false := by
          simp only [bne_eq_false_iff_eq]; exact beq_iff_eq.mp hpad
        simp [decodeCanonical4, hr0, hr1, hr2, hpad']
    | b0 :: b1 :: b2 :: b3 :: rest =>
      cases rest with
      | nil =>
        cases padding with
        | unpadded =>
          simp only [isCanonicalBase64, List.length_cons, List.length_nil, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true] at hcan
          have hs0 := hcan.1.2.1
          have hs1 := hcan.1.2.2.1
          have hs2 := hcan.1.2.2.2.1
          have hs3 := hcan.1.2.2.2.2
          have hr0 : (standardReverse b0 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b0; rw [hs0] at this; simpa using this
          have hr1 : (standardReverse b1 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b1; rw [hs1] at this; simpa using this
          have hr2 : (standardReverse b2 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b2; rw [hs2] at this; simpa using this
          have hr3 : (standardReverse b3 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b3; rw [hs3] at this; simpa using this
          simp [decodeCanonical4, decodeBlock4, hr0, hr1, hr2, hr3]
        | padded =>
          unfold isCanonicalBase64 at hcan
          simp only [Bool.and_eq_true] at hcan
          have hpre := hcan.2
          have hnz4 : (([b0, b1, b2, b3] : List UInt8).length == 0) = false := rfl
          simp only [hnz4, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpre
          have hpre2 : (([b0, b1, b2, b3] : List UInt8).take 2).all isStdBase64Byte = true := by
            simpa using hpre.1
          simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true] at hpre2
          have hs0 := hpre2.1
          have hs1 := hpre2.2
          have hr0 : (standardReverse b0 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b0; rw [hs0] at this; simpa using this
          have hr1 : (standardReverse b1 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b1; rw [hs1] at this; simpa using this
          have htail := hpre.2
          by_cases hb3 : b3 = 61
          · subst hb3
            have hidx_1 : ([b0, b1, b2, 61] : List UInt8)[([b0, b1, b2, 61] : List UInt8).length - 1]? = some 61 := rfl
            have hidx_2 : ([b0, b1, b2, 61] : List UInt8)[([b0, b1, b2, 61] : List UInt8).length - 2]? = some b2 := rfl
            have hidx_3 : ([b0, b1, b2, 61] : List UInt8)[([b0, b1, b2, 61] : List UInt8).length - 3]? = some b1 := rfl
            rw [hidx_1, hidx_2, hidx_3] at htail
            simp only [Option.getD_some, beq_self_eq_true, ↓reduceIte] at htail
            by_cases hb2 : b2 = 61
            · subst hb2
              simp only [beq_self_eq_true, ↓reduceIte] at htail
              have hpad_z : standardReverse b1 &&& 15 = 0 := beq_iff_eq.mp htail
              simp [decodeCanonical4, hr0, hr1, hpad_z]
            · have hb2b : (b2 == 61) = false := beq_false_of_ne hb2
              simp only [hb2b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htail
              have hr2 : (standardReverse b2 == 0xFF) = false := by
                have := standardReverse_eq_iff_isStd b2; rw [htail.1] at this; simpa using this
              have hpad_z : standardReverse b2 &&& 3 = 0 := beq_iff_eq.mp htail.2
              simp [decodeCanonical4, hr0, hr1, hr2, hpad_z]
          · have hb3b : (b3 == 61) = false := beq_false_of_ne hb3
            have hidx_1 : ([b0, b1, b2, b3] : List UInt8)[([b0, b1, b2, b3] : List UInt8).length - 1]? = some b3 := rfl
            have hidx_2 : ([b0, b1, b2, b3] : List UInt8)[([b0, b1, b2, b3] : List UInt8).length - 2]? = some b2 := rfl
            rw [hidx_1, hidx_2] at htail
            simp only [Option.getD_some, hb3b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htail
            have hr2 : (standardReverse b2 == 0xFF) = false := by
              have := standardReverse_eq_iff_isStd b2; rw [htail.1] at this; simpa using this
            have hr3 : (standardReverse b3 == 0xFF) = false := by
              have := standardReverse_eq_iff_isStd b3; rw [htail.2] at this; simpa using this
            simp [decodeCanonical4, hb3, decodeBlock4, hr0, hr1, hr2, hr3]
      | cons r0 rs =>
        have ih' := ih (r0 :: rs).length (by simp [← hl]) (r0 :: rs) rfl
        have hstep_dec : decodeCanonical4 (b0 :: b1 :: b2 :: b3 :: r0 :: rs) padding =
            match decodeBlock4 b0 b1 b2 b3, decodeCanonical4 (r0 :: rs) padding with
            | some o1, some o2 => some (o1 ++ o2)
            | _, _ => none := by
          cases padding <;> simp [decodeCanonical4]
        cases padding with
        | unpadded =>
          unfold isCanonicalBase64 at hcan
          simp only [Bool.and_eq_true, bne_iff_ne] at hcan
          have hrem_orig := hcan.1.1
          have hall := hcan.1.2
          simp only [List.all_cons, Bool.and_eq_true] at hall
          have hs0 := hall.1
          have hs1 := hall.2.1
          have hs2 := hall.2.2.1
          have hs3 := hall.2.2.2.1
          have hall_rest : (r0 :: rs).all isStdBase64Byte = true := by
            simpa [List.all_cons] using hall.2.2.2.2
          have hr0 : (standardReverse b0 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b0; rw [hs0] at this; simpa using this
          have hr1 : (standardReverse b1 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b1; rw [hs1] at this; simpa using this
          have hr2 : (standardReverse b2 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b2; rw [hs2] at this; simpa using this
          have hr3 : (standardReverse b3 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b3; rw [hs3] at this; simpa using this
          have hblock : (decodeBlock4 b0 b1 b2 b3).isSome = true := by
            simp [decodeBlock4, hr0, hr1, hr2, hr3]
          have hlen_add : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).length = (r0 :: rs).length + 4 := by
            simp [List.length_cons]
          have hrem : (r0 :: rs).length % 4 ≠ 1 := by
            rw [hlen_add] at hrem_orig; omega
          have hidx : (b0 :: b1 :: b2 :: b3 :: r0 :: rs)[(r0 :: rs).length + 4 - 1]? =
              (r0 :: rs)[(r0 :: rs).length - 1]? := by
            have hk : (r0 :: rs).length + 4 - 1 = ((r0 :: rs).length - 1) + 4 := by
              simp only [List.length_cons]; omega
            rw [hk]; rfl
          have hcan_rest : isCanonicalBase64 (r0 :: rs) .unpadded = true := by
            unfold isCanonicalBase64
            simp only [Bool.and_eq_true, bne_iff_ne]
            refine ⟨⟨hrem, hall_rest⟩, ?_⟩
            have hm4 : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).length % 4 = (r0 :: rs).length % 4 := by
              rw [hlen_add]; omega
            have hpad_rest := hcan.2
            rw [hm4, hlen_add, hidx] at hpad_rest
            exact hpad_rest
          have hrest_some := ih' hcan_rest
          rw [hstep_dec]
          cases hb4 : decodeBlock4 b0 b1 b2 b3 with
          | none => simp [hb4] at hblock
          | some o1 =>
            cases hrest_dec : decodeCanonical4 (r0 :: rs) .unpadded with
            | none => simp [hrest_dec] at hrest_some
            | some o2 => simp
        | padded =>
          unfold isCanonicalBase64 at hcan
          simp only [Bool.and_eq_true] at hcan
          have hlen_add : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).length = (r0 :: rs).length + 4 := by
            simp [List.length_cons]
          have hmod_r : (r0 :: rs).length % 4 = 0 := by
            have := beq_iff_eq.mp hcan.1; rw [hlen_add] at this; omega
          have hlen_ge4 : (r0 :: rs).length ≥ 4 := by
            simp only [List.length_cons] at hmod_r ⊢; omega
          have hnz_big : ((b0 :: b1 :: b2 :: b3 :: r0 :: rs).length == 0) = false := rfl
          have hbody := hcan.2
          simp only [hnz_big, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbody
          have htake : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).take ((b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 2) =
              [b0, b1, b2, b3] ++ (r0 :: rs).take ((r0 :: rs).length - 2) := by
            have hk : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 2 = ((r0 :: rs).length - 2) + 4 := by
              rw [hlen_add]; omega
            rw [hk]; rfl
          have hidx1 : (b0 :: b1 :: b2 :: b3 :: r0 :: rs)[(b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 1]? =
              (r0 :: rs)[(r0 :: rs).length - 1]? := by
            have hk : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 1 = ((r0 :: rs).length - 1) + 4 := by
              rw [hlen_add]; omega
            rw [hk]; rfl
          have hidx2 : (b0 :: b1 :: b2 :: b3 :: r0 :: rs)[(b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 2]? =
              (r0 :: rs)[(r0 :: rs).length - 2]? := by
            have hk : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 2 = ((r0 :: rs).length - 2) + 4 := by
              rw [hlen_add]; omega
            rw [hk]; rfl
          have hidx3 : (b0 :: b1 :: b2 :: b3 :: r0 :: rs)[(b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 3]? =
              (r0 :: rs)[(r0 :: rs).length - 3]? := by
            have hk : (b0 :: b1 :: b2 :: b3 :: r0 :: rs).length - 3 = ((r0 :: rs).length - 3) + 4 := by
              rw [hlen_add]; omega
            rw [hk]; rfl
          have hpre := hbody.1
          rw [htake, List.all_append] at hpre
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpre
          have hs0 := hpre.1.1
          have hs1 := hpre.1.2.1
          have hs2 := hpre.1.2.2.1
          have hs3 := hpre.1.2.2.2
          have hr0 : (standardReverse b0 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b0; rw [hs0] at this; simpa using this
          have hr1 : (standardReverse b1 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b1; rw [hs1] at this; simpa using this
          have hr2 : (standardReverse b2 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b2; rw [hs2] at this; simpa using this
          have hr3 : (standardReverse b3 == 0xFF) = false := by
            have := standardReverse_eq_iff_isStd b3; rw [hs3] at this; simpa using this
          have hblock : (decodeBlock4 b0 b1 b2 b3).isSome = true := by
            simp [decodeBlock4, hr0, hr1, hr2, hr3]
          have hcan_rest : isCanonicalBase64 (r0 :: rs) .padded = true := by
            unfold isCanonicalBase64
            have hnz_r : ((r0 :: rs).length == 0) = false := rfl
            simp only [Bool.and_eq_true, hnz_r, Bool.false_eq_true, ↓reduceIte]
            refine ⟨beq_iff_eq.mpr hmod_r, hpre.2, ?_⟩
            have htail := hbody.2
            rw [hidx1, hidx2, hidx3] at htail
            exact htail
          have hrest_some := ih' hcan_rest
          rw [hstep_dec]
          cases hb4 : decodeBlock4 b0 b1 b2 b3 with
          | none => simp [hb4] at hblock
          | some o1 =>
            cases hrest_dec : decodeCanonical4 (r0 :: rs) .padded with
            | none => simp [hrest_dec] at hrest_some
            | some o2 => simp

/-- Theorem 1 (Completeness & Roundtrip): Every canonical Base64 encoding of `bs` decodes back to `bs`
    whenever `dstLen` meets the C3 `decode_len` requirement. -/
theorem decode_roundtrip_canonical (bs : List UInt8) (padding : Base64Padding) (dstLen : Nat)
    (hbuf : (match padding with
      | .padded => ((canonicalEncode bs .padded).length / 4) * 3
      | .unpadded => bs.length) ≤ dstLen) :
    decodeTheBase64Span (canonicalEncode bs padding) padding dstLen = some bs := by
  rw [decodeTheBase64Span_eq]
  have hsuf : hasSufficientDestination (canonicalEncode bs padding) padding dstLen = true := by
    unfold hasSufficientDestination
    rw [canonicalEncode_length]
    simpa using hbuf
  simp [hsuf, decodeCanonical4_canonicalEncode]

/-- Theorem 2 (Soundness): Whenever `decode_the_base64_span` accepts `s` and produces `bs`,
    `s` is the unique RFC 4648 canonical encoding of `bs`. -/
theorem decode_sound_canonical (s : List UInt8) (padding : Base64Padding) (dstLen : Nat)
    (bs : List UInt8) (h : decodeTheBase64Span s padding dstLen = some bs) :
    canonicalEncode bs padding = s := by
  rw [decodeTheBase64Span_eq] at h
  by_cases hsuf : hasSufficientDestination s padding dstLen = true
  · simp [hsuf] at h
    exact decodeCanonical4_sound s padding bs h
  · simp [hsuf] at h

/-- Theorem 3 (Rejection of every non-canonical encoding): If `s` violates RFC 4648 canonicity,
    `decode_the_base64_span` refuses it regardless of buffer size. -/
theorem decode_rejects_every_noncanonical (s : List UInt8) (padding : Base64Padding) (dstLen : Nat)
    (hnoncan : isCanonicalBase64 s padding = false) :
    decodeTheBase64Span s padding dstLen = none := by
  cases h : decodeTheBase64Span s padding dstLen with
  | none => rfl
  | some bs =>
    have henc := decode_sound_canonical s padding dstLen bs h
    have hcan := canonicalEncode_isCanonical bs padding
    rw [henc, hnoncan] at hcan
    simp at hcan

/-- Theorem 4 (Exact accept characterization): `decode_the_base64_span` accepts iff `s` is canonical
    AND satisfies the C3 `decode_len` destination ceiling. -/
theorem decode_accept_iff_canonical_and_fits (s : List UInt8) (padding : Base64Padding) (dstLen : Nat) :
    (decodeTheBase64Span s padding dstLen).isSome = true ↔
      isCanonicalBase64 s padding = true ∧ hasSufficientDestination s padding dstLen = true := by
  constructor
  · intro h
    cases hdec : decodeTheBase64Span s padding dstLen with
    | none => simp [hdec] at h
    | some bs =>
      have henc := decode_sound_canonical s padding dstLen bs hdec
      have hcan := canonicalEncode_isCanonical bs padding
      rw [henc] at hcan
      rw [decodeTheBase64Span_eq] at hdec
      by_cases hsuf : hasSufficientDestination s padding dstLen = true
      · exact ⟨hcan, hsuf⟩
      · simp [hsuf] at hdec
  · intro ⟨hcan, hsuf⟩
    rw [decodeTheBase64Span_eq, hsuf]
    exact isCanonicalBase64_decodeCanonical4_isSome s padding hcan

/-- Theorem 5 (Non-malleability / Injectivity): Under a fixed padding mode, no two distinct
    strings can decode to the same byte sequence. -/
theorem decode_injective (s1 s2 : List UInt8) (padding : Base64Padding) (d1 d2 : Nat)
    (bs : List UInt8)
    (h1 : decodeTheBase64Span s1 padding d1 = some bs)
    (h2 : decodeTheBase64Span s2 padding d2 = some bs) :
    s1 = s2 := by
  rw [← decode_sound_canonical s1 padding d1 bs h1,
      ← decode_sound_canonical s2 padding d2 bs h2]

/-- Theorem 6 (Attack-class rejection: non-zero trailing pad bits in `==`, `=`, and unpadded tails). -/
theorem decode_rejects_nonzero_pad_bits_padded_eq2 (s : List UInt8) (dstLen : Nat)
    (h4 : s.length ≥ 4)
    (hl1 : s[s.length - 1]? = some 61)
    (hl2 : s[s.length - 2]? = some 61)
    (hpad : (standardReverse (s[s.length - 3]?.getD 0) &&& 0x0F) ≠ 0) :
    decodeTheBase64Span s .padded dstLen = none := by
  apply decode_rejects_every_noncanonical
  unfold isCanonicalBase64
  have hnz : s.length ≠ 0 := by omega
  simp [hnz, hl1, hl2, hpad]

theorem decode_rejects_nonzero_pad_bits_padded_eq1 (s : List UInt8) (dstLen : Nat)
    (h4 : s.length ≥ 4)
    (hl1 : s[s.length - 1]? = some 61)
    (hl2 : s[s.length - 2]? ≠ some 61)
    (hpad : (standardReverse (s[s.length - 2]?.getD 0) &&& 0x03) ≠ 0) :
    decodeTheBase64Span s .padded dstLen = none := by
  apply decode_rejects_every_noncanonical
  unfold isCanonicalBase64
  have hnz : s.length ≠ 0 := by omega
  have hc3 : (s[s.length - 2]?.getD 0 == 61) = false := by
    cases hx : s[s.length - 2]? with
    | none => simp at hx; omega
    | some v =>
      simp only [Option.getD_some, beq_eq_false_iff_ne]
      intro hv; subst hv; exact hl2 hx
  simp [hnz, hl1, hc3, hpad]

theorem decode_rejects_nonzero_pad_bits_unpadded_rem2 (s : List UInt8) (dstLen : Nat)
    (hrem : s.length % 4 = 2)
    (hpad : (standardReverse (s[s.length - 1]?.getD 0) &&& 0x0F) ≠ 0) :
    decodeTheBase64Span s .unpadded dstLen = none := by
  apply decode_rejects_every_noncanonical
  unfold isCanonicalBase64
  simp [hrem, hpad]

theorem decode_rejects_nonzero_pad_bits_unpadded_rem3 (s : List UInt8) (dstLen : Nat)
    (hrem : s.length % 4 = 3)
    (hpad : (standardReverse (s[s.length - 1]?.getD 0) &&& 0x03) ≠ 0) :
    decodeTheBase64Span s .unpadded dstLen = none := by
  apply decode_rejects_every_noncanonical
  unfold isCanonicalBase64
  simp [hrem, hpad]

theorem decode_rejects_padding_in_unpadded (s : List UInt8) (dstLen : Nat)
    (hmem : (61 : UInt8) ∈ s) :
    decodeTheBase64Span s .unpadded dstLen = none := by
  apply decode_rejects_every_noncanonical
  unfold isCanonicalBase64
  have hall : s.all isStdBase64Byte = false := by
    by_cases h : s.all isStdBase64Byte = true
    · have := List.all_eq_true.mp h 61 hmem
      rw [eq_61_not_isStd] at this
      simp at this
    · exact Bool.eq_false_iff.mpr h
  simp [hall]

/-- Theorem 7 (Buffer safety & length ceiling): `decode_the_base64_span` never returns more bytes
    than `dstLen`, and `decode_len` never overflows `n`. -/
theorem decode_len_le_input (n : Nat) (padding : Base64Padding) (exp : Nat)
    (h : decodeLen n padding = some exp) : exp ≤ n := by
  unfold decodeLen at h
  cases padding with
  | padded =>
    by_cases hm : n % 4 = 0
    · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      omega
    · simp [hm] at h
  | unpadded =>
    by_cases hm : n % 4 = 1
    · simp [hm] at h
    · simp only [hm, beq_iff_eq, ↓reduceIte, Option.some.injEq] at h
      omega

private theorem canonicalEncode_padded_bound (xs : List UInt8) :
    xs.length ≤ (canonicalEncode xs .padded).length / 4 * 3 := by
  match xs with
  | [] => simp [canonicalEncode]
  | [_] => simp [canonicalEncode]
  | [_, _] => simp [canonicalEncode]
  | _ :: _ :: _ :: r =>
    have ih := canonicalEncode_padded_bound r
    simp only [canonicalEncode, List.length_cons]
    omega

theorem decode_buffer_bound (s : List UInt8) (padding : Base64Padding) (dstLen : Nat)
    (bs : List UInt8) (h : decodeTheBase64Span s padding dstLen = some bs) :
    bs.length ≤ dstLen := by
  have hcanon := decode_sound_canonical s padding dstLen bs h
  have hacc := (decode_accept_iff_canonical_and_fits s padding dstLen).mp (by simp [h])
  have hsuf := hacc.2
  unfold hasSufficientDestination at hsuf
  rw [← hcanon, canonicalEncode_length] at hsuf
  simp only [decide_eq_true_eq] at hsuf
  cases padding with
  | padded =>
    simp only at hsuf
    have hlen_le := canonicalEncode_padded_bound bs
    omega
  | unpadded =>
    simpa using hsuf

theorem decode_empty_always_succeeds (padding : Base64Padding) (dstLen : Nat) :
    decodeTheBase64Span [] padding dstLen = some [] := by
  rw [decodeTheBase64Span_eq]
  cases padding <;> simp [hasSufficientDestination, decodeLen, decodeCanonical4]

/-! ## 9. Conformance Vectors (Curated Adversarial + Bounded Exhaustive) -/

structure Base64Vector where
  inputSpan : List UInt8
  padding : Base64Padding
  dstLen : Nat
  expectedBytes : Option (List UInt8)
  deriving Repr

structure CompareVector where
  leftBytes : List UInt8
  rightBytes : List UInt8
  expectedEqual : Bool
  deriving Repr

def mkBase64Vec (s : String) (p : Base64Padding) (dstLen : Nat) : Base64Vector :=
  let bs := bytesOf s
  { inputSpan := bs, padding := p, dstLen := dstLen, expectedBytes := decodeTheBase64Span bs p dstLen }

def mkBase64BytesVec (bs : List UInt8) (p : Base64Padding) (dstLen : Nat) : Base64Vector :=
  { inputSpan := bs, padding := p, dstLen := dstLen, expectedBytes := decodeTheBase64Span bs p dstLen }

def mkCompareVec (l r : List UInt8) : CompareVector :=
  { leftBytes := l, rightBytes := r, expectedEqual := compareTheBytesInConstantTime l r }

def curatedBase64Vectors : List Base64Vector :=
  [ mkBase64Vec "" .padded 0
  , mkBase64Vec "" .unpadded 0
  , mkBase64Vec "" .padded 16
  , mkBase64Vec "" .unpadded 16
  -- RFC 4648 Section 10 test vectors (padded & unpadded)
  , mkBase64Vec "Zg==" .padded 16
  , mkBase64Vec "Zm8=" .padded 16
  , mkBase64Vec "Zm9v" .padded 16
  , mkBase64Vec "Zm9vYg==" .padded 16
  , mkBase64Vec "Zm9vYmE=" .padded 16
  , mkBase64Vec "Zm9vYmFy" .padded 16
  , mkBase64Vec "Zg" .unpadded 16
  , mkBase64Vec "Zm8" .unpadded 16
  , mkBase64Vec "Zm9v" .unpadded 16
  , mkBase64Vec "Zm9vYg" .unpadded 16
  , mkBase64Vec "Zm9vYmE" .unpadded 16
  , mkBase64Vec "Zm9vYmFy" .unpadded 16
  -- 16-byte salt and 32-byte Argon2 tag shapes
  , mkBase64Vec "EBESExQVFhcYGRobHB0eHw==" .padded 64
  , mkBase64Vec "EBESExQVFhcYGRobHB0eHw" .unpadded 64
  , mkBase64Vec "I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE=" .padded 96
  , mkBase64Vec "I4v5LZ0bjpmqWWc2bafOfbhKejV4ScG/wYaMqHqIgpE" .unpadded 96
  -- Canonical 1-byte padded & unpadded (0x00, 0x01, 0x02, 0xFF)
  , mkBase64Vec "AA==" .padded 16
  , mkBase64Vec "AQ==" .padded 16
  , mkBase64Vec "Ag==" .padded 16
  , mkBase64Vec "/w==" .padded 16
  , mkBase64Vec "AA" .unpadded 16
  , mkBase64Vec "AQ" .unpadded 16
  , mkBase64Vec "Ag" .unpadded 16
  , mkBase64Vec "/w" .unpadded 16
  -- Non-zero trailing pad bits: padded == (all 15 non-zero low-4-bit nibbles for byte 0x00)
  , mkBase64Vec "AB==" .padded 16
  , mkBase64Vec "AC==" .padded 16
  , mkBase64Vec "AD==" .padded 16
  , mkBase64Vec "AE==" .padded 16
  , mkBase64Vec "AF==" .padded 16
  , mkBase64Vec "AG==" .padded 16
  , mkBase64Vec "AH==" .padded 16
  , mkBase64Vec "AI==" .padded 16
  , mkBase64Vec "AJ==" .padded 16
  , mkBase64Vec "AK==" .padded 16
  , mkBase64Vec "AL==" .padded 16
  , mkBase64Vec "AM==" .padded 16
  , mkBase64Vec "AN==" .padded 16
  , mkBase64Vec "AO==" .padded 16
  , mkBase64Vec "AP==" .padded 16
  , mkBase64Vec "AR==" .padded 16
  , mkBase64Vec "/x==" .padded 16
  , mkBase64Vec "//==" .padded 16
  -- Non-zero trailing pad bits: padded = (2-byte tail, low 2 bits != 0)
  , mkBase64Vec "AAA=" .padded 16
  , mkBase64Vec "AAB=" .padded 16
  , mkBase64Vec "AAC=" .padded 16
  , mkBase64Vec "AAD=" .padded 16
  , mkBase64Vec "AAE=" .padded 16
  , mkBase64Vec "//8=" .padded 16
  , mkBase64Vec "//9=" .padded 16
  , mkBase64Vec "//+=" .padded 16
  , mkBase64Vec "///=" .padded 16
  -- Non-zero trailing pad bits: unpadded rem=2 and rem=3
  , mkBase64Vec "AB" .unpadded 16
  , mkBase64Vec "AC" .unpadded 16
  , mkBase64Vec "AP" .unpadded 16
  , mkBase64Vec "AR" .unpadded 16
  , mkBase64Vec "/x" .unpadded 16
  , mkBase64Vec "//" .unpadded 16
  , mkBase64Vec "AAA" .unpadded 16
  , mkBase64Vec "AAB" .unpadded 16
  , mkBase64Vec "AAC" .unpadded 16
  , mkBase64Vec "AAD" .unpadded 16
  , mkBase64Vec "AAE" .unpadded 16
  , mkBase64Vec "//8" .unpadded 16
  , mkBase64Vec "//9" .unpadded 16
  , mkBase64Vec "//+" .unpadded 16
  , mkBase64Vec "///" .unpadded 16
  -- Cross-mode padding rejections
  , mkBase64Vec "AA==" .unpadded 16
  , mkBase64Vec "AAA=" .unpadded 16
  , mkBase64Vec "AA" .padded 16
  , mkBase64Vec "AAA" .padded 16
  -- Invalid lengths & malformed padding placement
  , mkBase64Vec "A" .padded 16
  , mkBase64Vec "A" .unpadded 16
  , mkBase64Vec "AAAAA" .padded 16
  , mkBase64Vec "AAAAA" .unpadded 16
  , mkBase64Vec "=" .padded 16
  , mkBase64Vec "==" .padded 16
  , mkBase64Vec "===" .padded 16
  , mkBase64Vec "====" .padded 16
  , mkBase64Vec "A===" .padded 16
  , mkBase64Vec "=A==" .padded 16
  , mkBase64Vec "AA=A" .padded 16
  , mkBase64Vec "AAA=A" .padded 16
  , mkBase64Vec "AA==AAAA" .padded 16
  , mkBase64Vec "AAA=AAAA" .padded 16
  , mkBase64Vec "AA==AA==" .padded 16
  , mkBase64Vec "AAA=AAA=" .padded 16
  , mkBase64Vec "AAAA====" .padded 16
  -- Non-alphabet bytes: base64url, whitespace, punctuation, NUL, high bit
  , mkBase64Vec "ab-d" .padded 16
  , mkBase64Vec "ab_d" .padded 16
  , mkBase64Vec "ab-d" .unpadded 16
  , mkBase64Vec "ab_d" .unpadded 16
  , mkBase64Vec "AA AA" .padded 16
  , mkBase64Vec "AAAA\n" .padded 16
  , mkBase64Vec "AAAA\r" .unpadded 16
  , mkBase64Vec "AA$A" .padded 16
  , mkBase64BytesVec [65, 65, 65, 0] .padded 16
  , mkBase64BytesVec [0, 61, 61, 61] .padded 16
  , mkBase64BytesVec [65, 65, 128, 65] .unpadded 16
  , mkBase64BytesVec [65, 65, 255, 65] .padded 16
  -- Destination buffer ceiling edge cases (exact C3 decode_len semantics)
  , mkBase64Vec "AAAA" .padded 0
  , mkBase64Vec "AAAA" .padded 2
  , mkBase64Vec "AAAA" .padded 3
  , mkBase64Vec "AA==" .padded 1
  , mkBase64Vec "AA==" .padded 2
  , mkBase64Vec "AA==" .padded 3
  , mkBase64Vec "AAA=" .padded 2
  , mkBase64Vec "AAA=" .padded 3
  , mkBase64Vec "AA" .unpadded 0
  , mkBase64Vec "AA" .unpadded 1
  , mkBase64Vec "AAA" .unpadded 1
  , mkBase64Vec "AAA" .unpadded 2
  , mkBase64Vec "AAAA" .unpadded 2
  , mkBase64Vec "AAAA" .unpadded 3
  -- Multi-block (>= 8 chars) trailing non-zero pad bits and block 2+ invalid chars
  , mkBase64Vec "Zm9vAB==" .padded 16
  , mkBase64Vec "Zm9vAAB=" .padded 16
  , mkBase64Vec "Zm9vAB" .unpadded 16
  , mkBase64Vec "Zm9vAAB" .unpadded 16
  , mkBase64Vec "Zm9vAA$A" .padded 16
  , mkBase64Vec "Zm9vAA==Zm9v" .padded 16
  , mkBase64Vec "Zm9vZm9vA===" .padded 16
  -- Multi-block buffer-ceiling edge cases (expected_len > decoded.len) and auth_c3 ceilings (64, 96)
  , mkBase64Vec "Zm9vYg==" .padded 4
  , mkBase64Vec "Zm9vYg==" .padded 5
  , mkBase64Vec "Zm9vYg==" .padded 6
  , mkBase64BytesVec (List.replicate 86 65 ++ [61, 61]) .padded 64
  , mkBase64BytesVec (List.replicate 86 65 ++ [61, 61]) .padded 66
  , mkBase64BytesVec (List.replicate 85 65 ++ [81]) .unpadded 64
  , mkBase64BytesVec (List.replicate 85 65 ++ [81]) .unpadded 63
  , mkBase64BytesVec (List.replicate 128 65) .padded 96
  , mkBase64BytesVec (List.replicate 130 65 ++ [61, 61]) .padded 96
  , mkBase64BytesVec (List.replicate 130 65 ++ [61, 61]) .padded 99
  -- ASCII alphabet boundary characters around '+', '/', '0'-'9', 'A'-'Z', 'a'-'z'
  , mkBase64BytesVec [65, 65, 65, 42] .padded 16   -- '*' (42)
  , mkBase64BytesVec [65, 65, 65, 44] .padded 16   -- ',' (44)
  , mkBase64BytesVec [65, 65, 65, 46] .padded 16   -- '.' (46)
  , mkBase64BytesVec [65, 65, 65, 58] .padded 16   -- ':' (58)
  , mkBase64BytesVec [65, 65, 65, 64] .padded 16   -- '@' (64)
  , mkBase64BytesVec [65, 65, 65, 91] .padded 16   -- '[' (91)
  , mkBase64BytesVec [65, 65, 65, 96] .padded 16   -- '`' (96)
  , mkBase64BytesVec [65, 65, 65, 123] .padded 16  -- '{' (123)
  ]

def enumStrings (alphabet : List UInt8) : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 =>
    let sub := enumStrings alphabet n
    alphabet.flatMap fun c => sub.map (c :: ·)

def smallAlpha7 : List UInt8 := bytesOf "ABEQ/=-"
def smallAlpha5 : List UInt8 := bytesOf "ABE=-"
def smallAlpha4 : List UInt8 := bytesOf "AB=-"

def exhaustiveBase64Vectors : List Base64Vector :=
  let len12 := (enumStrings smallAlpha7 1 ++ enumStrings smallAlpha7 2).flatMap fun bs =>
    [mkBase64BytesVec bs .padded 16, mkBase64BytesVec bs .unpadded 16]
  let len3 := (enumStrings smallAlpha5 3).flatMap fun bs =>
    [mkBase64BytesVec bs .padded 16, mkBase64BytesVec bs .unpadded 16]
  let len4p := (enumStrings smallAlpha4 4).map fun bs =>
    mkBase64BytesVec bs .padded 16
  let len4u := (enumStrings (bytesOf "AB=") 4).map fun bs =>
    mkBase64BytesVec bs .unpadded 16
  let sampleBytes : List UInt8 := [0, 1, 2, 15, 16, 63, 64, 127, 128, 254, 255]
  let roundtrips1 := sampleBytes.flatMap fun b =>
    [ mkBase64BytesVec (canonicalEncode [b] .padded) .padded 16
    , mkBase64BytesVec (canonicalEncode [b] .unpadded) .unpadded 16 ]
  let roundtrips2 := (sampleBytes.take 5).flatMap fun b0 =>
    (sampleBytes.drop 6).flatMap fun b1 =>
      [ mkBase64BytesVec (canonicalEncode [b0, b1] .padded) .padded 16
      , mkBase64BytesVec (canonicalEncode [b0, b1] .unpadded) .unpadded 16 ]
  len12 ++ len3 ++ len4p ++ len4u ++ roundtrips1 ++ roundtrips2

def base64Vectors : List Base64Vector :=
  curatedBase64Vectors ++ exhaustiveBase64Vectors

def curatedCompareVectors : List CompareVector :=
  [ mkCompareVec [] []
  , mkCompareVec [] [0]
  , mkCompareVec [0] []
  , mkCompareVec [0] [0]
  , mkCompareVec [0] [1]
  , mkCompareVec [0xFF] [0xFF]
  , mkCompareVec [0xFF] [0x7F]
  -- Embedded NUL bytes (must not short-circuit like C strcmp)
  , mkCompareVec [1, 0, 2] [1, 0, 2]
  , mkCompareVec [1, 0, 2] [1, 0, 3]
  , mkCompareVec [0, 0, 0, 0] [0, 0, 0, 1]
  , mkCompareVec [0, 0, 0, 0] [0, 0, 0]
  -- Single-bit flips across all 8 bits at index 0, middle, and last byte
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAA, 0x55, 0xCC, 0x33]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAB, 0x55, 0xCC, 0x33]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xA8, 0x55, 0xCC, 0x33]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAA, 0x51, 0xCC, 0x33]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAA, 0x5D, 0xCC, 0x33]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAA, 0x55, 0xDC, 0x33]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAA, 0x55, 0xEC, 0x33]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAA, 0x55, 0xCC, 0x73]
  , mkCompareVec [0xAA, 0x55, 0xCC, 0x33] [0xAA, 0x55, 0xCC, 0xB3]
  -- Prefix / length mismatch
  , mkCompareVec (bytesOf "abc") (bytesOf "abcd")
  , mkCompareVec (bytesOf "abcd") (bytesOf "abc")
  -- 32-byte digest equal, first/middle/last flips, and embedded NULs
  , mkCompareVec (List.replicate 32 0xA5) (List.replicate 32 0xA5)
  , mkCompareVec (List.replicate 32 0xA5) (List.replicate 31 0xA5 ++ [0xA4])
  , mkCompareVec (List.replicate 32 0xA5) (List.replicate 16 0xA5 ++ [0xA4] ++ List.replicate 15 0xA5)
  , mkCompareVec (List.replicate 32 0x00) (0x01 :: List.replicate 31 0x00)
  , mkCompareVec (List.replicate 15 0xAA ++ [0x00] ++ List.replicate 16 0xAA)
                 (List.replicate 15 0xAA ++ [0x00, 0xAB] ++ List.replicate 15 0xAA)
  -- 64-byte hex-digest shape: equal, middle flip, last flip, embedded NUL
  , mkCompareVec (List.replicate 64 0x30) (List.replicate 64 0x30)
  , mkCompareVec (List.replicate 64 0x30) (List.replicate 32 0x30 ++ [0x31] ++ List.replicate 31 0x30)
  , mkCompareVec (List.replicate 64 0x30) (List.replicate 63 0x30 ++ [0x31])
  , mkCompareVec (List.replicate 30 0x30 ++ [0x00] ++ List.replicate 33 0x30)
                 (List.replicate 30 0x30 ++ [0x00, 0x31] ++ List.replicate 32 0x30)
  ]

def exhaustiveCompareVectors : List CompareVector :=
  let vals : List UInt8 := [0, 1, 255]
  let lists : List (List UInt8) :=
    [[]] ++ vals.map (fun x => [x]) ++ vals.flatMap (fun x => vals.map (fun y => [x, y]))
  lists.flatMap fun l => lists.map fun r => mkCompareVec l r

def compareVectors : List CompareVector :=
  curatedCompareVectors ++ exhaustiveCompareVectors

structure UrlEncodeVector where
  rawBytes : List UInt8
  padding : Base64Padding
  expectedEncoded : List UInt8
  deriving Repr

def mkUrlEncodeVec (bs : List UInt8) (p : Base64Padding) : UrlEncodeVector :=
  { rawBytes := bs, padding := p, expectedEncoded := canonicalEncodeWith .url bs p }

def urlEncodeVectors : List UrlEncodeVector :=
  [ mkUrlEncodeVec [] .unpadded
  , mkUrlEncodeVec [] .padded
  , mkUrlEncodeVec [0] .unpadded
  , mkUrlEncodeVec [255] .unpadded
  , mkUrlEncodeVec [251, 255] .unpadded
  , mkUrlEncodeVec [251, 239, 190] .unpadded
  , mkUrlEncodeVec [251, 239, 190] .padded
  , mkUrlEncodeVec (List.replicate 32 0xFF) .unpadded
  , mkUrlEncodeVec (List.replicate 32 0xFB) .unpadded
  , mkUrlEncodeVec (List.range 32 |>.map UInt8.ofNat) .unpadded
  , mkUrlEncodeVec (bytesOf "{\"anonymous_id\":\"00000000-0000-4000-8000-000000000000\",\"issued_at\":1,\"expires_at\":301}") .unpadded
  ]

/-! ## 10. C3 Conformance Test Code Generation -/

def c3Padding : Base64Padding → String
  | .unpadded => "Base64Padding.UNPADDED"
  | .padded   => "Base64Padding.PADDED"

def renderBase64Vector (v : Base64Vector) : String :=
  let (ok, out) := match v.expectedBytes with
    | some bs => (true, bs)
    | none    => (false, [])
  "    { .input_span = " ++ c3Bytes v.inputSpan ++
  ", .padding = " ++ c3Padding v.padding ++
  ", .destination_len = " ++ toString v.dstLen ++
  ", .expected_ok = " ++ c3Bool ok ++
  ", .expected_bytes = " ++ c3Bytes out ++ " }"

def renderCompareVector (v : CompareVector) : String :=
  "    { .left_bytes = " ++ c3Bytes v.leftBytes ++
  ", .right_bytes = " ++ c3Bytes v.rightBytes ++
  ", .expected_equal = " ++ c3Bool v.expectedEqual ++ " }"

def renderUrlEncodeVector (v : UrlEncodeVector) : String :=
  "    { .raw_bytes = " ++ c3Bytes v.rawBytes ++
  ", .padding = " ++ c3Padding v.padding ++
  ", .expected_encoded = " ++ c3Bytes v.expectedEncoded ++ " }"

def renderC3TestFile : String :=
  let decodeRows := String.intercalate ",\n" (base64Vectors.map renderBase64Vector)
  let compareRows := String.intercalate ",\n" (compareVectors.map renderCompareVector)
  let urlEncodeRows := String.intercalate ",\n" (urlEncodeVectors.map renderUrlEncodeVector)
  String.intercalate "\n"
    [ "module foundation::auth;"
    , "import std::encoding::base64;"
    , ""
    , "struct LeanBase64AndCompareBase64Vector"
    , "{"
    , "    String input_span;"
    , "    Base64Padding padding;"
    , "    sz destination_len;"
    , "    bool expected_ok;"
    , "    String expected_bytes;"
    , "}"
    , ""
    , "struct LeanBase64AndCompareCompareVector"
    , "{"
    , "    String left_bytes;"
    , "    String right_bytes;"
    , "    bool expected_equal;"
    , "}"
    , ""
    , "struct LeanBase64AndCompareUrlEncodeVector"
    , "{"
    , "    String raw_bytes;"
    , "    Base64Padding padding;"
    , "    String expected_encoded;"
    , "}"
    , ""
    , "const LeanBase64AndCompareBase64Vector[*] LEAN_BASE64ANDCOMPARE_DECODE_VECTORS = {"
    , decodeRows
    , "};"
    , ""
    , "const LeanBase64AndCompareCompareVector[*] LEAN_BASE64ANDCOMPARE_COMPARE_VECTORS = {"
    , compareRows
    , "};"
    , ""
    , "const LeanBase64AndCompareUrlEncodeVector[*] LEAN_BASE64ANDCOMPARE_URL_ENCODE_VECTORS = {"
    , urlEncodeRows
    , "};"
    , ""
    , "fn void lean_base64andcompare_decode_vectors_match() @test"
    , "{"
    , "    char[140] destination_buffer;"
    , "    foreach (index, vector : LEAN_BASE64ANDCOMPARE_DECODE_VECTORS)"
    , "    {"
    , "        char[] destination_slice = destination_buffer[:vector.destination_len];"
    , "        if (try char[] decoded_bytes = decode_the_base64_span(vector.input_span, vector.padding, destination_slice))"
    , "        {"
    , "            assert(vector.expected_ok, \"base64 vector %d: unexpected accept\", index);"
    , "            assert((String)decoded_bytes == vector.expected_bytes, \"base64 vector %d: decoded bytes mismatch\", index);"
    , "        }"
    , "        else"
    , "        {"
    , "            assert(!vector.expected_ok, \"base64 vector %d: unexpected refusal\", index);"
    , "        }"
    , "    }"
    , "}"
    , ""
    , "fn void lean_base64andcompare_compare_vectors_match() @test"
    , "{"
    , "    foreach (index, vector : LEAN_BASE64ANDCOMPARE_COMPARE_VECTORS)"
    , "    {"
    , "        bool actual = compare_the_bytes_in_constant_time(vector.left_bytes, vector.right_bytes);"
    , "        assert(actual == vector.expected_equal, \"compare vector %d: comparison mismatch\", index);"
    , "    }"
    , "}"
    , ""
    , "fn void lean_base64andcompare_url_encode_vectors_match() @test"
    , "{"
    , "    foreach (index, vector : LEAN_BASE64ANDCOMPARE_URL_ENCODE_VECTORS)"
    , "    {"
    , "        String actual = base64::tencode(vector.raw_bytes, vector.padding.pad_char, &base64::URL);"
    , "        assert(actual == vector.expected_encoded, \"url encode vector %d: mismatch\", index);"
    , "        if (vector.raw_bytes.len == 32 && vector.padding == Base64Padding.UNPADDED)"
    , "        {"
    , "            assert(actual.len == 43, \"url encode 32-byte digest length mismatch at %d\", index);"
    , "        }"
    , "    }"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_base64andcompare_conformance_test.c3", renderC3TestFile)]

end AuthSpec.Base64AndCompare
