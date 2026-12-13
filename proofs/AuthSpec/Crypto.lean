namespace AuthSpec.Crypto

private def kConsts : Array UInt32 :=
  #[ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
   , 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
   , 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
   , 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
   , 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
   , 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
   , 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
   , 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
   ]

private def initH : Array UInt32 :=
  #[ 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a
   , 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
   ]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padMessage (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := (UInt64.ofNat msg.length) * 8
  let rem := (msg.length + 1 + 8) % 64
  let zeroCount := if rem == 0 then 0 else 64 - rem
  let lenBytes : List UInt8 :=
    [ ((bitLen >>> 56) &&& 0xFF).toUInt8
    , ((bitLen >>> 48) &&& 0xFF).toUInt8
    , ((bitLen >>> 40) &&& 0xFF).toUInt8
    , ((bitLen >>> 32) &&& 0xFF).toUInt8
    , ((bitLen >>> 24) &&& 0xFF).toUInt8
    , ((bitLen >>> 16) &&& 0xFF).toUInt8
    , ((bitLen >>> 8) &&& 0xFF).toUInt8
    , (bitLen &&& 0xFF).toUInt8
    ]
  msg ++ [0x80] ++ List.replicate zeroCount 0 ++ lenBytes

private def readWord32 (bs : List UInt8) (offset : Nat) : UInt32 :=
  let b0 := (bs[offset]?.getD 0).toUInt32
  let b1 := (bs[offset + 1]?.getD 0).toUInt32
  let b2 := (bs[offset + 2]?.getD 0).toUInt32
  let b3 := (bs[offset + 3]?.getD 0).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def expandScheduleAux (i : Nat) (w : Array UInt32) : Array UInt32 :=
  if h : i < 64 then
    let w15 := w[i - 15]?.getD 0
    let w2 := w[i - 2]?.getD 0
    let w16 := w[i - 16]?.getD 0
    let w7 := w[i - 7]?.getD 0
    let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
    let wi := w16 + s0 + w7 + s1
    expandScheduleAux (i + 1) (w.push wi)
  else
    w
termination_by 64 - i

private def expandSchedule (block : List UInt8) : Array UInt32 :=
  let w0 : Array UInt32 := (List.range 16).foldl (fun acc j => acc.push (readWord32 block (j * 4))) #[]
  expandScheduleAux 16 w0

private def compressRound (i : Nat) (w : Array UInt32)
    (a b c d e f g h : UInt32) : (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) :=
  if _hlt : i < 64 then
    let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + s1 + ch + (kConsts[i]?.getD 0) + (w[i]?.getD 0)
    let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    compressRound (i + 1) w (temp1 + temp2) a b c (d + temp1) e f g
  else
    (a, b, c, d, e, f, g, h)
termination_by 64 - i

private def compressBlock (state : Array UInt32) (block : List UInt8) : Array UInt32 :=
  let w := expandSchedule block
  let h0 := state[0]?.getD 0
  let h1 := state[1]?.getD 0
  let h2 := state[2]?.getD 0
  let h3 := state[3]?.getD 0
  let h4 := state[4]?.getD 0
  let h5 := state[5]?.getD 0
  let h6 := state[6]?.getD 0
  let h7 := state[7]?.getD 0
  let (a, b, c, d, e, f, g, h) := compressRound 0 w h0 h1 h2 h3 h4 h5 h6 h7
  #[h0 + a, h1 + b, h2 + c, h3 + d, h4 + e, h5 + f, h6 + g, h7 + h]

private def processBlocks (state : Array UInt32) (bs : List UInt8) : Array UInt32 :=
  if bs.length < 64 then
    state
  else
    processBlocks (compressBlock state (bs.take 64)) (bs.drop 64)
termination_by bs.length
decreasing_by
  simp only [List.length_drop]
  omega

private def wordToBytesBE (w : UInt32) : List UInt8 :=
  [ ((w >>> 24) &&& 0xFF).toUInt8
  , ((w >>> 16) &&& 0xFF).toUInt8
  , ((w >>> 8) &&& 0xFF).toUInt8
  , (w &&& 0xFF).toUInt8
  ]

def sha256 (msg : List UInt8) : List UInt8 :=
  let finalState := processBlocks initH (padMessage msg)
  [0, 1, 2, 3, 4, 5, 6, 7].flatMap fun i => wordToBytesBE (finalState[i]?.getD 0)

theorem sha256_length (msg : List UInt8) : (sha256 msg).length = 32 := by
  unfold sha256
  simp [wordToBytesBE]

def hmacSha256 (key msg : List UInt8) : List UInt8 :=
  let k0 := if key.length > 64 then sha256 key else key
  let kPad := k0 ++ List.replicate (64 - k0.length) 0
  let iPad := kPad.map (· ^^^ 0x36)
  let oPad := kPad.map (· ^^^ 0x5c)
  sha256 (oPad ++ sha256 (iPad ++ msg))

theorem hmacSha256_length (key msg : List UInt8) : (hmacSha256 key msg).length = 32 := by
  unfold hmacSha256
  exact sha256_length _

def hexNibble (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

def isLowerHexByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)

def hexEncode : List UInt8 → List UInt8
  | [] => []
  | b :: bs => hexNibble (b >>> 4) :: hexNibble (b &&& 0x0F) :: hexEncode bs

theorem hexEncode_length (bs : List UInt8) : (hexEncode bs).length = 2 * bs.length := by
  induction bs with
  | nil => simp [hexEncode]
  | cons b bs ih =>
    simp only [hexEncode, List.length_cons, ih]
    omega

theorem hexNibble_isLowerHex (n : UInt8) (hn : n.toNat < 16) :
    isLowerHexByte (hexNibble n) = true := by
  unfold hexNibble isLowerHexByte
  by_cases h : n.toNat < 10
  · have hc : n < 10 := UInt8.lt_iff_toNat_lt.mpr (by simpa using h)
    simp only [hc, ↓reduceIte, Bool.or_eq_true]
    left
    have hadd : (48 + n).toNat = 48 + n.toNat := by
      rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
    simp [UInt8.le_iff_toNat_le, hadd]; omega
  · have hc : ¬ (n < 10) := fun hx => h (by simpa [UInt8.lt_iff_toNat_lt] using hx)
    simp only [hc, ↓reduceIte, Bool.or_eq_true]
    right
    have hadd : (87 + n).toNat = 87 + n.toNat := by
      rw [UInt8.toNat_add]; simp only [UInt8.reduceToNat]; omega
    simp [UInt8.le_iff_toNat_le, hadd]; omega

theorem hexEncode_all_lowerHex (bs : List UInt8) :
    ∀ c ∈ hexEncode bs, isLowerHexByte c = true := by
  induction bs with
  | nil => simp [hexEncode]
  | cons b bs ih =>
    intro c hc
    simp only [hexEncode, List.mem_cons] at hc
    rcases hc with rfl | rfl | hrest
    · apply hexNibble_isLowerHex
      simp only [UInt8.toNat_shiftRight]
      have hb := UInt8.toNat_lt b
      have h4 : (4 : UInt8).toNat % 8 = 4 := by decide
      rw [h4]
      omega
    · apply hexNibble_isLowerHex
      simp only [UInt8.toNat_and]
      have h15 : UInt8.toNat 0x0F = 2 ^ 4 - 1 := by decide
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    · exact ih c hrest

end AuthSpec.Crypto
