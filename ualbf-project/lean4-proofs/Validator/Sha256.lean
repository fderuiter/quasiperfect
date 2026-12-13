namespace Validator

-- Pure SHA256 implementation (FIPS 180-4 standard specification)

def rotr32 (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)

def sha256_Ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~ x) &&& z)

def sha256_Maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def sha256_Sigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def sha256_Sigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def sha256_sigma0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> (3 : UInt32))

def sha256_sigma1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> (10 : UInt32))

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def getUInt32BE (b : ByteArray) (off : Nat) : UInt32 :=
  let b0 := b[off]!.toUInt32
  let b1 := b[off + 1]!.toUInt32
  let b2 := b[off + 2]!.toUInt32
  let b3 := b[off + 3]!.toUInt32
  (b0 <<< (24 : UInt32)) ||| (b1 <<< (16 : UInt32)) ||| (b2 <<< (8 : UInt32)) ||| b3

def padMessage (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let bitLen : UInt64 := len.toUInt64 * 8
  let mut padded := msg.push 0x80
  let rem := (len + 1) % 64
  let padZeros := if rem <= 56 then 56 - rem else 120 - rem
  for _ in [:padZeros] do
    padded := padded.push 0x00
  padded := padded.push (bitLen >>> (56 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (48 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (40 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (32 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (24 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (16 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (8 : UInt64)).toUInt8
  padded := padded.push bitLen.toUInt8
  return padded

def uint32ToHex (n : UInt32) : String :=
  let hexChars : Array Char := #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']
  let d7 := hexChars[(n >>> (28 : UInt32)).toNat % 16]!
  let d6 := hexChars[((n >>> (24 : UInt32)) &&& 0xf).toNat]!
  let d5 := hexChars[((n >>> (20 : UInt32)) &&& 0xf).toNat]!
  let d4 := hexChars[((n >>> (16 : UInt32)) &&& 0xf).toNat]!
  let d3 := hexChars[((n >>> (12 : UInt32)) &&& 0xf).toNat]!
  let d2 := hexChars[((n >>> (8 : UInt32)) &&& 0xf).toNat]!
  let d1 := hexChars[((n >>> (4 : UInt32)) &&& 0xf).toNat]!
  let d0 := hexChars[(n &&& 0xf).toNat]!
  String.ofList [d7, d6, d5, d4, d3, d2, d1, d0]

/-- Incremental FIPS 180-4 SHA-256 state for streaming file verification without loading
    entire shard payloads into memory. -/
structure Sha256State where
  h0 : UInt32 := 0x6a09e667
  h1 : UInt32 := 0xbb67ae85
  h2 : UInt32 := 0x3c6ef372
  h3 : UInt32 := 0xa54ff53a
  h4 : UInt32 := 0x510e527f
  h5 : UInt32 := 0x9b05688c
  h6 : UInt32 := 0x1f83d9ab
  h7 : UInt32 := 0x5be0cd19
  buf : ByteArray := ByteArray.empty
  totalLen : UInt64 := 0

def Sha256State.init : Sha256State := {}

/-- Shared 64-round FIPS 180-4 compression function used by both one-shot `sha256`
    and incremental `Sha256State`. -/
def Sha256State.compressBlock (st : Sha256State) (data : ByteArray) (off : Nat) : Sha256State := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for i in [:16] do
    w := w.push (getUInt32BE data (off + i * 4))
  for i in [16:64] do
    let w_i := sha256_sigma1 w[i-2]! + w[i-7]! + sha256_sigma0 w[i-15]! + w[i-16]!
    w := w.push w_i
  let mut a := st.h0
  let mut b := st.h1
  let mut c := st.h2
  let mut d := st.h3
  let mut e := st.h4
  let mut f := st.h5
  let mut g := st.h6
  let mut h := st.h7
  for i in [:64] do
    let t1 := h + sha256_Sigma1 e + sha256_Ch e f g + sha256K[i]! + w[i]!
    let t2 := sha256_Sigma0 a + sha256_Maj a b c
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return { st with
    h0 := st.h0 + a
    h1 := st.h1 + b
    h2 := st.h2 + c
    h3 := st.h3 + d
    h4 := st.h4 + e
    h5 := st.h5 + f
    h6 := st.h6 + g
    h7 := st.h7 + h }

def Sha256State.update (st : Sha256State) (chunk : ByteArray) : Sha256State := Id.run do
  if chunk.size == 0 then
    return st
  let mut cur := { st with totalLen := st.totalLen + chunk.size.toUInt64 }
  let mut off : Nat := 0
  if cur.buf.size > 0 then
    let need := 64 - cur.buf.size
    if chunk.size < need then
      let mut b := cur.buf
      for i in [:chunk.size] do
        b := b.push chunk[i]!
      return { cur with buf := b }
    else
      let mut b := cur.buf
      for i in [:need] do
        b := b.push chunk[i]!
      cur := cur.compressBlock b 0
      cur := { cur with buf := ByteArray.empty }
      off := need
  while off + 64 <= chunk.size do
    cur := cur.compressBlock chunk off
    off := off + 64
  if off < chunk.size then
    let mut rem := ByteArray.emptyWithCapacity (chunk.size - off)
    for i in [off:chunk.size] do
      rem := rem.push chunk[i]!
    cur := { cur with buf := rem }
  return cur

def Sha256State.finalize (st : Sha256State) : String := Id.run do
  let bitLen : UInt64 := st.totalLen * 8
  let mut padded := st.buf.push 0x80
  let rem := padded.size % 64
  let padZeros := if rem <= 56 then 56 - rem else 120 - rem
  for _ in [:padZeros] do
    padded := padded.push 0x00
  padded := padded.push (bitLen >>> (56 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (48 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (40 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (32 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (24 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (16 : UInt64)).toUInt8
  padded := padded.push (bitLen >>> (8 : UInt64)).toUInt8
  padded := padded.push bitLen.toUInt8
  let mut cur := { st with buf := ByteArray.empty }
  let numBlocks := padded.size / 64
  for blockIdx in [:numBlocks] do
    cur := cur.compressBlock padded (blockIdx * 64)
  return uint32ToHex cur.h0 ++ uint32ToHex cur.h1 ++ uint32ToHex cur.h2 ++ uint32ToHex cur.h3 ++
    uint32ToHex cur.h4 ++ uint32ToHex cur.h5 ++ uint32ToHex cur.h6 ++ uint32ToHex cur.h7

/-- Pure Lean SHA-256 function operating on ByteArray via the shared `compressBlock`. -/
def sha256 (data : ByteArray) : String := Id.run do
  let padded := padMessage data
  let numBlocks := padded.size / 64
  let mut st := Sha256State.init
  for blockIdx in [:numBlocks] do
    st := st.compressBlock padded (blockIdx * 64)
  return uint32ToHex st.h0 ++ uint32ToHex st.h1 ++ uint32ToHex st.h2 ++ uint32ToHex st.h3 ++
    uint32ToHex st.h4 ++ uint32ToHex st.h5 ++ uint32ToHex st.h6 ++ uint32ToHex st.h7

/-- Stream-hash a file on disk using incremental `Sha256State` (64 KiB chunks). -/
def streamFileSha256 (path : System.FilePath) : IO (Except String String) := do
  try
    let handle ← IO.FS.Handle.mk path IO.FS.Mode.read
    let mut st := Sha256State.init
    repeat do
      let chunk ← handle.read 65536
      if chunk.size == 0 then
        break
      st := st.update chunk
    return Except.ok st.finalize
  catch e =>
    return Except.error s!"ERROR: Failed to stream-hash file '{path}': {e}"

end Validator
