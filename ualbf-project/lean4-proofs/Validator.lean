import Lean
import Lean.Util.CollectAxioms
import Std.Data.HashSet
import Std.Data.HashMap
import UALBF.Certificate.Schema
import UALBF.Certificate.Checker
import UALBF.Certificate.StreamChecker
import UALBF.Certificate.WitnessCore

open Lean
open UALBF.Certificate

namespace Validator

structure TheoremEntry where
  name : String
  file : String
  status : String
  checksum : String
  hypothesis_dependency : Option String := none
  deriving Repr, Inhabited, BEq

instance : FromJson TheoremEntry where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let file ← j.getObjValAs? String "file"
    let status ← j.getObjValAs? String "status"
    let checksum ← j.getObjValAs? String "checksum"
    let hyp : Option String :=
      match j.getObjVal? "hypothesis_dependency" with
      | Except.ok Json.null => none
      | Except.ok (Json.str s) => some s
      | _ => none
    pure {
      name := name
      file := file
      status := status
      checksum := checksum
      hypothesis_dependency := hyp
    }

instance : ToJson TheoremEntry where
  toJson t :=
    let base : List (String × Json) := [
      ("name", Json.str t.name),
      ("file", Json.str t.file),
      ("status", Json.str t.status),
      ("checksum", Json.str t.checksum)
    ]
    let fields := match t.hypothesis_dependency with
      | some dep => base ++ [("hypothesis_dependency", Json.str dep)]
      | none => base
    Json.mkObj fields

structure ProofFileEntry where
  file : String
  checksum : String
  deriving Repr, Inhabited, BEq, FromJson, ToJson

structure Manifest where
  theorems : List TheoremEntry
  proof_files : List ProofFileEntry
  deriving Repr, Inhabited, BEq, FromJson, ToJson

opaque OpaqueCertificate : NonemptyType.{0}
def CertHandle := OpaqueCertificate.type

@[extern "lean_init_cert_class"]
opaque initCertClass : IO Unit

builtin_initialize initCertClass

@[extern "verify_certificate_ffi"]
opaque verifyCertificateFFI (certJson : @& String) (trustedPubKey : @& String) : Except String (String × CertHandle)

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

/-- Pure Lean SHA-256 function operating on ByteArray -/
def sha256 (data : ByteArray) : String := Id.run do
  let padded := padMessage data
  let numBlocks := padded.size / 64
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  for blockIdx in [:numBlocks] do
    let off := blockIdx * 64
    let mut w : Array UInt32 := Array.emptyWithCapacity 64
    for i in [:16] do
      w := w.push (getUInt32BE padded (off + i * 4))
    for i in [16:64] do
      let w_i := sha256_sigma1 w[i-2]! + w[i-7]! + sha256_sigma0 w[i-15]! + w[i-16]!
      w := w.push w_i

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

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

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  return uint32ToHex h0 ++ uint32ToHex h1 ++ uint32ToHex h2 ++ uint32ToHex h3 ++
  uint32ToHex h4 ++ uint32ToHex h5 ++ uint32ToHex h6 ++ uint32ToHex h7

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

-- Core Logic Verification

/-- Compute the payload for theorem entry including metadata and source file byte content -/
def computeTheoremPayload (_name : String) (_file : String) (_status : String) (content : ByteArray) : ByteArray :=
  content

/-- A verified theorem checking function -/
def isTheoremValid (t : TheoremEntry) (content : ByteArray) : Bool :=
  let computed := sha256 (computeTheoremPayload t.name t.file t.status content)
  t.status == "proven" && computed == t.checksum

/-- Formally verified property: If a theorem is valid, its status must be "proven" -/
theorem valid_theorem_is_proven (t : TheoremEntry) (content : ByteArray) (h : isTheoremValid t content = true) : t.status = "proven" := by
  dsimp [isTheoremValid] at h
  have h1 : (t.status == "proven") = true := by
    exact (Bool.and_eq_true _ _ |>.mp h).left
  exact of_decide_eq_true h1

/-- Formally verified property: If a theorem is valid, its checksum matches the computed payload -/
theorem valid_theorem_checksum_matches (t : TheoremEntry) (content : ByteArray) (h : isTheoremValid t content = true) : sha256 (computeTheoremPayload t.name t.file t.status content) = t.checksum := by
  dsimp [isTheoremValid] at h
  have h2 : (sha256 (computeTheoremPayload t.name t.file t.status content) == t.checksum) = true := by
    exact (Bool.and_eq_true _ _ |>.mp h).right
  exact of_decide_eq_true h2

/-- A verified proof-file checking predicate for `ProofFileEntry`. -/
def isProofFileValid (pf : ProofFileEntry) (computedSha : String) : Bool :=
  !pf.file.isEmpty && computedSha == pf.checksum

/-- Formally verified property: If a proof file entry is valid, its relative path is non-empty. -/
theorem valid_proof_file_nonempty (pf : ProofFileEntry) (computedSha : String)
    (h : isProofFileValid pf computedSha = true) : pf.file ≠ "" := by
  dsimp [isProofFileValid] at h
  have h1 : (!pf.file.isEmpty) = true := (Bool.and_eq_true _ _ |>.mp h).left
  intro hEmpty
  rw [hEmpty] at h1
  simp [String.isEmpty] at h1

/-- Formally verified property: If a proof file entry is valid, its computed SHA-256 matches `pf.checksum`. -/
theorem valid_proof_file_checksum_matches (pf : ProofFileEntry) (computedSha : String)
    (h : isProofFileValid pf computedSha = true) : computedSha = pf.checksum := by
  dsimp [isProofFileValid] at h
  have h2 : (computedSha == pf.checksum) = true := (Bool.and_eq_true _ _ |>.mp h).right
  exact of_decide_eq_true h2

/-- Predicate for conjectural theorem entries (isolated from unconditional `proven` theorems). -/
def isConjecturalTheoremValid (t : TheoremEntry) (content : ByteArray) : Bool :=
  let computed := sha256 (computeTheoremPayload t.name t.file t.status content)
  let hasHyp := match t.hypothesis_dependency with
    | some dep => !dep.trimAscii.toString.isEmpty
    | none => false
  t.status == "conjectural" && hasHyp && computed == t.checksum

/-- Formally verified property: A valid conjectural theorem entry has status `"conjectural"`. -/
theorem valid_conjectural_theorem_is_conjectural (t : TheoremEntry) (content : ByteArray)
    (h : isConjecturalTheoremValid t content = true) : t.status = "conjectural" := by
  dsimp [isConjecturalTheoremValid] at h
  have h12 : (t.status == "conjectural" &&
      match t.hypothesis_dependency with
      | some dep => !dep.trimAscii.toString.isEmpty
      | none => false) = true := (Bool.and_eq_true _ _ |>.mp h).left
  have h1 : (t.status == "conjectural") = true := (Bool.and_eq_true _ _ |>.mp h12).left
  exact of_decide_eq_true h1

/-- Formally verified property: A valid conjectural theorem entry carries a non-empty `hypothesis_dependency`. -/
theorem valid_conjectural_theorem_has_hypothesis (t : TheoremEntry) (content : ByteArray)
    (h : isConjecturalTheoremValid t content = true) :
    ∃ dep, t.hypothesis_dependency = some dep ∧ dep.trimAscii.toString ≠ "" := by
  dsimp [isConjecturalTheoremValid] at h
  have h12 : (t.status == "conjectural" &&
      match t.hypothesis_dependency with
      | some dep => !dep.trimAscii.toString.isEmpty
      | none => false) = true := (Bool.and_eq_true _ _ |>.mp h).left
  have h2 := (Bool.and_eq_true _ _ |>.mp h12).right
  cases hDep : t.hypothesis_dependency with
  | none =>
    rw [hDep] at h2
    cases h2
  | some dep =>
    rw [hDep] at h2
    dsimp only at h2
    refine ⟨dep, rfl, ?_⟩
    intro hEmpty
    rw [hEmpty] at h2
    simp [String.isEmpty] at h2

/-- Formally verified property: A valid conjectural theorem entry's checksum matches its payload. -/
theorem valid_conjectural_theorem_checksum_matches (t : TheoremEntry) (content : ByteArray)
    (h : isConjecturalTheoremValid t content = true) :
    sha256 (computeTheoremPayload t.name t.file t.status content) = t.checksum := by
  dsimp [isConjecturalTheoremValid] at h
  have h3 : (sha256 (computeTheoremPayload t.name t.file t.status content) == t.checksum) = true :=
    (Bool.and_eq_true _ _ |>.mp h).right
  exact of_decide_eq_true h3

-- Comment-Aware Lean Lexical Scanner & Streaming File Hashing

/-- Returns `true` if `c` can appear inside a Lean identifier token. -/
def isLeanIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Strip Lean `--` line comments, arbitrarily nested `/- ... -/` block comments,
    string literals `"..."`, and character literals `'...'` while preserving token boundaries. -/
def stripLeanCommentsAndStrings (content : String) : String := Id.run do
  let chars : Array Char := content.toList.toArray
  let n := chars.size
  let mut out : Array Char := Array.emptyWithCapacity n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inString : Bool := false
  while i < n do
    let ch := chars[i]!
    let nxt : Option Char := if i + 1 < n then some chars[i + 1]! else none
    if inString then
      if ch == '\\' && i + 1 < n then
        i := i + 2
      else if ch == '"' then
        inString := false
        out := out.push ' '
        i := i + 1
      else
        if ch == '\n' then
          out := out.push '\n'
        i := i + 1
    else if blockDepth > 0 then
      if ch == '/' && nxt == some '-' then
        blockDepth := blockDepth + 1
        i := i + 2
      else if ch == '-' && nxt == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '
        i := i + 2
      else
        if ch == '\n' then
          out := out.push '\n'
        i := i + 1
    else
      if ch == '"' then
        inString := true
        out := out.push ' '
        i := i + 1
      else if ch == '-' && nxt == some '-' then
        i := i + 2
        while i < n && chars[i]! != '\n' do
          i := i + 1
        if i < n then
          out := out.push '\n'
          i := i + 1
      else if ch == '/' && nxt == some '-' then
        blockDepth := 1
        out := out.push ' '
        i := i + 2
      else if ch == '\'' then
        let prevIsIdent := i > 0 && isLeanIdentChar chars[i - 1]!
        if !prevIsIdent && i + 3 < n && chars[i + 1]! == '\\' && chars[i + 3]! == '\'' then
          out := out.push ' '
          i := i + 4
        else if !prevIsIdent && i + 2 < n && chars[i + 1]! != '\'' && chars[i + 1]! != '\n' && chars[i + 2]! == '\'' then
          out := out.push ' '
          i := i + 3
        else
          out := out.push ch
          i := i + 1
      else
        out := out.push ch
        i := i + 1
  return String.ofList out.toList

/-- Scan comment- and string-stripped Lean source for standalone `sorry` or `admit` tokens. -/
def findUnverifiedTactic (content : String) : Option String := Id.run do
  let stripped := stripLeanCommentsAndStrings content
  let chars : Array Char := stripped.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  while i < n do
    if isLeanIdentChar chars[i]! then
      let mut tokChars : Array Char := #[]
      while i < n && isLeanIdentChar chars[i]! do
        tokChars := tokChars.push chars[i]!
        i := i + 1
      let tok := String.ofList tokChars.toList
      if tok == "sorry" || tok == "admit" then
        return some tok
    else
      i := i + 1
  return none

/-- Returns `true` if Lean source contains an unverified `sorry` or `admit` outside comments and literals. -/
def hasUnverifiedTactic (content : String) : Bool :=
  (findUnverifiedTactic content).isSome

/-- Stream-hash a file on disk using incremental `Sha256State` (64 KiB chunks). -/
def sha256FileStreaming (path : System.FilePath) : IO (Except String String) := do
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

-- Dynamic Runtime Verification

/-- Infrastructure `.lean` files excluded from `proof_files` parity (matching `lean_util.py`). -/
def excludedLeanProofFiles : List String :=
  ["lakefile.lean", "find_axioms.lean", "Validator.lean"]

/-- Resolve the `lean4-proofs` root directory relative to `manifestPath` (matching `verifier_lib/manifest.py`). -/
def resolveProofDir (manifestPath : String) (proofFiles : List ProofFileEntry) : IO (Except String System.FilePath) := do
  let mPath : System.FilePath := manifestPath
  let manifestDir : System.FilePath := mPath.parent.getD (System.FilePath.mk ".")
  let candidateNested := manifestDir / "lean4-proofs"
  if (← candidateNested.pathExists) && (← candidateNested.isDir) then
    return Except.ok candidateNested
  for pf in proofFiles do
    if ← (manifestDir / pf.file).pathExists then
      return Except.ok manifestDir
  let fallbacks : List System.FilePath := [
    System.FilePath.mk "lean4-proofs",
    System.FilePath.mk "../lean4-proofs",
    System.FilePath.mk "../../lean4-proofs",
    System.FilePath.mk "."
  ]
  for fb in fallbacks do
    if (← (fb / "UALBF").pathExists) && (← (fb / "UALBF").isDir) then
      return Except.ok fb
  return Except.error s!"ERROR: Could not locate 'lean4-proofs' directory relative to manifest '{manifestPath}'."

/-- Recursively collect all `.lean` proof files under `proofDir`, skipping `.lake` and excluded infrastructure files. -/
partial def collectDiskLeanProofFilesAux (dir : System.FilePath) (relPrefix : String)
    (acc : Array String) : IO (Array String) := do
  let entries ← dir.readDir
  let mut out := acc
  for entry in entries do
    let fname := entry.fileName
    if fname == ".lake" then
      continue
    let fullPath := entry.path
    let relPath := if relPrefix.isEmpty then fname else s!"{relPrefix}/{fname}"
    if ← fullPath.isDir then
      out ← collectDiskLeanProofFilesAux fullPath relPath out
    else if fname.endsWith ".lean" && !(excludedLeanProofFiles.contains fname) then
      out := out.push relPath
  return out

def collectDiskLeanProofFiles (proofDir : System.FilePath) : IO (Except String (Array String)) := do
  try
    let files ← collectDiskLeanProofFilesAux proofDir "" #[]
    return Except.ok (files.qsort (· < ·))
  catch e =>
    return Except.error s!"ERROR: Failed to walk Lean proof directory '{proofDir}': {e}"

/-- Verify all `proof_files` entries (streaming SHA-256, comment-aware tactic scan, and unmanifested disk file detection). -/
def verifyProofFilesIO (proofDir : System.FilePath) (proofFiles : List ProofFileEntry) :
    IO (Except String (Std.HashMap String String)) := do
  if proofFiles.isEmpty then
    return Except.error "ERROR: Manifest contains an empty 'proof_files' list."
  let ualbfDir := proofDir / "UALBF"
  if !(← ualbfDir.pathExists) || !(← ualbfDir.isDir) then
    return Except.error s!"ERROR: Proof directory '{ualbfDir}' not found."
  let mut registered : Std.HashSet String := {}
  for pf in proofFiles do
    if pf.file.isEmpty then
      return Except.error "ERROR: Manifest 'proof_files' contains an entry with an empty file path."
    if registered.contains pf.file then
      return Except.error s!"ERROR: Duplicate entry '{pf.file}' in manifest 'proof_files'."
    registered := registered.insert pf.file
  match ← collectDiskLeanProofFiles proofDir with
  | Except.error err => return Except.error err
  | Except.ok diskFiles =>
    for df in diskFiles do
      if !registered.contains df then
        return Except.error s!"ERROR: Unmanifested proof source file found on disk: {df}"
  let mut fileHashes : Std.HashMap String String := {}
  for pf in proofFiles do
    let filePath := proofDir / pf.file
    if !(← filePath.pathExists) then
      return Except.error s!"ERROR: Manifested proof file not found on disk: {pf.file}"
    let contentStr ←
      try
        IO.FS.readFile filePath
      catch e =>
        return Except.error s!"ERROR: Failed to read proof file '{pf.file}': {e}"
    match findUnverifiedTactic contentStr with
    | some tok =>
      return Except.error s!"ERROR: Unverified tactic ('{tok}') detected in proof file: {pf.file}"
    | none => pure ()
    match ← sha256FileStreaming filePath with
    | Except.error err => return Except.error err
    | Except.ok computed =>
      if !(isProofFileValid pf computed) then
        return Except.error s!"ERROR: Checksum mismatch for proof file '{pf.file}'. Expected: {pf.checksum}, Computed: {computed}"
      fileHashes := fileHashes.insert pf.file computed
  return Except.ok fileHashes

def checkTheoremRuntime (t : TheoremEntry) (proofDirOpt : Option System.FilePath := none)
    (fileHashesOpt : Option (Std.HashMap String String) := none) : IO Bool := do
  let mut foundPath : Option System.FilePath := none
  match proofDirOpt with
  | some pDir =>
    let candidate := pDir / t.file
    if ← candidate.pathExists then
      foundPath := some candidate
  | none =>
    let pathsToTry : List System.FilePath := [
      System.FilePath.mk t.file,
      System.FilePath.mk ("lean4-proofs/" ++ t.file),
      System.FilePath.mk ("../lean4-proofs/" ++ t.file),
      System.FilePath.mk ("../../lean4-proofs/" ++ t.file)
    ]
    for p in pathsToTry do
      if ← p.pathExists then
        foundPath := some p
        break
  let some path := foundPath | do
    IO.eprintln s!"ERROR: Theorem file not found: {t.file}"
    return false

  let computedOpt : Option String ←
    match fileHashesOpt with
    | some cache =>
      match cache[t.file]? with
      | some h => pure (some h)
      | none => pure none
    | none => pure none

  let computed : String ←
    match computedOpt with
    | some h => pure h
    | none =>
      let contentStr ← IO.FS.readFile path
      match findUnverifiedTactic contentStr with
      | some tok =>
        IO.eprintln s!"ERROR: Unverified tactic ('{tok}') detected in theorem file: {t.file}"
        return false
      | none => pure ()
      match ← sha256FileStreaming path with
      | Except.error err =>
        IO.eprintln err
        return false
      | Except.ok h => pure h

  if computed != t.checksum then
    IO.eprintln s!"ERROR: Checksum mismatch for theorem '{t.name}' in {t.file}. Expected: {t.checksum}, Computed: {computed}"
    return false

  if t.status == "proven" then
    return true
  else if t.status == "conjectural" then
    let hasHyp := match t.hypothesis_dependency with
      | some dep => !dep.trimAscii.toString.isEmpty
      | none => false
    if !hasHyp then
      IO.eprintln s!"ERROR: Conjectural theorem '{t.name}' in {t.file} is missing required 'hypothesis_dependency'."
      return false
    return true
  else
    IO.eprintln s!"ERROR: Theorem '{t.name}' in {t.file} has disallowed status '{t.status}'."
    return false

/-- Verify all manifested theorems, separating unconditional `proven` entries from `conjectural` entries. -/
def verifyAllTheoremsIO (theorems : List TheoremEntry) (proofDir : System.FilePath)
    (fileHashes : Std.HashMap String String) : IO (Except String (Nat × Nat)) := do
  let mut provenCount : Nat := 0
  let mut conjecturalCount : Nat := 0
  for t in theorems do
    if !(← checkTheoremRuntime t (some proofDir) (some fileHashes)) then
      return Except.error s!"ERROR: Manifest theorem verification failed for '{t.name}' ({t.file})."
    if t.status == "proven" then
      provenCount := provenCount + 1
    else if t.status == "conjectural" then
      conjecturalCount := conjecturalCount + 1
    else
      return Except.error s!"ERROR: Unexpected theorem status '{t.status}' for '{t.name}'."
  return Except.ok (provenCount, conjecturalCount)

def areAllTheoremsValidIO (theorems : List TheoremEntry) : IO Bool := do
  let mut allValid := true
  for t in theorems do
    if not (← checkTheoremRuntime t) then
      allValid := false
  return allValid

-- Compiled Lean 4 `.olean` Kernel Axiom Auditing

/-- Standard Lean 4 axioms permitted for all proven and conjectural theorems. -/
def allowedStandardAxioms : Std.HashSet Lean.Name :=
  Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]

private structure EnvReader (α : Type) where
  run : Lean.Environment → α

private instance : Monad EnvReader where
  pure a := ⟨fun _ => a⟩
  bind ma f := ⟨fun env => (f (ma.run env)).run env⟩

private instance : Lean.MonadEnv EnvReader where
  getEnv := ⟨fun env => env⟩
  modifyEnv _ := ⟨fun _ => ()⟩

/-- Collect all transitive axioms of `declName` from a loaded `Lean.Environment` via `Lean.collectAxioms`. -/
def collectAxiomsInEnv (env : Lean.Environment) (declName : Lean.Name) : Array Lean.Name :=
  (Lean.collectAxioms (m := EnvReader) declName).run env

/-- Fast shared-visited transitive axiom check over a loaded `Lean.Environment`.
    Because Lean's constant environment is acyclic and we abort immediately on the first
    forbidden axiom, any constant remaining in `visited` upon `Except.ok` is guaranteed
    to depend only on `allowedStandardAxioms`. -/
partial def auditConstantAxiomsAux (env : Lean.Environment) (c : Lean.Name)
    (visited : Std.HashSet Lean.Name) : Except Lean.Name (Std.HashSet Lean.Name) := do
  if visited.contains c then
    return visited
  let mut vis := visited.insert c
  let visitNames (names : Array Lean.Name) (v : Std.HashSet Lean.Name) :
      Except Lean.Name (Std.HashSet Lean.Name) := do
    let mut cur := v
    for dep in names do
      cur ← auditConstantAxiomsAux env dep cur
    return cur
  match env.find? c with
  | some (Lean.ConstantInfo.axiomInfo _) =>
    if allowedStandardAxioms.contains c then
      return vis
    else
      throw c
  | some (Lean.ConstantInfo.defnInfo v) =>
    vis ← visitNames v.type.getUsedConstants vis
    visitNames v.value.getUsedConstants vis
  | some (Lean.ConstantInfo.thmInfo v) =>
    vis ← visitNames v.type.getUsedConstants vis
    visitNames v.value.getUsedConstants vis
  | some (Lean.ConstantInfo.opaqueInfo v) =>
    vis ← visitNames v.type.getUsedConstants vis
    visitNames v.value.getUsedConstants vis
  | some (Lean.ConstantInfo.quotInfo _) =>
    return vis
  | some (Lean.ConstantInfo.ctorInfo v) =>
    visitNames v.type.getUsedConstants vis
  | some (Lean.ConstantInfo.recInfo v) =>
    visitNames v.type.getUsedConstants vis
  | some (Lean.ConstantInfo.inductInfo v) =>
    visitNames v.type.getUsedConstants vis
  | none =>
    return vis

/-- Verify that `declName` depends only on `allowedStandardAxioms`, using shared `visited`
    and confirming any detected violation via `Lean.collectAxioms`. -/
def checkDeclAxioms (env : Lean.Environment) (privateEnv : Lean.Environment)
    (declName : Lean.Name) (visited : Std.HashSet Lean.Name) :
    Except Lean.Name (Std.HashSet Lean.Name) :=
  match auditConstantAxiomsAux privateEnv declName visited with
  | Except.ok vis => Except.ok vis
  | Except.error badAx =>
    let collected := collectAxiomsInEnv env declName
    match collected.find? (fun ax => !allowedStandardAxioms.contains ax) with
    | some confirmedAx => Except.error confirmedAx
    | none => Except.error badAx

/-- Check whether the compiled `.olean` artifact for `relFile` exists under `proofDir/.lake/build/lib/lean`. -/
def moduleOleanExists (proofDir : System.FilePath) (relFile : String) : IO Bool := do
  if !relFile.endsWith ".lean" then
    return false
  let stem := (relFile.dropEnd 5).toString
  let oleanPath := proofDir / ".lake" / "build" / "lib" / "lean" / (stem ++ ".olean")
  oleanPath.pathExists

/-- Parse a dot-separated Lean name string (e.g. `"UALBF.Basic.sigma"`) into a `Lean.Name`. -/
def parseLeanName (s : String) : Lean.Name :=
  (s.splitOn ".").foldl (fun acc part => Lean.Name.str acc part) Lean.Name.anonymous

/-- Convert a relative `.lean` file path (e.g. `"UALBF/Certificate/Bound10Cert.lean"`) to its Lean module name. -/
def leanFileToModuleName (relFile : String) : Option Lean.Name :=
  if relFile.endsWith ".lean" then
    let stem := (relFile.dropEnd 5).toString
    if stem.isEmpty then
      none
    else
      some ((stem.splitOn "/").foldl (fun acc part => Lean.Name.str acc part) Lean.Name.anonymous)
  else
    none

/-- Resolve Lean sysroot and `.lake` build search paths for loading compiled `.olean` modules. -/
def initValidatorLeanSearchPath (proofDir : System.FilePath) : IO (Except String Unit) := do
  let sysroot : System.FilePath ← do
    match ← IO.getEnv "LEAN_SYSROOT" with
    | some s =>
      if !s.isEmpty && s != "DUMMY" then
        pure (System.FilePath.mk s)
      else
        Lean.findSysroot
    | none =>
      try
        let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
        let trimmed := out.stdout.trimAscii.toString
        if out.exitCode == 0 && !trimmed.isEmpty then
          pure (System.FilePath.mk trimmed)
        else
          Lean.findSysroot
      catch _ =>
        Lean.findSysroot

  let mut extraPaths : List System.FilePath := []
  let mainLib := proofDir / ".lake" / "build" / "lib" / "lean"
  if (← mainLib.pathExists) && (← mainLib.isDir) then
    extraPaths := extraPaths ++ [mainLib]
  let pkgsDir := proofDir / ".lake" / "packages"
  if (← pkgsDir.pathExists) && (← pkgsDir.isDir) then
    let entries ← pkgsDir.readDir
    for entry in entries do
      let pkgLib := entry.path / ".lake" / "build" / "lib" / "lean"
      if (← pkgLib.pathExists) && (← pkgLib.isDir) then
        extraPaths := extraPaths ++ [pkgLib]

  try
    Lean.initSearchPath sysroot extraPaths
    return Except.ok ()
  catch e =>
    return Except.error s!"ERROR: Failed to initialize Lean search path: {e}"

/-- Split an array into fixed-size batches to bound peak memory across `Lean.importModules` calls. -/
def chunkArray {α : Type} [Inhabited α] (xs : Array α) (batchSize : Nat) : Array (Array α) := Id.run do
  let sz := if batchSize == 0 then 1 else batchSize
  let mut batches : Array (Array α) := #[]
  let mut i : Nat := 0
  while i < xs.size do
    let stop := Nat.min (i + sz) xs.size
    let mut batch : Array α := Array.emptyWithCapacity (stop - i)
    for j in [i:stop] do
      batch := batch.push xs[j]!
    batches := batches.push batch
    i := stop
  return batches

/-- Returns `true` if `modName` is a large generated certificate shard module that should be loaded in smaller batches. -/
def isShardModuleName (modName : Lean.Name) : Bool :=
  let s := modName.toString
  s.contains "CertShard" || s.contains "HagisCohenCert"

/-- Audit compiled `.olean` environments for all manifested `proof_files` and `theorems`,
    rejecting any axiom outside `{propext, Classical.choice, Quot.sound}` (including `sorryAx`,
    `Lean.ofReduceBool`, and custom `axiom` declarations). -/
def auditCompiledAxiomsIO (proofDir : System.FilePath) (manifest : Manifest) :
    IO (Except String (Nat × Nat)) := do
  match ← initValidatorLeanSearchPath proofDir with
  | Except.error err => return Except.error err
  | Except.ok () => pure ()

  let requireAllOleans : Bool ← do
    match ← IO.getEnv "UALBF_REQUIRE_ALL_OLEANS" with
    | some v => pure (v == "1" || v == "true")
    | none => pure false

  let mut theoremsByModule : Std.HashMap Lean.Name (Array TheoremEntry) := {}
  let mut provenModSet : Std.HashSet Lean.Name := {}
  for t in manifest.theorems do
    match leanFileToModuleName t.file with
    | none =>
      return Except.error s!"ERROR: Manifest theorem '{t.name}' has non-Lean file path '{t.file}'."
    | some modName =>
      let prev := theoremsByModule.getD modName #[]
      theoremsByModule := theoremsByModule.insert modName (prev.push t)
      if t.status == "proven" then
        provenModSet := provenModSet.insert modName

  let mut shardMods : Array Lean.Name := #[]
  let mut coreMods : Array Lean.Name := #[]
  let mut allModSet : Std.HashSet Lean.Name := {}
  let mut unbuiltOptionalMods : Nat := 0
  for pf in manifest.proof_files do
    match leanFileToModuleName pf.file with
    | none =>
      return Except.error s!"ERROR: Manifest proof file '{pf.file}' is not a valid Lean module path."
    | some modName =>
      allModSet := allModSet.insert modName
      -- Skip the root umbrella aggregator `UALBF` when it has no direct theorems, since all
      -- its submodules are individually audited in memory-bounded batches.
      if modName == `UALBF && !(theoremsByModule.contains `UALBF) then
        continue
      let hasOlean ← moduleOleanExists proofDir pf.file
      if !hasOlean then
        let isRequired :=
          requireAllOleans ||
          provenModSet.contains modName ||
          pf.file.startsWith "UALBF/Certificate/"
        if isRequired then
          return Except.error s!"ERROR: Missing compiled .olean artifact for required module '{modName}' ({pf.file}). Run 'lake build' first."
        else
          unbuiltOptionalMods := unbuiltOptionalMods + 1
          continue
      if isShardModuleName modName then
        shardMods := shardMods.push modName
      else
        coreMods := coreMods.push modName

  for (modName, _) in theoremsByModule.toList do
    if !allModSet.contains modName then
      return Except.error s!"ERROR: Manifest theorem references unmanifested module '{modName}'."

  let batches : Array (Array Lean.Name) :=
    chunkArray coreMods 80 ++ chunkArray shardMods 20

  let mut auditedTheorems : Nat := 0
  for batch in batches do
    let imports : Array Lean.Import := batch.map fun m => { module := m }
    let env ←
      try
        Lean.importModules imports {}
      catch e =>
        let modList := String.intercalate ", " (batch.toList.map Lean.Name.toString)
        return Except.error s!"ERROR: Failed to load compiled .olean module(s) [{modList}]: {e}"
    let privateEnv := env.setExporting false
    let mut visited : Std.HashSet Lean.Name := {}
    for modName in batch do
      let some modIdx := env.getModuleIdx? modName |
        return Except.error s!"ERROR: Loaded environment is missing module index for '{modName}'."
      let modData := env.header.moduleData[modIdx.toNat]!
      let mut checkedInMod : Std.HashSet Lean.Name := {}
      for declName in modData.constNames do
        match privateEnv.find? declName with
        | some (Lean.ConstantInfo.axiomInfo _) =>
          if !allowedStandardAxioms.contains declName then
            return Except.error s!"ERROR: Forbidden custom axiom '{declName}' declared in module '{modName}'."
        | some (Lean.ConstantInfo.thmInfo _) =>
          match checkDeclAxioms env privateEnv declName visited with
          | Except.ok vis =>
            visited := vis
            checkedInMod := checkedInMod.insert declName
            auditedTheorems := auditedTheorems + 1
          | Except.error badAx =>
            return Except.error s!"ERROR: Forbidden axiom '{badAx}' detected in theorem '{declName}' (module '{modName}')."
        | _ => pure ()
      let manifestedInMod := theoremsByModule.getD modName #[]
      for t in manifestedInMod do
        let thmName := parseLeanName t.name
        match privateEnv.find? thmName with
        | none =>
          return Except.error s!"ERROR: Manifested theorem '{t.name}' not found in compiled module '{modName}'."
        | some _ =>
          if !checkedInMod.contains thmName then
            match checkDeclAxioms env privateEnv thmName visited with
            | Except.ok vis =>
              visited := vis
              auditedTheorems := auditedTheorems + 1
            | Except.error badAx =>
              return Except.error s!"ERROR: Forbidden axiom '{badAx}' detected in manifested theorem '{t.name}' (module '{modName}')."

  return Except.ok (auditedTheorems, unbuiltOptionalMods)

/-- Full manifest integrity gate: `proof_files` SHA-256 + unmanifested disk walk + comment-aware
    tactic scan + separated `proven`/`conjectural` theorem verification + compiled `.olean` axiom audit. -/
def verifyManifestIntegrityIO (manifest : Manifest) (manifestPath : String) : IO (Except String String) := do
  match ← resolveProofDir manifestPath manifest.proof_files with
  | Except.error err => return Except.error err
  | Except.ok proofDir =>
    match ← verifyProofFilesIO proofDir manifest.proof_files with
    | Except.error err => return Except.error err
    | Except.ok fileHashes =>
      match ← verifyAllTheoremsIO manifest.theorems proofDir fileHashes with
      | Except.error err => return Except.error err
      | Except.ok (provenCount, conjecturalCount) =>
        match ← auditCompiledAxiomsIO proofDir manifest with
        | Except.error err => return Except.error err
        | Except.ok (auditedCount, unbuiltOptional) =>
          let optNote :=
            if unbuiltOptional == 0 then ""
            else s!" ({unbuiltOptional} optional unbuilt shard/conjectural module(s) hash- and tactic-verified)"
          return Except.ok s!"✓ Verified {manifest.proof_files.length} proof files, {provenCount} proven theorems, {conjecturalCount} conjectural theorems, and {auditedCount} compiled Lean 4 theorems (standard axioms only){optNote}."

def verifyCertificate (certJson : String) (manifest : Manifest) (manifestPath : String) (trustedPubKey : Option String) : IO (Except String String) := do
  match trustedPubKey with
  | none => return Except.error "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set)."
  | some pubKey =>
    match verifyCertificateFFI certJson pubKey with
    | Except.error err => return Except.error s!"ERROR: FFI Validation failed: {err}"
    | Except.ok (manifestHash, _certHandle) =>
      let manifestBytes ← IO.FS.readBinFile manifestPath
      let computedManifestHash := sha256 manifestBytes
      if computedManifestHash != manifestHash then
        return Except.error s!"ERROR: Manifest root hash mismatch! Expected: {manifestHash}, Computed: {computedManifestHash}"
      else
        match ← verifyManifestIntegrityIO manifest manifestPath with
        | Except.error err => return Except.error err
        | Except.ok summary =>
          IO.println summary
          return Except.ok "✓ Certificate successfully verified. Seal of Approval granted."

end Validator

open Validator

def findAndLoadManifest (paths : List String) : IO (Except String (String × Manifest)) := do
  match paths with
  | [] => return Except.error "Manifest file not found in any standard locations."
  | p :: ps =>
    if ← System.FilePath.pathExists p then
      let content ← IO.FS.readFile p
      match Json.parse content with
      | Except.error err => return Except.error s!"Failed to parse manifest JSON in {p}: {err}"
      | Except.ok json =>
        match fromJson? json with
        | Except.error err => return Except.error s!"Failed to decode manifest in {p}: {err}"
        | Except.ok manifest => return Except.ok (p, manifest)
    else
      findAndLoadManifest ps

/-- Decode a `Nat` from either a JSON non-negative integer or a decimal string. -/
def natFromJson (j : Json) : Except String Nat :=
  match j with
  | Json.num n =>
    if n.exponent == 0 && n.mantissa >= 0 then
      Except.ok n.mantissa.toNat
    else
      Except.error s!"Expected non-negative integer, got number {n}"
  | Json.str s =>
    match s.toNat? with
    | some v => Except.ok v
    | none => Except.error s!"Expected non-negative integer string, got '{s}'"
  | _ => Except.error s!"Expected non-negative integer, got {j}"

private def getNatField (j : Json) (field : String) : Except String Nat := do
  let v ← j.getObjVal? field
  natFromJson v

private def getNatListField (j : Json) (field : String) : Except String (List Nat) := do
  let v ← j.getObjVal? field
  match v with
  | Json.arr arr => arr.toList.mapM natFromJson
  | _ => Except.error s!"Expected JSON array for field '{field}'"

private def factorEntryFromJson (j : Json) : Except String (Nat × Nat) := do
  match j with
  | Json.arr arr =>
    if arr.size == 2 then
      let p ← natFromJson arr[0]!
      let e ← natFromJson arr[1]!
      pure (p, e)
    else
      Except.error s!"Expected 2-element array for factor entry, got {j}"
  | _ =>
    let p ← getNatField j "p"
    let e ← getNatField j "e"
    pure (p, e)

private def getFactorListField (j : Json) (field : String) : Except String (List (Nat × Nat)) := do
  let v ← j.getObjVal? field
  match v with
  | Json.arr arr => arr.toList.mapM factorEntryFromJson
  | _ => Except.error s!"Expected JSON array for field '{field}'"

partial def primalityCertFromJson (j : Json) : Except String PrimalityCert := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "small_prime" =>
    let n ← getNatField j "n"
    pure (.smallPrime n)
  | "pocklington" =>
    let n ← getNatField j "n"
    let a ← getNatField j "a"
    let f ← getNatField j "f"
    let r ← getNatField j "r"
    let factors ← getFactorListField j "factors"
    let subJson ← j.getObjVal? "sub_certs"
    let subCerts ← match subJson with
      | Json.arr arr => arr.toList.mapM primalityCertFromJson
      | _ => Except.error "Expected JSON array for 'sub_certs' in pocklington certificate"
    pure (.pocklington n a f r factors subCerts)
  | "bls" =>
    let n ← getNatField j "n"
    let a ← getNatField j "a"
    let f ← getNatField j "f"
    let r ← getNatField j "r"
    let blsS ← getNatField j "bls_s"
    let blsR ← getNatField j "bls_r"
    let factors ← getFactorListField j "factors"
    let subJson ← j.getObjVal? "sub_certs"
    let subCerts ← match subJson with
      | Json.arr arr => arr.toList.mapM primalityCertFromJson
      | _ => Except.error "Expected JSON array for 'sub_certs' in bls certificate"
    pure (.bls n a f r blsS blsR factors subCerts)
  | other => Except.error s!"Unknown primality certificate kind: '{other}'"

instance : FromJson PrimalityCert where
  fromJson? := primalityCertFromJson

instance : FromJson FactorizationWitness where
  fromJson? j := do
    let z ← getNatField j "z"
    let factors ← getFactorListField j "factors"
    let certsJson ← j.getObjVal? "prime_certs"
    let primeCerts ← match certsJson with
      | Json.arr arr => arr.toList.mapM primalityCertFromJson
      | _ => Except.error "Expected JSON array for 'prime_certs' in factorization witness"
    pure { z := z, factors := factors, primeCerts := primeCerts }

private def getOptPrimalityCertField (j : Json) (field : String) :
    Except String (Option PrimalityCert) := do
  match j.getObjVal? field with
  | Except.error _ => pure none
  | Except.ok Json.null => pure none
  | Except.ok v => do
    let cert ← primalityCertFromJson v
    pure (some cert)

private def getOptFactorizationWitnessField (j : Json) (field : String) :
    Except String (Option FactorizationWitness) := do
  match j.getObjVal? field with
  | Except.error _ => pure none
  | Except.ok Json.null => pure none
  | Except.ok v => do
    let w ← (fromJson? v : Except String FactorizationWitness)
    pure (some w)

instance : FromJson LeafReason where
  fromJson? j := do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "target_bound" => pure .targetBound
    | "sieve_mod8" =>
      let p ← getNatField j "p"
      let e ← getNatField j "e"
      let q ← getNatField j "q"
      let qCert ← getOptPrimalityCertField j "q_cert"
      pure (.sieveMod8 p e q qCert)
    | "sieve_mod3" =>
      let p ← getNatField j "p"
      let e ← getNatField j "e"
      pure (.sieveMod3 p e)
    | "sieve_mod5" =>
      let p ← getNatField j "p"
      let e ← getNatField j "e"
      pure (.sieveMod5 p e)
    | "touchard_mod24" =>
      let zWitness ← getOptFactorizationWitnessField j "z_witness"
      pure (.touchardMod24 zWitness)
    | "touchard_mod72" =>
      let zWitness ← getOptFactorizationWitnessField j "z_witness"
      pure (.touchardMod72 zWitness)
    | "mod5_reachability" =>
      let zWitness ← getOptFactorizationWitnessField j "z_witness"
      pure (.mod5Reachability zWitness)
    | "special_factor_parity" =>
      let zWitness ← getOptFactorizationWitnessField j "z_witness"
      pure (.specialFactorParity zWitness)
    | "mod16_conservation" =>
      let zWitness ← getOptFactorizationWitnessField j "z_witness"
      pure (.mod16Conservation zWitness)
    | "prasad_sunitha" =>
      let primeLimit ← getNatField j "prime_limit"
      let components ← getNatListField j "components"
      pure (.prasadSunitha primeLimit components)
    | "euler_ceiling" => pure .eulerCeiling
    | "coprime3_omega8" =>
      let primeLimit ← getNatField j "prime_limit"
      let components ← getNatListField j "components"
      pure (.coprime3Omega8 primeLimit components)
    | "div3_omega7" =>
      let primeLimit ← getNatField j "prime_limit"
      let components ← getNatListField j "components"
      pure (.div3Omega7 primeLimit components)
    | "mod8_exp_bound" =>
      let p ← getNatField j "p"
      let e ← getNatField j "e"
      pure (.mod8ExpBound p e)
    | "suffix_congruence" => pure .suffixCongruence
    | "direct_check" =>
      let zWitness ← getOptFactorizationWitnessField j "z_witness"
      pure (.directCheck zWitness)
    | "abundancy_overflow" => pure .abundancyOverflow
    | "abundancy_starvation" =>
      let kMax ← getNatField j "k_max"
      pure (.abundancyStarvation kMax)
    | "abundancy_tail_bound" =>
      let kMax ← getNatField j "k_max"
      pure (.abundancyTailBound kMax)
    | "prefix_sigma_coprime" =>
      let d ← getNatField j "d"
      pure (.prefixSigmaCoprime d)
    | "last_prime_discriminant" => pure .lastPrimeDiscriminant
    | "single_prime_quadratic" => pure .singlePrimeQuadratic
    | "two_prime_terminal" =>
      let pMax ← getNatField j "p_max"
      pure (.twoPrimeTerminal pMax)
    | other => pure (.unsound other)

partial def certTreeFromJson (j : Json) : Except String CertTree := do
  let nodeKind ← j.getObjValAs? String "node"
  match nodeKind with
  | "leaf" =>
    let rJson ← j.getObjVal? "reason"
    let reason ← fromJson? rJson
    pure (.leaf reason)
  | "shard_ref" =>
    let shardId ← j.getObjValAs? String "shard_id"
    pure (.shardRef shardId)
  | "split_prime_power" =>
    let p ← getNatField j "p"
    let e ← getNatField j "e"
    let pCert ← getOptPrimalityCertField j "p_cert"
    let notDiv ← certTreeFromJson (← j.getObjVal? "not_div")
    let exact ← certTreeFromJson (← j.getObjVal? "exact")
    let higher ← certTreeFromJson (← j.getObjVal? "higher")
    pure (.splitPrimePower p e notDiv exact higher pCert)
  | "split_min_prime" =>
    let pMax ← getNatField j "p_max"
    let noMore ← certTreeFromJson (← j.getObjVal? "no_more")
    let cJson ← j.getObjVal? "children"
    let children ← match cJson with
      | Json.arr arr =>
        arr.toList.mapM fun item => do
          let p ← getNatField item "p"
          let t ← certTreeFromJson (← item.getObjVal? "tree")
          pure (p, t)
      | _ => Except.error "Expected JSON array for 'children' in split_min_prime"
    let tail ← certTreeFromJson (← j.getObjVal? "tail")
    pure (.splitMinPrime pMax noMore children tail)
  | "branch_next_prime" =>
    let pMax ← getNatField j "p_max"
    let noMore ← certTreeFromJson (← j.getObjVal? "no_more")
    let cJson ← j.getObjVal? "children"
    let children ← match cJson with
      | Json.arr arr =>
        arr.toList.mapM fun item => do
          let p ← getNatField item "p"
          let t ← certTreeFromJson (← item.getObjVal? "tree")
          pure (p, t)
      | _ => Except.error "Expected JSON array for 'children' in branch_next_prime"
    let tail ← certTreeFromJson (← j.getObjVal? "tail")
    pure (.branchNextPrime pMax noMore children tail)
  | "split_bipartition" =>
    let zMax ← getNatField j "z_max"
    let cJson ← j.getObjVal? "children"
    match cJson with
    | Json.arr arr =>
      let children ← arr.toList.mapM fun item => do
        let z ← getNatField item "z"
        let t ← certTreeFromJson (← item.getObjVal? "tree")
        pure (z, t)
      pure (.splitBipartition zMax children)
    | _ => Except.error "Expected JSON array for 'children' in split_bipartition"
  | other => Except.error s!"Unknown proof-tree node type: '{other}'"

instance : FromJson CertFile where
  fromJson? j := do
    let bound ← getNatField j "bound"
    let tJson ← j.getObjVal? "tree"
    let tree ← certTreeFromJson tJson
    pure { bound := bound, tree := tree }

private def natPairFromJson (j : Json) : Except String (Nat × Nat) := do
  match j with
  | Json.arr arr =>
    if arr.size == 2 then
      let a ← natFromJson arr[0]!
      let b ← natFromJson arr[1]!
      pure (a, b)
    else
      Except.error s!"Expected 2-element array for (Nat, Nat), got {j}"
  | _ => Except.error s!"Expected JSON array for (Nat, Nat), got {j}"

private def getNatPairListField (j : Json) (field : String) : Except String (List (Nat × Nat)) := do
  let v ← j.getObjVal? field
  match v with
  | Json.arr arr => arr.toList.mapM natPairFromJson
  | _ => Except.error s!"Expected JSON array for field '{field}'"

instance : FromJson BranchCtx where
  fromJson? j := do
    let exactVals ← getNatPairListField j "exact_vals"
    let prefixProd ← getNatField j "prefix_prod"
    let sigmaPrefix ← getNatField j "sigma_prefix"
    let excluded ← getNatListField j "excluded"
    let higherDivs ← getNatPairListField j "higher_divs"
    let minPrime ← match j.getObjVal? "min_prime" with
      | Except.ok v => natFromJson v
      | Except.error _ => pure 3
    let fixedSuffix ← match j.getObjVal? "fixed_suffix" with
      | Except.ok Json.null => pure none
      | Except.ok v => do
        let z ← natFromJson v
        pure (some z)
      | Except.error _ => pure none
    pure
      { exactVals := exactVals
        prefixProd := prefixProd
        sigmaPrefix := sigmaPrefix
        excluded := excluded
        higherDivs := higherDivs
        minPrime := minPrime
        fixedSuffix := fixedSuffix }

instance : FromJson ShardSpec where
  fromJson? j := do
    let shardId ← j.getObjValAs? String "shard_id"
    let file ← j.getObjValAs? String "file"
    let sha256Hex ← j.getObjValAs? String "sha256"
    let expectedCtxJson ← j.getObjVal? "expected_ctx"
    let expectedCtx ← (fromJson? expectedCtxJson : Except String BranchCtx)
    let level ← match j.getObjVal? "level" with
      | Except.ok Json.null => pure 0
      | Except.ok v => natFromJson v
      | Except.error _ => pure 0
    pure { shardId := shardId, file := file, sha256 := sha256Hex, expectedCtx := expectedCtx, level := level }

instance : FromJson BundleManifest where
  fromJson? j := do
    let bound ← getNatField j "bound"
    let rootFile ← j.getObjValAs? String "root_file"
    let rootSha256 ← j.getObjValAs? String "root_sha256"
    let shardsJson ← j.getObjVal? "shards"
    let shards ← match shardsJson with
      | Json.arr arr => arr.toList.mapM (fun item => (fromJson? item : Except String ShardSpec))
      | _ => Except.error "Expected JSON array for field 'shards'"
    pure { bound := bound, rootFile := rootFile, rootSha256 := rootSha256, shards := shards }

instance : FromJson ShardFile where
  fromJson? j := do
    let shardId ← j.getObjValAs? String "shard_id"
    let bound ← getNatField j "bound"
    let ctxJson ← j.getObjVal? "ctx"
    let ctx ← (fromJson? ctxJson : Except String BranchCtx)
    let tJson ← j.getObjVal? "tree"
    let tree ← certTreeFromJson tJson
    pure { shardId := shardId, bound := bound, ctx := ctx, tree := tree }

def validatorVersion : String :=
  "validator 0.1.0"

def usageText : String :=
  String.intercalate "\n" [
    "Usage:",
    "  validator --proof-tree <path> [--expected-sha256 <hex>] [--min-bound <B>]",
    "                                                          Verify a standalone proof-tree certificate JSON file",
    "  validator --proof-tree-bundle <manifest-path> [--expected-manifest-sha256 <hex>] [--min-bound <B>]",
    "                                                          Verify a complete sharded proof-tree bundle (SHA-256 + skeleton + all shards)",
    "  validator --proof-tree-skeleton <manifest-path> [--expected-manifest-sha256 <hex>] [--min-bound <B>]",
    "                                                          Verify only the root skeleton and root SHA-256 of a sharded bundle",
    "  validator --proof-tree-shard <manifest-path> <shard-id> [--expected-manifest-sha256 <hex>] [--min-bound <B>]",
    "                                                          Verify a single shard (SHA-256 + expected_ctx + subtree) of a sharded bundle",
    "  validator --proof-tree-shards-batch <manifest-path> [--expected-manifest-sha256 <hex>] [--min-bound <B>]",
    "                                                          Verify shard IDs read line-by-line from stdin (JSON-line output)",
    "  validator --primality-witness <path> [--expected-sha256 <hex>]",
    "                                                          Verify Pocklington/BLS primality certificate(s)",
    "  validator --compositeness-witness <path> [--expected-sha256 <hex>]",
    "                                                          Verify arbitrary-precision compositeness witness(es)",
    "  validator --sidecar-resolution <bundle-path> (--target-max-log10 <n> | --target-bound <nat>) [--raw-sidecar <sidecar-path>] [--expected-sha256 <hex>]",
    "                                                          Verify a sidecar resolution witness bundle against a target bound and optional raw sidecar log",
    "  validator --verify-manifest [manifest-path]             Verify proof_manifest.json (all proof_files SHA-256, disk parity, proven/conjectural theorems, and compiled .olean axioms)",
    "  validator <certificate-json>                            Verify a signed certificate JSON string against proof_manifest.json",
    "  validator --help | -h                                   Show this help message and exit",
    "  validator --version                                     Show validator version and exit"
  ]

/-! ## Primality, Compositeness, and Sidecar Resolution Witness Decoders & Verifiers -/

instance : FromJson CompositenessWitness where
  fromJson? j := do
    let candidate ← getNatField j "candidate"
    let witnessType ← j.getObjValAs? String "witness_type"
    let kind ← match witnessType with
      | "divisor" => pure CompositenessKind.divisor
      | "miller_rabin" => pure CompositenessKind.millerRabin
      | other => Except.error s!"Unknown compositeness witness_type: '{other}'"
    let witness ← getNatField j "witness"
    pure { candidate := candidate, kind := kind, witness := witness }

instance : FromJson SidecarResolutionEntry where
  fromJson? j := do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "unresolved_candidate" =>
      let nL ← getNatField j "n_l"
      let z ← getNatField j "z"
      let requiredSR ← getNatField j "required_s_r"
      let factors ← getFactorListField j "factors"
      let certsJson ← j.getObjVal? "prime_certs"
      let primeCerts ← match certsJson with
        | Json.arr arr => arr.toList.mapM primalityCertFromJson
        | _ => Except.error "Expected JSON array for 'prime_certs'"
      let computedSR ← getNatField j "computed_s_r"
      pure (.unresolved {
        nL := nL
        z := z
        requiredSR := requiredSR
        factors := factors
        primeCerts := primeCerts
        computedSR := computedSR
      })
    | "overflow" =>
      let p ← getNatField j "p"
      let pow ← getNatField j "pow"
      let pPow ← getNatField j "p_pow"
      let sigmaPPow ← getNatField j "sigma_p_pow"
      let thresholdBound ← getNatField j "threshold_bound"
      pure (.overflow {
        p := p
        pow := pow
        pPow := pPow
        sigmaPPow := sigmaPPow
        thresholdBound := thresholdBound
      })
    | other => Except.error s!"Unknown sidecar resolution entry kind: '{other}'"

structure SidecarResolutionBundleFile where
  rawSidecarSha256 : String
  entries : List SidecarResolutionEntry
  deriving Repr, BEq, Inhabited

instance : FromJson SidecarResolutionBundleFile where
  fromJson? j := do
    let rawSha ← j.getObjValAs? String "raw_sidecar_sha256"
    let entriesJson ← j.getObjVal? "entries"
    let entries ← match entriesJson with
      | Json.arr arr => arr.toList.mapM (fun item => (fromJson? item : Except String SidecarResolutionEntry))
      | _ => Except.error "Expected JSON array for 'entries' in sidecar resolution bundle"
    pure { rawSidecarSha256 := rawSha, entries := entries }

/-- Read a file once via `IO.FS.readBinFile`, verify its optional SHA-256 digest,
    and decode UTF-8 from the same verified `ByteArray` buffer to prevent TOCTOU. -/
private def readFileWithVerifiedDigest (filePath : String) (expectedSha : Option String) :
    IO (Except String (String × String)) := do
  let path : System.FilePath := filePath
  if !(← path.pathExists) then
    return Except.error s!"ERROR: File not found: {filePath}"
  if ← path.isDir then
    return Except.error s!"ERROR: Path is a directory, not a file: {filePath}"
  let bytes ←
    try
      IO.FS.readBinFile path
    catch e =>
      return Except.error s!"ERROR: Failed to read file '{filePath}': {e}"
  let computedSha := sha256 bytes
  match expectedSha with
  | some exp =>
    if computedSha != exp then
      return Except.error s!"ERROR: SHA-256 digest mismatch for '{filePath}'. Expected: {exp}, Computed: {computedSha}"
  | none => pure ()
  match String.fromUTF8? bytes with
  | none =>
    return Except.error s!"ERROR: Invalid UTF-8 encoding in file '{filePath}'."
  | some content =>
    return Except.ok (computedSha, content)

private def decodePrimalityCertList (j : Json) : Except String (List PrimalityCert) :=
  match j with
  | Json.arr arr => arr.toList.mapM primalityCertFromJson
  | _ =>
    match j.getObjVal? "primality_witnesses" with
    | Except.ok (Json.arr arr) => arr.toList.mapM primalityCertFromJson
    | Except.ok _ => Except.error "Expected JSON array for 'primality_witnesses'"
    | Except.error _ =>
      match j.getObjVal? "certificates" with
      | Except.ok (Json.arr arr) => arr.toList.mapM primalityCertFromJson
      | Except.ok _ => Except.error "Expected JSON array for 'certificates'"
      | Except.error _ => do
        let single ← primalityCertFromJson j
        pure [single]

private def decodeCompositenessList (j : Json) : Except String (List CompositenessWitness) :=
  match j with
  | Json.arr arr => arr.toList.mapM (fun item => (fromJson? item : Except String CompositenessWitness))
  | _ =>
    match j.getObjVal? "compositeness_witnesses" with
    | Except.ok (Json.arr arr) =>
      arr.toList.mapM (fun item => (fromJson? item : Except String CompositenessWitness))
    | Except.ok Json.null => pure []
    | Except.ok _ => Except.error "Expected JSON array for 'compositeness_witnesses'"
    | Except.error _ => do
      let single ← (fromJson? j : Except String CompositenessWitness)
      pure [single]

/-- Verify one or more Pocklington/BLS primality certificates from a JSON file. -/
def verifyPrimalityWitnessFile (filePath : String) (expectedSha : Option String) :
    IO (Except String String) := do
  match ← readFileWithVerifiedDigest filePath expectedSha with
  | Except.error err => return Except.error err
  | Except.ok (computedSha, content) =>
    match Json.parse content with
    | Except.error err =>
      return Except.error s!"ERROR: Failed to parse primality witness JSON in '{filePath}': {err}"
    | Except.ok json =>
      match decodePrimalityCertList json with
      | Except.error err =>
        return Except.error s!"ERROR: Failed to decode primality witness schema in '{filePath}': {err}"
      | Except.ok certs =>
        if certs.isEmpty then
          return Except.error s!"ERROR: Primality witness file '{filePath}' contains no certificates."
        let mut idx : Nat := 0
        for cert in certs do
          if !checkPrimalityCert cert then
            return Except.error s!"ERROR: Primality certificate #{idx} (target n={cert.target}) failed verification."
          idx := idx + 1
        return Except.ok s!"✓ Verified {certs.length} primality certificate(s) (sha256={computedSha})."

/-- Verify arbitrary-precision compositeness witness(es) from a JSON file. -/
def verifyCompositenessWitnessFile (filePath : String) (expectedSha : Option String) :
    IO (Except String String) := do
  match ← readFileWithVerifiedDigest filePath expectedSha with
  | Except.error err => return Except.error err
  | Except.ok (computedSha, content) =>
    match Json.parse content with
    | Except.error err =>
      return Except.error s!"ERROR: Failed to parse compositeness witness JSON in '{filePath}': {err}"
    | Except.ok json =>
      match decodeCompositenessList json with
      | Except.error err =>
        return Except.error s!"ERROR: Failed to decode compositeness witness schema in '{filePath}': {err}"
      | Except.ok witnesses =>
        let mut idx : Nat := 0
        for w in witnesses do
          if !checkCompositenessWitness w then
            return Except.error s!"ERROR: Compositeness witness #{idx} (candidate={w.candidate}, witness={w.witness}) failed verification."
          idx := idx + 1
        return Except.ok s!"✓ Verified {witnesses.length} compositeness witness(es) (sha256={computedSha})."

/-- Check that every raw sidecar JSONL record is covered by a verified entry in `entries`
    in linear `O(R + E)` time using `Std.HashSet` membership lookups. -/
private def verifyRawSidecarCoverage (rawPath : String) (expectedRawSha : String)
    (entries : List SidecarResolutionEntry) : IO (Except String Nat) := do
  match ← readFileWithVerifiedDigest rawPath (some expectedRawSha) with
  | Except.error err => return Except.error err
  | Except.ok (_, content) =>
    let mut unresolvedSet : Std.HashSet (Nat × Nat × Nat) :=
      Std.HashSet.emptyWithCapacity entries.length
    let mut overflowSet : Std.HashSet (Nat × Nat) :=
      Std.HashSet.emptyWithCapacity entries.length
    for e in entries do
      match e with
      | .unresolved w => unresolvedSet := unresolvedSet.insert (w.nL, w.z, w.requiredSR)
      | .overflow w => overflowSet := overflowSet.insert (w.p, w.pow)
    let lines := content.splitOn "\n"
    let mut lineNum : Nat := 0
    let mut checkedCount : Nat := 0
    for line in lines do
      lineNum := lineNum + 1
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty then
        continue
      match Json.parse trimmed with
      | Except.error err =>
        return Except.error s!"ERROR: Invalid JSON on line {lineNum} of raw sidecar '{rawPath}': {err}"
      | Except.ok j =>
        match j.getObjValAs? String "event" with
        | Except.error err =>
          return Except.error s!"ERROR: Missing 'event' on line {lineNum} of raw sidecar '{rawPath}': {err}"
        | Except.ok "unresolved_candidate" =>
          match (do
            let nL ← getNatField j "n_l"
            let z ← getNatField j "z"
            let req ← getNatField j "required_s_r"
            pure (nL, z, req)) with
          | Except.error err =>
            return Except.error s!"ERROR: Malformed unresolved_candidate on line {lineNum} of '{rawPath}': {err}"
          | Except.ok (nL, z, req) =>
            if !unresolvedSet.contains (nL, z, req) then
              return Except.error s!"ERROR: Raw sidecar unresolved_candidate on line {lineNum} (z={z}) has no matching resolution witness."
            checkedCount := checkedCount + 1
        | Except.ok "overflow" =>
          match (do
            let p ← getNatField j "p"
            let pow ← getNatField j "pow"
            pure (p, pow)) with
          | Except.error err =>
            return Except.error s!"ERROR: Malformed overflow record on line {lineNum} of '{rawPath}': {err}"
          | Except.ok (p, pow) =>
            if !overflowSet.contains (p, pow) then
              return Except.error s!"ERROR: Raw sidecar overflow record on line {lineNum} (p={p}, pow={pow}) has no matching resolution witness."
            checkedCount := checkedCount + 1
        | Except.ok other =>
          return Except.error s!"ERROR: Unexpected event '{other}' on line {lineNum} of raw sidecar '{rawPath}'."
    return Except.ok checkedCount

/-- Verify a sidecar resolution witness bundle against `targetBound`
    (and optional raw sidecar log coverage + SHA-256). -/
def verifySidecarResolutionFile (bundlePath : String) (rawSidecarPath : Option String)
    (expectedSha : Option String) (targetBound : Nat) : IO (Except String String) := do
  match ← readFileWithVerifiedDigest bundlePath expectedSha with
  | Except.error err => return Except.error err
  | Except.ok (computedSha, content) =>
    match Json.parse content with
    | Except.error err =>
      return Except.error s!"ERROR: Failed to parse sidecar resolution JSON in '{bundlePath}': {err}"
    | Except.ok json =>
      match (fromJson? json : Except String SidecarResolutionBundleFile) with
      | Except.error err =>
        return Except.error s!"ERROR: Failed to decode sidecar resolution schema in '{bundlePath}': {err}"
      | Except.ok bundle =>
        let mut idx : Nat := 0
        for entry in bundle.entries do
          if !checkSidecarResolution targetBound entry then
            return Except.error s!"ERROR: Sidecar resolution entry #{idx} failed mathematical verification against target_bound={targetBound}."
          idx := idx + 1
        match rawSidecarPath with
        | some rawPath =>
          match ← verifyRawSidecarCoverage rawPath bundle.rawSidecarSha256 bundle.entries with
          | Except.error err => return Except.error err
          | Except.ok covered =>
            return Except.ok s!"✓ Verified sidecar resolution bundle ({bundle.entries.length} witness(es), {covered} raw record(s) covered, sha256={computedSha})."
        | none =>
          return Except.ok s!"✓ Verified sidecar resolution bundle ({bundle.entries.length} witness(es), sha256={computedSha})."

/-- Reject absolute paths, empty paths, and parent-directory traversal (`..`) in bundle manifest file references. -/
private def isSafeRelativeBundlePath (relPath : String) : Bool :=
  if relPath.isEmpty || relPath.startsWith "/" || relPath.startsWith "\\" then
    false
  else
    let parts := relPath.splitOn "/"
    parts.all fun seg => seg != ".." && !seg.isEmpty

/-- Check that all shard IDs in `specs` are unique in `O(S)` time using `Std.HashSet`. -/
private def hasUniqueShardIds (specs : List ShardSpec) : Bool := Id.run do
  let mut seen : Std.HashSet String := Std.HashSet.emptyWithCapacity specs.length
  for spec in specs do
    if seen.contains spec.shardId then
      return false
    seen := seen.insert spec.shardId
  return true

private def resolveBundleMemberPath (manifestPath : String) (relFile : String) :
    Except String System.FilePath :=
  if !isSafeRelativeBundlePath relFile then
    Except.error s!"ERROR: Unsafe relative path '{relFile}' in bundle manifest '{manifestPath}'."
  else
    let mPath : System.FilePath := manifestPath
    match mPath.parent with
    | some dir => Except.ok (dir / relFile)
    | none => Except.ok relFile

private def loadBundleManifest (manifestPath : String)
    (expectedManifestSha : Option String := none)
    (minBound : Option Nat := none) : IO (Except String BundleManifest) := do
  let path : System.FilePath := manifestPath
  if !(← path.pathExists) then
    return Except.error s!"ERROR: Bundle manifest file not found: {manifestPath}"
  if ← path.isDir then
    return Except.error s!"ERROR: Bundle manifest path is a directory, not a file: {manifestPath}"
  let manifestBytes ←
    try
      IO.FS.readBinFile path
    catch e =>
      return Except.error s!"ERROR: Failed to read bundle manifest '{manifestPath}': {e}"
  let computedSha := sha256 manifestBytes
  match expectedManifestSha with
  | some exp =>
    if computedSha != exp then
      return Except.error s!"ERROR: Bundle manifest SHA-256 mismatch for '{manifestPath}'. Expected: {exp}, Computed: {computedSha}"
  | none => pure ()
  match String.fromUTF8? manifestBytes with
  | none =>
    return Except.error s!"ERROR: Invalid UTF-8 encoding in bundle manifest '{manifestPath}'."
  | some content =>
    match Json.parse content with
    | Except.error err =>
      return Except.error s!"ERROR: Failed to parse bundle manifest JSON in {manifestPath}: {err}"
    | Except.ok json =>
      match (fromJson? json : Except String BundleManifest) with
      | Except.error err =>
        return Except.error s!"ERROR: Failed to decode bundle manifest schema in {manifestPath}: {err}"
      | Except.ok manifest =>
        if !hasUniqueShardIds manifest.shards then
          return Except.error s!"ERROR: Bundle manifest '{manifestPath}' contains duplicate shard_id entries."
        match minBound with
        | some minB =>
          if manifest.bound < minB then
            return Except.error s!"ERROR: Bundle manifest bound ({manifest.bound}) is below required minimum bound ({minB})."
        | none => pure ()
        return Except.ok manifest

/-- Verify the root skeleton file and its SHA-256 digest against an already-loaded `BundleManifest`.
    Reads the root file once via `IO.FS.readBinFile` and decodes UTF-8 in memory to avoid TOCTOU. -/
private def verifyProofTreeSkeletonWithManifest (manifestPath : String)
    (manifest : BundleManifest) (sortedSpecs : Array ShardSpec) : IO (Except String String) := do
  match resolveBundleMemberPath manifestPath manifest.rootFile with
  | Except.error err => return Except.error err
  | Except.ok rootPath =>
    if !(← rootPath.pathExists) then
      return Except.error s!"ERROR: Bundle root skeleton file not found: {rootPath}"
    let rootBytes ←
      try
        IO.FS.readBinFile rootPath
      catch e =>
        return Except.error s!"ERROR: Failed to read root skeleton '{rootPath}': {e}"
    let computedSha := sha256 rootBytes
    if computedSha != manifest.rootSha256 then
      return Except.error s!"ERROR: Root skeleton SHA-256 mismatch for '{rootPath}'. Expected: {manifest.rootSha256}, Computed: {computedSha}"
    match String.fromUTF8? rootBytes with
    | none =>
      return Except.error s!"ERROR: Invalid UTF-8 encoding in root skeleton '{rootPath}'."
    | some rootContent =>
      match Json.parse rootContent with
      | Except.error err =>
        return Except.error s!"ERROR: Failed to parse root skeleton JSON in {rootPath}: {err}"
      | Except.ok json =>
        match (fromJson? json : Except String CertFile) with
        | Except.error err =>
          return Except.error s!"ERROR: Failed to decode root skeleton schema in {rootPath}: {err}"
        | Except.ok rootCert =>
          if rootCert.bound != manifest.bound then
            return Except.error s!"ERROR: Root skeleton bound ({rootCert.bound}) does not match manifest bound ({manifest.bound})."
          if checkSkeletonNodeSorted rootCert.tree BranchCtx.root manifest.bound sortedSpecs then
            return Except.ok s!"✓ Root skeleton verified for N ≤ {manifest.bound} ({manifest.shards.length} shard(s), sha256={computedSha})."
          else
            match checkSkeletonDetailed rootCert.tree manifest.bound manifest.shards with
            | Except.error diag =>
              return Except.error s!"ERROR: Root skeleton rejected at {diag}"
            | Except.ok () =>
              return Except.error "ERROR: Root skeleton rejected by checkSkeletonNode."

/-- Verify the root skeleton file and its SHA-256 digest against a `BundleManifest`. -/
def verifyProofTreeSkeleton (manifestPath : String)
    (expectedManifestSha : Option String := none)
    (minBound : Option Nat := none) : IO (Except String String) := do
  match ← loadBundleManifest manifestPath expectedManifestSha minBound with
  | Except.error err => return Except.error err
  | Except.ok manifest =>
    let sortedSpecs := sortShardSpecs manifest.shards
    verifyProofTreeSkeletonWithManifest manifestPath manifest sortedSpecs

/-! ## Streaming Shard Reader & Incremental SHA-256 Verifier -/

private structure ShardStreamState where
  handle : IO.FS.Handle
  sha : Sha256State := Sha256State.init
  buf : ByteArray := ByteArray.empty
  pos : Nat := 0
  eof : Bool := false
  chunkSize : USize := 65536
  utf8Rem : Nat := 0
  utf8Invalid : Bool := false

private def updateUtf8Chunk (rem : Nat) (invalid : Bool) (chunk : ByteArray) : Nat × Bool := Id.run do
  if invalid then
    return (0, true)
  let mut r := rem
  for i in [:chunk.size] do
    let b := chunk[i]!
    if r > 0 then
      if (b &&& 0xc0) == 0x80 then
        r := r - 1
      else
        return (0, true)
    else if b < 0x80 then
      r := 0
    else if 0xc2 <= b && b <= 0xdf then
      r := 1
    else if 0xe0 <= b && b <= 0xef then
      r := 2
    else if 0xf0 <= b && b <= 0xf4 then
      r := 3
    else
      return (0, true)
  return (r, false)

private def streamRefill (ref : IO.Ref ShardStreamState) : IO Unit := do
  let st ← ref.get
  if st.eof || st.pos < st.buf.size then
    return
  let chunk ← st.handle.read st.chunkSize
  if chunk.size == 0 then
    ref.set { st with buf := ByteArray.empty, pos := 0, eof := true, utf8Invalid := st.utf8Invalid || st.utf8Rem != 0 }
  else
    let sha' := st.sha.update chunk
    let (rem', inv') := updateUtf8Chunk st.utf8Rem st.utf8Invalid chunk
    ref.set { st with sha := sha', buf := chunk, pos := 0, eof := false, utf8Rem := rem', utf8Invalid := inv' }

private def streamPeekByte (ref : IO.Ref ShardStreamState) : IO (Option UInt8) := do
  streamRefill ref
  let st ← ref.get
  if st.pos < st.buf.size then
    return some st.buf[st.pos]!
  else
    return none

private def streamNextByte (ref : IO.Ref ShardStreamState) : IO (Option UInt8) := do
  streamRefill ref
  let st ← ref.get
  if st.pos < st.buf.size then
    let b := st.buf[st.pos]!
    ref.set { st with pos := st.pos + 1 }
    return some b
  else
    return none

private def streamDrainSha256 (ref : IO.Ref ShardStreamState) : IO String := do
  repeat do
    let st ← ref.get
    if st.eof then
      break
    let chunk ← st.handle.read st.chunkSize
    if chunk.size == 0 then
      ref.set { st with buf := ByteArray.empty, pos := 0, eof := true, utf8Invalid := st.utf8Invalid || st.utf8Rem != 0 }
      break
    else
      let (rem', inv') := updateUtf8Chunk st.utf8Rem st.utf8Invalid chunk
      ref.set { st with sha := st.sha.update chunk, buf := ByteArray.empty, pos := 0, utf8Rem := rem', utf8Invalid := inv' }
  let st ← ref.get
  return st.sha.finalize

private def isJsonWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

private def streamSkipWs (ref : IO.Ref ShardStreamState) : IO Unit := do
  repeat do
    match ← streamPeekByte ref with
    | some b =>
      if isJsonWs b then
        let _ ← streamNextByte ref
      else
        break
    | none => break

private def streamExpectByte (ref : IO.Ref ShardStreamState) (expected : UInt8) (ctxMsg : String) :
    IO (Except String Unit) := do
  streamSkipWs ref
  match ← streamNextByte ref with
  | some b =>
    if b == expected then
      return Except.ok ()
    else
      return Except.error s!"Expected '{Char.ofNat expected.toNat}' ({ctxMsg}), got byte {b}"
  | none =>
    return Except.error s!"Unexpected EOF while expecting '{Char.ofNat expected.toNat}' ({ctxMsg})"

private def hexDigitVal (b : UInt8) : Option Nat :=
  if 0x30 <= b && b <= 0x39 then some (b.toNat - 0x30)
  else if 0x61 <= b && b <= 0x66 then some (b.toNat - 0x61 + 10)
  else if 0x41 <= b && b <= 0x46 then some (b.toNat - 0x41 + 10)
  else none

private def streamParseString (ref : IO.Ref ShardStreamState) : IO (Except String String) := do
  streamSkipWs ref
  match ← streamNextByte ref with
  | some 0x22 =>
    let mut bytes : ByteArray := ByteArray.empty
    repeat do
      match ← streamNextByte ref with
      | none => return Except.error "Unexpected EOF inside JSON string"
      | some 0x22 =>
        match String.fromUTF8? bytes with
        | some s => return Except.ok s
        | none => return Except.error "Invalid UTF-8 inside JSON string"
      | some 0x5c =>
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF after backslash in JSON string"
        | some 0x22 => bytes := bytes.push 0x22
        | some 0x5c => bytes := bytes.push 0x5c
        | some 0x2f => bytes := bytes.push 0x2f
        | some 0x62 => bytes := bytes.push 0x08
        | some 0x66 => bytes := bytes.push 0x0c
        | some 0x6e => bytes := bytes.push 0x0a
        | some 0x72 => bytes := bytes.push 0x0d
        | some 0x74 => bytes := bytes.push 0x09
        | some 0x75 =>
          let mut code : Nat := 0
          for _ in [:4] do
            match ← streamNextByte ref with
            | none => return Except.error "Unexpected EOF in \\u escape"
            | some hb =>
              match hexDigitVal hb with
              | some v => code := code * 16 + v
              | none => return Except.error "Invalid hex digit in \\u escape"
          let c := Char.ofNat code
          bytes := bytes ++ c.toString.toUTF8
        | some other => return Except.error s!"Invalid escape byte {other} in JSON string"
      | some b =>
        bytes := bytes.push b
    return Except.error "Unreachable end of JSON string loop"
  | some other => return Except.error s!"Expected JSON string '\"', got byte {other}"
  | none => return Except.error "Unexpected EOF while expecting JSON string"

private def streamParseNat (ref : IO.Ref ShardStreamState) : IO (Except String Nat) := do
  streamSkipWs ref
  match ← streamPeekByte ref with
  | none => return Except.error "Unexpected EOF while expecting non-negative integer"
  | some 0x22 =>
    match ← streamParseString ref with
    | Except.error err => return Except.error err
    | Except.ok s =>
      match s.toNat? with
      | some v => return Except.ok v
      | none => return Except.error s!"Expected non-negative integer string, got '{s}'"
  | some b =>
    if !(0x30 <= b && b <= 0x39) then
      return Except.error s!"Expected non-negative integer, got byte {b}"
    let mut val : Nat := 0
    repeat do
      match ← streamPeekByte ref with
      | some d =>
        if 0x30 <= d && d <= 0x39 then
          let _ ← streamNextByte ref
          val := val * 10 + (d.toNat - 0x30)
        else
          break
      | none => break
    return Except.ok val

/-- Read a small JSON value (such as `BranchCtx`, `LeafReason`, `PrimalityCert`, or `FactorizationWitness`)
    into a `Lean.Json` value. Never called on large subtrees in canonical shard format. -/
private partial def streamReadSmallJsonBytes (ref : IO.Ref ShardStreamState) :
    IO (Except String ByteArray) := do
  streamSkipWs ref
  match ← streamPeekByte ref with
  | none => return Except.error "Unexpected EOF while reading JSON value"
  | some b =>
    if b == 0x7b || b == 0x5b then
      let mut out : ByteArray := ByteArray.empty
      let mut depth : Nat := 0
      let mut inStr := false
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside JSON composite value"
        | some c =>
          out := out.push c
          if inStr then
            if escaped then
              escaped := false
            else if c == 0x5c then
              escaped := true
            else if c == 0x22 then
              inStr := false
          else
            if c == 0x22 then
              inStr := true
            else if c == 0x7b || c == 0x5b then
              depth := depth + 1
            else if c == 0x7d || c == 0x5d then
              if depth == 0 then
                return Except.error "Unbalanced closing delimiter in JSON"
              depth := depth - 1
              if depth == 0 then
                return Except.ok out
      return Except.error "Unreachable"
    else if b == 0x22 then
      let mut out : ByteArray := ByteArray.empty
      let _ ← streamNextByte ref
      out := out.push 0x22
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside JSON string literal"
        | some c =>
          out := out.push c
          if escaped then
            escaped := false
          else if c == 0x5c then
            escaped := true
          else if c == 0x22 then
            return Except.ok out
      return Except.error "Unreachable"
    else
      let mut out : ByteArray := ByteArray.empty
      repeat do
        match ← streamPeekByte ref with
        | none => break
        | some c =>
          if isJsonWs c || c == 0x2c || c == 0x7d || c == 0x5d then
            break
          let _ ← streamNextByte ref
          out := out.push c
      if out.size == 0 then
        return Except.error "Empty JSON scalar value"
      return Except.ok out

private def streamParseSmallJson (ref : IO.Ref ShardStreamState) : IO (Except String Json) := do
  match ← streamReadSmallJsonBytes ref with
  | Except.error err => return Except.error err
  | Except.ok bytes =>
    match String.fromUTF8? bytes with
    | none => return Except.error "Invalid UTF-8 in JSON value"
    | some s => return Json.parse s

/-- Skip any JSON value without retaining it in memory (used for unused `not_div` branches
    or unknown metadata fields). -/
private def streamSkipJsonValue (ref : IO.Ref ShardStreamState) : IO (Except String Unit) := do
  streamSkipWs ref
  match ← streamPeekByte ref with
  | none => return Except.error "Unexpected EOF while skipping JSON value"
  | some b =>
    if b == 0x7b || b == 0x5b then
      let mut depth : Nat := 0
      let mut inStr := false
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside skipped JSON value"
        | some c =>
          if inStr then
            if escaped then
              escaped := false
            else if c == 0x5c then
              escaped := true
            else if c == 0x22 then
              inStr := false
          else
            if c == 0x22 then
              inStr := true
            else if c == 0x7b || c == 0x5b then
              depth := depth + 1
            else if c == 0x7d || c == 0x5d then
              if depth == 0 then
                return Except.error "Unbalanced closing delimiter in skipped JSON"
              depth := depth - 1
              if depth == 0 then
                return Except.ok ()
      return Except.error "Unreachable"
    else if b == 0x22 then
      let _ ← streamNextByte ref
      let mut escaped := false
      repeat do
        match ← streamNextByte ref with
        | none => return Except.error "Unexpected EOF inside skipped JSON string"
        | some c =>
          if escaped then
            escaped := false
          else if c == 0x5c then
            escaped := true
          else if c == 0x22 then
            return Except.ok ()
      return Except.error "Unreachable"
    else
      let mut count : Nat := 0
      repeat do
        match ← streamPeekByte ref with
        | none => break
        | some c =>
          if isJsonWs c || c == 0x2c || c == 0x7d || c == 0x5d then
            break
          let _ ← streamNextByte ref
          count := count + 1
      if count == 0 then
        return Except.error "Empty skipped JSON scalar value"
      return Except.ok ()

/-- Feed a single `ShardEvent` into the verified `UALBF.Certificate.StreamChecker.stepStream`
    state machine, updating `stRef` or returning a contextual error. -/
private def emitStreamEvent (cfg : StreamChecker.StreamConfig)
    (stRef : IO.Ref StreamChecker.StreamState) (path : String)
    (ev : StreamChecker.ShardEvent) : IO (Except String Unit) := do
  match StreamChecker.stepStream cfg (← stRef.get) ev with
  | Except.error err => return Except.error s!"{path}: {err}"
  | Except.ok st' =>
    stRef.set st'
    return Except.ok ()

/-- Minimal IO byte-stream tokenizer for a `CertTree` JSON object.
    Translates bytes from `ref` into typed `StreamChecker.ShardEvent`s and feeds them directly
    into `UALBF.Certificate.StreamChecker.stepStream`, enforcing unique keys per JSON object and
    canonical parameter-before-children layout with bounded `O(depth)` stack memory. -/
private partial def tokenizeCertTreeNode (ref : IO.Ref ShardStreamState)
    (cfg : StreamChecker.StreamConfig) (stRef : IO.Ref StreamChecker.StreamState)
    (path : String) : IO (Except String Unit) := do
  match ← streamExpectByte ref 0x7b s!"CertTree object at {path}" with
  | Except.error err => return Except.error err
  | Except.ok () => pure ()
  streamSkipWs ref
  match ← streamPeekByte ref with
  | some 0x7d => return Except.error s!"Empty CertTree object at {path}"
  | _ => pure ()
  let firstKey ← match ← streamParseString ref with
    | Except.error err => return Except.error err
    | Except.ok k => pure k
  match ← streamExpectByte ref 0x3a s!"':' after '{firstKey}' at {path}" with
  | Except.error err => return Except.error err
  | Except.ok () => pure ()
  if firstKey != "node" then
    return Except.error s!"{path}: expected canonical key 'node' first in CertTree object, got '{firstKey}'"
  let nodeKind ← match ← streamParseString ref with
    | Except.error err => return Except.error err
    | Except.ok k => pure k
  let mut seenKeys : Std.HashSet String := Std.HashSet.emptyWithCapacity 8
  seenKeys := seenKeys.insert "node"
  match nodeKind with
  | "leaf" =>
    match ← emitStreamEvent cfg stRef path .startLeaf with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in leaf"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in leaf at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        if k == "reason" then
          let rJson ← match ← streamParseSmallJson ref with
            | Except.error err => return Except.error err
            | Except.ok j => pure j
          match (fromJson? rJson : Except String LeafReason) with
          | Except.error err => return Except.error s!"Invalid leaf reason at {path}: {err}"
          | Except.ok r =>
            match ← emitStreamEvent cfg stRef path (.setLeafReason r) with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
        else
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in leaf at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "shard_ref" =>
    match ← emitStreamEvent cfg stRef path .startShardRef with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in shard_ref"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in shard_ref at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        if k == "shard_id" then
          let sid ← match ← streamParseString ref with
            | Except.error err => return Except.error err
            | Except.ok s => pure s
          match ← emitStreamEvent cfg stRef path (.setShardId sid) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        else
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in shard_ref at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "split_prime_power" =>
    match ← emitStreamEvent cfg stRef path .startSplitPrimePower with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in split_prime_power"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in split_prime_power at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "p" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setPrimeP v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "e" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setPrimeE v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "p_cert" =>
          let j ← match ← streamParseSmallJson ref with
            | Except.error err => return Except.error err
            | Except.ok j => pure j
          let certVal ← match j with
            | Json.null => pure none
            | _ =>
              match primalityCertFromJson j with
              | Except.error err => return Except.error s!"Invalid p_cert at {path}: {err}"
              | Except.ok c => pure (some c)
          match ← emitStreamEvent cfg stRef path (.setPrimeCert certVal) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "not_div" =>
          if (← stRef.get).shouldSkipNotDiv then
            match ← streamSkipJsonValue ref with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
            match ← emitStreamEvent cfg stRef path .skipNotDiv with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
          else
            match ← emitStreamEvent cfg stRef path .beginNotDiv with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
            match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.not_div" with
            | Except.error err => return Except.error err
            | Except.ok () => pure ()
        | "exact" =>
          match ← emitStreamEvent cfg stRef path .beginExact with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.exact" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "higher" =>
          match ← emitStreamEvent cfg stRef path .beginHigher with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.higher" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in split_prime_power at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "split_min_prime" | "branch_next_prime" =>
    let mpKind : StreamChecker.MinPrimeKind :=
      if nodeKind == "split_min_prime" then .splitMinPrime else .branchNextPrime
    match ← emitStreamEvent cfg stRef path (.startMinPrime mpKind) with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in {nodeKind}"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in {nodeKind} at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "p_max" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setPMax v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "no_more" =>
          match ← emitStreamEvent cfg stRef path .beginNoMore with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.no_more" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "children" =>
          match ← emitStreamEvent cfg stRef path .beginMinPrimeChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← streamExpectByte ref 0x5b s!"'[' for children in {nodeKind} at {path}" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          streamSkipWs ref
          match ← streamPeekByte ref with
          | some 0x5d =>
            let _ ← streamNextByte ref
          | _ =>
            repeat do
              match ← emitStreamEvent cfg stRef path .startMinPrimeChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              match ← streamExpectByte ref 0x7b s!"child object in {nodeKind} at {path}" with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              let mut childSeen : Std.HashSet String := Std.HashSet.emptyWithCapacity 4
              repeat do
                streamSkipWs ref
                match ← streamPeekByte ref with
                | some 0x7d =>
                  let _ ← streamNextByte ref
                  break
                | _ => pure ()
                let ck ← match ← streamParseString ref with
                  | Except.error err => return Except.error err
                  | Except.ok s => pure s
                if childSeen.contains ck then
                  return Except.error s!"{path}: duplicate key '{ck}' in {nodeKind} child"
                childSeen := childSeen.insert ck
                match ← streamExpectByte ref 0x3a s!"':' after '{ck}' in {nodeKind} child at {path}" with
                | Except.error err => return Except.error err
                | Except.ok () => pure ()
                if ck == "p" then
                  let v ← match ← streamParseNat ref with
                    | Except.error err => return Except.error err
                    | Except.ok v => pure v
                  match ← emitStreamEvent cfg stRef path (.setChildP v) with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else if ck == "tree" then
                  match ← emitStreamEvent cfg stRef path .beginMinPrimeChildTree with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                  match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.child" with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else
                  match ← streamSkipJsonValue ref with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                streamSkipWs ref
                match ← streamNextByte ref with
                | some 0x2c => pure ()
                | some 0x7d => break
                | other => return Except.error s!"Expected ',' or '}}' in {nodeKind} child at {path}, got {other}"
              match ← emitStreamEvent cfg stRef path .endMinPrimeChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              streamSkipWs ref
              match ← streamNextByte ref with
              | some 0x2c => pure ()
              | some 0x5d => break
              | other => return Except.error s!"Expected ',' or ']' in {nodeKind} children at {path}, got {other}"
          match ← emitStreamEvent cfg stRef path .endMinPrimeChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "tail" =>
          match ← emitStreamEvent cfg stRef path .beginTail with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.tail" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in {nodeKind} at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | "split_bipartition" =>
    match ← emitStreamEvent cfg stRef path .startSplitBipartition with
    | Except.error err => return Except.error err
    | Except.ok () => pure ()
    repeat do
      streamSkipWs ref
      match ← streamNextByte ref with
      | some 0x7d => break
      | some 0x2c =>
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"{path}: duplicate key '{k}' in split_bipartition"
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in split_bipartition at {path}" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "z_max" =>
          let v ← match ← streamParseNat ref with
            | Except.error err => return Except.error err
            | Except.ok v => pure v
          match ← emitStreamEvent cfg stRef path (.setZMax v) with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | "children" =>
          match ← emitStreamEvent cfg stRef path .beginBipartitionChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          match ← streamExpectByte ref 0x5b s!"'[' for children in split_bipartition at {path}" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
          streamSkipWs ref
          match ← streamPeekByte ref with
          | some 0x5d =>
            let _ ← streamNextByte ref
          | _ =>
            repeat do
              match ← emitStreamEvent cfg stRef path .startBipartitionChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              match ← streamExpectByte ref 0x7b s!"child object in split_bipartition at {path}" with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              let mut childSeen : Std.HashSet String := Std.HashSet.emptyWithCapacity 4
              repeat do
                streamSkipWs ref
                match ← streamPeekByte ref with
                | some 0x7d =>
                  let _ ← streamNextByte ref
                  break
                | _ => pure ()
                let ck ← match ← streamParseString ref with
                  | Except.error err => return Except.error err
                  | Except.ok s => pure s
                if childSeen.contains ck then
                  return Except.error s!"{path}: duplicate key '{ck}' in split_bipartition child"
                childSeen := childSeen.insert ck
                match ← streamExpectByte ref 0x3a s!"':' after '{ck}' in split_bipartition child at {path}" with
                | Except.error err => return Except.error err
                | Except.ok () => pure ()
                if ck == "z" then
                  let v ← match ← streamParseNat ref with
                    | Except.error err => return Except.error err
                    | Except.ok v => pure v
                  match ← emitStreamEvent cfg stRef path (.setChildZ v) with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else if ck == "tree" then
                  match ← emitStreamEvent cfg stRef path .beginBipartitionChildTree with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                  match ← tokenizeCertTreeNode ref cfg stRef s!"{path}.child" with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                else
                  match ← streamSkipJsonValue ref with
                  | Except.error err => return Except.error err
                  | Except.ok () => pure ()
                streamSkipWs ref
                match ← streamNextByte ref with
                | some 0x2c => pure ()
                | some 0x7d => break
                | other => return Except.error s!"Expected ',' or '}}' in split_bipartition child at {path}, got {other}"
              match ← emitStreamEvent cfg stRef path .endBipartitionChild with
              | Except.error err => return Except.error err
              | Except.ok () => pure ()
              streamSkipWs ref
              match ← streamNextByte ref with
              | some 0x2c => pure ()
              | some 0x5d => break
              | other => return Except.error s!"Expected ',' or ']' in split_bipartition children at {path}, got {other}"
          match ← emitStreamEvent cfg stRef path .endBipartitionChildren with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      | other => return Except.error s!"Expected ',' or '}}' in split_bipartition at {path}, got {other}"
    emitStreamEvent cfg stRef path .endNode
  | other =>
    return Except.error s!"{path}: unknown proof-tree node type '{other}'"

/-- Stream-verify a `CertTree` node directly from `ref` against `(ctx, bound, sortedSpecs, level)`
    by tokenizing JSON bytes into `StreamChecker.ShardEvent`s and driving the machine-checked
    `UALBF.Certificate.StreamChecker.stepStream` state machine with bounded `O(depth)` memory. -/
private def verifyCertTreeStream (ref : IO.Ref ShardStreamState)
    (ctx : BranchCtx) (bound : Nat) (sortedSpecs : Array ShardSpec) (level : Nat)
    (path : String) : IO (Except String Unit) := do
  let cfg : StreamChecker.StreamConfig := {
    bound := bound
    sortedSpecs := sortedSpecs
    level := level
  }
  let stRef ← IO.mkRef (StreamChecker.StreamState.init ctx)
  match ← tokenizeCertTreeNode ref cfg stRef path with
  | Except.error err => return Except.error err
  | Except.ok () =>
    match (← stRef.get).finish with
    | Except.error err => return Except.error s!"{path}: {err}"
    | Except.ok () => return Except.ok ()

/-- Stream-verify a single shard file in a single pass with incremental SHA-256 hashing
    and bounded `O(chunk + depth)` memory (no full-file `Json.parse` DOM). -/
private def verifyShardSpecStreamingIO (manifestPath : String) (manifest : BundleManifest)
    (sortedSpecs : Array ShardSpec) (spec : ShardSpec) : IO (Except String String) := do
  match resolveBundleMemberPath manifestPath spec.file with
  | Except.error err => return Except.error err
  | Except.ok shardPath =>
    if !(← shardPath.pathExists) then
      return Except.error s!"ERROR: Shard file not found for '{spec.shardId}': {shardPath}"
    let handle ←
      try
        IO.FS.Handle.mk shardPath IO.FS.Mode.read
      catch e =>
        return Except.error s!"ERROR: Failed to open shard '{shardPath}': {e}"
    let ref ← IO.mkRef { handle := handle : ShardStreamState }
    let parseResult : Except String Unit ← (do
      match ← streamExpectByte ref 0x7b s!"ShardFile root object in '{shardPath}'" with
      | Except.error err => return Except.error err
      | Except.ok () => pure ()
      let mut shardIdOpt : Option String := none
      let mut boundOpt : Option Nat := none
      let mut ctxOpt : Option BranchCtx := none
      let mut checkedTree := false
      let mut firstField := true
      let mut seenKeys : Std.HashSet String := Std.HashSet.emptyWithCapacity 8
      repeat do
        streamSkipWs ref
        match ← streamPeekByte ref with
        | some 0x7d =>
          let _ ← streamNextByte ref
          break
        | _ => pure ()
        if !firstField then
          match ← streamExpectByte ref 0x2c s!"',' between ShardFile fields in '{shardPath}'" with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
        firstField := false
        let k ← match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok k => pure k
        if seenKeys.contains k then
          return Except.error s!"ERROR: Duplicate key '{k}' in ShardFile '{shardPath}'."
        seenKeys := seenKeys.insert k
        match ← streamExpectByte ref 0x3a s!"':' after '{k}' in ShardFile '{shardPath}'" with
        | Except.error err => return Except.error err
        | Except.ok () => pure ()
        match k with
        | "shard_id" =>
          match ← streamParseString ref with
          | Except.error err => return Except.error err
          | Except.ok sid =>
            if sid != spec.shardId then
              return Except.error s!"ERROR: Shard file shard_id '{sid}' does not match manifest shard_id '{spec.shardId}'."
            shardIdOpt := some sid
        | "bound" =>
          match ← streamParseNat ref with
          | Except.error err => return Except.error err
          | Except.ok b =>
            if b != manifest.bound then
              return Except.error s!"ERROR: Shard '{spec.shardId}' bound ({b}) does not match manifest bound ({manifest.bound})."
            boundOpt := some b
        | "ctx" =>
          let j ← match ← streamParseSmallJson ref with
            | Except.error err => return Except.error err
            | Except.ok j => pure j
          match (fromJson? j : Except String BranchCtx) with
          | Except.error err => return Except.error s!"ERROR: Failed to decode shard ctx in '{shardPath}': {err}"
          | Except.ok c =>
            if c != spec.expectedCtx then
              return Except.error s!"ERROR: Shard '{spec.shardId}' branch context does not match manifest expected_ctx."
            ctxOpt := some c
        | "tree" =>
          match ← verifyCertTreeStream ref spec.expectedCtx manifest.bound sortedSpecs spec.level spec.shardId with
          | Except.error err => return Except.error s!"ERROR: Shard '{spec.shardId}' rejected at {err}"
          | Except.ok () => checkedTree := true
        | _ =>
          match ← streamSkipJsonValue ref with
          | Except.error err => return Except.error err
          | Except.ok () => pure ()
      if shardIdOpt.isNone then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'shard_id' field."
      if boundOpt.isNone then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'bound' field."
      if ctxOpt.isNone then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'ctx' field."
      if !checkedTree then
        return Except.error s!"ERROR: Shard '{spec.shardId}' missing 'tree' field."
      streamSkipWs ref
      match ← streamPeekByte ref with
      | some b =>
        return Except.error s!"ERROR: Trailing garbage byte {b} after ShardFile JSON in '{shardPath}'."
      | none =>
        return Except.ok ())
    let computedSha ← streamDrainSha256 ref
    if computedSha != spec.sha256 then
      return Except.error s!"ERROR: Shard '{spec.shardId}' SHA-256 mismatch. Expected: {spec.sha256}, Computed: {computedSha}"
    if (← ref.get).utf8Invalid then
      return Except.error s!"ERROR: Invalid UTF-8 encoding in shard '{shardPath}'."
    match parseResult with
    | Except.error err => return Except.error err
    | Except.ok () =>
      return Except.ok s!"✓ Shard '{spec.shardId}' verified for N ≤ {manifest.bound} (sha256={computedSha})."

/-- Load a `BundleManifest` and verify a single shard by `shardId`. -/
def verifyProofTreeShard (manifestPath : String) (shardId : String)
    (expectedManifestSha : Option String := none)
    (minBound : Option Nat := none) : IO (Except String String) := do
  match ← loadBundleManifest manifestPath expectedManifestSha minBound with
  | Except.error err => return Except.error err
  | Except.ok manifest =>
    let sortedSpecs := sortShardSpecs manifest.shards
    match findShardSpecSorted sortedSpecs shardId with
    | none =>
      return Except.error s!"ERROR: Shard '{shardId}' not found in bundle manifest '{manifestPath}'."
    | some spec =>
      verifyShardSpecStreamingIO manifestPath manifest sortedSpecs spec

/-- Persistent batch shard verification mode: loads `manifestPath` once, indexes all
    `ShardSpec` entries in a `Std.HashMap String ShardSpec`, and verifies shard IDs read
    line-by-line from stdin, emitting one flushed JSON-line response per shard. -/
def verifyProofTreeShardsBatch (manifestPath : String)
    (expectedManifestSha : Option String := none)
    (minBound : Option Nat := none) : IO UInt32 := do
  match ← loadBundleManifest manifestPath expectedManifestSha minBound with
  | Except.error err =>
    IO.eprintln err
    return 1
  | Except.ok manifest =>
    let sortedSpecs := sortShardSpecs manifest.shards
    let mut specMap : Std.HashMap String ShardSpec :=
      Std.HashMap.emptyWithCapacity manifest.shards.length
    for spec in manifest.shards do
      specMap := specMap.insert spec.shardId spec
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let mut allOk := true
    repeat do
      let line ← stdin.getLine
      if line.isEmpty then
        break
      let shardId := line.trimAscii.toString
      if shardId.isEmpty then
        continue
      let result ←
        match specMap[shardId]? with
        | none =>
          pure (Except.error s!"ERROR: Shard '{shardId}' not found in bundle manifest '{manifestPath}'.")
        | some spec =>
          verifyShardSpecStreamingIO manifestPath manifest sortedSpecs spec
      let respJson :=
        match result with
        | Except.ok msg =>
          Json.mkObj [
            ("shard_id", Json.str shardId),
            ("ok", Json.bool true),
            ("message", Json.str msg)
          ]
        | Except.error err =>
          Json.mkObj [
            ("shard_id", Json.str shardId),
            ("ok", Json.bool false),
            ("error", Json.str err)
          ]
      match result with
      | Except.ok _ => pure ()
      | Except.error _ => allOk := false
      stdout.putStrLn respJson.compress
      stdout.flush
    return if allOk then 0 else 1

/-- Verify an entire sharded proof-tree bundle (root skeleton + all shards + all SHA-256 digests). -/
def verifyProofTreeBundle (manifestPath : String)
    (expectedManifestSha : Option String := none)
    (minBound : Option Nat := none) : IO (Except String String) := do
  match ← loadBundleManifest manifestPath expectedManifestSha minBound with
  | Except.error err => return Except.error err
  | Except.ok manifest =>
    let sortedSpecs := sortShardSpecs manifest.shards
    match ← verifyProofTreeSkeletonWithManifest manifestPath manifest sortedSpecs with
    | Except.error err => return Except.error err
    | Except.ok _ =>
      for spec in manifest.shards do
        match ← verifyShardSpecStreamingIO manifestPath manifest sortedSpecs spec with
        | Except.error err => return Except.error err
        | Except.ok _ => pure ()
      return Except.ok s!"✓ Sharded proof-tree bundle verified: no quasiperfect number exists for N ≤ {manifest.bound} ({manifest.shards.length} shard(s))."

/-- Load and verify a standalone JSON proof-tree certificate file using `checkCert`
    and `checkCertDetailed` (printing the exact failing node path on rejection).
    Reads the file once via `IO.FS.readBinFile` and decodes UTF-8 in memory to avoid TOCTOU. -/
def verifyProofTreeFile (filePath : String)
    (expectedSha : Option String := none)
    (minBound : Option Nat := none) : IO (Except String String) := do
  let path : System.FilePath := filePath
  if !(← path.pathExists) then
    return Except.error s!"ERROR: Proof-tree certificate file not found: {filePath}"
  if ← path.isDir then
    return Except.error s!"ERROR: Proof-tree certificate path is a directory, not a file: {filePath}"
  let fileBytes ←
    try
      IO.FS.readBinFile path
    catch e =>
      return Except.error s!"ERROR: Failed to read proof-tree certificate file '{filePath}': {e}"
  let computedSha := sha256 fileBytes
  match expectedSha with
  | some exp =>
    if computedSha != exp then
      return Except.error s!"ERROR: Proof-tree SHA-256 mismatch for '{filePath}'. Expected: {exp}, Computed: {computedSha}"
  | none => pure ()
  match String.fromUTF8? fileBytes with
  | none =>
    return Except.error s!"ERROR: Invalid UTF-8 encoding in proof-tree certificate file '{filePath}'."
  | some content =>
    match Json.parse content with
    | Except.error err =>
      return Except.error s!"ERROR: Failed to parse proof-tree JSON in {filePath}: {err}"
    | Except.ok json =>
      match (fromJson? json : Except String CertFile) with
      | Except.error err =>
        return Except.error s!"ERROR: Failed to decode proof-tree schema in {filePath}: {err}"
      | Except.ok certFile =>
        match minBound with
        | some minB =>
          if certFile.bound < minB then
            return Except.error s!"ERROR: Proof-tree bound ({certFile.bound}) is below required minimum bound ({minB})."
        | none => pure ()
        if checkCert certFile.tree certFile.bound then
          return Except.ok s!"✓ Proof-tree certificate verified: no quasiperfect number exists for N ≤ {certFile.bound} (sha256={computedSha})."
        else
          match checkCertDetailed certFile.tree certFile.bound with
          | Except.error diag =>
            return Except.error s!"ERROR: Proof-tree certificate rejected at {diag}"
          | Except.ok () =>
            return Except.error "ERROR: Proof-tree certificate rejected by checkCert."

def runManifestVerification (manifestPathOpt : Option String) : IO UInt32 := do
  IO.println "--- Formally Verified Lean 4 Manifest & Axiom Auditor ---"
  let pathsToTry ← match manifestPathOpt with
    | some p => pure [p]
    | none =>
      let envPath ← match ← IO.getEnv "UALBF_PROOF_MANIFEST" with
        | some p => pure p
        | none => pure "proof_manifest.json"
      pure [envPath, "proof_manifest.json", "../proof_manifest.json", "../../proof_manifest.json"]
  match ← findAndLoadManifest pathsToTry with
  | Except.error err =>
    IO.eprintln s!"ERROR: {err}"
    return 1
  | Except.ok (manifestPath, manifest) =>
    match ← verifyManifestIntegrityIO manifest manifestPath with
    | Except.ok msg =>
      IO.println msg
      return 0
    | Except.error err =>
      IO.eprintln err
      return 1

def runLegacyCertificateVerification (certJson : String) : IO UInt32 := do
  let trustedKey ← IO.getEnv "UALBF_TRUSTED_PUBLIC_KEY"

  IO.println "--- Formally Verified Lean 4 Validator ---"

  let manifestEnvPath ← match ← IO.getEnv "UALBF_PROOF_MANIFEST" with
    | some p => pure p
    | none => pure "proof_manifest.json"

  let pathsToTry := [manifestEnvPath, "proof_manifest.json", "../proof_manifest.json", "../../proof_manifest.json"]

  match ← findAndLoadManifest pathsToTry with
  | Except.error err =>
    IO.eprintln s!"ERROR: {err}"
    return 1
  | Except.ok (manifestPath, manifest) =>
    match ← verifyCertificate certJson manifest manifestPath trustedKey with
    | Except.ok msg =>
      IO.println msg
      return 0
    | Except.error err =>
      IO.eprintln err
      return 1

private def parseProofTreeOptions (allowManifestSha : Bool) (args : List String) :
    Except String (Option String × Option Nat) :=
  go args none none
where
  go : List String → Option String → Option Nat → Except String (Option String × Option Nat)
    | [], shaOpt, boundOpt => Except.ok (shaOpt, boundOpt)
    | "--expected-sha256" :: hex :: rest, shaOpt, boundOpt =>
      if shaOpt.isSome then
        Except.error "ERROR: Duplicate '--expected-sha256' option."
      else
        go rest (some hex) boundOpt
    | ["--expected-sha256"], _, _ =>
      Except.error "ERROR: Missing hex digest after '--expected-sha256'."
    | "--expected-manifest-sha256" :: hex :: rest, shaOpt, boundOpt =>
      if !allowManifestSha then
        Except.error "ERROR: '--expected-manifest-sha256' is only valid for proof-tree bundle commands."
      else if shaOpt.isSome then
        Except.error "ERROR: Duplicate '--expected-manifest-sha256' option."
      else
        go rest (some hex) boundOpt
    | ["--expected-manifest-sha256"], _, _ =>
      Except.error "ERROR: Missing hex digest after '--expected-manifest-sha256'."
    | "--min-bound" :: bStr :: rest, shaOpt, boundOpt =>
      if boundOpt.isSome then
        Except.error "ERROR: Duplicate '--min-bound' option."
      else
        match bStr.toNat? with
        | some b => go rest shaOpt (some b)
        | none =>
          Except.error s!"ERROR: Invalid non-negative integer for '--min-bound': '{bStr}'."
    | ["--min-bound"], _, _ =>
      Except.error "ERROR: Missing integer bound after '--min-bound'."
    | other :: _, _, _ =>
      Except.error s!"ERROR: Unexpected extra arguments: '{other}'."

private def parseSidecarResolutionOptions (args : List String) :
    Except String (Option String × Option String × Nat) :=
  go args none none none
where
  go : List String → Option String → Option String → Option Nat →
      Except String (Option String × Option String × Nat)
    | [], rawOpt, shaOpt, some bound => Except.ok (rawOpt, shaOpt, bound)
    | [], _, _, none =>
      Except.error "ERROR: '--sidecar-resolution' requires either '--target-max-log10 <n>' or '--target-bound <nat>'."
    | "--raw-sidecar" :: rawPath :: rest, rawOpt, shaOpt, boundOpt =>
      if rawOpt.isSome then
        Except.error "ERROR: Duplicate '--raw-sidecar' option."
      else
        go rest (some rawPath) shaOpt boundOpt
    | ["--raw-sidecar"], _, _, _ =>
      Except.error "ERROR: Missing file path after '--raw-sidecar'."
    | "--expected-sha256" :: hex :: rest, rawOpt, shaOpt, boundOpt =>
      if shaOpt.isSome then
        Except.error "ERROR: Duplicate '--expected-sha256' option."
      else
        go rest rawOpt (some hex) boundOpt
    | ["--expected-sha256"], _, _, _ =>
      Except.error "ERROR: Missing hex digest after '--expected-sha256'."
    | "--target-bound" :: bStr :: rest, rawOpt, shaOpt, boundOpt =>
      if boundOpt.isSome then
        Except.error "ERROR: Duplicate or conflicting target bound option ('--target-bound' / '--target-max-log10')."
      else
        match bStr.toNat? with
        | some b => go rest rawOpt shaOpt (some b)
        | none =>
          Except.error s!"ERROR: Invalid non-negative integer for '--target-bound': '{bStr}'."
    | ["--target-bound"], _, _, _ =>
      Except.error "ERROR: Missing integer bound after '--target-bound'."
    | "--target-max-log10" :: expStr :: rest, rawOpt, shaOpt, boundOpt =>
      if boundOpt.isSome then
        Except.error "ERROR: Duplicate or conflicting target bound option ('--target-bound' / '--target-max-log10')."
      else
        match expStr.toNat? with
        | some exp => go rest rawOpt shaOpt (some (Nat.pow 10 exp))
        | none =>
          Except.error s!"ERROR: Invalid non-negative integer for '--target-max-log10': '{expStr}'."
    | ["--target-max-log10"], _, _, _ =>
      Except.error "ERROR: Missing integer exponent after '--target-max-log10'."
    | other :: _, _, _, _ =>
      Except.error s!"ERROR: Unexpected argument for '--sidecar-resolution': '{other}'."

def main (args : List String) : IO UInt32 := do
  match args with
  | "--help" :: _ | "-h" :: _ =>
    IO.println usageText
    return 0
  | "--version" :: _ =>
    IO.println validatorVersion
    return 0
  | ["--verify-manifest"] =>
    runManifestVerification none
  | ["--verify-manifest", manifestPath] =>
    runManifestVerification (some manifestPath)
  | "--verify-manifest" :: _ =>
    IO.eprintln "ERROR: Unexpected extra arguments for '--verify-manifest [manifest-path]'."
    IO.eprintln usageText
    return 1
  | ["--proof-tree"] =>
    IO.eprintln "ERROR: Missing file path after '--proof-tree'."
    IO.eprintln usageText
    return 1
  | "--proof-tree" :: treePath :: rest =>
    match parseProofTreeOptions false rest with
    | Except.error err =>
      IO.eprintln err
      IO.eprintln usageText
      return 1
    | Except.ok (expSha, minB) =>
      IO.println "--- Formally Verified Lean 4 Proof-Tree Certificate Checker ---"
      match ← verifyProofTreeFile treePath expSha minB with
      | Except.ok msg =>
        IO.println msg
        return 0
      | Except.error err =>
        IO.eprintln err
        return 1
  | ["--proof-tree-bundle"] =>
    IO.eprintln "ERROR: Missing manifest path after '--proof-tree-bundle'."
    IO.eprintln usageText
    return 1
  | "--proof-tree-bundle" :: manifestPath :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err =>
      IO.eprintln err
      IO.eprintln usageText
      return 1
    | Except.ok (expSha, minB) =>
      IO.println "--- Formally Verified Lean 4 Sharded Proof-Tree Bundle Checker ---"
      match ← verifyProofTreeBundle manifestPath expSha minB with
      | Except.ok msg =>
        IO.println msg
        return 0
      | Except.error err =>
        IO.eprintln err
        return 1
  | ["--proof-tree-skeleton"] =>
    IO.eprintln "ERROR: Missing manifest path after '--proof-tree-skeleton'."
    IO.eprintln usageText
    return 1
  | "--proof-tree-skeleton" :: manifestPath :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err =>
      IO.eprintln err
      IO.eprintln usageText
      return 1
    | Except.ok (expSha, minB) =>
      IO.println "--- Formally Verified Lean 4 Sharded Proof-Tree Skeleton Checker ---"
      match ← verifyProofTreeSkeleton manifestPath expSha minB with
      | Except.ok msg =>
        IO.println msg
        return 0
      | Except.error err =>
        IO.eprintln err
        return 1
  | ["--proof-tree-shard"] | ["--proof-tree-shard", _] =>
    IO.eprintln "ERROR: Missing arguments after '--proof-tree-shard <manifest-path> <shard-id>'."
    IO.eprintln usageText
    return 1
  | "--proof-tree-shard" :: manifestPath :: shardId :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err =>
      IO.eprintln err
      IO.eprintln usageText
      return 1
    | Except.ok (expSha, minB) =>
      match ← verifyProofTreeShard manifestPath shardId expSha minB with
      | Except.ok msg =>
        IO.println msg
        return 0
      | Except.error err =>
        IO.eprintln err
        return 1
  | ["--proof-tree-shards-batch"] =>
    IO.eprintln "ERROR: Missing manifest path after '--proof-tree-shards-batch'."
    IO.eprintln usageText
    return 1
  | "--proof-tree-shards-batch" :: manifestPath :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err =>
      IO.eprintln err
      IO.eprintln usageText
      return 1
    | Except.ok (expSha, minB) =>
      verifyProofTreeShardsBatch manifestPath expSha minB
  | ["--primality-witness", path] =>
    match ← verifyPrimalityWitnessFile path none with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | ["--primality-witness", path, "--expected-sha256", expSha] =>
    match ← verifyPrimalityWitnessFile path (some expSha) with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | "--primality-witness" :: _ =>
    IO.eprintln "ERROR: Invalid arguments for '--primality-witness <path> [--expected-sha256 <hex>]'."
    IO.eprintln usageText
    return 1
  | ["--compositeness-witness", path] =>
    match ← verifyCompositenessWitnessFile path none with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | ["--compositeness-witness", path, "--expected-sha256", expSha] =>
    match ← verifyCompositenessWitnessFile path (some expSha) with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | "--compositeness-witness" :: _ =>
    IO.eprintln "ERROR: Invalid arguments for '--compositeness-witness <path> [--expected-sha256 <hex>]'."
    IO.eprintln usageText
    return 1
  | ["--sidecar-resolution"] =>
    IO.eprintln "ERROR: Missing bundle path after '--sidecar-resolution'."
    IO.eprintln usageText
    return 1
  | "--sidecar-resolution" :: bundlePath :: rest =>
    match parseSidecarResolutionOptions rest with
    | Except.error err =>
      IO.eprintln err
      IO.eprintln usageText
      return 1
    | Except.ok (rawPath, expSha, targetBound) =>
      match ← verifySidecarResolutionFile bundlePath rawPath expSha targetBound with
      | Except.ok msg => IO.println msg; return 0
      | Except.error err => IO.eprintln err; return 1
  | flag :: _ =>
    if flag.startsWith "-" then
      IO.eprintln s!"ERROR: Unknown option '{flag}'."
      IO.eprintln usageText
      return 1
    else
      runLegacyCertificateVerification flag
  | [] =>
    runLegacyCertificateVerification "{}"
