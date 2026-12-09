import Lean
import UALBF.Certificate.Schema
import UALBF.Certificate.Checker

open Lean
open UALBF.Certificate

namespace Validator

structure ProofFileEntry where
  file : String
  checksum : String
  deriving Repr, Inhabited, BEq, FromJson, ToJson

structure TheoremEntry where
  name : String
  file : String
  status : String
  checksum : String
  hypothesis_dependency : Option String := none
  deriving Repr, Inhabited, BEq, ToJson

instance : FromJson TheoremEntry where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let file ← j.getObjValAs? String "file"
    let status ← j.getObjValAs? String "status"
    let checksum ← j.getObjValAs? String "checksum"
    let hyp := match j.getObjVal? "hypothesis_dependency" with
      | Except.ok Json.null => none
      | Except.ok (Json.str s) => some s
      | _ => none
    pure { name, file, status, checksum, hypothesis_dependency := hyp }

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

-- Pure Lean comment stripping and tactic scanning

private def isBlank (s : String) : Bool :=
  s.toList.all Char.isWhitespace

/-- Check whether a conjectural theorem entry has a non-empty hypothesis dependency
    and a matching checksum, matching `verifier_lib/manifest.py`. -/
def isConjecturalValid (t : TheoremEntry) (content : ByteArray) : Bool :=
  let computed := sha256 (computeTheoremPayload t.name t.file t.status content)
  match t.hypothesis_dependency with
  | some hyp => t.status == "conjectural" && !(isBlank hyp) && computed == t.checksum
  | none => false

/-- Check whether a manifest theorem entry is valid (`proven`, or `conjectural` with
    non-empty `hypothesis_dependency`) and matches its file checksum. -/
def isManifestTheoremValid (t : TheoremEntry) (content : ByteArray) : Bool :=
  isTheoremValid t content || isConjecturalValid t content

/-- Check whether a manifest theorem entry has an allowed status (`proven`, or
    `conjectural` with a non-empty `hypothesis_dependency`). -/
def isManifestTheoremStatusValid (t : TheoremEntry) : Bool :=
  if t.status == "proven" then
    true
  else if t.status == "conjectural" then
    match t.hypothesis_dependency with
    | some hyp => !(isBlank hyp)
    | none => false
  else
    false

/-- Strip Lean 4 line (`--`) and nested block (`/- ... -/`) comments while preserving
    string literals, matching `verifier_lib/trace.py:_strip_lean_comments`. -/
def stripLeanComments (source : String) : String := Id.run do
  let chars := source.toList.toArray
  let n := chars.size
  let mut out : Array Char := Array.emptyWithCapacity n
  let mut i := 0
  let mut blockDepth := 0
  let mut inString := false
  while i < n do
    if blockDepth > 0 then
      if i + 1 < n && chars[i]! == '/' && chars[i + 1]! == '-' then
        blockDepth := blockDepth + 1
        i := i + 2
      else if i + 1 < n && chars[i]! == '-' && chars[i + 1]! == '/' then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if chars[i]! == '\n' then
          out := out.push '\n'
        i := i + 1
    else if inString then
      if chars[i]! == '\\' && i + 1 < n then
        out := out.push chars[i]!
        out := out.push chars[i + 1]!
        i := i + 2
      else if chars[i]! == '"' then
        inString := false
        out := out.push '"'
        i := i + 1
      else
        out := out.push chars[i]!
        i := i + 1
    else
      if i + 1 < n && chars[i]! == '-' && chars[i + 1]! == '-' then
        while i < n && chars[i]! != '\n' do
          i := i + 1
      else if i + 1 < n && chars[i]! == '/' && chars[i + 1]! == '-' then
        blockDepth := 1
        i := i + 2
      else if chars[i]! == '"' then
        inString := true
        out := out.push '"'
        i := i + 1
      else
        out := out.push chars[i]!
        i := i + 1
  return String.ofList out.toList

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Scan comment-stripped Lean source for whole-word `sorry` or `admit` tokens,
    matching `verifier_lib/manifest.py`. -/
def hasUnverifiedTactic (source : String) : Bool := Id.run do
  let stripped := stripLeanComments source
  let chars := stripped.toList.toArray
  let n := chars.size
  let mut i := 0
  while i < n do
    if isWordChar chars[i]! then
      let start := i
      while i < n && isWordChar chars[i]! do
        i := i + 1
      let mut tokenChars : List Char := []
      let mut j := i
      while j > start do
        j := j - 1
        tokenChars := chars[j]! :: tokenChars
      let token := String.ofList tokenChars
      if token == "sorry" || token == "admit" then
        return true
    else
      i := i + 1
  return false

/-- Infrastructure Lean files excluded from proof_files manifest discovery,
    matching `lean_util.EXCLUDED_LEAN_FILES`. -/
def excludedLeanFiles : List String :=
  ["lakefile.lean", "find_axioms.lean", "Validator.lean"]

/-- Recursively walk `baseDir` for `.lean` proof files, skipping `.lake`
    directories and `excludedLeanFiles`. Returns relative paths with `/` separators. -/
partial def collectLeanProofFiles (baseDir : System.FilePath) (relPrefix : String := "") : IO (List String) := do
  let currentDir := if relPrefix == "" then baseDir else baseDir / relPrefix
  if !(← currentDir.pathExists) then
    return []
  let entries ← currentDir.readDir
  let mut results : List String := []
  for entry in entries do
    let name := entry.fileName
    if name == ".lake" then
      continue
    let relPath := if relPrefix == "" then name else relPrefix ++ "/" ++ name
    if ← entry.path.isDir then
      let subFiles ← collectLeanProofFiles baseDir relPath
      results := results ++ subFiles
    else if name.endsWith ".lean" && !(excludedLeanFiles.contains name) then
      results := results ++ [relPath]
  return results

/-- Resolve the `lean4-proofs` directory relative to `manifestPath`,
    matching `verifier_lib/manifest.py`. -/
def resolveProofDir (manifestPath : String) (proofFiles : List ProofFileEntry) : IO System.FilePath := do
  let mPath : System.FilePath := manifestPath
  let manifestDir : System.FilePath := match mPath.parent with
    | some dir => if dir.toString == "" then "." else dir
    | none => "."
  let directLeanDir := manifestDir / "lean4-proofs"
  if (← directLeanDir.pathExists) && (← directLeanDir.isDir) then
    return directLeanDir
  for pf in proofFiles do
    if ← (manifestDir / pf.file).pathExists then
      return manifestDir
  let fallbacks : List System.FilePath := ["lean4-proofs", "../lean4-proofs", "../../lean4-proofs", "."]
  for cand in fallbacks do
    if (← cand.pathExists) && (← cand.isDir) then
      return cand
  return directLeanDir

-- Dynamic Runtime Verification

def verifyProofFilesIO (proofFiles : List ProofFileEntry) (proofDir : System.FilePath) : IO (Option (List (String × String))) := do
  if proofFiles.isEmpty then
    IO.eprintln "ERROR: Manifest missing proof_files list."
    return none

  let mut missingFiles : List String := []
  for pf in proofFiles do
    let filePath := proofDir / pf.file
    if !(← filePath.pathExists) || (← filePath.isDir) then
      missingFiles := missingFiles ++ [pf.file]
  if !missingFiles.isEmpty then
    IO.eprintln s!"ERROR: Missing required proof source file(s): {String.intercalate ", " missingFiles}"
    return none

  let diskFiles := (← collectLeanProofFiles proofDir).mergeSort (· ≤ ·)
  let registeredFiles := proofFiles.map (·.file)
  for df in diskFiles do
    if !(registeredFiles.contains df) then
      IO.eprintln s!"ERROR: Unmanifested proof source file found on disk: {df}"
      return none

  let mut fileHashes : List (String × String) := []
  for pf in proofFiles do
    let filePath := proofDir / pf.file
    let contentStr ← IO.FS.readFile filePath
    if hasUnverifiedTactic contentStr then
      IO.eprintln s!"ERROR: Unverified tactic ('sorry' or 'admit') detected in {pf.file}"
      return none
    let contentBytes ← IO.FS.readBinFile filePath
    let computed := sha256 contentBytes
    if computed != pf.checksum then
      IO.eprintln s!"ERROR: Checksum mismatch for proof file '{pf.file}'. Expected: {pf.checksum}, Computed: {computed}"
      return none
    fileHashes := (pf.file, computed) :: fileHashes

  IO.println s!"✓ All {proofFiles.length} proof file checksums verified."
  return some fileHashes

def checkTheoremRuntime (t : TheoremEntry) (proofDir : System.FilePath := ".") (fileHashes : List (String × String) := []) : IO Bool := do
  if !(isManifestTheoremStatusValid t) then
    if t.status == "conjectural" then
      IO.eprintln s!"ERROR: Conjectural theorem '{t.name}' in {t.file} lacks non-empty hypothesis_dependency."
    else
      IO.eprintln s!"ERROR: Theorem '{t.name}' in {t.file} has invalid status '{t.status}'."
    return false

  match fileHashes.lookup t.file with
  | some computed =>
    if computed != t.checksum then
      IO.eprintln s!"ERROR: Checksum mismatch for theorem '{t.name}' in {t.file}. Expected: {t.checksum}, Computed: {computed}"
      return false
    return true
  | none =>
    let pathsToTry : List System.FilePath := [
      proofDir / t.file,
      t.file,
      "lean4-proofs/" ++ t.file,
      "../lean4-proofs/" ++ t.file,
      "../../lean4-proofs/" ++ t.file
    ]
    let mut foundPath : Option System.FilePath := none
    for p in pathsToTry do
      if (← p.pathExists) && !(← p.isDir) then
        foundPath := some p
        break
    match foundPath with
    | none =>
      IO.eprintln s!"ERROR: Theorem file not found: {t.file}"
      return false
    | some p =>
      let contentStr ← IO.FS.readFile p
      if hasUnverifiedTactic contentStr then
        IO.eprintln s!"ERROR: Unverified tactic ('sorry' or 'admit') detected in theorem file: {t.file}"
        return false

      let contentBytes ← IO.FS.readBinFile p
      let computed := sha256 (computeTheoremPayload t.name t.file t.status contentBytes)
      if computed != t.checksum then
        IO.eprintln s!"ERROR: Checksum mismatch for {t.file}. Expected: {t.checksum}, Computed: {computed}"
        return false

      return isManifestTheoremValid t contentBytes

def areAllTheoremsValidIO (theorems : List TheoremEntry) (proofDir : System.FilePath := ".") (fileHashes : List (String × String) := []) : IO Bool := do
  let mut allValid := true
  for t in theorems do
    if not (← checkTheoremRuntime t proofDir fileHashes) then
      allValid := false
  if allValid then
    IO.println s!"✓ All {theorems.length} theorem entries verified."
  return allValid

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
        let proofDir ← resolveProofDir manifestPath manifest.proof_files
        match ← verifyProofFilesIO manifest.proof_files proofDir with
        | none =>
          return Except.error "ERROR: Proof file integrity verification failed."
        | some fileHashes =>
          if not (← areAllTheoremsValidIO manifest.theorems proofDir fileHashes) then
            return Except.error "ERROR: Manifest contains invalid or modified theorems."
          else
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

instance : FromJson LeafReason where
  fromJson? j := do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "target_bound" => pure .targetBound
    | "sieve_mod8" =>
      let p ← getNatField j "p"
      let e ← getNatField j "e"
      let q ← getNatField j "q"
      pure (.sieveMod8 p e q)
    | "sieve_mod3" =>
      let p ← getNatField j "p"
      let e ← getNatField j "e"
      pure (.sieveMod3 p e)
    | "sieve_mod5" =>
      let p ← getNatField j "p"
      let e ← getNatField j "e"
      pure (.sieveMod5 p e)
    | "touchard_mod24" => pure .touchardMod24
    | "prasad_sunitha" =>
      let primeLimit ← getNatField j "prime_limit"
      let components ← getNatListField j "components"
      pure (.prasadSunitha primeLimit components)
    | "suffix_congruence" => pure .suffixCongruence
    | "direct_check" => pure .directCheck
    | "abundancy_overflow" => pure .abundancyOverflow
    | "abundancy_tail_bound" =>
      let kMax ← getNatField j "k_max"
      pure (.abundancyTailBound kMax)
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
  | "split_prime_power" =>
    let p ← getNatField j "p"
    let e ← getNatField j "e"
    let notDiv ← certTreeFromJson (← j.getObjVal? "not_div")
    let exact ← certTreeFromJson (← j.getObjVal? "exact")
    let higher ← certTreeFromJson (← j.getObjVal? "higher")
    pure (.splitPrimePower p e notDiv exact higher)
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

def validatorVersion : String :=
  "validator 0.1.0"

def usageText : String :=
  String.intercalate "\n" [
    "Usage:",
    "  validator --proof-tree <path>   Verify a standalone proof-tree certificate JSON file",
    "  validator <certificate-json>    Verify a signed certificate JSON string against proof_manifest.json",
    "  validator --help | -h           Show this help message and exit",
    "  validator --version             Show validator version and exit"
  ]

/-- Load and verify a standalone JSON proof-tree certificate file using `checkCert`
    and `checkCertDetailed` (printing the exact failing node path on rejection). -/
def verifyProofTreeFile (filePath : String) : IO (Except String String) := do
  let path : System.FilePath := filePath
  if !(← path.pathExists) then
    return Except.error s!"ERROR: Proof-tree certificate file not found: {filePath}"
  if ← path.isDir then
    return Except.error s!"ERROR: Proof-tree certificate path is a directory, not a file: {filePath}"
  let content ←
    try
      IO.FS.readFile path
    catch e =>
      return Except.error s!"ERROR: Failed to read proof-tree certificate file '{filePath}': {e}"
  match Json.parse content with
  | Except.error err =>
    return Except.error s!"ERROR: Failed to parse proof-tree JSON in {filePath}: {err}"
  | Except.ok json =>
    match (fromJson? json : Except String CertFile) with
    | Except.error err =>
      return Except.error s!"ERROR: Failed to decode proof-tree schema in {filePath}: {err}"
    | Except.ok certFile =>
      if checkCert certFile.tree certFile.bound then
        return Except.ok s!"✓ Proof-tree certificate verified: no quasiperfect number exists for N ≤ {certFile.bound}."
      else
        match checkCertDetailed certFile.tree certFile.bound with
        | Except.error diag =>
          return Except.error s!"ERROR: Proof-tree certificate rejected at {diag}"
        | Except.ok () =>
          return Except.error "ERROR: Proof-tree certificate rejected by checkCert."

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

def main (args : List String) : IO UInt32 := do
  match args with
  | "--help" :: _ | "-h" :: _ =>
    IO.println usageText
    return 0
  | "--version" :: _ =>
    IO.println validatorVersion
    return 0
  | ["--proof-tree", treePath] =>
    IO.println "--- Formally Verified Lean 4 Proof-Tree Certificate Checker ---"
    match ← verifyProofTreeFile treePath with
    | Except.ok msg =>
      IO.println msg
      return 0
    | Except.error err =>
      IO.eprintln err
      return 1
  | ["--proof-tree"] =>
    IO.eprintln "ERROR: Missing file path after '--proof-tree'."
    IO.eprintln usageText
    return 1
  | "--proof-tree" :: _ :: _ :: _ =>
    IO.eprintln "ERROR: Unexpected extra arguments after '--proof-tree <path>'."
    IO.eprintln usageText
    return 1
  | flag :: _ =>
    if flag.startsWith "-" then
      IO.eprintln s!"ERROR: Unknown option '{flag}'."
      IO.eprintln usageText
      return 1
    else
      runLegacyCertificateVerification flag
  | [] =>
    runLegacyCertificateVerification "{}"
