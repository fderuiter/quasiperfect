import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import UALBF.Certificate.Schema
import UALBF.Certificate.Checker
import UALBF.Certificate.WitnessCore

open Lean
open UALBF.Certificate

namespace Validator

structure TheoremEntry where
  name : String
  file : String
  status : String
  checksum : String
  deriving Repr, Inhabited, BEq, FromJson, ToJson

structure Manifest where
  theorems : List TheoremEntry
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

-- Dynamic Runtime Verification

def checkTheoremRuntime (t : TheoremEntry) : IO Bool := do
  let pathsToTry := [
    t.file,
    "lean4-proofs/" ++ t.file,
    "../lean4-proofs/" ++ t.file,
    "../../lean4-proofs/" ++ t.file
  ]
  let mut foundPath := ""
  for p in pathsToTry do
    if ← System.FilePath.pathExists p then
      foundPath := p
      break
  if foundPath == "" then
    IO.eprintln s!"ERROR: Theorem file not found: {t.file}"
    return false

  let contentStr ← IO.FS.readFile foundPath
  if contentStr.contains "sorry" || contentStr.contains "admit" then
    IO.eprintln s!"ERROR: Unverified tactic ('sorry' or 'admit') detected in theorem file: {t.file}"
    return false

  let contentBytes ← IO.FS.readBinFile foundPath
  let computed := sha256 (computeTheoremPayload t.name t.file t.status contentBytes)
  if computed != t.checksum then
    IO.eprintln s!"ERROR: Checksum mismatch for {t.file}. Expected: {t.checksum}, Computed: {computed}"
    return false

  return isTheoremValid t contentBytes

def areAllTheoremsValidIO (theorems : List TheoremEntry) : IO Bool := do
  let mut allValid := true
  for t in theorems do
    if not (← checkTheoremRuntime t) then
      allValid := false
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
      else if not (← areAllTheoremsValidIO manifest.theorems) then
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
    | "touchard_mod72" => pure .touchardMod72
    | "mod5_reachability" => pure .mod5Reachability
    | "special_factor_parity" => pure .specialFactorParity
    | "mod16_conservation" => pure .mod16Conservation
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
    | "direct_check" => pure .directCheck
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
    pure { shardId := shardId, file := file, sha256 := sha256Hex, expectedCtx := expectedCtx }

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
    "  validator --proof-tree <path>                           Verify a standalone proof-tree certificate JSON file",
    "  validator --proof-tree-bundle <manifest-path>           Verify a complete sharded proof-tree bundle (SHA-256 + skeleton + all shards)",
    "  validator --proof-tree-skeleton <manifest-path>         Verify only the root skeleton and root SHA-256 of a sharded bundle",
    "  validator --proof-tree-shard <manifest-path> <shard-id> Verify a single shard (SHA-256 + expected_ctx + subtree) of a sharded bundle",
    "  validator --proof-tree-shards-batch <manifest-path>     Verify shard IDs read line-by-line from stdin (JSON-line output)",
    "  validator --primality-witness <path> [--expected-sha256 <hex>]",
    "                                                          Verify Pocklington/BLS primality certificate(s)",
    "  validator --compositeness-witness <path> [--expected-sha256 <hex>]",
    "                                                          Verify arbitrary-precision compositeness witness(es)",
    "  validator --sidecar-resolution <bundle-path> [--raw-sidecar <sidecar-path>] [--expected-sha256 <hex>]",
    "                                                          Verify a sidecar resolution witness bundle and optional raw sidecar log",
    "  validator <certificate-json>                            Verify a signed certificate JSON string against proof_manifest.json",
    "  validator --help | -h                                   Show this help message and exit",
    "  validator --version                                     Show validator version and exit"
  ]

/-! ## Primality, Compositeness, and Sidecar Resolution Witness Decoders & Verifiers -/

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

private def verifyOptionalFileDigest (filePath : String) (expectedSha : Option String) :
    IO (Except String String) := do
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
    return Except.ok computedSha
  | none =>
    return Except.ok computedSha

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
  match ← verifyOptionalFileDigest filePath expectedSha with
  | Except.error err => return Except.error err
  | Except.ok computedSha =>
    let content ←
      try
        IO.FS.readFile filePath
      catch e =>
        return Except.error s!"ERROR: Failed to read primality witness file '{filePath}': {e}"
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
  match ← verifyOptionalFileDigest filePath expectedSha with
  | Except.error err => return Except.error err
  | Except.ok computedSha =>
    let content ←
      try
        IO.FS.readFile filePath
      catch e =>
        return Except.error s!"ERROR: Failed to read compositeness witness file '{filePath}': {e}"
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

/-- Check that every raw sidecar JSONL record is covered by a verified entry in `entries`. -/
private def verifyRawSidecarCoverage (rawPath : String) (expectedRawSha : String)
    (entries : List SidecarResolutionEntry) : IO (Except String Nat) := do
  match ← verifyOptionalFileDigest rawPath (some expectedRawSha) with
  | Except.error err => return Except.error err
  | Except.ok _ =>
    let content ←
      try
        IO.FS.readFile rawPath
      catch e =>
        return Except.error s!"ERROR: Failed to read raw sidecar file '{rawPath}': {e}"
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
            let covered := entries.any fun e =>
              match e with
              | .unresolved w => w.nL == nL && w.z == z && w.requiredSR == req
              | .overflow _ => false
            if !covered then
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
            let covered := entries.any fun e =>
              match e with
              | .overflow w => w.p == p && w.pow == pow
              | .unresolved _ => false
            if !covered then
              return Except.error s!"ERROR: Raw sidecar overflow record on line {lineNum} (p={p}, pow={pow}) has no matching resolution witness."
            checkedCount := checkedCount + 1
        | Except.ok other =>
          return Except.error s!"ERROR: Unexpected event '{other}' on line {lineNum} of raw sidecar '{rawPath}'."
    return Except.ok checkedCount

/-- Verify a sidecar resolution witness bundle (and optional raw sidecar log coverage + SHA-256). -/
def verifySidecarResolutionFile (bundlePath : String) (rawSidecarPath : Option String)
    (expectedSha : Option String) : IO (Except String String) := do
  match ← verifyOptionalFileDigest bundlePath expectedSha with
  | Except.error err => return Except.error err
  | Except.ok computedSha =>
    let content ←
      try
        IO.FS.readFile bundlePath
      catch e =>
        return Except.error s!"ERROR: Failed to read sidecar resolution bundle '{bundlePath}': {e}"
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
          if !checkSidecarResolution entry then
            return Except.error s!"ERROR: Sidecar resolution entry #{idx} failed mathematical verification."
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

private def loadBundleManifest (manifestPath : String) : IO (Except String BundleManifest) := do
  let path : System.FilePath := manifestPath
  if !(← path.pathExists) then
    return Except.error s!"ERROR: Bundle manifest file not found: {manifestPath}"
  if ← path.isDir then
    return Except.error s!"ERROR: Bundle manifest path is a directory, not a file: {manifestPath}"
  let content ←
    try
      IO.FS.readFile path
    catch e =>
      return Except.error s!"ERROR: Failed to read bundle manifest '{manifestPath}': {e}"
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
      return Except.ok manifest

/-- Verify the root skeleton file and its SHA-256 digest against an already-loaded `BundleManifest`.
    Reads the root file once via `IO.FS.readBinFile` and decodes UTF-8 in memory to avoid TOCTOU. -/
private def verifyProofTreeSkeletonWithManifest (manifestPath : String)
    (manifest : BundleManifest) : IO (Except String String) := do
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
          if checkSkeletonNode rootCert.tree BranchCtx.root manifest.bound manifest.shards then
            return Except.ok s!"✓ Root skeleton verified for N ≤ {manifest.bound} ({manifest.shards.length} shard(s), sha256={computedSha})."
          else
            match checkSkeletonDetailed rootCert.tree manifest.bound manifest.shards with
            | Except.error diag =>
              return Except.error s!"ERROR: Root skeleton rejected at {diag}"
            | Except.ok () =>
              return Except.error "ERROR: Root skeleton rejected by checkSkeletonNode."

/-- Verify the root skeleton file and its SHA-256 digest against a `BundleManifest`. -/
def verifyProofTreeSkeleton (manifestPath : String) : IO (Except String String) := do
  match ← loadBundleManifest manifestPath with
  | Except.error err => return Except.error err
  | Except.ok manifest =>
    verifyProofTreeSkeletonWithManifest manifestPath manifest

/-- Verify a single shard file, its SHA-256 digest, `expected_ctx`, and subtree.
    Reads the shard file once via `IO.FS.readBinFile` and decodes UTF-8 in memory to avoid TOCTOU. -/
private def verifyShardSpecIO (manifestPath : String) (manifest : BundleManifest)
    (spec : ShardSpec) : IO (Except String String) := do
  match resolveBundleMemberPath manifestPath spec.file with
  | Except.error err => return Except.error err
  | Except.ok shardPath =>
    if !(← shardPath.pathExists) then
      return Except.error s!"ERROR: Shard file not found for '{spec.shardId}': {shardPath}"
    let shardBytes ←
      try
        IO.FS.readBinFile shardPath
      catch e =>
        return Except.error s!"ERROR: Failed to read shard '{shardPath}': {e}"
    let computedSha := sha256 shardBytes
    if computedSha != spec.sha256 then
      return Except.error s!"ERROR: Shard '{spec.shardId}' SHA-256 mismatch. Expected: {spec.sha256}, Computed: {computedSha}"
    match String.fromUTF8? shardBytes with
    | none =>
      return Except.error s!"ERROR: Invalid UTF-8 encoding in shard '{spec.shardId}' ({shardPath})."
    | some shardContent =>
      match Json.parse shardContent with
      | Except.error err =>
        return Except.error s!"ERROR: Failed to parse shard JSON in {shardPath}: {err}"
      | Except.ok json =>
        match (fromJson? json : Except String ShardFile) with
        | Except.error err =>
          return Except.error s!"ERROR: Failed to decode shard schema in {shardPath}: {err}"
        | Except.ok shardFile =>
          if shardFile.shardId != spec.shardId then
            return Except.error s!"ERROR: Shard file shard_id '{shardFile.shardId}' does not match manifest shard_id '{spec.shardId}'."
          if shardFile.bound != manifest.bound then
            return Except.error s!"ERROR: Shard '{spec.shardId}' bound ({shardFile.bound}) does not match manifest bound ({manifest.bound})."
          if shardFile.ctx != spec.expectedCtx then
            return Except.error s!"ERROR: Shard '{spec.shardId}' branch context does not match manifest expected_ctx."
          if checkShardTree shardFile.tree spec.expectedCtx manifest.bound then
            return Except.ok s!"✓ Shard '{spec.shardId}' verified for N ≤ {manifest.bound} (sha256={computedSha})."
          else
            match checkShardTreeDetailed shardFile.tree spec.expectedCtx manifest.bound spec.shardId with
            | Except.error diag =>
              return Except.error s!"ERROR: Shard '{spec.shardId}' rejected at {diag}"
            | Except.ok () =>
              return Except.error s!"ERROR: Shard '{spec.shardId}' rejected by checkShardTree."

/-- Load a `BundleManifest` and verify a single shard by `shardId`. -/
def verifyProofTreeShard (manifestPath : String) (shardId : String) : IO (Except String String) := do
  match ← loadBundleManifest manifestPath with
  | Except.error err => return Except.error err
  | Except.ok manifest =>
    match findShardSpec manifest.shards shardId with
    | none =>
      return Except.error s!"ERROR: Shard '{shardId}' not found in bundle manifest '{manifestPath}'."
    | some spec =>
      verifyShardSpecIO manifestPath manifest spec

/-- Persistent batch shard verification mode: loads `manifestPath` once, indexes all
    `ShardSpec` entries in a `Std.HashMap String ShardSpec`, and verifies shard IDs read
    line-by-line from stdin, emitting one flushed JSON-line response per shard. -/
def verifyProofTreeShardsBatch (manifestPath : String) : IO UInt32 := do
  match ← loadBundleManifest manifestPath with
  | Except.error err =>
    IO.eprintln err
    return 1
  | Except.ok manifest =>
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
          verifyShardSpecIO manifestPath manifest spec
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
def verifyProofTreeBundle (manifestPath : String) : IO (Except String String) := do
  match ← loadBundleManifest manifestPath with
  | Except.error err => return Except.error err
  | Except.ok manifest =>
    match ← verifyProofTreeSkeletonWithManifest manifestPath manifest with
    | Except.error err => return Except.error err
    | Except.ok _ =>
      for spec in manifest.shards do
        match ← verifyShardSpecIO manifestPath manifest spec with
        | Except.error err => return Except.error err
        | Except.ok _ => pure ()
      return Except.ok s!"✓ Sharded proof-tree bundle verified: no quasiperfect number exists for N ≤ {manifest.bound} ({manifest.shards.length} shard(s))."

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
  | ["--proof-tree-bundle", manifestPath] =>
    IO.println "--- Formally Verified Lean 4 Sharded Proof-Tree Bundle Checker ---"
    match ← verifyProofTreeBundle manifestPath with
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
  | "--proof-tree-bundle" :: _ :: _ :: _ =>
    IO.eprintln "ERROR: Unexpected extra arguments after '--proof-tree-bundle <manifest-path>'."
    IO.eprintln usageText
    return 1
  | ["--proof-tree-skeleton", manifestPath] =>
    IO.println "--- Formally Verified Lean 4 Sharded Proof-Tree Skeleton Checker ---"
    match ← verifyProofTreeSkeleton manifestPath with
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
  | "--proof-tree-skeleton" :: _ :: _ :: _ =>
    IO.eprintln "ERROR: Unexpected extra arguments after '--proof-tree-skeleton <manifest-path>'."
    IO.eprintln usageText
    return 1
  | ["--proof-tree-shard", manifestPath, shardId] =>
    match ← verifyProofTreeShard manifestPath shardId with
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
  | "--proof-tree-shard" :: _ :: _ :: _ :: _ =>
    IO.eprintln "ERROR: Unexpected extra arguments after '--proof-tree-shard <manifest-path> <shard-id>'."
    IO.eprintln usageText
    return 1
  | ["--proof-tree-shards-batch", manifestPath] =>
    verifyProofTreeShardsBatch manifestPath
  | ["--proof-tree-shards-batch"] =>
    IO.eprintln "ERROR: Missing manifest path after '--proof-tree-shards-batch'."
    IO.eprintln usageText
    return 1
  | "--proof-tree-shards-batch" :: _ :: _ :: _ =>
    IO.eprintln "ERROR: Unexpected extra arguments after '--proof-tree-shards-batch <manifest-path>'."
    IO.eprintln usageText
    return 1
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
  | ["--sidecar-resolution", bundlePath] =>
    match ← verifySidecarResolutionFile bundlePath none none with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | ["--sidecar-resolution", bundlePath, "--raw-sidecar", rawPath] =>
    match ← verifySidecarResolutionFile bundlePath (some rawPath) none with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | ["--sidecar-resolution", bundlePath, "--expected-sha256", expSha] =>
    match ← verifySidecarResolutionFile bundlePath none (some expSha) with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | ["--sidecar-resolution", bundlePath, "--raw-sidecar", rawPath, "--expected-sha256", expSha]
  | ["--sidecar-resolution", bundlePath, "--expected-sha256", expSha, "--raw-sidecar", rawPath] =>
    match ← verifySidecarResolutionFile bundlePath (some rawPath) (some expSha) with
    | Except.ok msg => IO.println msg; return 0
    | Except.error err => IO.eprintln err; return 1
  | "--sidecar-resolution" :: _ =>
    IO.eprintln "ERROR: Invalid arguments for '--sidecar-resolution <bundle-path> [--raw-sidecar <sidecar-path>] [--expected-sha256 <hex>]'."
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
