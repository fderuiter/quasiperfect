import Lean
import Quasiperfect.Kernel.Schema
import Quasiperfect.Kernel.WitnessCore
import Validator.ManifestTheorems

open Lean
open UALBF.Certificate

namespace Validator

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

instance : FromJson ProofFileEntry where
  fromJson? j := do
    let file ← j.getObjValAs? String "file"
    let checksum ← j.getObjValAs? String "checksum"
    pure { file := file, checksum := checksum }

instance : ToJson ProofFileEntry where
  toJson pf := Json.mkObj [
    ("file", Json.str pf.file),
    ("checksum", Json.str pf.checksum)
  ]

instance : FromJson Manifest where
  fromJson? j := do
    let theorems ← j.getObjValAs? (List TheoremEntry) "theorems"
    let proofFiles ← j.getObjValAs? (List ProofFileEntry) "proof_files"
    pure { theorems := theorems, proof_files := proofFiles }

instance : ToJson Manifest where
  toJson m := Json.mkObj [
    ("theorems", toJson m.theorems),
    ("proof_files", toJson m.proof_files)
  ]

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

def getNatField (j : Json) (field : String) : Except String Nat := do
  let v ← j.getObjVal? field
  natFromJson v

def getNatListField (j : Json) (field : String) : Except String (List Nat) := do
  let v ← j.getObjVal? field
  match v with
  | Json.arr arr => arr.toList.mapM natFromJson
  | _ => Except.error s!"Expected JSON array for field '{field}'"

def factorEntryFromJson (j : Json) : Except String (Nat × Nat) := do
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

def getFactorListField (j : Json) (field : String) : Except String (List (Nat × Nat)) := do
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

end Validator
