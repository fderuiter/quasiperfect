import Lean
import Quasiperfect.Kernel.WitnessCore
import Validator.JsonDecode

open Lean
open UALBF.Certificate

namespace Validator

/-! ## Primality, Compositeness, and Sidecar Resolution Witness Decoders -/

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

def decodePrimalityCertList (j : Json) : Except String (List PrimalityCert) :=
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

def decodeCompositenessList (j : Json) : Except String (List CompositenessWitness) :=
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

end Validator
