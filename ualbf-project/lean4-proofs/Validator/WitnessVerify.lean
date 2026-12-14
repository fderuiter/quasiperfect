import Lean
import Std.Data.HashSet
import Quasiperfect.Kernel.WitnessCore
import Validator.Sha256
import Validator.JsonDecode
import Validator.WitnessDecode

open Lean
open UALBF.Certificate

namespace Validator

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

def parseSidecarResolutionOptions (args : List String) :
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

end Validator
