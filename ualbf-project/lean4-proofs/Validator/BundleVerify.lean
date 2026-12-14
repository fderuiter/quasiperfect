import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Quasiperfect.Kernel.Schema
import Quasiperfect.Kernel.Checker
import Validator.Sha256
import Validator.JsonDecode
import Validator.StreamVerify

open Lean
open UALBF.Certificate

namespace Validator

/-- Check that all shard IDs in `specs` are unique in `O(S)` time using `Std.HashSet`. -/
private def hasUniqueShardIds (specs : List ShardSpec) : Bool := Id.run do
  let mut seen : Std.HashSet String := Std.HashSet.emptyWithCapacity specs.length
  for spec in specs do
    if seen.contains spec.shardId then
      return false
    seen := seen.insert spec.shardId
  return true

def loadBundleManifest (manifestPath : String)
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

def parseProofTreeOptions (allowManifestSha : Bool) (args : List String) :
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

end Validator
