import Validator.BundleVerify
import Validator.WitnessVerify
import Validator.ManifestAudit
import Validator.LegacyCert

open Validator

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

private def reportResult (res : Except String String) : IO UInt32 := do
  match res with
  | Except.ok msg => IO.println msg; return 0
  | Except.error err => IO.eprintln err; return 1

private def usageError (msg : String) : IO UInt32 := do
  IO.eprintln msg
  IO.eprintln usageText
  return 1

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
    usageError "ERROR: Unexpected extra arguments for '--verify-manifest [manifest-path]'."
  | ["--proof-tree"] =>
    usageError "ERROR: Missing file path after '--proof-tree'."
  | "--proof-tree" :: treePath :: rest =>
    match parseProofTreeOptions false rest with
    | Except.error err => usageError err
    | Except.ok (expSha, minB) =>
      IO.println "--- Formally Verified Lean 4 Proof-Tree Certificate Checker ---"
      reportResult (← verifyProofTreeFile treePath expSha minB)
  | ["--proof-tree-bundle"] =>
    usageError "ERROR: Missing manifest path after '--proof-tree-bundle'."
  | "--proof-tree-bundle" :: manifestPath :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err => usageError err
    | Except.ok (expSha, minB) =>
      IO.println "--- Formally Verified Lean 4 Sharded Proof-Tree Bundle Checker ---"
      reportResult (← verifyProofTreeBundle manifestPath expSha minB)
  | ["--proof-tree-skeleton"] =>
    usageError "ERROR: Missing manifest path after '--proof-tree-skeleton'."
  | "--proof-tree-skeleton" :: manifestPath :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err => usageError err
    | Except.ok (expSha, minB) =>
      IO.println "--- Formally Verified Lean 4 Sharded Proof-Tree Skeleton Checker ---"
      reportResult (← verifyProofTreeSkeleton manifestPath expSha minB)
  | ["--proof-tree-shard"] | ["--proof-tree-shard", _] =>
    usageError "ERROR: Missing arguments after '--proof-tree-shard <manifest-path> <shard-id>'."
  | "--proof-tree-shard" :: manifestPath :: shardId :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err => usageError err
    | Except.ok (expSha, minB) =>
      reportResult (← verifyProofTreeShard manifestPath shardId expSha minB)
  | ["--proof-tree-shards-batch"] =>
    usageError "ERROR: Missing manifest path after '--proof-tree-shards-batch'."
  | "--proof-tree-shards-batch" :: manifestPath :: rest =>
    match parseProofTreeOptions true rest with
    | Except.error err => usageError err
    | Except.ok (expSha, minB) =>
      verifyProofTreeShardsBatch manifestPath expSha minB
  | ["--primality-witness", path] =>
    reportResult (← verifyPrimalityWitnessFile path none)
  | ["--primality-witness", path, "--expected-sha256", expSha] =>
    reportResult (← verifyPrimalityWitnessFile path (some expSha))
  | "--primality-witness" :: _ =>
    usageError "ERROR: Invalid arguments for '--primality-witness <path> [--expected-sha256 <hex>]'."
  | ["--compositeness-witness", path] =>
    reportResult (← verifyCompositenessWitnessFile path none)
  | ["--compositeness-witness", path, "--expected-sha256", expSha] =>
    reportResult (← verifyCompositenessWitnessFile path (some expSha))
  | "--compositeness-witness" :: _ =>
    usageError "ERROR: Invalid arguments for '--compositeness-witness <path> [--expected-sha256 <hex>]'."
  | ["--sidecar-resolution"] =>
    usageError "ERROR: Missing bundle path after '--sidecar-resolution'."
  | "--sidecar-resolution" :: bundlePath :: rest =>
    match parseSidecarResolutionOptions rest with
    | Except.error err => usageError err
    | Except.ok (rawPath, expSha, targetBound) =>
      reportResult (← verifySidecarResolutionFile bundlePath rawPath expSha targetBound)
  | flag :: _ =>
    if flag.startsWith "-" then
      usageError s!"ERROR: Unknown option '{flag}'."
    else
      runLegacyCertificateVerification flag
  | [] =>
    runLegacyCertificateVerification "{}"
