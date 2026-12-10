//! Command-line argument schema for `ualbf_engine`.
//!
//! Extracted from `main.rs` so adding or updating CLI flags does not collide
//! with orchestration changes in `main.rs`.

use clap::{Parser, ValueEnum};

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum EngineModeArg {
    Standalone,
    Controller,
    Worker,
}

impl EngineModeArg {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Standalone => "standalone",
            Self::Controller => "controller",
            Self::Worker => "worker",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum ProofModeArg {
    Axiomatic,
    Pure,
}

impl ProofModeArg {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Axiomatic => "axiomatic",
            Self::Pure => "pure",
        }
    }
}

#[derive(Parser, Debug)]
#[command(
    name = "ualbf_engine",
    version,
    about = "UALBF quasiperfect number search and formal certification engine",
    group(
        clap::ArgGroup::new("search_flags")
            .multiple(true)
            .conflicts_with("sharded_emit")
    ),
    group(
        clap::ArgGroup::new("shard_depth_owner")
            .args(["emit_proof_tree_bundle", "emit_lean_cert", "emit_omega_cert", "proof_tree_bundle_dir"])
    ),
    group(
        clap::ArgGroup::new("shard_budget_owner")
            .args(["emit_proof_tree_bundle", "emit_omega_cert", "proof_tree_bundle_dir"])
    ),
    group(
        clap::ArgGroup::new("bundle_budget_owner")
            .args(["emit_proof_tree_bundle", "proof_tree_bundle_dir"])
    )
)]
pub struct EngineCli {
    /// Path to a JSON configuration file (env: UALBF_CONFIG)
    #[arg(long = "config", group = "search_flags")]
    pub config: Option<String>,

    /// Generate a starter JSON configuration offline (stdout for '-', or write a new file at PATH) and exit
    #[arg(
        long = "init-config",
        num_args = 0..=1,
        default_missing_value = "-",
        value_name = "PATH",
        conflicts_with_all = [
            "config",
            "dry_run",
            "verify_sidecar",
            "inspect_checkpoint",
            "emit_proof_tree",
            "emit_proof_tree_bundle",
            "emit_lean_cert",
            "emit_omega_cert",
        ]
    )]
    pub init_config: Option<String>,

    /// Validate configuration, signing keys, proof manifest, and Lean FFI parity, print redacted config JSON, and exit without sieving
    #[arg(long = "dry-run", group = "search_flags")]
    pub dry_run: bool,

    /// Lower bound log10 exponent for N (env: UALBF_TARGET_MIN_LOG10)
    #[arg(long = "target-min-log10", group = "search_flags")]
    pub target_min_log10: Option<u32>,

    /// Upper bound log10 exponent for N (env: UALBF_TARGET_MAX_LOG10)
    #[arg(long = "target-max-log10", group = "search_flags")]
    pub target_max_log10: Option<u32>,

    /// Number of primes evaluated in Phase 1 sieve (env: UALBF_SIEVE_LIMIT)
    #[arg(long = "sieve-limit", group = "search_flags")]
    pub sieve_limit: Option<usize>,

    /// Maximum prime-power exponent considered (env: UALBF_MAX_EXPONENT)
    #[arg(long = "max-exponent", group = "search_flags")]
    pub max_exponent: Option<u32>,

    /// Prefix stop threshold for Phase 2 DFS (env: UALBF_PREFIX_STOP_THRESHOLD)
    #[arg(long = "prefix-stop", group = "search_flags")]
    pub prefix_stop: Option<u64>,

    /// Path to proof_manifest.json (env: UALBF_PROOF_MANIFEST)
    #[arg(long = "proof-manifest", group = "search_flags")]
    pub proof_manifest: Option<String>,

    /// Execution mode: standalone, controller, or worker (env: UALBF_MODE)
    #[arg(long = "mode", value_enum, ignore_case = true, group = "search_flags")]
    pub mode: Option<EngineModeArg>,

    /// Controller TCP address host:port (env: UALBF_CONTROLLER_ADDR)
    #[arg(long = "controller-addr", group = "search_flags")]
    pub controller_addr: Option<String>,

    /// Optional read-only HTTP status bind address host:port for controller mode (env: UALBF_STATUS_ADDR)
    #[arg(long = "status-addr", group = "search_flags")]
    pub status_addr: Option<String>,

    /// Periodic controller status summary interval in seconds (env: UALBF_STATUS_INTERVAL_SEC)
    #[arg(long = "status-interval-sec", group = "search_flags")]
    pub status_interval_sec: Option<u64>,

    /// Inspect a controller or standalone checkpoint JSON file offline and exit
    #[arg(long = "inspect-checkpoint", exclusive = true)]
    pub inspect_checkpoint: Option<String>,

    /// Shared authentication token for distributed runs (env: UALBF_CLUSTER_TOKEN)
    #[arg(long = "cluster-token", group = "search_flags")]
    pub cluster_token: Option<String>,

    /// Statistical verification sampling rate (env: UALBF_SAMPLING_RATE)
    #[arg(
        long = "sampling-rate",
        allow_hyphen_values = true,
        group = "search_flags"
    )]
    pub sampling_rate: Option<f64>,

    /// Deterministic RNG seed for sampled verification (env: UALBF_DETERMINISTIC_SEED)
    #[arg(long = "deterministic-seed", group = "search_flags")]
    pub deterministic_seed: Option<u64>,

    /// Trial division prime cutoff (env: UALBF_TRIAL_DIVISION_LIMIT)
    #[arg(long = "trial-division-limit", group = "search_flags")]
    pub trial_division_limit: Option<usize>,

    /// Proof mode: axiomatic or pure (env: UALBF_PROOF_MODE)
    #[arg(
        long = "proof-mode",
        value_enum,
        ignore_case = true,
        group = "search_flags"
    )]
    pub proof_mode: Option<ProofModeArg>,

    /// Shorthand for --proof-mode pure (disables axiomatic pruning bounds)
    #[arg(
        long = "pure-proofs",
        conflicts_with = "proof_mode",
        group = "search_flags"
    )]
    pub pure_proofs: bool,

    /// Path to overflow sidecar log file (env: UALBF_SIDECAR_PATH)
    #[arg(long = "sidecar-path", group = "search_flags")]
    pub sidecar_path: Option<String>,

    /// Worker heartbeat timeout in seconds (env: UALBF_HEARTBEAT_TIMEOUT_SEC)
    #[arg(long = "heartbeat-timeout-sec", group = "search_flags")]
    pub heartbeat_timeout_sec: Option<u64>,

    /// Worker heartbeat interval in seconds (env: UALBF_HEARTBEAT_INTERVAL_SEC)
    #[arg(long = "heartbeat-interval-sec", group = "search_flags")]
    pub heartbeat_interval_sec: Option<u64>,

    /// Controller drain timeout in seconds after stop signal (env: UALBF_DRAIN_TIMEOUT_SEC)
    #[arg(long = "drain-timeout-sec", group = "search_flags")]
    pub drain_timeout_sec: Option<u64>,

    /// Verify an existing overflow sidecar log file offline and exit (env: UALBF_VERIFY_SIDECAR)
    #[arg(long = "verify-sidecar", exclusive = true)]
    pub verify_sidecar: Option<String>,

    /// Path to Ed25519 signing key file (env: UALBF_SIGNING_KEY_PATH)
    #[arg(
        long = "signing-key-path",
        group = "search_flags",
        conflicts_with_all = ["allow_ephemeral_signing_key", "skip_cert"]
    )]
    pub signing_key_path: Option<String>,

    /// Allow generating an ephemeral Ed25519 signing key for local testing
    #[arg(
        long = "allow-ephemeral-signing-key",
        group = "search_flags",
        conflicts_with_all = ["signing_key_path", "skip_cert"]
    )]
    pub allow_ephemeral_signing_key: bool,

    /// Opt out of Ed25519 certificate generation for unsigned development runs (env: UALBF_SKIP_CERT)
    #[arg(
        long = "skip-cert",
        num_args = 0..=1,
        default_missing_value = "true",
        group = "search_flags",
        conflicts_with_all = ["signing_key_path", "allow_ephemeral_signing_key"]
    )]
    pub skip_cert: Option<bool>,

    /// Enable DFS trace emission (env: UALBF_ENABLE_TRACE)
    #[arg(
        long = "enable-trace",
        num_args = 0..=1,
        default_missing_value = "true",
        group = "search_flags"
    )]
    pub enable_trace: Option<bool>,

    /// Enable buffered DATA|COMP| stdout export of retained Phase 1 components (env: UALBF_EXPORT_COMPONENTS)
    #[arg(
        long = "export-components",
        num_args = 0..=1,
        default_missing_value = "true",
        group = "search_flags"
    )]
    pub export_components: Option<bool>,

    /// Maximum number of Rayon worker threads (env: UALBF_THREADS)
    #[arg(long = "threads")]
    pub threads: Option<usize>,

    /// Path to atomic JSON checkpoint file (env: UALBF_CHECKPOINT_PATH)
    #[arg(long = "checkpoint-path", group = "search_flags")]
    pub checkpoint_path: Option<String>,

    /// Periodic checkpoint flush interval in seconds (env: UALBF_CHECKPOINT_INTERVAL_SEC)
    #[arg(long = "checkpoint-interval-sec", group = "search_flags")]
    pub checkpoint_interval_sec: Option<u64>,

    /// Disable automatic resume from an existing standalone or controller checkpoint (env: UALBF_NO_RESUME)
    #[arg(
        long = "no-resume",
        num_args = 0..=1,
        default_missing_value = "true",
        group = "search_flags"
    )]
    pub no_resume: Option<bool>,

    /// [Deprecated] Legacy GPU flag (ignored; CPU-only verified pipeline is always active)
    #[arg(long = "allow-unverified-gpu", group = "search_flags")]
    pub allow_unverified_gpu: bool,

    /// Emit a complete recursive proof-tree certificate for N <= BOUND to OUT_PATH and exit.
    /// BOUND must be a non-negative base-10 integer in 0..=1000000000000000000 (10^18).
    #[arg(
        long = "emit-proof-tree",
        num_args = 2,
        value_names = ["BOUND", "OUT_PATH"],
        exclusive = true
    )]
    pub emit_proof_tree: Option<Vec<String>>,

    /// Emit a sharded SHA-256-indexed proof-tree certificate bundle for N <= BOUND into OUT_DIR and exit.
    /// BOUND must be a non-negative base-10 integer in 0..=10^45.
    #[arg(
        long = "emit-proof-tree-bundle",
        num_args = 2,
        value_names = ["BOUND", "OUT_DIR"],
        group = "sharded_emit",
        conflicts_with_all = ["emit_proof_tree", "emit_lean_cert", "emit_omega_cert", "inspect_checkpoint", "verify_sidecar"]
    )]
    pub emit_proof_tree_bundle: Option<Vec<String>>,

    /// Emit sharded pure-kernel Lean 4 certificate modules for N <= BOUND into OUT_DIR and exit.
    /// BOUND must be a non-negative base-10 integer in 0..=10^45.
    #[arg(
        long = "emit-lean-cert",
        num_args = 2,
        value_names = ["BOUND", "OUT_DIR"],
        group = "sharded_emit",
        conflicts_with_all = ["emit_proof_tree", "emit_proof_tree_bundle", "emit_omega_cert", "inspect_checkpoint", "verify_sidecar"]
    )]
    pub emit_lean_cert: Option<Vec<String>>,

    /// Emit sharded Mathlib-free Lean 4 certificate modules and SHA-256 JSON bundle refuting
    /// `3 | N, omega(N) <= OMEGA_MAX` (or `gcd(N, 3) = 1` with `--coprime-3`) into OUT_DIR and exit.
    /// OMEGA_MAX must be an integer in 1..=15.
    #[arg(
        long = "emit-omega-cert",
        num_args = 2,
        value_names = ["OMEGA_MAX", "OUT_DIR"],
        group = "sharded_emit",
        conflicts_with_all = ["emit_proof_tree", "emit_proof_tree_bundle", "emit_lean_cert", "inspect_checkpoint", "verify_sidecar"]
    )]
    pub emit_omega_cert: Option<Vec<String>>,

    /// Emit an adaptive, SHA-256-indexed proof-tree certificate bundle into DIR during standalone or controller runs (requires --proof-mode pure; env: UALBF_PROOF_TREE_BUNDLE_DIR)
    #[arg(
        long = "proof-tree-bundle-dir",
        value_name = "DIR",
        group = "search_flags"
    )]
    pub proof_tree_bundle_dir: Option<String>,

    /// Target `gcd(N, 3) = 1` instead of `3 | N` when used with `--emit-omega-cert`.
    #[arg(long = "coprime-3", requires = "emit_omega_cert")]
    pub coprime_3: bool,

    /// In `3 | N, omega(N) = 7` mode, isolate the residual high-exponent Fermat-stem predicate
    /// via `Div3Cert.assumeNotFermatHighExp` (verified by `checkDiv3Omega8_conditional_sound`).
    #[arg(long = "isolate-fermat-high-exp", requires = "emit_omega_cert")]
    pub isolate_fermat_high_exp: bool,

    /// Maximum AST node budget per emitted shard (used with `--emit-omega-cert`, `--emit-proof-tree-bundle`, or `--proof-tree-bundle-dir`; env: UALBF_MAX_SHARD_NODES).
    #[arg(long = "max-shard-nodes", requires = "shard_budget_owner")]
    pub max_shard_nodes: Option<usize>,

    /// Maximum serialized JSON byte budget per emitted proof-tree shard (used with `--emit-proof-tree-bundle` or `--proof-tree-bundle-dir`; default: 33554432; env: UALBF_MAX_SHARD_BYTES).
    #[arg(long = "max-shard-bytes", requires = "bundle_budget_owner")]
    pub max_shard_bytes: Option<u64>,

    /// Skeleton split depth before transitioning to independent shards (used with --emit-proof-tree-bundle, --emit-lean-cert, --emit-omega-cert, or --proof-tree-bundle-dir; default: 2; env: UALBF_SHARD_DEPTH)
    #[arg(long = "shard-depth", requires = "shard_depth_owner")]
    pub shard_depth: Option<usize>,
}

impl EngineCli {
    pub fn into_cli_map(self) -> std::collections::HashMap<String, String> {
        if self.allow_unverified_gpu {
            eprintln!(
                "WARNING: Runtime flag '--allow-unverified-gpu' is deprecated. The unverified GPU path has been eliminated; all calculations now run securely on the CPU."
            );
        }

        let mut map = std::collections::HashMap::new();
        if let Some(v) = self.config {
            map.insert("--config".to_string(), v);
        }
        if self.dry_run {
            map.insert("--dry-run".to_string(), "true".to_string());
        }
        if let Some(v) = self.target_min_log10 {
            map.insert("--target-min-log10".to_string(), v.to_string());
        }
        if let Some(v) = self.target_max_log10 {
            map.insert("--target-max-log10".to_string(), v.to_string());
        }
        if let Some(v) = self.sieve_limit {
            map.insert("--sieve-limit".to_string(), v.to_string());
        }
        if let Some(v) = self.max_exponent {
            map.insert("--max-exponent".to_string(), v.to_string());
        }
        if let Some(v) = self.prefix_stop {
            map.insert("--prefix-stop".to_string(), v.to_string());
        }
        if let Some(v) = self.proof_manifest {
            map.insert("--proof-manifest".to_string(), v);
        }
        if let Some(v) = self.mode {
            map.insert("--mode".to_string(), v.as_str().to_string());
        }
        if let Some(v) = self.controller_addr {
            map.insert("--controller-addr".to_string(), v);
        }
        if let Some(v) = self.status_addr {
            map.insert("--status-addr".to_string(), v);
        }
        if let Some(v) = self.status_interval_sec {
            map.insert("--status-interval-sec".to_string(), v.to_string());
        }
        if let Some(v) = self.inspect_checkpoint {
            map.insert("--inspect-checkpoint".to_string(), v);
        }
        if let Some(v) = self.cluster_token {
            map.insert("--cluster-token".to_string(), v);
        }
        if let Some(v) = self.sampling_rate {
            map.insert("--sampling-rate".to_string(), v.to_string());
        }
        if let Some(v) = self.deterministic_seed {
            map.insert("--deterministic-seed".to_string(), v.to_string());
        }
        if let Some(v) = self.trial_division_limit {
            map.insert("--trial-division-limit".to_string(), v.to_string());
        }
        if self.pure_proofs {
            map.insert("--proof-mode".to_string(), "pure".to_string());
        } else if let Some(v) = self.proof_mode {
            map.insert("--proof-mode".to_string(), v.as_str().to_string());
        }
        if let Some(v) = self.sidecar_path {
            map.insert("--sidecar-path".to_string(), v);
        }
        if let Some(v) = self.heartbeat_timeout_sec {
            map.insert("--heartbeat-timeout-sec".to_string(), v.to_string());
        }
        if let Some(v) = self.heartbeat_interval_sec {
            map.insert("--heartbeat-interval-sec".to_string(), v.to_string());
        }
        if let Some(v) = self.drain_timeout_sec {
            map.insert("--drain-timeout-sec".to_string(), v.to_string());
        }
        if let Some(v) = self.verify_sidecar {
            map.insert("--verify-sidecar".to_string(), v);
        }
        if let Some(v) = self.signing_key_path {
            map.insert("--signing-key-path".to_string(), v);
        }
        if self.allow_ephemeral_signing_key {
            map.insert(
                "--allow-ephemeral-signing-key".to_string(),
                "true".to_string(),
            );
        }
        if let Some(v) = self.skip_cert {
            map.insert("--skip-cert".to_string(), v.to_string());
        }
        if let Some(v) = self.enable_trace {
            map.insert("--enable-trace".to_string(), v.to_string());
        }
        if let Some(v) = self.export_components {
            map.insert("--export-components".to_string(), v.to_string());
        }
        if let Some(v) = self.threads {
            map.insert("--threads".to_string(), v.to_string());
        }
        if let Some(v) = self.checkpoint_path {
            map.insert("--checkpoint-path".to_string(), v);
        }
        if let Some(v) = self.checkpoint_interval_sec {
            map.insert("--checkpoint-interval-sec".to_string(), v.to_string());
        }
        if let Some(v) = self.no_resume {
            map.insert("--no-resume".to_string(), v.to_string());
        }
        if let Some(v) = self.proof_tree_bundle_dir {
            map.insert("--proof-tree-bundle-dir".to_string(), v);
        }
        if let Some(v) = self.max_shard_nodes {
            map.insert("--max-shard-nodes".to_string(), v.to_string());
        }
        if let Some(v) = self.max_shard_bytes {
            map.insert("--max-shard-bytes".to_string(), v.to_string());
        }
        if let Some(v) = self.shard_depth {
            map.insert("--shard-depth".to_string(), v.to_string());
        }
        map
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mode_and_proof_mode_as_str() {
        assert_eq!(EngineModeArg::Standalone.as_str(), "standalone");
        assert_eq!(EngineModeArg::Controller.as_str(), "controller");
        assert_eq!(EngineModeArg::Worker.as_str(), "worker");
        assert_eq!(ProofModeArg::Axiomatic.as_str(), "axiomatic");
        assert_eq!(ProofModeArg::Pure.as_str(), "pure");
    }

    #[test]
    fn test_engine_cli_parse_and_into_cli_map_all_flags() {
        let cli = EngineCli::try_parse_from([
            "ualbf_engine",
            "--target-min-log10",
            "10",
            "--target-max-log10",
            "12",
            "--sieve-limit",
            "200",
            "--max-exponent",
            "6",
            "--prefix-stop",
            "1000000",
            "--proof-manifest",
            "proof_manifest.json",
            "--mode",
            "controller",
            "--controller-addr",
            "127.0.0.1:8080",
            "--status-addr",
            "127.0.0.1:8081",
            "--status-interval-sec",
            "10",
            "--cluster-token",
            "tok",
            "--sampling-rate",
            "0.25",
            "--deterministic-seed",
            "42",
            "--trial-division-limit",
            "500",
            "--proof-mode",
            "axiomatic",
            "--sidecar-path",
            "sidecar.jsonl",
            "--heartbeat-timeout-sec",
            "60",
            "--heartbeat-interval-sec",
            "15",
            "--drain-timeout-sec",
            "45",
            "--signing-key-path",
            "key.pem",
            "--enable-trace",
            "false",
            "--export-components",
            "true",
            "--threads",
            "4",
            "--checkpoint-path",
            "ckpt.json",
            "--checkpoint-interval-sec",
            "45",
            "--no-resume",
            "--allow-unverified-gpu",
        ])
        .expect("CLI flags should parse");

        let map = cli.into_cli_map();
        assert_eq!(
            map.get("--target-min-log10").map(String::as_str),
            Some("10")
        );
        assert_eq!(
            map.get("--target-max-log10").map(String::as_str),
            Some("12")
        );
        assert_eq!(map.get("--sieve-limit").map(String::as_str), Some("200"));
        assert_eq!(map.get("--max-exponent").map(String::as_str), Some("6"));
        assert_eq!(
            map.get("--prefix-stop").map(String::as_str),
            Some("1000000")
        );
        assert_eq!(
            map.get("--proof-manifest").map(String::as_str),
            Some("proof_manifest.json")
        );
        assert_eq!(map.get("--mode").map(String::as_str), Some("controller"));
        assert_eq!(
            map.get("--controller-addr").map(String::as_str),
            Some("127.0.0.1:8080")
        );
        assert_eq!(
            map.get("--status-addr").map(String::as_str),
            Some("127.0.0.1:8081")
        );
        assert_eq!(
            map.get("--status-interval-sec").map(String::as_str),
            Some("10")
        );
        assert_eq!(map.get("--cluster-token").map(String::as_str), Some("tok"));
        assert_eq!(map.get("--sampling-rate").map(String::as_str), Some("0.25"));
        assert_eq!(
            map.get("--deterministic-seed").map(String::as_str),
            Some("42")
        );
        assert_eq!(
            map.get("--trial-division-limit").map(String::as_str),
            Some("500")
        );
        assert_eq!(
            map.get("--proof-mode").map(String::as_str),
            Some("axiomatic")
        );
        assert_eq!(
            map.get("--sidecar-path").map(String::as_str),
            Some("sidecar.jsonl")
        );
        assert_eq!(
            map.get("--heartbeat-timeout-sec").map(String::as_str),
            Some("60")
        );
        assert_eq!(
            map.get("--heartbeat-interval-sec").map(String::as_str),
            Some("15")
        );
        assert_eq!(
            map.get("--drain-timeout-sec").map(String::as_str),
            Some("45")
        );
        assert_eq!(
            map.get("--signing-key-path").map(String::as_str),
            Some("key.pem")
        );
        assert_eq!(map.get("--enable-trace").map(String::as_str), Some("false"));
        assert_eq!(
            map.get("--export-components").map(String::as_str),
            Some("true")
        );
        assert_eq!(map.get("--threads").map(String::as_str), Some("4"));
        assert_eq!(
            map.get("--checkpoint-path").map(String::as_str),
            Some("ckpt.json")
        );
        assert_eq!(
            map.get("--checkpoint-interval-sec").map(String::as_str),
            Some("45")
        );
        assert_eq!(map.get("--no-resume").map(String::as_str), Some("true"));

        // Verify exclusive and mutually exclusive flags individually
        let verify_cli =
            EngineCli::try_parse_from(["ualbf_engine", "--verify-sidecar", "verify.jsonl"])
                .expect("--verify-sidecar alone should parse");
        let verify_map = verify_cli.into_cli_map();
        assert_eq!(
            verify_map.get("--verify-sidecar").map(String::as_str),
            Some("verify.jsonl")
        );

        let inspect_cli =
            EngineCli::try_parse_from(["ualbf_engine", "--inspect-checkpoint", "checkpoint.json"])
                .expect("--inspect-checkpoint alone should parse");
        let inspect_map = inspect_cli.into_cli_map();
        assert_eq!(
            inspect_map.get("--inspect-checkpoint").map(String::as_str),
            Some("checkpoint.json")
        );

        let ephemeral_cli =
            EngineCli::try_parse_from(["ualbf_engine", "--allow-ephemeral-signing-key"])
                .expect("--allow-ephemeral-signing-key alone should parse");
        assert_eq!(
            ephemeral_cli
                .into_cli_map()
                .get("--allow-ephemeral-signing-key")
                .map(String::as_str),
            Some("true")
        );

        let skip_cert_cli = EngineCli::try_parse_from(["ualbf_engine", "--skip-cert"])
            .expect("--skip-cert alone should parse");
        assert_eq!(
            skip_cert_cli
                .into_cli_map()
                .get("--skip-cert")
                .map(String::as_str),
            Some("true")
        );
    }

    #[test]
    fn test_engine_cli_pure_proofs_shorthand_overrides_proof_mode() {
        let cli = EngineCli::try_parse_from(["ualbf_engine", "--pure-proofs"])
            .expect("pure-proofs shorthand should parse");
        let map = cli.into_cli_map();
        assert_eq!(map.get("--proof-mode").map(String::as_str), Some("pure"));
    }

    #[test]
    fn test_engine_cli_conflict_and_exclusivity_rules() {
        let proof_conflict = EngineCli::try_parse_from([
            "ualbf_engine",
            "--proof-mode",
            "axiomatic",
            "--pure-proofs",
        ])
        .unwrap_err();
        assert_eq!(
            proof_conflict.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        let key_vs_skip = EngineCli::try_parse_from([
            "ualbf_engine",
            "--signing-key-path",
            "key.pem",
            "--skip-cert",
        ])
        .unwrap_err();
        assert_eq!(key_vs_skip.kind(), clap::error::ErrorKind::ArgumentConflict);

        let key_vs_ephemeral = EngineCli::try_parse_from([
            "ualbf_engine",
            "--signing-key-path",
            "key.pem",
            "--allow-ephemeral-signing-key",
        ])
        .unwrap_err();
        assert_eq!(
            key_vs_ephemeral.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        let ephemeral_vs_skip = EngineCli::try_parse_from([
            "ualbf_engine",
            "--allow-ephemeral-signing-key",
            "--skip-cert",
        ])
        .unwrap_err();
        assert_eq!(
            ephemeral_vs_skip.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        let verify_sidecar_exclusive = EngineCli::try_parse_from([
            "ualbf_engine",
            "--verify-sidecar",
            "sidecar.jsonl",
            "--threads",
            "4",
        ])
        .unwrap_err();
        assert_eq!(
            verify_sidecar_exclusive.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        let inspect_checkpoint_exclusive = EngineCli::try_parse_from([
            "ualbf_engine",
            "--inspect-checkpoint",
            "checkpoint.json",
            "--threads",
            "4",
        ])
        .unwrap_err();
        assert_eq!(
            inspect_checkpoint_exclusive.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        // Negative sampling rate is accepted by clap so policy.rs can return BoundOutOfRange
        let neg_rate = EngineCli::try_parse_from(["ualbf_engine", "--sampling-rate", "-0.1"])
            .expect("negative sampling rate should parse for policy range validation");
        assert_eq!(neg_rate.sampling_rate, Some(-0.1));
    }

    #[test]
    fn test_engine_cli_config_and_dry_run_flags() {
        let cli = EngineCli::try_parse_from([
            "ualbf_engine",
            "--config",
            "run.json",
            "--dry-run",
            "--threads",
            "2",
        ])
        .expect("--config and --dry-run should parse together");
        assert_eq!(cli.config.as_deref(), Some("run.json"));
        assert!(cli.dry_run);
        let map = cli.into_cli_map();
        assert_eq!(map.get("--config").map(String::as_str), Some("run.json"));
        assert_eq!(map.get("--dry-run").map(String::as_str), Some("true"));
        assert_eq!(map.get("--threads").map(String::as_str), Some("2"));

        let verify_with_dry_run = EngineCli::try_parse_from([
            "ualbf_engine",
            "--verify-sidecar",
            "sidecar.jsonl",
            "--dry-run",
        ])
        .unwrap_err();
        assert_eq!(
            verify_with_dry_run.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        let emit_with_config = EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-proof-tree",
            "1000",
            "out.json",
            "--config",
            "run.json",
        ])
        .unwrap_err();
        assert_eq!(
            emit_with_config.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        let inspect_with_config = EngineCli::try_parse_from([
            "ualbf_engine",
            "--inspect-checkpoint",
            "checkpoint.json",
            "--config",
            "run.json",
        ])
        .unwrap_err();
        assert_eq!(
            inspect_with_config.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );

        let inspect_with_dry_run = EngineCli::try_parse_from([
            "ualbf_engine",
            "--inspect-checkpoint",
            "checkpoint.json",
            "--dry-run",
        ])
        .unwrap_err();
        assert_eq!(
            inspect_with_dry_run.kind(),
            clap::error::ErrorKind::ArgumentConflict
        );
    }

    #[test]
    fn test_no_resume_help_text_covers_standalone_and_controller() {
        use clap::CommandFactory;
        let mut cmd = EngineCli::command();
        let help = cmd.render_long_help().to_string();
        assert!(
            help.contains("standalone or controller checkpoint"),
            "Expected --no-resume help text to document standalone and controller checkpoints, got:\n{}",
            help
        );
    }

    #[test]
    fn test_no_resume_optional_bool_parsing() {
        let omitted =
            EngineCli::try_parse_from(["ualbf_engine"]).expect("omitted --no-resume should parse");
        assert_eq!(omitted.no_resume, None);
        assert!(!omitted.into_cli_map().contains_key("--no-resume"));

        let bare = EngineCli::try_parse_from(["ualbf_engine", "--no-resume"])
            .expect("bare --no-resume should parse as true");
        assert_eq!(bare.no_resume, Some(true));
        assert_eq!(
            bare.into_cli_map().get("--no-resume").map(String::as_str),
            Some("true")
        );

        let eq_false = EngineCli::try_parse_from(["ualbf_engine", "--no-resume=false"])
            .expect("--no-resume=false should parse");
        assert_eq!(eq_false.no_resume, Some(false));
        assert_eq!(
            eq_false
                .into_cli_map()
                .get("--no-resume")
                .map(String::as_str),
            Some("false")
        );

        let sep_false = EngineCli::try_parse_from(["ualbf_engine", "--no-resume", "false"])
            .expect("--no-resume false should parse");
        assert_eq!(sep_false.no_resume, Some(false));
        assert_eq!(
            sep_false
                .into_cli_map()
                .get("--no-resume")
                .map(String::as_str),
            Some("false")
        );

        let eq_true = EngineCli::try_parse_from(["ualbf_engine", "--no-resume=true"])
            .expect("--no-resume=true should parse");
        assert_eq!(eq_true.no_resume, Some(true));
        assert_eq!(
            eq_true
                .into_cli_map()
                .get("--no-resume")
                .map(String::as_str),
            Some("true")
        );
    }

    #[test]
    fn test_emit_proof_tree_bundle_flags_and_conflicts() {
        let cli = EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-proof-tree-bundle",
            "10000",
            "out_dir",
            "--shard-depth",
            "3",
            "--threads",
            "4",
        ])
        .expect("--emit-proof-tree-bundle with --shard-depth and --threads should parse");
        assert_eq!(
            cli.emit_proof_tree_bundle,
            Some(vec!["10000".to_string(), "out_dir".to_string()])
        );
        assert_eq!(cli.shard_depth, Some(3));
        assert_eq!(cli.threads, Some(4));

        // --shard-depth requires --emit-proof-tree-bundle
        let orphan_depth = EngineCli::try_parse_from(["ualbf_engine", "--shard-depth", "2"]);
        assert!(orphan_depth.is_err());

        // --emit-proof-tree-bundle conflicts with --emit-proof-tree
        let conflict = EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-proof-tree-bundle",
            "10000",
            "out_dir",
            "--emit-proof-tree",
            "1000",
            "out.json",
        ]);
        assert!(conflict.is_err());

        // --emit-lean-cert parses with --shard-depth and conflicts with --emit-proof-tree-bundle
        let lean_cli = EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-lean-cert",
            "10000000000",
            "lean4-proofs/UALBF/Certificate",
            "--shard-depth",
            "4",
        ])
        .expect("--emit-lean-cert with --shard-depth should parse");
        assert_eq!(
            lean_cli.emit_lean_cert,
            Some(vec![
                "10000000000".to_string(),
                "lean4-proofs/UALBF/Certificate".to_string()
            ])
        );
        assert_eq!(lean_cli.shard_depth, Some(4));

        let lean_conflict = EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-lean-cert",
            "10000",
            "lean_dir",
            "--emit-proof-tree-bundle",
            "10000",
            "bundle_dir",
        ]);
        assert!(lean_conflict.is_err());

        // --emit-omega-cert parses with --shard-depth, --max-shard-nodes, and --coprime-3
        let omega_cli = EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-omega-cert",
            "7",
            "lean4-proofs/UALBF/QPN",
            "--shard-depth",
            "3",
            "--max-shard-nodes",
            "48",
            "--coprime-3",
            "--threads",
            "2",
        ])
        .expect("--emit-omega-cert with sharding flags should parse");
        assert_eq!(
            omega_cli.emit_omega_cert,
            Some(vec!["7".to_string(), "lean4-proofs/UALBF/QPN".to_string()])
        );
        assert_eq!(omega_cli.shard_depth, Some(3));
        assert_eq!(omega_cli.max_shard_nodes, Some(48));
        assert!(omega_cli.coprime_3);
        assert_eq!(omega_cli.threads, Some(2));

        // --coprime-3 and --max-shard-nodes require --emit-omega-cert
        assert!(EngineCli::try_parse_from(["ualbf_engine", "--coprime-3"]).is_err());
        assert!(EngineCli::try_parse_from(["ualbf_engine", "--max-shard-nodes", "32"]).is_err());

        // --emit-omega-cert conflicts with --emit-lean-cert
        assert!(EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-omega-cert",
            "7",
            "out_omega",
            "--emit-lean-cert",
            "10000",
            "out_lean",
        ])
        .is_err());
    }

    #[test]
    fn test_init_config_flag_parsing_and_conflicts() {
        let stdout_default = EngineCli::try_parse_from(["ualbf_engine", "--init-config"])
            .expect("--init-config without value should default to stdout '-'");
        assert_eq!(stdout_default.init_config.as_deref(), Some("-"));
        assert_eq!(stdout_default.mode, None);

        let explicit_stdout = EngineCli::try_parse_from(["ualbf_engine", "--init-config", "-"])
            .expect("--init-config - should parse");
        assert_eq!(explicit_stdout.init_config.as_deref(), Some("-"));

        let stdout_with_mode =
            EngineCli::try_parse_from(["ualbf_engine", "--init-config", "--mode", "controller"])
                .expect("--init-config with --mode should parse");
        assert_eq!(stdout_with_mode.init_config.as_deref(), Some("-"));
        assert_eq!(stdout_with_mode.mode, Some(EngineModeArg::Controller));

        let file_with_mode = EngineCli::try_parse_from([
            "ualbf_engine",
            "--init-config",
            "worker.json",
            "--mode",
            "worker",
        ])
        .expect("--init-config <PATH> with --mode should parse");
        assert_eq!(file_with_mode.init_config.as_deref(), Some("worker.json"));
        assert_eq!(file_with_mode.mode, Some(EngineModeArg::Worker));

        for conflicting_args in [
            vec!["ualbf_engine", "--init-config", "--config", "run.json"],
            vec!["ualbf_engine", "--init-config", "--dry-run"],
            vec![
                "ualbf_engine",
                "--init-config",
                "--verify-sidecar",
                "sidecar.log",
            ],
            vec![
                "ualbf_engine",
                "--init-config",
                "--inspect-checkpoint",
                "checkpoint.json",
            ],
            vec![
                "ualbf_engine",
                "--init-config",
                "--emit-proof-tree",
                "1000",
                "out.json",
            ],
            vec![
                "ualbf_engine",
                "--init-config",
                "--emit-proof-tree-bundle",
                "1000",
                "out_dir",
            ],
            vec![
                "ualbf_engine",
                "--init-config",
                "--emit-lean-cert",
                "1000",
                "lean_dir",
            ],
            vec![
                "ualbf_engine",
                "--init-config",
                "--emit-omega-cert",
                "7",
                "omega_dir",
            ],
        ] {
            let err = EngineCli::try_parse_from(conflicting_args.clone()).unwrap_err();
            assert_eq!(
                err.kind(),
                clap::error::ErrorKind::ArgumentConflict,
                "Expected ArgumentConflict for {:?}",
                conflicting_args
            );
        }
    }

    #[test]
    fn test_emit_omega_cert_help_documents_supported_range() {
        use clap::CommandFactory;
        let mut cmd = EngineCli::command();
        let help = cmd.render_long_help().to_string();
        assert!(
            help.contains("1..=15"),
            "Expected --emit-omega-cert help text to document 1..=15 range, got:\n{}",
            help
        );
    }

    #[test]
    fn test_sharded_emit_conflicts_with_all_non_allowlisted_flags() {
        use clap::CommandFactory;
        use std::collections::BTreeSet;

        const ALLOWED_COMPANIONS: &[&str] = &[
            "threads",
            "shard_depth",
            "coprime_3",
            "isolate_fermat_high_exp",
            "max_shard_nodes",
            "max_shard_bytes",
        ];
        const SHARDED_EMIT_MODES: &[&str] = &[
            "emit_proof_tree_bundle",
            "emit_lean_cert",
            "emit_omega_cert",
        ];
        const STANDALONE_EXCLUSIVE_MODES: &[&str] = &[
            "init_config",
            "inspect_checkpoint",
            "verify_sidecar",
            "emit_proof_tree",
        ];

        let mut cmd = EngineCli::command();
        cmd.build();
        let search_group_args: BTreeSet<&str> = cmd
            .get_groups()
            .find(|g| g.get_id() == "search_flags")
            .expect("search_flags ArgGroup must exist")
            .get_args()
            .map(|id| id.as_str())
            .collect();

        // Introspection guard: every EngineCli argument must be explicitly classified
        // so future flags cannot silently bypass the search_flags conflict group.
        for arg in cmd.get_arguments() {
            let id = arg.get_id().as_str();
            if id == "help" || id == "version" {
                continue;
            }
            let is_classified = ALLOWED_COMPANIONS.contains(&id)
                || SHARDED_EMIT_MODES.contains(&id)
                || STANDALONE_EXCLUSIVE_MODES.contains(&id)
                || search_group_args.contains(id);
            assert!(
                is_classified,
                "Flag '{}' is not in search_flags, sharded_emit, standalone modes, or the sharded-emit companion allowlist; add `group = \"search_flags\"` or update the allowlist",
                id
            );
        }

        // Sample CLI tokens for every non-allowlisted flag in EngineCli
        let conflicting_flag_samples: &[(&str, &[&str])] = &[
            ("config", &["--config", "run.json"]),
            ("init_config", &["--init-config"]),
            ("dry_run", &["--dry-run"]),
            ("target_min_log10", &["--target-min-log10", "10"]),
            ("target_max_log10", &["--target-max-log10", "12"]),
            ("sieve_limit", &["--sieve-limit", "200"]),
            ("max_exponent", &["--max-exponent", "6"]),
            ("prefix_stop", &["--prefix-stop", "1000"]),
            ("proof_manifest", &["--proof-manifest", "manifest.json"]),
            ("mode", &["--mode", "controller"]),
            ("controller_addr", &["--controller-addr", "127.0.0.1:8080"]),
            ("status_addr", &["--status-addr", "127.0.0.1:8081"]),
            ("status_interval_sec", &["--status-interval-sec", "10"]),
            ("inspect_checkpoint", &["--inspect-checkpoint", "ckpt.json"]),
            ("cluster_token", &["--cluster-token", "tok"]),
            ("sampling_rate", &["--sampling-rate", "0.25"]),
            ("deterministic_seed", &["--deterministic-seed", "42"]),
            ("trial_division_limit", &["--trial-division-limit", "500"]),
            ("proof_mode", &["--proof-mode", "pure"]),
            ("pure_proofs", &["--pure-proofs"]),
            ("sidecar_path", &["--sidecar-path", "sidecar.jsonl"]),
            ("heartbeat_timeout_sec", &["--heartbeat-timeout-sec", "60"]),
            (
                "heartbeat_interval_sec",
                &["--heartbeat-interval-sec", "15"],
            ),
            ("drain_timeout_sec", &["--drain-timeout-sec", "45"]),
            ("verify_sidecar", &["--verify-sidecar", "sidecar.jsonl"]),
            ("signing_key_path", &["--signing-key-path", "key.pem"]),
            (
                "allow_ephemeral_signing_key",
                &["--allow-ephemeral-signing-key"],
            ),
            ("skip_cert", &["--skip-cert"]),
            ("enable_trace", &["--enable-trace"]),
            ("export_components", &["--export-components"]),
            ("checkpoint_path", &["--checkpoint-path", "ckpt.json"]),
            (
                "checkpoint_interval_sec",
                &["--checkpoint-interval-sec", "30"],
            ),
            ("no_resume", &["--no-resume"]),
            ("allow_unverified_gpu", &["--allow-unverified-gpu"]),
            (
                "emit_proof_tree",
                &["--emit-proof-tree", "1000", "out.json"],
            ),
            (
                "proof_tree_bundle_dir",
                &["--proof-tree-bundle-dir", "bundle_out"],
            ),
        ];

        let sampled_ids: BTreeSet<&str> =
            conflicting_flag_samples.iter().map(|(id, _)| *id).collect();
        for arg in cmd.get_arguments() {
            let id = arg.get_id().as_str();
            if id == "help"
                || id == "version"
                || ALLOWED_COMPANIONS.contains(&id)
                || SHARDED_EMIT_MODES.contains(&id)
            {
                continue;
            }
            assert!(
                sampled_ids.contains(id),
                "Non-allowlisted flag '{}' is missing from conflicting_flag_samples",
                id
            );
        }

        let sharded_invocations: &[&[&str]] = &[
            &[
                "ualbf_engine",
                "--emit-proof-tree-bundle",
                "10000",
                "out_dir",
            ],
            &["ualbf_engine", "--emit-lean-cert", "10000", "out_dir"],
            &["ualbf_engine", "--emit-omega-cert", "7", "out_dir"],
        ];

        for base_args in sharded_invocations {
            for (flag_id, flag_tokens) in conflicting_flag_samples {
                let mut argv: Vec<&str> = Vec::with_capacity(base_args.len() + flag_tokens.len());
                argv.extend_from_slice(base_args);
                argv.extend_from_slice(flag_tokens);
                let err = EngineCli::try_parse_from(argv.clone()).unwrap_err();
                assert_eq!(
                    err.kind(),
                    clap::error::ErrorKind::ArgumentConflict,
                    "Expected ArgumentConflict for flag '{}' in {:?}",
                    flag_id,
                    argv
                );
            }
        }
    }
}
