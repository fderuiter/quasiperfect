//! Configuration, error, manifest, and summary types for omega certificate emission.

use super::model::OmegaEntry;
use super::{
    DEFAULT_OMEGA_MAX_RECURSION_DEPTH, DEFAULT_OMEGA_MAX_SHARD_NODES,
    DEFAULT_OMEGA_PARALLEL_MAX_DEPTH, DEFAULT_OMEGA_PARALLEL_MIN_BRANCH_WIDTH,
    DEFAULT_OMEGA_SHARD_DEPTH,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::PathBuf;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OmegaCertError {
    InvalidConfig(String),
    SearchExhausted(String),
    SelfVerificationFailed(String),
    Interrupted,
    IoError(String),
}

impl std::fmt::Display for OmegaCertError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OmegaCertError::InvalidConfig(msg) => write!(f, "invalid omega-cert config: {}", msg),
            OmegaCertError::SearchExhausted(msg) => {
                write!(f, "omega-cert search could not close branch: {}", msg)
            }
            OmegaCertError::SelfVerificationFailed(msg) => {
                write!(f, "generated certificate failed verifier mirror: {}", msg)
            }
            OmegaCertError::Interrupted => write!(f, "omega-cert emission interrupted by signal"),
            OmegaCertError::IoError(msg) => write!(f, "omega-cert I/O error: {}", msg),
        }
    }
}

impl std::error::Error for OmegaCertError {}

#[derive(Clone, Debug)]
pub struct OmegaSearchConfig {
    /// Target `ω(N) ≤ omega_max` to refute (proving `ω(N) ≥ omega_max + 1`).
    /// Default is `7` (refuting `3 ∣ N, ω(N) ≤ 7` to prove `ω(N) ≥ 8`).
    pub omega_max: usize,
    /// If `true`, assumes `3 ∣ N` (initial state `[{p: 3, e: 4, fixed: false}], lastP = 3, rem = omega_max - 1`).
    /// If `false`, assumes `gcd(N, 3) = 1` (initial state `[], lastP = 3, rem = omega_max`).
    pub div3: bool,
    /// Skeleton split depth before handing off to parallel shards.
    pub shard_depth: usize,
    /// Maximum AST nodes packed into a single emitted Lean 4 shard module.
    pub max_shard_nodes: usize,
    /// Maximum `[lo, hi]` interval span attempted directly by `LastPrimeRange` before splitting.
    pub max_last_prime_span: u64,
    /// Maximum `[lo, hi]` interval span attempted by `P5Sweep` before splitting.
    pub max_p5_sweep_span: u64,
    /// Maximum number of primes in a single `BranchNext` before splitting an unfixed entry.
    pub max_branch_primes: usize,
    /// Maximum even exponent considered when lifting a prime power.
    pub max_exp: u32,
    /// Maximum recursion depth allowed inside `build_omega_cert_inner`.
    pub max_recursion_depth: usize,
    /// Maximum recursion depth at which nested Rayon work-stealing spawns parallel tasks.
    pub parallel_max_depth: usize,
    /// Minimum child-list width for spawning parallel iterators inside `build_omega_cert_inner`.
    pub parallel_min_branch_width: usize,
    /// Optional Lean module prefix override (defaults to `Div3Omega8Cert` for `div3=true, omega_max=7`).
    pub module_prefix: Option<String>,
    /// Whether to emit SHA-256-indexed JSON bundle files alongside Lean 4 shard modules.
    pub emit_json_bundle: bool,
}

impl Default for OmegaSearchConfig {
    fn default() -> Self {
        Self {
            omega_max: 7,
            div3: true,
            shard_depth: DEFAULT_OMEGA_SHARD_DEPTH,
            max_shard_nodes: DEFAULT_OMEGA_MAX_SHARD_NODES,
            max_last_prime_span: 512,
            max_p5_sweep_span: 131_072,
            max_branch_primes: 80,
            max_exp: 60,
            max_recursion_depth: DEFAULT_OMEGA_MAX_RECURSION_DEPTH,
            parallel_max_depth: DEFAULT_OMEGA_PARALLEL_MAX_DEPTH,
            parallel_min_branch_width: DEFAULT_OMEGA_PARALLEL_MIN_BRANCH_WIDTH,
            module_prefix: None,
            emit_json_bundle: true,
        }
    }
}

impl OmegaSearchConfig {
    /// Deterministic SHA-256 fingerprint of search parameters that affect frontier structure
    /// and certificate generation (`omega_max`, `div3`, `shard_depth`, `max_exp`, `max_branch_primes`).
    pub fn checkpoint_fingerprint(&self) -> String {
        let canonical = format!(
            "omega_max={};div3={};shard_depth={};max_exp={};max_branch_primes={}",
            self.omega_max, self.div3, self.shard_depth, self.max_exp, self.max_branch_primes
        );
        hex::encode(Sha256::digest(canonical.as_bytes()))
    }

    pub fn resolved_module_prefix(&self) -> String {
        if let Some(ref custom) = self.module_prefix {
            return custom.clone();
        }
        if self.div3 {
            format!("Div3Omega{}Cert", self.omega_max + 1)
        } else {
            format!("Coprime3Omega{}Cert", self.omega_max + 1)
        }
    }

    pub fn initial_state(&self) -> (Vec<OmegaEntry>, u64, usize) {
        if self.div3 {
            (
                vec![OmegaEntry {
                    p: 3,
                    e: 4,
                    fixed: false,
                }],
                3,
                self.omega_max.saturating_sub(1),
            )
        } else {
            (Vec::new(), 3, self.omega_max)
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaShardManifestEntry {
    pub shard_id: String,
    pub module_name: String,
    pub lean_file: String,
    pub lean_sha256: String,
    pub json_file: Option<String>,
    pub json_sha256: Option<String>,
    pub subcert_count: usize,
    pub node_count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaBundleManifest {
    pub schema_version: u32,
    pub verifier_core: String,
    pub omega_max: usize,
    pub div3: bool,
    pub namespace: String,
    pub module_prefix: String,
    pub assembly_file: String,
    pub assembly_sha256: String,
    pub total_shards: usize,
    pub total_subcerts: usize,
    pub total_nodes: usize,
    pub root_fuel: usize,
    pub shards: Vec<OmegaShardManifestEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OmegaCertSummary {
    pub omega_max: usize,
    pub div3: bool,
    pub namespace: String,
    pub module_prefix: String,
    pub shard_count: usize,
    pub subcert_count: usize,
    pub total_nodes: usize,
    pub root_fuel: usize,
    pub assembly_path: PathBuf,
    pub manifest_path: Option<PathBuf>,
    pub shard_paths: Vec<PathBuf>,
}
