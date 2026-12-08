pub mod backbone;
pub mod cdg;
pub mod events;
pub mod ffi_boundary;
use crate::types::UintExt;
use clap::{Parser, ValueEnum};
pub mod obstruction;
#[cfg(feature = "signing")]
use ed25519_dalek::{Signer, SigningKey};
#[cfg(feature = "signing")]
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs;

mod dfs_tree;
mod lean_ffi;
// Constants shared with Verus proofs and bounds_manifest.json.
#[allow(dead_code)]
mod manifest_constants;
pub mod math;
mod profile;
pub mod pruning_dispatch;
pub mod residue;
pub mod trace;
// vstd::prelude::* is required by Verus ghost verification.
#[allow(unused_imports)]
pub mod verus_proofs;

mod distributed;
mod math_utils;
mod policy;
mod raycast;
// Auto-generated from schema_manifest.json.
#[allow(dead_code, unused_imports, clippy::clone_on_copy)]
mod schema_generated;
mod sieve;
pub mod state;
mod types;
// Proc-macro generates multi-argument pruning bound functions from bounds_manifest.json.
#[allow(clippy::too_many_arguments)]
mod universal_bounds;

#[cfg(feature = "lattice")]
pub mod lattice;
use crate::types::Uint;

#[derive(Deserialize, Debug)]
struct Theorem {
    name: String,
    file: String,
    status: String,
    checksum: String,
}

#[derive(Deserialize, Debug)]
struct GhostBinding {
    lean_theorem: String,
    theorem_hash: String,
}

#[derive(Deserialize, Debug)]
struct Manifest {
    theorems: Vec<Theorem>,
    verus_hashes: std::collections::HashMap<String, String>,
    ghost_pruning_bindings: Option<std::collections::HashMap<String, GhostBinding>>,
    bounds_manifest_hash: String,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct VerificationProfile {
    pub sampling_rate: f64,
    pub deterministic_seed: u64,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
struct SearchTelemetry {
    target_min_log10: u32,
    target_max_log10: u32,
    sieve_limit: usize,
    max_exponent: u32,
    prefix_stop: u64,
    total_branches_searched: usize,
    abundance_pruned: usize,
    raycast_pruned: usize,
    boundary_pruned: usize,
    phase1_retained: usize,
    phase1_pruned: usize,
    phase1_trial_only: usize,
    phase1_ecm_fallback: usize,
    phase1_execution_time_ms: u128,
    search_space_density: f64,
    math_interruptions: usize,
    phase2_execution_time_ms: u128,
    total_execution_time_ms: u128,
    baseline_min_prime_factors: usize,
    prasad_sunitha_bound: usize,
    trace_hash: String,
    #[serde(alias = "sidecar_log_digest")]
    sidecar_hash: String,
    factorization_depth: u32,
    bounds_exceeded: bool,
    pub explored_ranges: Vec<crate::distributed::RangeWorkUnit>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verification_profile: Option<VerificationProfile>,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Deserialize, Debug, Clone)]
struct Citation {
    author: String,
    year: String,
    title: String,
    identifier: String,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
struct CertificateCitations {
    target_min_log10: Option<Citation>,
    baseline_min_prime_factors: Option<Citation>,
    prasad_sunitha_bound: Option<Citation>,
    euler_ceiling: Option<Citation>,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Deserialize, Debug, Clone)]
struct ConjectureMetadata {
    pub conditional: bool,
    pub conjecture_name: String,
    pub conjectural_max_log10_ceiling: u32,
}

#[cfg_attr(not(feature = "signing"), allow(dead_code))]
#[derive(Serialize, Debug)]
struct Certificate {
    manifest_hash: String,
    verified_logic_hash: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    verified_extension_hash: Option<String>,
    pub is_conditional: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conjecture: Option<ConjectureMetadata>,
    telemetry: SearchTelemetry,
    citations: CertificateCitations,
    signature: String,
    public_key: String,
    engine_version: String,
    commit_hash: String,
    verification_mode: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lattice_witnesses: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu_witnesses: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compositeness_witnesses: Option<serde_json::Value>,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct WorkerTaskReceipt {
    pub node_id: u32,
    pub mode: String,
    pub status: String,
    pub target_min_log10: u32,
    pub target_max_log10: u32,
    pub total_branches_searched: usize,
    pub abundance_pruned: usize,
    pub raycast_pruned: usize,
    pub boundary_pruned: usize,
    pub math_interruptions: usize,
    pub phase2_execution_time_ms: u128,
    pub explored_ranges: Vec<crate::distributed::RangeWorkUnit>,
}

pub fn validate_suffix_bounds_sequence(suffix_abundance: &[u128]) -> Result<(), String> {
    let expected_k0 = 1u128 << 64;
    if suffix_abundance.is_empty() {
        return Err(
            "FATAL: Loaded bounds sequence is empty! Boundary value verification cannot proceed."
                .to_string(),
        );
    }

    if suffix_abundance[0] != expected_k0 {
        return Err(format!(
            "FATAL: Initial boundary value does not match the expected core model fixed-point limit!\n\
             Expected (expected_k0): {}\n\
             Actual: {}",
            expected_k0, suffix_abundance[0]
        ));
    }

    if suffix_abundance.len() > 1 {
        let expected_k1 = (1u128 << 64) * 3 / 2;
        if suffix_abundance[1] != expected_k1 {
            return Err(format!(
                "FATAL: Boundary value suffix_abundance[1] does not match the expected core model fixed-point limit!\n\
                 Expected (expected_k1): {}\n\
                 Actual: {}",
                expected_k1, suffix_abundance[1]
            ));
        }
    }

    for k in 1..suffix_abundance.len() {
        if suffix_abundance[k] < suffix_abundance[k - 1] {
            return Err(format!(
                "FATAL: Monotonicity violation detected in FFI bounds sequence!\n\
                 suffix_abundance[{}] ({}) is less than suffix_abundance[{}] ({})",
                k,
                suffix_abundance[k],
                k - 1,
                suffix_abundance[k - 1]
            ));
        }
    }

    Ok(())
}

/// Program entry point that runs the full UALBF engine, performs the verified search,
/// and optionally emits a signed formal certificate.
///
/// This is the program entry point. It performs the following high-level actions:
/// - Loads and hashes a proof manifest and verifies no theorems are marked `sorry` or `axiom`.
/// - Computes a SHA-256 hash over the engine's verified search logic source files (including FFI bridge files).
/// - Initializes the Lean runtime and configures Rayon worker thread initialization.
/// - Reads configurable search parameters from environment variables and enforces certificate bounds.
/// - Runs phase-1 sieving and precomputations, then executes the phase-2 search in the selected mode.
/// - If standard bounds are used, signs and writes a JSON certificate containing telemetry and cryptographic metadata.
///
/// The function aborts if the manifest contains incomplete theorems (`"sorry"` or
/// `"axiom"`). Network modes (`controller` / `worker`) run the distributed protocol
/// and exit the process after completion; standalone mode runs the local fused search.
///
/// # Examples
///
/// ```no_run
/// // Run the compiled binary after placing a valid `proof_manifest.json` in the
/// // working directory:
/// // UALBF_PROOF_MANIFEST=proof_manifest.json UALBF_MODE=standalone ./ualbf_engine
/// ```
fn find_lean_file(thm_file: &str, manifest_path: &str) -> Option<std::path::PathBuf> {
    use std::path::{Path, PathBuf};

    let candidates = [
        Path::new("lean4-proofs").join(thm_file),
        PathBuf::from(thm_file),
        if let Some(parent) = Path::new(manifest_path).parent() {
            parent.join("lean4-proofs").join(thm_file)
        } else {
            PathBuf::new()
        },
        if let Some(parent) = Path::new(manifest_path).parent() {
            parent.join(thm_file)
        } else {
            PathBuf::new()
        },
        Path::new("../lean4-proofs").join(thm_file),
    ];

    for cand in candidates {
        if cand.as_os_str().is_empty() {
            continue;
        }
        if cand.exists() && cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn sha256_digest_file(path: &std::path::Path) -> std::io::Result<String> {
    use sha2::{Digest, Sha256};
    use std::fs::File;
    use std::io::Read;

    let mut file = File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buffer = vec![0; 4096];
    loop {
        let count = file.read(&mut buffer)?;
        if count == 0 {
            break;
        }
        hasher.update(&buffer[..count]);
    }
    Ok(hex::encode(hasher.finalize()))
}

fn spawn_stdout_reporter() -> (
    crossbeam_channel::Sender<crate::events::SearchEvent>,
    std::thread::JoinHandle<()>,
) {
    let (tx, rx) = crossbeam_channel::unbounded::<crate::events::SearchEvent>();
    let handle = std::thread::spawn(move || {
        use std::io::Write;
        let stdout = std::io::stdout();
        while let Ok(event) = rx.recv() {
            if let Ok(json) = serde_json::to_string(&event) {
                let mut lock = stdout.lock();
                let _ = writeln!(lock, "{}", json);
                let _ = lock.flush();
            }
        }
    });
    (tx, handle)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum EngineModeArg {
    Standalone,
    Controller,
    Worker,
}

impl EngineModeArg {
    fn as_str(self) -> &'static str {
        match self {
            Self::Standalone => "standalone",
            Self::Controller => "controller",
            Self::Worker => "worker",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum ProofModeArg {
    Axiomatic,
    Pure,
}

impl ProofModeArg {
    fn as_str(self) -> &'static str {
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
    about = "UALBF quasiperfect number search and formal certification engine"
)]
struct EngineCli {
    /// Lower bound log10 exponent for N (env: UALBF_TARGET_MIN_LOG10)
    #[arg(long = "target-min-log10")]
    target_min_log10: Option<u32>,

    /// Upper bound log10 exponent for N (env: UALBF_TARGET_MAX_LOG10)
    #[arg(long = "target-max-log10")]
    target_max_log10: Option<u32>,

    /// Number of primes evaluated in Phase 1 sieve (env: UALBF_SIEVE_LIMIT)
    #[arg(long = "sieve-limit")]
    sieve_limit: Option<usize>,

    /// Maximum prime-power exponent considered (env: UALBF_MAX_EXPONENT)
    #[arg(long = "max-exponent")]
    max_exponent: Option<u32>,

    /// Prefix stop threshold for Phase 2 DFS (env: UALBF_PREFIX_STOP_THRESHOLD)
    #[arg(long = "prefix-stop")]
    prefix_stop: Option<u64>,

    /// Path to proof_manifest.json (env: UALBF_PROOF_MANIFEST)
    #[arg(long = "proof-manifest")]
    proof_manifest: Option<String>,

    /// Execution mode: standalone, controller, or worker (env: UALBF_MODE)
    #[arg(long = "mode", value_enum, ignore_case = true)]
    mode: Option<EngineModeArg>,

    /// Controller TCP address host:port (env: UALBF_CONTROLLER_ADDR)
    #[arg(long = "controller-addr")]
    controller_addr: Option<String>,

    /// Shared authentication token for distributed runs (env: UALBF_CLUSTER_TOKEN)
    #[arg(long = "cluster-token")]
    cluster_token: Option<String>,

    /// Statistical verification sampling rate (env: UALBF_SAMPLING_RATE)
    #[arg(long = "sampling-rate")]
    sampling_rate: Option<f64>,

    /// Deterministic RNG seed for sampled verification (env: UALBF_DETERMINISTIC_SEED)
    #[arg(long = "deterministic-seed")]
    deterministic_seed: Option<u64>,

    /// Trial division prime cutoff (env: UALBF_TRIAL_DIVISION_LIMIT)
    #[arg(long = "trial-division-limit")]
    trial_division_limit: Option<usize>,

    /// Proof mode: axiomatic or pure (env: UALBF_PROOF_MODE)
    #[arg(long = "proof-mode", value_enum, ignore_case = true)]
    proof_mode: Option<ProofModeArg>,

    /// Shorthand for --proof-mode pure (disables axiomatic pruning bounds)
    #[arg(long = "pure-proofs")]
    pure_proofs: bool,

    /// Path to overflow sidecar log file (env: UALBF_SIDECAR_PATH)
    #[arg(long = "sidecar-path")]
    sidecar_path: Option<String>,

    /// Worker heartbeat timeout in seconds (env: UALBF_HEARTBEAT_TIMEOUT_SEC)
    #[arg(long = "heartbeat-timeout-sec")]
    heartbeat_timeout_sec: Option<u64>,

    /// Worker heartbeat interval in seconds (env: UALBF_HEARTBEAT_INTERVAL_SEC)
    #[arg(long = "heartbeat-interval-sec")]
    heartbeat_interval_sec: Option<u64>,

    /// Verify an existing overflow sidecar log file offline and exit (env: UALBF_VERIFY_SIDECAR)
    #[arg(long = "verify-sidecar")]
    verify_sidecar: Option<String>,

    /// Path to Ed25519 signing key file (env: UALBF_SIGNING_KEY_PATH)
    #[arg(long = "signing-key-path")]
    signing_key_path: Option<String>,

    /// Allow generating an ephemeral Ed25519 signing key for local testing
    #[arg(long = "allow-ephemeral-signing-key")]
    allow_ephemeral_signing_key: bool,

    /// [Deprecated] Legacy GPU flag (ignored; CPU-only verified pipeline is always active)
    #[arg(long = "allow-unverified-gpu")]
    allow_unverified_gpu: bool,

    /// Emit a bounded proof-tree certificate for N <= BOUND to OUT_PATH and exit
    #[arg(
        long = "emit-proof-tree",
        num_args = 2,
        value_names = ["BOUND", "OUT_PATH"],
        exclusive = true
    )]
    emit_proof_tree: Option<Vec<String>>,
}

impl EngineCli {
    fn into_cli_map(self) -> std::collections::HashMap<String, String> {
        if self.allow_unverified_gpu {
            eprintln!(
                "WARNING: Runtime flag '--allow-unverified-gpu' is deprecated. The unverified GPU path has been eliminated; all calculations now run securely on the CPU."
            );
        }

        let mut map = std::collections::HashMap::new();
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
        map
    }
}

fn main() {
    let cli = EngineCli::parse();
    if let Some(proof_tree_args) = cli.emit_proof_tree {
        let bound: u128 = proof_tree_args[0].parse().unwrap_or_else(|e| {
            eprintln!("ERROR: Invalid bound '{}': {}", proof_tree_args[0], e);
            std::process::exit(1);
        });
        let out_path = &proof_tree_args[1];
        let cert = dfs_tree::emit_bounded_proof_tree(bound);
        if let Err(e) = trace::write_proof_tree_certificate(out_path, &cert) {
            eprintln!(
                "ERROR: Failed to write proof-tree certificate to '{}': {}",
                out_path, e
            );
            std::process::exit(1);
        }
        println!(
            "Emitted proof-tree certificate for N <= {} to {}",
            bound, out_path
        );
        std::process::exit(0);
    }

    let config = policy::init_config_from_cli_map(cli.into_cli_map(), std::env::vars());

    if let Some(path) = &config.verify_sidecar {
        if let Err(e) = sieve::run_offline_verification(path) {
            eprintln!("Verification failed: {}", e);
            std::process::exit(1);
        }
        std::process::exit(0);
    }

    let total_start = std::time::Instant::now();
    crate::lean_ffi::initialize_lean_runtime();

    // Initialize sidecar logger
    let sidecar_path = &config.sidecar_path;
    if let Err(e) = sieve::init_sidecar_logger(sidecar_path) {
        eprintln!(
            "FATAL: Failed to initialize sidecar logger at {}: {}",
            sidecar_path, e
        );
        std::process::exit(1);
    }

    // ── Formal Certification Initialization ──
    let manifest_path = config.proof_manifest.clone();

    let manifest_content = fs::read_to_string(&manifest_path).expect(
        "Failed to read proof manifest. Engine must ingest a machine-readable manifest at startup.",
    );
    let manifest: Manifest =
        serde_json::from_str(&manifest_content).expect("Failed to parse proof manifest");

    // Hash the manifest for the certificate
    let manifest_hash = {
        let mut hasher = Sha256::new();
        hasher.update(&manifest_content);
        hex::encode(hasher.finalize())
    };

    #[cfg(feature = "signing")]
    let is_verified_build = true;
    #[cfg(not(feature = "signing"))]
    let is_verified_build = false;

    println!("=== Formal Certification Framework ===");
    println!(
        "Verification Status: {}",
        if is_verified_build {
            "VERIFIED (Signing Enabled)"
        } else {
            "UNVERIFIED (Signing Disabled)"
        }
    );
    println!("Ingested proof manifest: {}", manifest_hash);

    if config.proof_mode == "pure" {
        println!();
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!(
            "! WARNING: PURE PROOFS MODE ACTIVE                                             !"
        );
        println!(
            "! Hagis-Cohen 11-factor pruning is disabled. Falling back to proven bounds.    !"
        );
        println!(
            "! The search space is significantly expanded and execution will be slower.      !"
        );
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!();
    }

    if crate::lean_ffi::is_conjectural_active() {
        println!();
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!(
            "! WARNING: CONJECTURAL MODE IS ACTIVATED                                       !"
        );
        println!(
            "! The search is running with conjectural limits ({}).                         !",
            crate::manifest_constants::CONJECTURE_NAME
        );
        println!(
            "! Any generated exhaustion certificates are conditional and NOT absolute.      !"
        );
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!();
    }

    // Hash the verified search logic (Verus proofs + core logic)
    let verified_logic_hash = verification_lib::compute_core_tcb_hash_at_compile_time!();
    println!("Verified core search logic hash: {}", verified_logic_hash);

    let verified_extension_hash: Option<String> = None;

    // --- Runtime Audit: Verus Specification Hashes ---
    let verus_content = include_str!("verus_proofs.rs");
    let lean_export_content = include_str!("lean_export.rs");
    let mut runtime_verus_hashes = verification_lib::compute_verus_hashes(verus_content);
    runtime_verus_hashes.extend(verification_lib::compute_verus_hashes(lean_export_content));

    if runtime_verus_hashes != manifest.verus_hashes {
        println!("ERROR: Runtime Verus specification hashes do not match the proof manifest!");
        println!("Manifest hashes: {:?}", manifest.verus_hashes);
        println!("Runtime hashes: {:?}", runtime_verus_hashes);
        panic!("FATAL: Epistemological severance detected: Logic version mismatch.");
    }

    if manifest.bounds_manifest_hash != crate::manifest_constants::MANIFEST_HASH {
        println!("ERROR: Configuration hash does not match the proven execution certificate!");
        println!("Manifest hash: {}", manifest.bounds_manifest_hash);
        println!("Runtime hash: {}", crate::manifest_constants::MANIFEST_HASH);
        panic!("FATAL: Configuration mismatch. The execution certificate bounds do not match the binary bounds.");
    }

    println!("Epistemological Linkage Verified.");
    let mut proof_incomplete = false;
    for thm in &manifest.theorems {
        let mut matched = false;
        if let Some(file_path) = find_lean_file(&thm.file, &manifest_path) {
            if let Ok(file_hash) = sha256_digest_file(&file_path) {
                if file_hash == thm.checksum {
                    matched = true;
                }
            }
        }

        if !matched {
            let expected_payload = format!("{}|{}|{}", thm.name, thm.file, thm.status);
            let mut hasher = sha2::Sha256::new();
            sha2::Digest::update(&mut hasher, expected_payload.as_bytes());
            let computed_checksum = hex::encode(hasher.finalize());
            if computed_checksum == thm.checksum {
                matched = true;
            }
        }

        if !matched {
            panic!("FATAL: Checksum mismatch for theorem {}. The proof manifest has been tampered with.", thm.name);
        }

        // No Lean axioms are whitelisted, so an axiom is as incomplete as a sorry.
        if thm.status == "sorry" || thm.status == "unverified" || thm.status == "axiom" {
            println!(
                "ERROR: Theorem '{}' in '{}' is incomplete (status: {}).",
                thm.name, thm.file, thm.status
            );
            proof_incomplete = true;
        }
    }
    if proof_incomplete {
        panic!("FATAL: The verification process refuses to start/sign the certificate because 'sorry' or 'axiom' was detected in the formal proof manifest.");
    }

    // --- Ghost Pruning Assumption Binding Validation ---
    let required_ghost_functions = [
        "ruleA_safe",
        "ruleB_safe",
        "ruleA_pruning",
        "ruleB_pruning",
        "check_starvation_kill",
        "check_abundancy_overflow",
        "check_cdg_forced_kill",
        "lean_abundancy_starvation_theorem",
        "verify_starvation_pruning",
        "is_starved",
        "is_cdg_forced_pruned",
        "lemma_sigma_multiplicative",
        "lemma_coprime_implies_multiplicative_nonlinear",
        "lemma_coprime_implies_multiplicative",
        "lemma_disjoint_by_construction",
        "prasad_sunitha_bound_satisfied",
        "verify_prasad_sunitha",
        "screen_mod_8",
        "reachability_soundness",
        "is_valid_mod_8",
        "passes_raycast_sieve_spec",
        "verified_passes_raycast_sieve",
        "zsigmondy_preconditions_satisfied",
        "proof_verify_zsigmondy_preconditions",
        "lemma_composite_has_prime_factor_le_sqrt",
        "lemma_smallest_factor_is_prime",
        "lemma_modpow_mod_divisibility",
        "lemma_modpow_add_mul",
        "lemma_order_exists",
        "lemma_order_prime_factor",
        "lemma_divisibility_bounds",
        "lemma_fermat_little_theorem",
        "lemma_order_le_p_minus_1",
        "lemma_square_comparison_contradiction",
        "lemma_f_squared_gt_n_minus_1",
        "lemma_pocklington_certificate",
        "lemma_divisibility_transitive",
        "scale_bound_ceil",
    ];

    if let Some(ref bindings) = manifest.ghost_pruning_bindings {
        let thm_map: std::collections::HashMap<String, &Theorem> = manifest
            .theorems
            .iter()
            .map(|t| (t.name.clone(), t))
            .collect();

        for fn_name in &required_ghost_functions {
            let binding = match bindings.get(*fn_name) {
                Some(b) => b,
                None => {
                    panic!(
                        "FATAL: Search pruning assumption '{}' lacks a matching Lean 4 manifest entry in ghost_pruning_bindings!",
                        fn_name
                    );
                }
            };

            let target_thm = match thm_map.get(&binding.lean_theorem) {
                Some(t) => t,
                None => {
                    panic!(
                        "FATAL: Search pruning assumption '{}' references unknown Lean theorem '{}'!",
                        fn_name, binding.lean_theorem
                    );
                }
            };

            if target_thm.status != "proven" {
                panic!(
                    "FATAL: Lean theorem '{}' bound to pruning assumption '{}' is incomplete (status: {}).",
                    target_thm.name, fn_name, target_thm.status
                );
            }

            if target_thm.checksum != binding.theorem_hash {
                panic!(
                    "FATAL: SHA-256 hash mismatch for Lean theorem '{}' bound to pruning assumption '{}'! Expected: '{}', Found in binding: '{}'",
                    target_thm.name, fn_name, target_thm.checksum, binding.theorem_hash
                );
            }
        }
    } else {
        panic!("FATAL: proof_manifest.json is missing required 'ghost_pruning_bindings' field!");
    }

    // Initialize the Lean 4 runtime before any FFI calls
    lean_ffi::initialize_lean_runtime();

    // Execute runtime bridge negotiation parity checks
    println!("Executing Runtime Bridge Negotiation Parity Checks...");
    println!("FFI Signature: pub fn ualbf_mod_inverse(a_obj: *mut lean_object, a_neg: u8, m_obj: *mut lean_object) -> *mut lean_object");
    println!(
        "FFI Mapping: U512 representation mapped to [u64; {}] ({}-bit representation)",
        lean_ffi::LIMB_COUNT,
        lean_ffi::LIMB_COUNT * 64
    );
    lean_ffi::run_runtime_parity_check();
    crate::lean_ffi::STARTUP_COMPLETE.store(true, std::sync::atomic::Ordering::SeqCst);
    println!("Bridge Negotiation Successful: Data representations strictly match.");

    // Eagerly resolve unified mathematical bounds from Lean 4 proof environment
    dfs_tree::init_bounds();

    // Force Rayon to initialize Lean's memory allocator on all worker threads
    rayon::ThreadPoolBuilder::new()
        .start_handler(|_| lean_ffi::initialize_lean_worker_thread())
        .build_global()
        .unwrap();

    // ── Read configurable parameters via Policy Registry ──
    let target_min_log10 = config.target_min_log10;
    let target_max_log10 = config.target_max_log10;
    let sieve_limit = config.sieve_limit;
    let max_exponent = config.max_exponent;
    let prefix_stop = config.prefix_stop;

    let target_min: Uint = Uint::from_u32(10).pow(target_min_log10);
    let target_bound: Uint = Uint::from_u32(10).pow(target_max_log10);
    let threshold: Uint = Uint::from_u128(prefix_stop as u128);
    let effective_sieve_limit =
        sieve::compute_effective_sieve_limit(sieve_limit, threshold, target_bound);

    println!("=== UALBF Engine Initializing ===");
    println!(
        "Target Bound: 10^{} < N < 10^{}",
        target_min_log10, target_max_log10
    );
    println!(
        "Sieve: configured_limit={} (effective={}), max_exponent={} (0=dynamic), prefix_stop={}",
        sieve_limit, effective_sieve_limit, max_exponent, prefix_stop
    );
    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::SearchScope {
            target_min_log10,
            target_max_log10,
            sieve_limit,
            max_exponent,
            exhaustive: false,
        })
        .unwrap()
    );

    let (euler_num, euler_den) = lean_ffi::get_euler_ceiling();
    println!(
        "Euler Ceiling: {}/{} (proven via manifest)",
        euler_num, euler_den
    );

    let mut skip_cert = false;
    if sieve_limit > 0 || max_exponent > 0 {
        println!(
            "WARNING: Fixed sieve_limit ({}) or max_exponent ({}) truncates the prime-power universe. \
             This run is NOT an exhaustive search of the target interval; certificate generation will be skipped.",
            sieve_limit, max_exponent
        );
        skip_cert = true;
    } else {
        println!(
            "Search scope: complete interval bipartition over 10^{} < N < 10^{} \
             (dynamic exponents p^(2e) <= target_bound, prefix primes up to {}, exact ray-casting for all suffixes).",
            target_min_log10, target_max_log10, effective_sieve_limit
        );
    }
    if !(target_max_log10 == crate::lean_ffi::get_target_max_log10()
        && target_min_log10 == crate::lean_ffi::get_target_min_log10())
    {
        println!("WARNING: Immutable Bounds constraint violated. The engine prohibits the generation of a 'Formal' certificate if custom, non-standard search bounds are used. The bound must be 10^{} < N < 10^{}. Certificate generation will be skipped.", crate::lean_ffi::get_target_min_log10(), crate::lean_ffi::get_target_max_log10());
        skip_cert = true;
    }

    let mode = config.mode.clone();
    let mut stdout_reporter = if mode != "worker" {
        Some(spawn_stdout_reporter())
    } else {
        None
    };

    let phase1_trace_path = "trace_phase1.jsonl";
    let phase1_trace_writer = if mode != "worker" {
        Some(crate::trace::TraceWriter::new(phase1_trace_path))
    } else {
        None
    };
    let phase1_tx = phase1_trace_writer.as_ref().map(|w| &w.sender);

    let div3_sieve_result = sieve::phase1_global_annihilation_sieve_with_trace(
        effective_sieve_limit,
        max_exponent,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
        phase1_tx,
        stdout_reporter.as_ref().map(|(tx, _)| tx),
    );
    let coprime3_sieve_result = sieve::phase1_global_annihilation_sieve_with_trace(
        effective_sieve_limit,
        max_exponent,
        target_bound,
        crate::obstruction::Mod3Partition::CoprimeTo3,
        phase1_tx,
        stdout_reporter.as_ref().map(|(tx, _)| tx),
    );
    if let Some(w) = phase1_trace_writer {
        let _ = w.finish();
    }

    let div3_components = div3_sieve_result.components;
    let div3_sigma_cache = div3_sieve_result.sigma_cache;
    let coprime3_components = coprime3_sieve_result.components;
    let coprime3_sigma_cache = coprime3_sieve_result.sigma_cache;

    // GPU sieve execution is permanently disabled in favor of Lean-verified CPU sieving.
    println!("GPU sieve execution disabled (CPU-only verified pipeline active).");

    // Precompute suffix-max abundance product array for DFS pruning.
    // We dynamically calculate the maximum possible depth before the product overflows target_bound
    // over all odd primes (never capped by valid_components.len()).
    let mut max_factors_needed = 0;
    let mut p_prod = crate::types::Uint::one();
    for p in primal::Primes::all().skip(1) {
        let p_u = crate::types::Uint::from_u64(p as u64);
        let Some(p_sq) = p_u.checked_mul(p_u) else {
            break;
        };
        if let Some(new_p) = p_prod.checked_mul(p_sq) {
            if new_p <= target_bound {
                p_prod = new_p;
                max_factors_needed += 1;
            } else {
                break;
            }
        } else {
            break;
        }
    }

    let max_factors = max_factors_needed.min(128);
    let mut suffix_abundance = vec![0u128; max_factors + 1];
    for (k, slot) in suffix_abundance.iter_mut().enumerate() {
        *slot = lean_ffi::get_static_suffix_bound(k as u32);
    }

    {
        println!("Executing Startup Invariant Validation checks on FFI bounds sequence...");
        if let Err(err_msg) = validate_suffix_bounds_sequence(&suffix_abundance) {
            eprintln!("{}", err_msg);
            sieve::finalize_sidecar_logger();
            std::process::exit(1);
        }
        println!("Startup Invariant Validation Successful: Monotonicity and fixed-point boundary limits are verified.");
    }

    // Precompute bounded illegal valuations once to pass into the parallel pipeline
    let raycast_sieve_limit = effective_sieve_limit.min(2000) as u64;
    let raycast_max_e = if max_exponent == 0 { 4 } else { max_exponent };
    let illegal_z_valuations =
        raycast::generate_illegal_z_valuations(raycast_sieve_limit, raycast_max_e);

    // Check illegal valuations

    // Launch fused perfectly-balanced parallel pipeline!
    #[cfg(feature = "lattice")]
    crate::lattice::clear_lattice_witnesses();
    crate::math_utils::clear_compositeness_witnesses();

    let phase2_start = std::time::Instant::now();
    let mut explored_ranges_out = Vec::new();
    let telemetry_data;
    let mut controller_is_complete = true;

    let mut controller_state: Option<crate::distributed::ControllerExecutionState> = None;
    #[cfg(feature = "signing")]
    let mut distributed_lattice_witnesses: Option<Vec<serde_json::Value>> = None;
    #[cfg(feature = "signing")]
    let mut distributed_compositeness_witnesses: Option<
        Vec<crate::math::factorization::CompositenessWitness>,
    > = None;

    let handshake_cfg = distributed::HandshakeConfig {
        target_min_log10,
        target_max_log10,
        sieve_limit,
        max_exponent,
        prefix_stop,
        proof_mode: config.proof_mode.clone(),
        manifest_hash: manifest_hash.clone(),
        verified_logic_hash: verified_logic_hash.clone(),
    };

    if mode == "controller" {
        // Drain and join Phase 1 stdout reporter before controller takes over stdout
        if let Some((tx, handle)) = stdout_reporter.take() {
            drop(tx);
            let _ = handle.join();
        }
        let depth_limit = 1; // shallow DFS depths
        let mut work_units = distributed::generate_work_units(
            &div3_components,
            &target_bound,
            depth_limit,
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        work_units.extend(distributed::generate_work_units(
            &coprime3_components,
            &target_bound,
            depth_limit,
            crate::obstruction::Mod3Partition::CoprimeTo3,
        ));
        let total_work_units = work_units.len();
        let addr = config.controller_addr.clone();
        match distributed::run_controller_with_config(
            &addr,
            work_units,
            "checkpoint.json",
            &handshake_cfg,
            &config.cluster_token,
        ) {
            Ok(ctrl_out) => {
                let tel = ctrl_out.telemetry;
                let mut ranges = ctrl_out.completed_ranges;
                let is_complete = ctrl_out.is_complete;
                if tel.math_interruptions > 0 || ranges.len() < total_work_units {
                    eprintln!(
                        "FATAL: Controller run terminated with unrecovered evaluation interruptions ({}) or incomplete ranges (completed {}/{}). Aborting search run.",
                        tel.math_interruptions,
                        ranges.len(),
                        total_work_units
                    );
                    std::process::exit(1);
                }
                let mut all_trace_paths = ctrl_out.committed_trace_paths.clone();
                if std::path::Path::new(phase1_trace_path).exists() {
                    all_trace_paths.push((usize::MAX, phase1_trace_path.to_string()));
                }
                if let Err(e) = distributed::merge_committed_traces(&all_trace_paths, "trace.jsonl")
                {
                    eprintln!(
                        "FATAL: Failed to merge committed worker traces into trace.jsonl: {}",
                        e
                    );
                    std::process::exit(1);
                }
                let _ = fs::remove_file(phase1_trace_path);
                if !ctrl_out.interruption_diagnostics.is_empty() {
                    println!(
                        "Controller recovered from {} worker interruption(s); all committed units are clean.",
                        ctrl_out.interruption_diagnostics.len()
                    );
                }
                if is_complete {
                    distributed::cleanup_staging_dir(&ctrl_out.staging_dir);
                }
                ranges.sort_by(|a, b| {
                    a.partition
                        .cmp(&b.partition)
                        .then_with(|| a.start_bound.cmp(&b.start_bound))
                        .then_with(|| a.end_bound.cmp(&b.end_bound))
                });
                telemetry_data = tel;
                explored_ranges_out = ranges;
                controller_is_complete = is_complete;
                #[cfg(feature = "signing")]
                {
                    distributed_lattice_witnesses = Some(ctrl_out.lattice_witnesses);
                    distributed_compositeness_witnesses = Some(ctrl_out.compositeness_witnesses);
                }
                controller_state = Some(if is_complete {
                    crate::distributed::ControllerExecutionState::Completed
                } else {
                    crate::distributed::ControllerExecutionState::Failed
                });
            }
            Err(e) => {
                eprintln!("Controller initialization or execution failed: {}", e);
                std::process::exit(1);
            }
        }
    } else if mode == "worker" {
        let addr = config.controller_addr.clone();
        let div3_weight_scaled: usize = div3_components
            .iter()
            .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
            .sum();
        let div3_max_idx_3 = div3_components.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let div3_max_idx_5 = div3_components.iter().rposition(|c| c.p == 5).unwrap_or(0);

        let coprime3_weight_scaled: usize = coprime3_components
            .iter()
            .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
            .sum();
        let coprime3_max_idx_5 = coprime3_components
            .iter()
            .rposition(|c| c.p == 5)
            .unwrap_or(0);

        let div3_ctx = distributed::PartitionWorkerContext {
            components: &div3_components,
            suffix_abundance: &suffix_abundance,
            total_weight_scaled: div3_weight_scaled,
            sigma_cache: &div3_sigma_cache,
            max_idx_3: div3_max_idx_3,
            max_idx_5: div3_max_idx_5,
        };
        let coprime3_ctx = distributed::PartitionWorkerContext {
            components: &coprime3_components,
            suffix_abundance: &suffix_abundance,
            total_weight_scaled: coprime3_weight_scaled,
            sigma_cache: &coprime3_sigma_cache,
            max_idx_3: 0,
            max_idx_5: coprime3_max_idx_5,
        };

        let (tel, ranges) = distributed::run_worker(
            &addr,
            &div3_ctx,
            &coprime3_ctx,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &handshake_cfg,
            &config.cluster_token,
        );
        telemetry_data = tel;
        explored_ranges_out = ranges;
    } else {
        let div3_trace_path = "trace_div3.jsonl";
        let coprime3_trace_path = "trace_coprime3.jsonl";

        let div3_tel = dfs_tree::phase2_and_4_fused(
            &div3_components,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &suffix_abundance,
            &div3_sigma_cache,
            stdout_reporter.as_ref().map(|(tx, _)| tx),
            crate::obstruction::Mod3Partition::DivisibleBy3,
            div3_trace_path,
        );
        let coprime3_tel = dfs_tree::phase2_and_4_fused(
            &coprime3_components,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &suffix_abundance,
            &coprime3_sigma_cache,
            stdout_reporter.as_ref().map(|(tx, _)| tx),
            crate::obstruction::Mod3Partition::CoprimeTo3,
            coprime3_trace_path,
        );

        let mut merge_paths: Vec<(usize, String)> = Vec::new();
        for (idx, p) in [phase1_trace_path, div3_trace_path, coprime3_trace_path]
            .iter()
            .enumerate()
        {
            if std::path::Path::new(p).exists() {
                merge_paths.push((idx, (*p).to_string()));
            }
        }
        if let Err(e) = distributed::merge_committed_traces(&merge_paths, "trace.jsonl") {
            eprintln!(
                "FATAL: Failed to merge and canonicalize partition traces into trace.jsonl: {}",
                e
            );
            std::process::exit(1);
        }
        let _ = fs::remove_file(phase1_trace_path);
        let _ = fs::remove_file(div3_trace_path);
        let _ = fs::remove_file(coprime3_trace_path);

        telemetry_data = dfs_tree::DfsTelemetry {
            total_branches: div3_tel.total_branches + coprime3_tel.total_branches,
            abundance_pruned: div3_tel.abundance_pruned + coprime3_tel.abundance_pruned,
            raycast_pruned: div3_tel.raycast_pruned + coprime3_tel.raycast_pruned,
            search_space_density: (div3_tel.search_space_density
                + coprime3_tel.search_space_density)
                / 2.0,
            math_interruptions: div3_tel.math_interruptions + coprime3_tel.math_interruptions,
            boundary_pruned: div3_tel.boundary_pruned + coprime3_tel.boundary_pruned,
        };
        explored_ranges_out.push(crate::distributed::RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![],
        });
        explored_ranges_out.push(crate::distributed::RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::CoprimeTo3,
            start_bound: vec![],
            end_bound: vec![],
        });
    }
    if let Some((tx, handle)) = stdout_reporter.take() {
        drop(tx);
        let _ = handle.join();
    }
    let phase2_elapsed = phase2_start.elapsed();

    // Finalize sidecar logger so all log writes finish before certificate signature generation
    sieve::finalize_sidecar_logger();

    // Compute sidecar log SHA-256 digest from the configured sidecar path
    let sidecar_hash = compute_sidecar_hash(&config.sidecar_path);

    // ── Generate and Hash Trace (deferred until certificate generation) ──
    #[cfg(not(feature = "signing"))]
    let trace_hash = "unverified_trace_hash".to_string();

    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::Done {
            target_min_log10,
            target_max_log10,
            elapsed_ms: phase2_elapsed.as_millis() as u64,
            exhaustive: false,
            sieve_limit,
            max_exponent,
        })
        .unwrap()
    );

    if mode == "worker" {
        let pid = std::process::id();
        let receipt = WorkerTaskReceipt {
            node_id: pid,
            mode: "worker".to_string(),
            status: "completed".to_string(),
            target_min_log10,
            target_max_log10,
            total_branches_searched: telemetry_data.total_branches,
            abundance_pruned: telemetry_data.abundance_pruned,
            raycast_pruned: telemetry_data.raycast_pruned,
            boundary_pruned: telemetry_data.boundary_pruned,
            math_interruptions: telemetry_data.math_interruptions,
            phase2_execution_time_ms: phase2_elapsed.as_millis(),
            explored_ranges: explored_ranges_out,
        };
        let receipt_json = serde_json::to_string_pretty(&receipt)
            .expect("Failed to serialize worker task receipt");
        let receipt_path = format!("worker_receipt_{}.json", pid);
        fs::write(&receipt_path, &receipt_json)
            .expect("Failed to write node-scoped worker receipt");
        fs::write("worker_receipt.json", &receipt_json)
            .expect("Failed to write default worker receipt");
        println!("=== Worker Task Receipt Generated: {} ===", receipt_path);
        return;
    }

    // ── Generate Formal Exhaustion Certificate ──
    if mode == "controller"
        && controller_state != Some(crate::distributed::ControllerExecutionState::Completed)
    {
        eprintln!(
            "ERROR: Refusing to generate certificate: Controller execution state is not Completed (state: {:?})",
            controller_state
        );
        std::process::exit(1);
    }

    if let Err(e) = validate_certificate_eligibility(telemetry_data.math_interruptions, false) {
        eprintln!("ERROR: {}", e);
        std::process::exit(1);
    }

    if skip_cert {
        println!("=== Certificate Generation Skipped due to custom or truncated bounds ===");
        return;
    }

    if mode == "controller" && !controller_is_complete {
        println!("=== Certificate Generation Skipped due to incomplete distributed search ===");
        return;
    }

    #[cfg(not(feature = "signing"))]
    {
        let _ = (
            &total_start,
            &verified_extension_hash,
            &sidecar_hash,
            &trace_hash,
            &manifest_hash,
            &verified_logic_hash,
        );
        panic!(
            "ERROR: Refusing to generate certificate. Certificate generation requires the 'signing' feature flag."
        );
    }

    #[cfg(feature = "signing")]
    {
        if let Err(e) = crate::distributed::verify_both_partitions_complete(&explored_ranges_out) {
            eprintln!("ERROR: Refusing to generate formal certificate: {}", e);
            std::process::exit(1);
        }

        let trace_path = "trace.jsonl";
        let trace_hash = match compute_required_trace_hash(trace_path) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("ERROR: {}", e);
                std::process::exit(1);
            }
        };

        let signing_key = match load_signing_key(
            config.signing_key_path.as_deref(),
            config.allow_ephemeral_signing_key,
        ) {
            Ok(key) => key,
            Err(e) => {
                eprintln!("ERROR: {}", e);
                std::process::exit(1);
            }
        };

        let (signature_hex, public_key_hex) = {
            let payload_to_sign = verification_lib::format_payload(
                &manifest_hash,
                &verified_logic_hash,
                verified_extension_hash.as_deref(),
                telemetry_data.total_branches,
                target_min_log10,
                target_max_log10,
                &trace_hash,
                crate::lean_ffi::get_pollard_rho_iteration_limit(),
                config.sampling_rate,
                config.deterministic_seed,
                Some(crate::lean_ffi::is_conjectural_active()),
                if crate::lean_ffi::is_conjectural_active() {
                    Some(crate::manifest_constants::CONJECTURE_NAME)
                } else {
                    None
                },
                serde_json::to_value(&explored_ranges_out).ok(),
                Some(&config.proof_mode),
                Some(&sidecar_hash),
            );
            let signature = signing_key.sign(payload_to_sign.as_bytes());
            (
                hex::encode(signature.to_bytes()),
                hex::encode(signing_key.verifying_key().to_bytes()),
            )
        };

        let telemetry = SearchTelemetry {
            target_min_log10,
            target_max_log10,
            sieve_limit,
            max_exponent,
            prefix_stop,
            total_branches_searched: telemetry_data.total_branches,
            abundance_pruned: telemetry_data.abundance_pruned,
            raycast_pruned: telemetry_data.raycast_pruned,
            boundary_pruned: telemetry_data.boundary_pruned,
            phase1_retained: div3_components.len() + coprime3_components.len(),
            phase1_pruned: div3_sieve_result.pruned + coprime3_sieve_result.pruned,
            phase1_trial_only: div3_sieve_result.trial_only + coprime3_sieve_result.trial_only,
            phase1_ecm_fallback: div3_sieve_result.ecm_fallback
                + coprime3_sieve_result.ecm_fallback,
            phase1_execution_time_ms: div3_sieve_result.execution_time_ms
                + coprime3_sieve_result.execution_time_ms,
            search_space_density: telemetry_data.search_space_density,
            math_interruptions: telemetry_data.math_interruptions,
            phase2_execution_time_ms: phase2_elapsed.as_millis(),
            total_execution_time_ms: total_start.elapsed().as_millis(),
            baseline_min_prime_factors: lean_ffi::get_baseline_min_prime_factors(),
            prasad_sunitha_bound: lean_ffi::get_prasad_sunitha_bound(),
            trace_hash: trace_hash.clone(),
            sidecar_hash: sidecar_hash.clone(),
            factorization_depth: crate::lean_ffi::get_pollard_rho_iteration_limit(),
            bounds_exceeded: false,
            explored_ranges: explored_ranges_out,
            verification_profile: config.sampling_rate.map(|rate| VerificationProfile {
                sampling_rate: rate,
                deterministic_seed: config.deterministic_seed.unwrap_or(0),
            }),
        };

        let bounds_manifest_str = include_str!("../../bounds_manifest.json");
        let bounds_json: serde_json::Value = serde_json::from_str(bounds_manifest_str)
            .expect("Failed to parse bounds_manifest.json");

        let cert_citations = CertificateCitations {
            target_min_log10: serde_json::from_value(
                bounds_json["search_bounds"]["target_min_log10"]["citation"].clone(),
            )
            .unwrap_or(None),
            baseline_min_prime_factors: serde_json::from_value(
                bounds_json["omega_bounds"]["hagis1982"]["citation"].clone(),
            )
            .unwrap_or(None),
            prasad_sunitha_bound: serde_json::from_value(
                bounds_json["omega_bounds"]["prasad_sunitha"]["citation"].clone(),
            )
            .unwrap_or(None),
            euler_ceiling: serde_json::from_value(bounds_json["euler_ceiling"]["citation"].clone())
                .unwrap_or(None),
        };

        let is_cond = crate::lean_ffi::is_conjectural_active();
        let conjecture_meta = if is_cond {
            Some(ConjectureMetadata {
                conditional: true,
                conjecture_name: crate::manifest_constants::CONJECTURE_NAME.to_string(),
                conjectural_max_log10_ceiling: crate::lean_ffi::get_conjectural_max_log10_ceiling(),
            })
        } else {
            None
        };

        let lattice_witnesses = if let Some(witnesses) = distributed_lattice_witnesses {
            if witnesses.is_empty() {
                None
            } else {
                serde_json::to_value(witnesses).ok()
            }
        } else {
            #[cfg(feature = "lattice")]
            {
                let witnesses = crate::lattice::get_lattice_witnesses();
                if witnesses.is_empty() {
                    None
                } else {
                    serde_json::to_value(witnesses).ok()
                }
            }
            #[cfg(not(feature = "lattice"))]
            {
                None
            }
        };

        let gpu_witnesses: Option<serde_json::Value> = None;

        let compositeness_witnesses = if let Some(witnesses) = distributed_compositeness_witnesses {
            if witnesses.is_empty() {
                None
            } else {
                serde_json::to_value(witnesses).ok()
            }
        } else {
            let witnesses = crate::math_utils::get_compositeness_witnesses();
            if witnesses.is_empty() {
                None
            } else {
                serde_json::to_value(witnesses).ok()
            }
        };

        let cert = Certificate {
            manifest_hash,
            verified_logic_hash,
            verified_extension_hash,
            is_conditional: is_cond,
            conjecture: conjecture_meta,
            telemetry,
            citations: cert_citations,
            signature: signature_hex,
            public_key: public_key_hex,
            engine_version: env!("CARGO_PKG_VERSION").to_string(),
            commit_hash: option_env!("GIT_HASH").unwrap_or("unknown").to_string(),
            verification_mode: config.proof_mode.clone(),
            lattice_witnesses,
            gpu_witnesses,
            compositeness_witnesses,
        };

        let cert_json =
            serde_json::to_string_pretty(&cert).expect("Failed to serialize certificate");
        fs::write("formal_certificate.json", &cert_json).expect("Failed to write certificate");
        fs::write("certificate.json", &cert_json).expect("Failed to write certificate");
        println!("=== Certificate Generated: formal_certificate.json & certificate.json ===");
    }
}

fn validate_certificate_eligibility(
    math_interruptions: usize,
    bounds_exceeded: bool,
) -> Result<(), String> {
    if math_interruptions > 0 {
        return Err(format!(
            "Refusing to generate formal certificate: {} branch(es) were abandoned or interrupted (math_interruptions > 0).",
            math_interruptions
        ));
    }
    if bounds_exceeded {
        return Err(
            "Refusing to generate formal certificate: search bounds were exceeded (bounds_exceeded == true)."
                .to_string(),
        );
    }
    Ok(())
}

#[cfg(feature = "signing")]
fn load_signing_key(
    signing_key_path: Option<&str>,
    allow_ephemeral: bool,
) -> Result<SigningKey, String> {
    if let Some(path) = signing_key_path {
        let raw_bytes = fs::read(path).map_err(|e| {
            format!(
                "Refusing to generate formal certificate: failed to read signing key file '{}': {}",
                path, e
            )
        })?;

        if raw_bytes.len() == 32 {
            let mut key_bytes = [0u8; 32];
            key_bytes.copy_from_slice(&raw_bytes);
            return Ok(SigningKey::from_bytes(&key_bytes));
        }

        if let Ok(text) = std::str::from_utf8(&raw_bytes) {
            let trimmed = text.trim();
            if trimmed.len() == 64 {
                if let Ok(decoded) = hex::decode(trimmed) {
                    if decoded.len() == 32 {
                        let mut key_bytes = [0u8; 32];
                        key_bytes.copy_from_slice(&decoded);
                        return Ok(SigningKey::from_bytes(&key_bytes));
                    }
                }
            }
        }

        return Err(format!(
            "Refusing to generate formal certificate: invalid Ed25519 signing key format in '{}' (expected 32 raw bytes or 64 hex characters).",
            path
        ));
    }

    if allow_ephemeral {
        eprintln!(
            "WARNING: Generating ephemeral Ed25519 signing key (--allow-ephemeral-signing-key). Formal verification with a pinned UALBF_TRUSTED_PUBLIC_KEY will fail."
        );
        let mut csprng = OsRng;
        return Ok(SigningKey::generate(&mut csprng));
    }

    Err(
        "Refusing to generate formal certificate: no Ed25519 signing key configured. Set --signing-key-path or UALBF_SIGNING_KEY_PATH (or pass --allow-ephemeral-signing-key for local testing)."
            .to_string(),
    )
}

#[cfg(feature = "signing")]
fn compute_required_trace_hash(trace_path: &str) -> Result<String, String> {
    if !std::path::Path::new(trace_path).exists() {
        return Err(format!(
            "Refusing to generate formal certificate: required trace file '{}' is missing.",
            trace_path
        ));
    }

    crate::trace::canonicalize_trace_file(trace_path).map_err(|e| {
        format!(
            "Refusing to generate formal certificate: failed to canonicalize trace file '{}': {}",
            trace_path, e
        )
    })?;

    let bytes = fs::read(trace_path).map_err(|e| {
        format!(
            "Refusing to generate formal certificate: failed to read trace file '{}': {}",
            trace_path, e
        )
    })?;
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    Ok(hex::encode(hasher.finalize()))
}

fn compute_sidecar_hash(sidecar_path: &str) -> String {
    let mut hasher = Sha256::new();
    if std::path::Path::new(sidecar_path).exists() {
        let bytes = std::fs::read(sidecar_path).unwrap_or_default();
        hasher.update(&bytes);
    } else {
        hasher.update(b"");
    }
    hex::encode(hasher.finalize())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    fn sample_telemetry(baseline: usize, ps_bound: usize) -> SearchTelemetry {
        crate::lean_ffi::initialize_lean_runtime();
        SearchTelemetry {
            target_min_log10: crate::lean_ffi::get_target_min_log10(),
            target_max_log10: crate::lean_ffi::get_target_max_log10(),
            sieve_limit: 1000,
            max_exponent: 4,
            prefix_stop: 100_000_000_000,
            total_branches_searched: 42,
            abundance_pruned: 10,
            raycast_pruned: 0,
            boundary_pruned: 0,
            phase1_retained: 0,
            phase1_pruned: 0,
            phase1_trial_only: 0,
            phase1_ecm_fallback: 0,
            phase1_execution_time_ms: 0,
            search_space_density: 0.5,
            math_interruptions: 0,
            phase2_execution_time_ms: 1234,
            total_execution_time_ms: 1234,
            explored_ranges: vec![],
            baseline_min_prime_factors: baseline,
            prasad_sunitha_bound: ps_bound,
            trace_hash: "dummy_hash".to_string(),
            sidecar_hash: "dummy_sidecar_hash".to_string(),
            factorization_depth: crate::lean_ffi::get_pollard_rho_iteration_limit(),
            bounds_exceeded: false,
            verification_profile: None,
        }
    }

    /// SearchTelemetry must serialise the new baseline_min_prime_factors field.
    #[test]
    fn test_telemetry_serialises_baseline_min_prime_factors() {
        let tel = sample_telemetry(
            7,
            crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
        );
        let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
        assert!(
            json.get("baseline_min_prime_factors").is_some(),
            "JSON must contain 'baseline_min_prime_factors' key"
        );
        assert_eq!(
            json["baseline_min_prime_factors"].as_u64().unwrap(),
            7,
            "baseline_min_prime_factors must serialise as 7"
        );
    }

    /// SearchTelemetry must serialise the new boundary_pruned field.
    #[test]
    fn test_telemetry_serialises_boundary_pruned() {
        let mut tel = sample_telemetry(
            7,
            crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
        );
        tel.boundary_pruned = 123;
        let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
        assert!(
            json.get("boundary_pruned").is_some(),
            "JSON must contain 'boundary_pruned' key"
        );
        assert_eq!(
            json["boundary_pruned"].as_u64().unwrap(),
            123,
            "boundary_pruned must serialise as 123"
        );
    }

    /// SearchTelemetry must serialise the new prasad_sunitha_bound field.
    #[test]
    fn test_telemetry_serialises_prasad_sunitha_bound() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
        assert!(
            json.get("prasad_sunitha_bound").is_some(),
            "JSON must contain 'prasad_sunitha_bound' key"
        );
        assert_eq!(
            json["prasad_sunitha_bound"].as_u64().unwrap(),
            ps_bound,
            "prasad_sunitha_bound must serialise correctly"
        );
    }

    /// Both new fields must survive a round-trip through JSON deserialisation.
    #[test]
    fn test_telemetry_new_fields_round_trip() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        let json_str = serde_json::to_string(&tel).expect("serialisation must succeed");
        let decoded: Value = serde_json::from_str(&json_str).expect("deserialisation must succeed");
        assert_eq!(decoded["baseline_min_prime_factors"], 7);
        assert_eq!(decoded["prasad_sunitha_bound"], ps_bound);
    }

    /// The Prasad-Sunitha bound stored in the telemetry must exceed the baseline.
    #[test]
    fn test_telemetry_ps_bound_exceeds_baseline() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        assert!(
            tel.prasad_sunitha_bound > tel.baseline_min_prime_factors,
            "prasad_sunitha_bound ({}) must exceed baseline_min_prime_factors ({})",
            tel.prasad_sunitha_bound,
            tel.baseline_min_prime_factors
        );
    }

    /// Verify neither new field is accidentally zero, which would indicate a
    /// failed FFI resolution.
    #[test]
    fn test_telemetry_new_fields_nonzero() {
        let tel = sample_telemetry(
            7,
            crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
        );
        assert!(
            tel.baseline_min_prime_factors > 0,
            "baseline_min_prime_factors must be > 0"
        );
        assert!(
            tel.prasad_sunitha_bound > 0,
            "prasad_sunitha_bound must be > 0"
        );
    }

    #[test]
    fn test_certificate_verification_mode_serialization() {
        let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
        let tel = sample_telemetry(7, ps_bound as usize);
        let cert_citations = CertificateCitations {
            target_min_log10: None,
            baseline_min_prime_factors: None,
            prasad_sunitha_bound: None,
            euler_ceiling: None,
        };
        let cert = Certificate {
            manifest_hash: "dummy_manifest_hash".to_string(),
            verified_logic_hash: "dummy_logic_hash".to_string(),
            verified_extension_hash: None,
            is_conditional: false,
            conjecture: None,
            telemetry: tel,
            citations: cert_citations,
            signature: "dummy_sig".to_string(),
            public_key: "dummy_pub".to_string(),
            engine_version: "1.0.0".to_string(),
            commit_hash: "dummy_commit".to_string(),
            verification_mode: "pure".to_string(),
            lattice_witnesses: None,
            gpu_witnesses: None,
            compositeness_witnesses: None,
        };
        let json_val: serde_json::Value = serde_json::to_value(&cert).unwrap();
        assert_eq!(json_val["verification_mode"], "pure");
    }

    #[test]
    fn test_worker_task_receipt_serialization() {
        let receipt = WorkerTaskReceipt {
            node_id: 12345,
            mode: "worker".to_string(),
            status: "completed".to_string(),
            target_min_log10: 37,
            target_max_log10: 43,
            total_branches_searched: 100,
            abundance_pruned: 10,
            raycast_pruned: 5,
            boundary_pruned: 2,
            math_interruptions: 0,
            phase2_execution_time_ms: 123,
            explored_ranges: vec![crate::distributed::RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![2],
                end_bound: vec![3],
            }],
        };
        let json_val: Value = serde_json::to_value(&receipt).unwrap();
        assert_eq!(json_val["mode"], "worker");
        assert_eq!(json_val["status"], "completed");
        assert_eq!(json_val["node_id"], 12345);
        assert_eq!(json_val["explored_ranges"][0]["start_bound"][0], 2);
    }

    #[test]
    fn test_validate_suffix_bounds_valid() {
        let expected_k0 = 1u128 << 64;
        let expected_k1 = (1u128 << 64) * 3 / 2;
        let valid_seq = vec![expected_k0, expected_k1, expected_k1 + 10, expected_k1 + 20];
        assert!(validate_suffix_bounds_sequence(&valid_seq).is_ok());
    }

    #[test]
    fn test_validate_suffix_bounds_invalid_k0() {
        let invalid_seq = vec![0, 100];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[test]
    fn test_validate_suffix_bounds_invalid_k1() {
        let expected_k0 = 1u128 << 64;
        let invalid_seq = vec![expected_k0, 100];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[test]
    fn test_validate_suffix_bounds_non_monotonic() {
        let expected_k0 = 1u128 << 64;
        let expected_k1 = (1u128 << 64) * 3 / 2;
        let invalid_seq = vec![expected_k0, expected_k1, expected_k1 - 1];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[test]
    fn test_validate_suffix_bounds_empty() {
        let invalid_seq = vec![];
        assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_load_signing_key_fails_closed_when_unconfigured() {
        let err = load_signing_key(None, false).unwrap_err();
        assert!(
            err.contains("no Ed25519 signing key configured"),
            "Unexpected error: {}",
            err
        );
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_load_signing_key_ephemeral_opt_in_succeeds() {
        let key = load_signing_key(None, true).expect("ephemeral opt-in should succeed");
        assert_eq!(key.verifying_key().to_bytes().len(), 32);
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_load_signing_key_raw_and_hex_formats_match_public_key() {
        let seed = [0x42u8; 32];
        let expected_pub = SigningKey::from_bytes(&seed).verifying_key().to_bytes();

        let dir =
            std::env::temp_dir().join(format!("ualbf_test_signing_key_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let raw_path = dir.join("signing_key.bin");
        fs::write(&raw_path, seed).unwrap();
        let raw_loaded = load_signing_key(Some(raw_path.to_str().unwrap()), false).unwrap();
        assert_eq!(raw_loaded.verifying_key().to_bytes(), expected_pub);

        let hex_path = dir.join("signing_key.hex");
        let hex_content = format!("{}\n", hex::encode(seed));
        fs::write(&hex_path, &hex_content).unwrap();
        let hex_loaded = load_signing_key(Some(hex_path.to_str().unwrap()), false).unwrap();
        assert_eq!(hex_loaded.verifying_key().to_bytes(), expected_pub);

        let bad_path = dir.join("bad_key.txt");
        let secret_sentinel = "super_secret_invalid_material_12345";
        fs::write(&bad_path, secret_sentinel).unwrap();
        let err = load_signing_key(Some(bad_path.to_str().unwrap()), false).unwrap_err();
        assert!(err.contains("invalid Ed25519 signing key format"));
        assert!(
            !err.contains(secret_sentinel),
            "Error message must never leak key material"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(feature = "signing")]
    #[test]
    fn test_compute_required_trace_hash_fails_when_missing_and_hashes_when_present() {
        let dir =
            std::env::temp_dir().join(format!("ualbf_test_trace_hash_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let missing_path = dir.join("missing_trace.jsonl");
        let err = compute_required_trace_hash(missing_path.to_str().unwrap()).unwrap_err();
        assert!(err.contains("missing"));

        let trace_path = dir.join("trace.jsonl");
        let line = r#"{"work_unit_id":0,"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","event_kind":"prune","verification_status":"lean: UALBF.Engine.ruleA_safe"}"#;
        fs::write(&trace_path, format!("{}\n", line)).unwrap();

        let digest = compute_required_trace_hash(trace_path.to_str().unwrap()).unwrap();
        assert_eq!(digest.len(), 64);
        let mut hasher = Sha256::new();
        hasher.update(format!("{}\n", line).as_bytes());
        assert_eq!(digest, hex::encode(hasher.finalize()));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_validate_certificate_eligibility_gating() {
        assert!(
            validate_certificate_eligibility(0, false).is_ok(),
            "Zero math_interruptions and bounds_exceeded=false must be eligible for signing"
        );
        let err_interruptions = validate_certificate_eligibility(1, false).unwrap_err();
        assert!(
            err_interruptions.contains("math_interruptions"),
            "Expected math_interruptions error, got: {}",
            err_interruptions
        );
        let err_bounds = validate_certificate_eligibility(0, true).unwrap_err();
        assert!(
            err_bounds.contains("bounds_exceeded"),
            "Expected bounds_exceeded error, got: {}",
            err_bounds
        );
        assert!(
            validate_certificate_eligibility(2, true).is_err(),
            "Both math_interruptions > 0 and bounds_exceeded=true must block certificate signing"
        );
    }

    #[test]
    fn test_engine_cli_help_and_version() {
        let help_err = EngineCli::try_parse_from(["ualbf_engine", "--help"]).unwrap_err();
        assert_eq!(help_err.kind(), clap::error::ErrorKind::DisplayHelp);

        let short_help = EngineCli::try_parse_from(["ualbf_engine", "-h"]).unwrap_err();
        assert_eq!(short_help.kind(), clap::error::ErrorKind::DisplayHelp);

        let ver_err = EngineCli::try_parse_from(["ualbf_engine", "--version"]).unwrap_err();
        assert_eq!(ver_err.kind(), clap::error::ErrorKind::DisplayVersion);
        assert!(ver_err.to_string().contains("ualbf_engine"));
    }

    #[test]
    fn test_engine_cli_rejects_missing_value_and_unknown_flag() {
        let missing = EngineCli::try_parse_from(["ualbf_engine", "--sieve-limit"]).unwrap_err();
        assert_eq!(missing.kind(), clap::error::ErrorKind::InvalidValue);

        let unknown = EngineCli::try_parse_from(["ualbf_engine", "--unknown-flag"]).unwrap_err();
        assert_eq!(unknown.kind(), clap::error::ErrorKind::UnknownArgument);

        for removed in ["--enable-diagnostics", "--fp-rate"] {
            let err = EngineCli::try_parse_from(["ualbf_engine", removed]).unwrap_err();
            assert_eq!(err.kind(), clap::error::ErrorKind::UnknownArgument);
        }
    }

    #[test]
    fn test_engine_cli_emit_proof_tree_validation() {
        let ok =
            EngineCli::try_parse_from(["ualbf_engine", "--emit-proof-tree", "1000", "tree.json"])
                .unwrap();
        assert_eq!(
            ok.emit_proof_tree,
            Some(vec!["1000".to_string(), "tree.json".to_string()])
        );

        let too_few =
            EngineCli::try_parse_from(["ualbf_engine", "--emit-proof-tree", "1000"]).unwrap_err();
        assert_eq!(too_few.kind(), clap::error::ErrorKind::WrongNumberOfValues);

        let no_args = EngineCli::try_parse_from(["ualbf_engine", "--emit-proof-tree"]).unwrap_err();
        assert_eq!(no_args.kind(), clap::error::ErrorKind::InvalidValue);

        let conflict = EngineCli::try_parse_from([
            "ualbf_engine",
            "--emit-proof-tree",
            "1000",
            "tree.json",
            "--pure-proofs",
        ])
        .unwrap_err();
        assert_eq!(conflict.kind(), clap::error::ErrorKind::ArgumentConflict);
    }

    #[test]
    fn test_engine_cli_into_cli_map_and_deprecated_gpu() {
        let cli = EngineCli::try_parse_from([
            "ualbf_engine",
            "--mode",
            "controller",
            "--pure-proofs",
            "--allow-unverified-gpu",
            "--allow-ephemeral-signing-key",
        ])
        .unwrap();
        assert!(cli.allow_unverified_gpu);
        let map = cli.into_cli_map();
        assert_eq!(map.get("--mode").map(String::as_str), Some("controller"));
        assert_eq!(map.get("--proof-mode").map(String::as_str), Some("pure"));
        assert_eq!(
            map.get("--allow-ephemeral-signing-key").map(String::as_str),
            Some("true")
        );
    }

    #[test]
    fn test_compute_sidecar_hash_uses_configured_cli_sidecar_path() {
        let unique = format!(
            "ualbf_sidecar_hash_test_{}_{}.log",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        );
        let custom_path = std::env::temp_dir().join(&unique);
        let payload = b"overflow_entry_1\noverflow_entry_2\n";
        std::fs::write(&custom_path, payload).expect("failed to write temp sidecar log");

        let config = policy::parse_config_from(
            vec![
                "ualbf_engine".to_string(),
                format!("--sidecar-path={}", custom_path.display()),
            ],
            vec![(
                "UALBF_SIDECAR_PATH".to_string(),
                "/tmp/ignored_env_sidecar.log".to_string(),
            )],
        );
        assert_eq!(config.sidecar_path, custom_path.display().to_string());

        let actual_hash = compute_sidecar_hash(&config.sidecar_path);
        let mut expected_hasher = Sha256::new();
        expected_hasher.update(payload);
        let expected_hash = hex::encode(expected_hasher.finalize());

        let _ = std::fs::remove_file(&custom_path);
        assert_eq!(actual_hash, expected_hash);
    }
}
