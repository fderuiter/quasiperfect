pub mod backbone;
pub mod biguint_verify;
pub mod cdg;
pub mod events;
pub mod ffi_boundary;
use crate::types::UintExt;
use clap::Parser;
pub mod obstruction;
pub mod sidecar_resolver;
#[cfg(feature = "signing")]
use ed25519_dalek::{Signer, SigningKey};
#[cfg(feature = "signing")]
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs;

mod dfs_tree;
mod lean_ffi;
// Constants shared with Lean 4 proofs and bounds_manifest.json.
#[allow(dead_code)]
mod manifest_constants;
pub mod math;
mod profile;
pub mod pruning_dispatch;
pub mod residue;
pub mod trace;

mod checkpoint;
mod cli;
mod distributed;
mod math_utils;
mod policy;
mod raycast;
// Auto-generated from schema_manifest.json.
#[allow(dead_code, unused_imports, clippy::clone_on_copy)]
mod schema_generated;
mod sieve;
mod standalone;
mod startup;
pub mod state;
mod types;
// Proc-macro generates multi-argument pruning bound functions from bounds_manifest.json.
#[allow(clippy::too_many_arguments)]
mod universal_bounds;
mod worker_receipt;

#[cfg(feature = "lattice")]
pub mod lattice;
use crate::cli::EngineCli;
#[cfg(not(feature = "signing"))]
use crate::startup::StartupError;
use crate::startup::{
    check_signing_preflight, is_custom_bounds, load_and_verify_manifest, EXIT_CONFIG_ERROR,
    EXIT_RUNTIME_IO_ERROR, EXIT_SUCCESS,
};
use crate::types::Uint;
use crate::worker_receipt::{build_worker_task_receipt, write_worker_task_receipts};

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

const PROOF_TREE_USAGE_HINT: &str =
    "Usage: ualbf_engine --emit-proof-tree <BOUND> <OUT_PATH> (example: ualbf_engine --emit-proof-tree 1000 target/proof_tree_1000.json)";

const PROOF_TREE_BUNDLE_USAGE_HINT: &str =
    "Usage: ualbf_engine --emit-proof-tree-bundle <BOUND> <OUT_DIR> [--shard-depth <DEPTH>] (example: ualbf_engine --emit-proof-tree-bundle 1000 target/proof_tree_bundle_1000)";

fn parse_proof_tree_bound(raw: &str) -> Result<u128, String> {
    let max_bound = dfs_tree::PROOF_TREE_MAX_BOUND;
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "Invalid --emit-proof-tree bound '{}': BOUND must be a non-negative base-10 integer in 0..={} (10^12).\n{}",
            raw, max_bound, PROOF_TREE_USAGE_HINT
        ));
    }
    let bound = raw.parse::<u128>().map_err(|_| {
        format!(
            "Invalid --emit-proof-tree bound '{}': exceeds the maximum supported safe bound of {} (10^12).\n{}",
            raw, max_bound, PROOF_TREE_USAGE_HINT
        )
    })?;
    if bound > max_bound {
        return Err(format!(
            "Invalid --emit-proof-tree bound '{}': exceeds the maximum supported safe bound of {} (10^12).\n{}",
            raw, max_bound, PROOF_TREE_USAGE_HINT
        ));
    }
    Ok(bound)
}

fn parse_proof_tree_bundle_bound(raw: &str) -> Result<crate::types::Uint, String> {
    use crate::types::Uint;
    let max_bound = dfs_tree::proof_tree_bundle_max_bound();
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "Invalid --emit-proof-tree-bundle bound '{}': BOUND must be a non-negative base-10 integer in 0..=10^{}.\n{}",
            raw,
            dfs_tree::PROOF_TREE_BUNDLE_MAX_LOG10,
            PROOF_TREE_BUNDLE_USAGE_HINT
        ));
    }
    let bound = Uint::from_str_radix(raw, 10).map_err(|_| {
        format!(
            "Invalid --emit-proof-tree-bundle bound '{}': exceeds the maximum supported safe bound of 10^{}.\n{}",
            raw,
            dfs_tree::PROOF_TREE_BUNDLE_MAX_LOG10,
            PROOF_TREE_BUNDLE_USAGE_HINT
        )
    })?;
    if bound > max_bound {
        return Err(format!(
            "Invalid --emit-proof-tree-bundle bound '{}': exceeds the maximum supported safe bound of 10^{}.\n{}",
            raw,
            dfs_tree::PROOF_TREE_BUNDLE_MAX_LOG10,
            PROOF_TREE_BUNDLE_USAGE_HINT
        ));
    }
    Ok(bound)
}

fn main() {
    let cli = EngineCli::parse();
    if let Some(bundle_args) = cli.emit_proof_tree_bundle {
        let bound = parse_proof_tree_bundle_bound(&bundle_args[0]).unwrap_or_else(|msg| {
            eprintln!("ERROR: {}", msg);
            std::process::exit(EXIT_CONFIG_ERROR);
        });
        let out_dir = std::path::Path::new(&bundle_args[1]);
        let shard_depth = cli.shard_depth;

        let shutdown_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        #[cfg(unix)]
        {
            let _ = signal_hook::flag::register(
                signal_hook::consts::SIGINT,
                std::sync::Arc::clone(&shutdown_flag),
            );
            let _ = signal_hook::flag::register(
                signal_hook::consts::SIGTERM,
                std::sync::Arc::clone(&shutdown_flag),
            );
        }

        let summary = match dfs_tree::emit_sharded_proof_tree_bundle(
            bound,
            out_dir,
            shard_depth,
            Some(&shutdown_flag),
            true,
        ) {
            Ok(summary) => summary,
            Err(dfs_tree::ProofTreeError::Interrupted {
                nodes_visited,
                leaves_pruned,
            }) => {
                eprintln!(
                    "Sharded proof-tree bundle emission interrupted by signal (nodes_visited={}, leaves_pruned={}).",
                    nodes_visited, leaves_pruned
                );
                std::process::exit(130);
            }
            Err(err) => {
                eprintln!("ERROR: Sharded proof-tree bundle emission failed: {}", err);
                std::process::exit(EXIT_RUNTIME_IO_ERROR);
            }
        };

        println!(
            "Emitted sharded proof-tree bundle for N <= {} to {} ({} shard(s), root_sha256={}, manifest_sha256={})",
            summary.bound,
            out_dir.display(),
            summary.shard_count,
            summary.root_sha256,
            summary.manifest_sha256
        );
        std::process::exit(EXIT_SUCCESS);
    }
    if let Some(proof_tree_args) = cli.emit_proof_tree {
        let bound = parse_proof_tree_bound(&proof_tree_args[0]).unwrap_or_else(|msg| {
            eprintln!("ERROR: {}", msg);
            std::process::exit(EXIT_CONFIG_ERROR);
        });
        let out_path = &proof_tree_args[1];
        if let Err(e) = trace::preflight_proof_tree_output_path(out_path) {
            eprintln!(
                "ERROR: Cannot write proof-tree certificate to '{}': {}",
                out_path, e
            );
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }

        let shutdown_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        #[cfg(unix)]
        {
            let _ = signal_hook::flag::register(
                signal_hook::consts::SIGINT,
                std::sync::Arc::clone(&shutdown_flag),
            );
            let _ = signal_hook::flag::register(
                signal_hook::consts::SIGTERM,
                std::sync::Arc::clone(&shutdown_flag),
            );
        }

        let cert = match dfs_tree::emit_bounded_proof_tree_checked(
            bound,
            Some(&shutdown_flag),
            true,
        ) {
            Ok(cert) => cert,
            Err(dfs_tree::ProofTreeError::Interrupted {
                nodes_visited,
                leaves_pruned,
            }) => {
                eprintln!(
                    "Proof-tree emission interrupted by signal (nodes_visited={}, leaves_pruned={}); no output file was written.",
                    nodes_visited, leaves_pruned
                );
                std::process::exit(130);
            }
            Err(err) => {
                eprintln!("ERROR: Proof-tree emission failed: {}", err);
                std::process::exit(EXIT_RUNTIME_IO_ERROR);
            }
        };

        if shutdown_flag.load(std::sync::atomic::Ordering::Relaxed) {
            eprintln!("Proof-tree emission interrupted by signal before write; no output file was written.");
            std::process::exit(130);
        }

        if let Err(e) = trace::write_proof_tree_certificate(out_path, &cert) {
            eprintln!(
                "ERROR: Failed to write proof-tree certificate to '{}': {}",
                out_path, e
            );
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        println!(
            "Emitted proof-tree certificate for N <= {} to {}",
            bound, out_path
        );
        std::process::exit(EXIT_SUCCESS);
    }

    let config = match policy::init_config_from_cli_map(cli.into_cli_map(), std::env::vars()) {
        Ok(cfg) => cfg,
        Err(err) => {
            eprintln!("{}", err);
            std::process::exit(EXIT_CONFIG_ERROR);
        }
    };

    if let Some(path) = &config.verify_sidecar {
        if let Err(e) = sieve::run_offline_verification(path) {
            eprintln!("Verification failed: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        std::process::exit(EXIT_SUCCESS);
    }

    if let Some(path) = &config.inspect_checkpoint {
        if let Err(e) = distributed::run_inspect_checkpoint(path) {
            eprintln!("ERROR: Checkpoint inspection failed: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        std::process::exit(EXIT_SUCCESS);
    }

    let total_start = std::time::Instant::now();
    crate::lean_ffi::initialize_lean_runtime();

    let custom_bounds = is_custom_bounds(
        config.target_min_log10,
        config.target_max_log10,
        crate::lean_ffi::get_target_min_log10(),
        crate::lean_ffi::get_target_max_log10(),
    );
    let truncated_bounds = config.sieve_limit > 0 || config.max_exponent > 0;
    let will_skip_cert = config.skip_cert || custom_bounds || truncated_bounds;

    if let Err(err) = check_signing_preflight(
        cfg!(feature = "signing"),
        config.skip_cert,
        custom_bounds || truncated_bounds,
        &config.mode,
    ) {
        eprintln!("{}", err);
        std::process::exit(err.exit_code());
    }

    #[cfg(feature = "signing")]
    let preloaded_signing_key = match preflight_signing_key(
        will_skip_cert,
        &config.mode,
        config.signing_key_path.as_deref(),
        config.allow_ephemeral_signing_key,
    ) {
        Ok(key) => key,
        Err(e) => {
            eprintln!("ERROR: {}", e);
            std::process::exit(EXIT_CONFIG_ERROR);
        }
    };
    #[cfg(not(feature = "signing"))]
    let _ = will_skip_cert;

    // Initialize sidecar logger (skipped during --dry-run so no output files are created)
    if !config.dry_run {
        let sidecar_path = &config.sidecar_path;
        if let Err(e) = sieve::init_sidecar_logger(sidecar_path) {
            eprintln!(
                "ERROR: Failed to initialize sidecar logger at {}: {}",
                sidecar_path, e
            );
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
    }

    // ── Formal Certification Initialization ──
    let manifest_path = config.proof_manifest.clone();

    // Hash the verified core search logic (generated at compile time by build.rs)
    #[cfg(feature = "signing")]
    let verified_logic_hash =
        include_str!(concat!(env!("OUT_DIR"), "/verified_logic_hash.txt")).to_string();
    #[cfg(not(feature = "signing"))]
    let verified_logic_hash = "unverified_logic_hash".to_string();
    let verified_extension_hash: Option<String> = None;

    let (_manifest, manifest_hash) =
        match load_and_verify_manifest(&manifest_path, crate::manifest_constants::MANIFEST_HASH) {
            Ok(result) => result,
            Err(err) => {
                eprintln!("{}", err);
                if !config.dry_run {
                    sieve::finalize_sidecar_logger();
                }
                std::process::exit(err.exit_code());
            }
        };

    if config.dry_run {
        lean_ffi::run_runtime_parity_check();
        crate::lean_ffi::STARTUP_COMPLETE.store(true, std::sync::atomic::Ordering::SeqCst);
        match config.to_redacted_json_pretty() {
            Ok(json) => {
                println!("{}", json);
                std::process::exit(EXIT_SUCCESS);
            }
            Err(e) => {
                eprintln!("ERROR: Failed to serialize resolved configuration: {}", e);
                std::process::exit(EXIT_RUNTIME_IO_ERROR);
            }
        }
    }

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

    println!("Verified core search logic hash: {}", verified_logic_hash);
    println!("Epistemological Linkage Verified.");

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
    let mut pool_builder = rayon::ThreadPoolBuilder::new()
        .start_handler(|_| lean_ffi::initialize_lean_worker_thread());
    if let Some(num_threads) = config.threads {
        pool_builder = pool_builder.num_threads(num_threads);
    }
    if let Err(e) = pool_builder.build_global() {
        eprintln!(
            "ERROR: Failed to initialize Rayon worker thread pool{}: {}.\n\
             Hint: Reduce --threads / UALBF_THREADS or omit it to use available host cores.",
            config
                .threads
                .map(|n| format!(" with --threads={}", n))
                .unwrap_or_default(),
            e
        );
        sieve::finalize_sidecar_logger();
        std::process::exit(EXIT_CONFIG_ERROR);
    }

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
    println!("Worker Threads: {}", rayon::current_num_threads());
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

    let mut skip_cert = config.skip_cert;
    if config.skip_cert {
        println!(
            "Notice: Certificate generation explicitly disabled via --skip-cert / UALBF_SKIP_CERT."
        );
    }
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
    if custom_bounds {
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

    let (div3_sieve_result, coprime3_sieve_result) = {
        let _phase1_witness_guard =
            crate::math_utils::CompositenessWitnessRecordingGuard::disable();
        let div3 = sieve::phase1_global_annihilation_sieve_with_trace(
            effective_sieve_limit,
            max_exponent,
            target_bound,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            phase1_tx,
            stdout_reporter.as_ref().map(|(tx, _)| tx),
        );
        let coprime3 = sieve::phase1_global_annihilation_sieve_with_trace(
            effective_sieve_limit,
            max_exponent,
            target_bound,
            crate::obstruction::Mod3Partition::CoprimeTo3,
            phase1_tx,
            stdout_reporter.as_ref().map(|(tx, _)| tx),
        );
        (div3, coprime3)
    };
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
    let explored_ranges_out;
    let mut telemetry_data;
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

    let mut worker_error: Option<distributed::WorkerError> = None;
    let mut worker_interrupted = false;

    let shutdown_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    #[cfg(unix)]
    {
        let _ = signal_hook::flag::register(
            signal_hook::consts::SIGINT,
            std::sync::Arc::clone(&shutdown_flag),
        );
        let _ = signal_hook::flag::register(
            signal_hook::consts::SIGTERM,
            std::sync::Arc::clone(&shutdown_flag),
        );
    }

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
        let controller_ckpt_cfg = distributed::ControllerCheckpointConfig {
            checkpoint_path: config.checkpoint_path.clone(),
            no_resume: config.no_resume,
        };
        match distributed::run_controller_with_status_config(
            &addr,
            work_units,
            &controller_ckpt_cfg,
            &handshake_cfg,
            &config.cluster_token,
            &shutdown_flag,
            config.status_addr.as_deref(),
            config.status_interval_sec,
        ) {
            Ok(ctrl_out) => {
                if ctrl_out.interrupted_by_signal {
                    sieve::finalize_sidecar_logger();
                    let _ = fs::remove_file(phase1_trace_path);
                    eprintln!(
                        "Controller search interrupted by signal. Saved checkpoint ({}/{} work units completed) to '{}'. Staging directory '{}' preserved. Re-run with the same parameters to resume.",
                        ctrl_out.completed_work_units,
                        ctrl_out.total_work_units,
                        config.checkpoint_path,
                        ctrl_out.staging_dir.display()
                    );
                    std::process::exit(130);
                }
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
                    checkpoint::cleanup_completed_checkpoint(
                        &config.checkpoint_path,
                        &ctrl_out.staging_dir,
                    );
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

        match distributed::run_worker(
            &addr,
            &div3_ctx,
            &coprime3_ctx,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &handshake_cfg,
            &config.cluster_token,
            &shutdown_flag,
        ) {
            Ok(out) => {
                telemetry_data = out.telemetry;
                explored_ranges_out = out.explored_ranges;
                worker_interrupted = out.interrupted_by_signal;
            }
            Err(fail) => {
                telemetry_data = fail.telemetry;
                explored_ranges_out = fail.explored_ranges;
                worker_error = Some(fail.error);
            }
        }
    } else {
        let trace_enabled = cfg!(feature = "signing") || config.enable_trace;
        let standalone_ckpt_cfg = standalone::StandaloneCheckpointConfig {
            checkpoint_path: config.checkpoint_path.clone(),
            checkpoint_interval_sec: config.checkpoint_interval_sec,
            no_resume: config.no_resume,
            trace_enabled,
        };

        match standalone::run_standalone_with_checkpoint(
            &div3_components,
            &div3_sigma_cache,
            &coprime3_components,
            &coprime3_sigma_cache,
            &threshold,
            &target_min,
            &target_bound,
            &illegal_z_valuations,
            &suffix_abundance,
            stdout_reporter.as_ref().map(|(tx, _)| tx),
            &standalone_ckpt_cfg,
            &handshake_cfg,
            &shutdown_flag,
        ) {
            Ok(standalone_out) => {
                if standalone_out.interrupted_by_signal || !standalone_out.is_complete {
                    if let Some((tx, handle)) = stdout_reporter.take() {
                        drop(tx);
                        let _ = handle.join();
                    }
                    sieve::finalize_sidecar_logger();
                    let _ = fs::remove_file(phase1_trace_path);
                    if standalone_out.interrupted_by_signal {
                        eprintln!(
                            "Standalone search interrupted by signal. Saved checkpoint ({}/{} work units completed) to '{}'. Re-run with the same parameters to resume.",
                            standalone_out.completed_work_units,
                            standalone_out.total_work_units,
                            config.checkpoint_path
                        );
                        std::process::exit(130);
                    } else {
                        eprintln!(
                            "FATAL: Standalone search ended incomplete ({}/{} work units completed, {} math interruption(s)). Checkpoint preserved at '{}'; refusing to sign partial certificate.",
                            standalone_out.completed_work_units,
                            standalone_out.total_work_units,
                            standalone_out.telemetry.math_interruptions,
                            config.checkpoint_path
                        );
                        std::process::exit(1);
                    }
                }

                if trace_enabled {
                    let mut all_trace_paths = standalone_out.committed_trace_paths.clone();
                    if std::path::Path::new(phase1_trace_path).exists() {
                        all_trace_paths.push((usize::MAX, phase1_trace_path.to_string()));
                    }
                    if let Err(e) =
                        distributed::merge_committed_traces(&all_trace_paths, "trace.jsonl")
                    {
                        eprintln!(
                            "FATAL: Failed to merge committed standalone traces into trace.jsonl: {}",
                            e
                        );
                        std::process::exit(1);
                    }
                }
                let _ = fs::remove_file(phase1_trace_path);

                checkpoint::cleanup_completed_checkpoint(
                    &config.checkpoint_path,
                    &standalone_out.staging_dir,
                );

                telemetry_data = standalone_out.telemetry;
                explored_ranges_out = standalone_out.completed_ranges;
                #[cfg(feature = "signing")]
                {
                    distributed_lattice_witnesses = Some(standalone_out.lattice_witnesses);
                    distributed_compositeness_witnesses =
                        Some(standalone_out.compositeness_witnesses);
                }
            }
            Err(e) => {
                if let Some((tx, handle)) = stdout_reporter.take() {
                    drop(tx);
                    let _ = handle.join();
                }
                sieve::finalize_sidecar_logger();
                let _ = fs::remove_file(phase1_trace_path);
                eprintln!("FATAL: Standalone checkpointed search failed: {}", e);
                std::process::exit(1);
            }
        }
    }
    if let Some((tx, handle)) = stdout_reporter.take() {
        drop(tx);
        let _ = handle.join();
    }
    let phase2_elapsed = phase2_start.elapsed();

    // Finalize sidecar logger so all log writes finish before sidecar post-pass and hashing
    sieve::finalize_sidecar_logger();

    // Execute deterministic sidecar resolution post-pass and compute sidecar SHA-256 digest
    if mode != "controller" {
        let budget = sidecar_resolver::SidecarResolutionBudget::from_env();
        match sidecar_resolver::run_sidecar_post_pass(&config.sidecar_path, budget, None) {
            Ok(summary) => {
                if summary.total_candidates > 0 {
                    println!(
                        "=== Sidecar Post-Pass Summary: total={}, resolved_non_matches={}, matches={}, unresolved={} ===",
                        summary.total_candidates,
                        summary.resolved_non_matches,
                        summary.matches_found,
                        summary.unresolved_count
                    );
                }
                telemetry_data.math_interruptions = telemetry_data
                    .math_interruptions
                    .saturating_add(summary.unresolved_count);
            }
            Err(e) => {
                eprintln!("ERROR: Sidecar post-pass failed: {}", e);
                telemetry_data.math_interruptions =
                    telemetry_data.math_interruptions.saturating_add(1);
            }
        }
    }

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
        let receipt = build_worker_task_receipt(
            pid,
            target_min_log10,
            target_max_log10,
            &telemetry_data,
            phase2_elapsed.as_millis(),
            explored_ranges_out,
            worker_error.as_ref(),
        );
        let receipt_path = match write_worker_task_receipts(&receipt, std::path::Path::new(".")) {
            Ok(path) => path,
            Err(e) => {
                eprintln!("ERROR: {}", e);
                std::process::exit(EXIT_RUNTIME_IO_ERROR);
            }
        };
        if let Some(err) = worker_error {
            eprintln!("FATAL: Worker execution failed: {}", err);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        println!(
            "=== Worker Task Receipt Generated: {} ===",
            receipt_path.display()
        );
        if worker_interrupted {
            eprintln!("Worker interrupted by signal. Disconnected cleanly and wrote task receipt.");
            std::process::exit(130);
        }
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
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }

    let bounds_exceeded = telemetry_data.math_interruptions > 0;
    if let Err(reason) =
        validate_certificate_readiness(telemetry_data.math_interruptions, bounds_exceeded)
    {
        eprintln!("ERROR: {}", reason);
        std::process::exit(1);
    }

    if skip_cert {
        if config.skip_cert {
            println!("=== Certificate Generation Skipped (--skip-cert / UALBF_SKIP_CERT) ===");
        } else {
            println!("=== Certificate Generation Skipped due to custom or truncated bounds ===");
        }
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
        eprintln!("{}", StartupError::SigningUnavailable);
        std::process::exit(EXIT_CONFIG_ERROR);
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

        let signing_key = match preloaded_signing_key {
            Some(key) => key,
            None => match load_signing_key(
                config.signing_key_path.as_deref(),
                config.allow_ephemeral_signing_key,
            ) {
                Ok(key) => key,
                Err(e) => {
                    eprintln!("ERROR: {}", e);
                    std::process::exit(1);
                }
            },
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
                Some(telemetry_data.math_interruptions as u64),
                Some(bounds_exceeded),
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
            bounds_exceeded,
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

        let cert_json = match serde_json::to_string_pretty(&cert) {
            Ok(json) => json,
            Err(e) => {
                eprintln!("ERROR: Failed to serialize certificate: {}", e);
                std::process::exit(EXIT_RUNTIME_IO_ERROR);
            }
        };
        if let Err(e) = fs::write("formal_certificate.json", &cert_json) {
            eprintln!("ERROR: Failed to write formal_certificate.json: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        if let Err(e) = fs::write("certificate.json", &cert_json) {
            eprintln!("ERROR: Failed to write certificate.json: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
        println!("=== Certificate Generated: formal_certificate.json & certificate.json ===");
    }
}

pub fn validate_certificate_readiness(
    math_interruptions: usize,
    bounds_exceeded: bool,
) -> Result<(), String> {
    if math_interruptions > 0 || bounds_exceeded {
        return Err(format!(
            "Refusing to sign exhaustion certificate: math_interruptions={}, bounds_exceeded={}.",
            math_interruptions, bounds_exceeded
        ));
    }
    Ok(())
}

#[cfg_attr(not(test), allow(dead_code))]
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
fn preflight_signing_key(
    will_skip_cert: bool,
    mode: &str,
    signing_key_path: Option<&str>,
    allow_ephemeral: bool,
) -> Result<Option<SigningKey>, String> {
    if !will_skip_cert && mode != "worker" {
        load_signing_key(signing_key_path, allow_ephemeral).map(Some)
    } else {
        Ok(None)
    }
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
    fn test_validate_certificate_readiness_fail_closed() {
        assert!(validate_certificate_readiness(0, false).is_ok());
        assert!(validate_certificate_readiness(1, false).is_err());
        assert!(validate_certificate_readiness(0, true).is_err());
        assert!(validate_certificate_readiness(3, true).is_err());
    }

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
    fn test_preflight_signing_key_gating_and_preload() {
        // Standalone & controller without skip_cert require a signing key at startup
        let err = preflight_signing_key(false, "standalone", None, false).unwrap_err();
        assert!(err.contains("no Ed25519 signing key configured"));

        let ctrl_err = preflight_signing_key(false, "controller", None, false).unwrap_err();
        assert!(ctrl_err.contains("no Ed25519 signing key configured"));

        // Worker mode and skip_cert runs do not require a signing key
        assert!(preflight_signing_key(false, "worker", None, false)
            .unwrap()
            .is_none());
        assert!(preflight_signing_key(true, "standalone", None, false)
            .unwrap()
            .is_none());

        // Ephemeral opt-in preloads a valid key at startup
        let ephemeral = preflight_signing_key(false, "standalone", None, true)
            .unwrap()
            .expect("expected preloaded ephemeral signing key");
        assert_eq!(ephemeral.verifying_key().to_bytes().len(), 32);

        // Persistent key file is validated and preloaded at startup
        let seed = [0x24u8; 32];
        let expected_pub = SigningKey::from_bytes(&seed).verifying_key().to_bytes();
        let dir = std::env::temp_dir().join(format!(
            "ualbf_test_preflight_signing_key_{}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();
        let key_path = dir.join("key.bin");
        fs::write(&key_path, seed).unwrap();
        let loaded =
            preflight_signing_key(false, "standalone", Some(key_path.to_str().unwrap()), false)
                .unwrap()
                .expect("expected preloaded persistent signing key");
        assert_eq!(loaded.verifying_key().to_bytes(), expected_pub);
        let _ = fs::remove_dir_all(&dir);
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

        let help = <EngineCli as clap::CommandFactory>::command()
            .render_long_help()
            .to_string();
        assert!(help.contains("1000000000000"));
        assert!(help.contains("base-10"));
    }

    #[test]
    fn test_parse_proof_tree_bound_accepts_valid_and_rejects_invalid_or_unsafe() {
        assert_eq!(parse_proof_tree_bound("0").unwrap(), 0);
        assert_eq!(parse_proof_tree_bound("1000").unwrap(), 1000);
        assert_eq!(
            parse_proof_tree_bound(&dfs_tree::PROOF_TREE_MAX_BOUND.to_string()).unwrap(),
            dfs_tree::PROOF_TREE_MAX_BOUND
        );

        for invalid in ["", "abc", "-1", "+1000", "1e9", "0x10", "1_000"] {
            let err = parse_proof_tree_bound(invalid).unwrap_err();
            assert!(
                err.contains("base-10") && err.contains("Usage:"),
                "Expected clear message and usage hint for '{}', got: {}",
                invalid,
                err
            );
            assert!(
                !err.contains("invalid digit found in string"),
                "Should not leak raw ParseIntError for '{}': {}",
                invalid,
                err
            );
        }

        let above_max = (dfs_tree::PROOF_TREE_MAX_BOUND + 1).to_string();
        for too_large in [
            above_max.as_str(),
            "10000000000000000000000000000000000000",
            "99999999999999999999999999999999999999999999999999",
        ] {
            let err = parse_proof_tree_bound(too_large).unwrap_err();
            assert!(
                err.contains("exceeds the maximum supported safe bound") && err.contains("Usage:"),
                "Expected safe-ceiling message and usage hint for '{}', got: {}",
                too_large,
                err
            );
        }
    }

    #[test]
    fn test_parse_proof_tree_bundle_bound_accepts_up_to_10_45() {
        use crate::types::{Uint, UintExt};

        assert_eq!(parse_proof_tree_bundle_bound("0").unwrap(), Uint::zero());
        assert_eq!(
            parse_proof_tree_bundle_bound("1000").unwrap(),
            Uint::from_u64(1000)
        );
        let b35 = format!("1{}", "0".repeat(35));
        assert_eq!(
            parse_proof_tree_bundle_bound(&b35).unwrap(),
            Uint::from_u64(10).pow(35)
        );
        let b45 = format!("1{}", "0".repeat(45));
        assert_eq!(
            parse_proof_tree_bundle_bound(&b45).unwrap(),
            dfs_tree::proof_tree_bundle_max_bound()
        );
        let above_b45 = (dfs_tree::proof_tree_bundle_max_bound() + Uint::one()).to_string();
        assert!(parse_proof_tree_bundle_bound(&above_b45).is_err());
        assert!(parse_proof_tree_bundle_bound("not_a_number").is_err());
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
            "--threads",
            "4",
        ])
        .unwrap();
        assert!(cli.allow_unverified_gpu);
        assert_eq!(cli.threads, Some(4));
        let map = cli.into_cli_map();
        assert_eq!(map.get("--mode").map(String::as_str), Some("controller"));
        assert_eq!(map.get("--proof-mode").map(String::as_str), Some("pure"));
        assert_eq!(
            map.get("--allow-ephemeral-signing-key").map(String::as_str),
            Some("true")
        );
        assert_eq!(map.get("--threads").map(String::as_str), Some("4"));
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
        )
        .unwrap();
        assert_eq!(config.sidecar_path, custom_path.display().to_string());

        let actual_hash = compute_sidecar_hash(&config.sidecar_path);
        let mut expected_hasher = Sha256::new();
        expected_hasher.update(payload);
        let expected_hash = hex::encode(expected_hasher.finalize());

        let _ = std::fs::remove_file(&custom_path);
        assert_eq!(actual_hash, expected_hash);
    }
}
