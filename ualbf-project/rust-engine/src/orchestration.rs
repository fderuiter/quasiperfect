#[cfg(feature = "signing")]
use crate::certificate::{
    compute_required_trace_hash, load_signing_key, preflight_signing_key, Certificate,
    CertificateCitations, ConjectureMetadata, SearchTelemetry, VerificationProfile,
};
use crate::certificate::{resolve_merged_sidecar_and_hash, validate_certificate_readiness};
use crate::cli::EngineCli;
#[cfg(not(feature = "signing"))]
use crate::startup::StartupError;
use crate::startup::{
    check_signing_preflight, is_custom_bounds, load_and_verify_manifest, EXIT_CONFIG_ERROR,
    EXIT_RUNTIME_IO_ERROR, EXIT_SUCCESS,
};
use crate::types::{Uint, UintExt};
use crate::worker_receipt::{build_worker_task_receipt, write_worker_task_receipts};
use crate::{
    checkpoint, dfs_tree, distributed, lean_ffi, parse_proof_tree_bound,
    parse_proof_tree_bundle_bound, policy, raycast, sidecar_resolver, sieve, standalone, trace,
    validate_suffix_bounds_sequence,
};
#[cfg(feature = "signing")]
use ed25519_dalek::Signer;
use std::fs;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

const STDOUT_REPORTER_CAPACITY: usize = 1024;
const STDOUT_REPORTER_MAX_BATCH: usize = 256;

type StdoutReporter = (
    crossbeam_channel::Sender<crate::events::SearchEvent>,
    std::thread::JoinHandle<()>,
);

fn run_buffered_reporter_loop<W, F>(
    rx: crossbeam_channel::Receiver<crate::events::SearchEvent>,
    mut acquire_writer: F,
    max_batch: usize,
) where
    W: std::io::Write,
    F: FnMut() -> W,
{
    use std::io::{BufWriter, Write};
    let batch_limit = max_batch.max(1);
    while let Ok(first) = rx.recv() {
        let mut buf = BufWriter::new(acquire_writer());
        if let Ok(json) = serde_json::to_string(&first) {
            let _ = writeln!(buf, "{}", json);
        }
        let mut batch_count = 1usize;
        while batch_count < batch_limit {
            match rx.try_recv() {
                Ok(next) => {
                    if let Ok(json) = serde_json::to_string(&next) {
                        let _ = writeln!(buf, "{}", json);
                    }
                    batch_count += 1;
                }
                Err(_) => break,
            }
        }
        let _ = buf.flush();
    }
}

fn spawn_stdout_reporter() -> StdoutReporter {
    let (tx, rx) =
        crossbeam_channel::bounded::<crate::events::SearchEvent>(STDOUT_REPORTER_CAPACITY);
    let handle = std::thread::spawn(move || {
        let stdout = std::io::stdout();
        run_buffered_reporter_loop(rx, || stdout.lock(), STDOUT_REPORTER_MAX_BATCH);
    });
    (tx, handle)
}

fn join_stdout_reporter(stdout_reporter: &mut Option<StdoutReporter>) {
    if let Some((tx, handle)) = stdout_reporter.take() {
        drop(tx);
        let _ = handle.join();
    }
}

fn register_shutdown_signals() -> Arc<AtomicBool> {
    let shutdown_flag = Arc::new(AtomicBool::new(false));
    #[cfg(unix)]
    {
        let _ =
            signal_hook::flag::register(signal_hook::consts::SIGINT, Arc::clone(&shutdown_flag));
        let _ =
            signal_hook::flag::register(signal_hook::consts::SIGTERM, Arc::clone(&shutdown_flag));
    }
    shutdown_flag
}

fn proof_tree_bound_log10(bound: u128) -> u32 {
    if bound == 0 {
        0
    } else {
        bound.ilog10()
    }
}

fn proof_tree_uint_bound_log10(bound: Uint) -> u32 {
    if bound == Uint::zero() {
        0
    } else {
        bound.to_string().len().saturating_sub(1) as u32
    }
}

#[cfg(feature = "signing")]
pub(crate) fn resolve_signing_trace_hash(
    trace_path: &str,
    precomputed_trace_hash: Option<String>,
) -> Result<String, String> {
    match precomputed_trace_hash {
        Some(hash) => Ok(hash),
        None => compute_required_trace_hash(trace_path),
    }
}

fn run_lean_cert_emission_mode(
    lean_args: Vec<String>,
    shard_depth: Option<usize>,
    threads: Option<usize>,
) -> ! {
    let bound = parse_proof_tree_bundle_bound(&lean_args[0]).unwrap_or_else(|msg| {
        eprintln!("ERROR: {}", msg);
        std::process::exit(EXIT_CONFIG_ERROR);
    });
    let out_dir = std::path::Path::new(&lean_args[1]);
    let shard_depth = shard_depth.unwrap_or(dfs_tree::DEFAULT_SHARD_DEPTH);

    if let Some(num_threads) = threads {
        if let Err(e) = rayon::ThreadPoolBuilder::new()
            .num_threads(num_threads)
            .build_global()
        {
            eprintln!(
                "ERROR: Failed to initialize Rayon worker thread pool with --threads={}: {}",
                num_threads, e
            );
            std::process::exit(EXIT_CONFIG_ERROR);
        }
    }

    let bound_log10 = proof_tree_uint_bound_log10(bound);
    let lean_start = std::time::Instant::now();
    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::SearchScope {
            target_min_log10: 0,
            target_max_log10: bound_log10,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
            exhaustive: true,
            omitted_tail_coverage: None,
        })
        .unwrap()
    );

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

    let summary = match dfs_tree::emit_lean_sharded_cert(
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
                "Lean certificate emission interrupted by signal (nodes_visited={}, leaves_pruned={}).",
                nodes_visited, leaves_pruned
            );
            std::process::exit(130);
        }
        Err(err) => {
            eprintln!("ERROR: Lean certificate emission failed: {}", err);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
    };

    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::Done {
            target_min_log10: 0,
            target_max_log10: bound_log10,
            elapsed_ms: lean_start.elapsed().as_millis() as u64,
            exhaustive: true,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
        })
        .unwrap()
    );
    println!(
        "Emitted sharded Lean 4 certificate for N <= {} to {} (shards={}, module={}.{})",
        summary.bound,
        summary.assembly_path.display(),
        summary.shard_count,
        summary.namespace,
        summary.module_prefix
    );
    std::process::exit(EXIT_SUCCESS);
}

fn format_sharded_bundle_summary(summary: &dfs_tree::ShardedBundleSummary) -> String {
    format!(
        "Emitted sharded proof-tree bundle for N <= {} to {} (shards={}, total_nodes={}, total_leaves={}, eliminated_branches={}, compression_ratio={:.2}, root_sha256={}, manifest_sha256={})",
        summary.bound,
        summary.manifest_path.display(),
        summary.shard_count,
        summary.total_nodes,
        summary.total_leaves,
        summary.eliminated_branches,
        summary.compression_ratio(),
        summary.root_sha256,
        summary.manifest_sha256
    )
}

fn run_proof_tree_bundle_mode(
    bundle_args: Vec<String>,
    shard_depth: Option<usize>,
    threads: Option<usize>,
) -> ! {
    let bound = parse_proof_tree_bundle_bound(&bundle_args[0]).unwrap_or_else(|msg| {
        eprintln!("ERROR: {}", msg);
        std::process::exit(EXIT_CONFIG_ERROR);
    });
    let out_dir = std::path::Path::new(&bundle_args[1]);
    let shard_depth = shard_depth.unwrap_or(dfs_tree::DEFAULT_SHARD_DEPTH);

    if let Some(num_threads) = threads {
        if let Err(e) = rayon::ThreadPoolBuilder::new()
            .num_threads(num_threads)
            .build_global()
        {
            eprintln!(
                "ERROR: Failed to initialize Rayon worker thread pool with --threads={}: {}",
                num_threads, e
            );
            std::process::exit(EXIT_CONFIG_ERROR);
        }
    }

    let bound_log10 = proof_tree_uint_bound_log10(bound);
    let bundle_start = std::time::Instant::now();
    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::SearchScope {
            target_min_log10: 0,
            target_max_log10: bound_log10,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
            exhaustive: true,
            omitted_tail_coverage: None,
        })
        .unwrap()
    );

    let shutdown_flag = register_shutdown_signals();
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
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::Done {
            target_min_log10: 0,
            target_max_log10: bound_log10,
            elapsed_ms: bundle_start.elapsed().as_millis() as u64,
            exhaustive: true,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
        })
        .unwrap()
    );
    println!("{}", format_sharded_bundle_summary(&summary));
    std::process::exit(EXIT_SUCCESS);
}

fn run_proof_tree_mode(proof_tree_args: Vec<String>) -> ! {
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

    let bound_log10 = proof_tree_bound_log10(bound);
    let proof_tree_start = std::time::Instant::now();
    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::SearchScope {
            target_min_log10: 0,
            target_max_log10: bound_log10,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
            exhaustive: true,
            omitted_tail_coverage: None,
        })
        .unwrap()
    );

    let shutdown_flag = register_shutdown_signals();
    let cert = match dfs_tree::emit_bounded_proof_tree_checked(bound, Some(&shutdown_flag), true) {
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
        eprintln!(
            "Proof-tree emission interrupted by signal before write; no output file was written."
        );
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
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::Done {
            target_min_log10: 0,
            target_max_log10: bound_log10,
            elapsed_ms: proof_tree_start.elapsed().as_millis() as u64,
            exhaustive: true,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
        })
        .unwrap()
    );
    println!(
        "Emitted proof-tree certificate for N <= {} to {}",
        bound, out_path
    );
    std::process::exit(EXIT_SUCCESS);
}

struct RuntimeBootstrap {
    manifest_hash: String,
    verified_logic_hash: String,
    verified_extension_hash: Option<String>,
    #[cfg(feature = "signing")]
    preloaded_signing_key: Option<ed25519_dalek::SigningKey>,
    custom_bounds: bool,
    truncated_bounds: bool,
    skip_cert: bool,
    target_min: Uint,
    target_bound: Uint,
    threshold: Uint,
    effective_sieve_limit: usize,
}

fn initialize_runtime_and_bounds(config: &policy::EngineConfig) -> RuntimeBootstrap {
    crate::lean_ffi::initialize_lean_runtime();

    let custom_bounds = is_custom_bounds(
        config.target_min_log10,
        config.target_max_log10,
        crate::lean_ffi::get_target_min_log10(),
        crate::lean_ffi::get_target_max_log10(),
    );
    let truncated_bounds = config.sieve_limit > 0 || config.max_exponent > 0;
    let unverified_stub_fallback = cfg!(feature = "allow-unverified-stub-fallback");
    let will_skip_cert =
        config.skip_cert || custom_bounds || truncated_bounds || unverified_stub_fallback;

    if let Err(err) = check_signing_preflight(
        cfg!(feature = "signing"),
        config.skip_cert,
        custom_bounds || truncated_bounds || unverified_stub_fallback,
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

    #[cfg(feature = "signing")]
    let verified_logic_hash =
        include_str!(concat!(env!("OUT_DIR"), "/verified_logic_hash.txt")).to_string();
    #[cfg(not(feature = "signing"))]
    let verified_logic_hash = "unverified_logic_hash".to_string();
    let verified_extension_hash: Option<String> = None;

    let (_manifest, manifest_hash) = match load_and_verify_manifest(
        &config.proof_manifest,
        crate::manifest_constants::MANIFEST_HASH,
    ) {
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

    print_startup_banners_and_init_pools(config, &manifest_hash, &verified_logic_hash);

    let target_min: Uint = Uint::from_u32(10).pow(config.target_min_log10);
    let target_bound: Uint = Uint::from_u32(10).pow(config.target_max_log10);
    let threshold: Uint = Uint::from_u128(config.prefix_stop as u128);
    let effective_sieve_limit =
        sieve::compute_effective_sieve_limit(config.sieve_limit, threshold, target_bound);

    let skip_cert = log_search_scope_and_skip_cert(
        config,
        effective_sieve_limit,
        truncated_bounds,
        custom_bounds,
    );

    RuntimeBootstrap {
        manifest_hash,
        verified_logic_hash,
        verified_extension_hash,
        #[cfg(feature = "signing")]
        preloaded_signing_key,
        custom_bounds,
        truncated_bounds,
        skip_cert,
        target_min,
        target_bound,
        threshold,
        effective_sieve_limit,
    }
}

fn print_startup_banners_and_init_pools(
    config: &policy::EngineConfig,
    manifest_hash: &str,
    verified_logic_hash: &str,
) {
    let is_verified_build =
        cfg!(feature = "signing") && !cfg!(feature = "allow-unverified-stub-fallback");

    println!("=== Formal Certification Framework ===");
    println!(
        "Verification Status: {}",
        if cfg!(feature = "allow-unverified-stub-fallback") {
            "UNVERIFIED (Stub Fallback Active - Certificate Signing Disabled)"
        } else if is_verified_build {
            "VERIFIED (Signing Enabled)"
        } else {
            "UNVERIFIED (Signing Disabled)"
        }
    );
    println!("Ingested proof manifest: {}", manifest_hash);

    if cfg!(feature = "allow-unverified-stub-fallback") {
        println!();
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!(
            "! WARNING: UNVERIFIED STUB FALLBACK BUILD ACTIVE                               !"
        );
        println!(
            "! Built with `--features allow-unverified-stub-fallback` (benchmark/dev only). !"
        );
        println!(
            "! Exhaustion certificate signing and emission are strictly disabled.           !"
        );
        println!(
            "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
        );
        println!();
    }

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

    lean_ffi::initialize_lean_runtime();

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

    dfs_tree::init_bounds();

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
}

fn log_search_scope_and_skip_cert(
    config: &policy::EngineConfig,
    effective_sieve_limit: usize,
    truncated_bounds: bool,
    custom_bounds: bool,
) -> bool {
    let target_min_log10 = config.target_min_log10;
    let target_max_log10 = config.target_max_log10;
    let sieve_limit = config.sieve_limit;
    let max_exponent = config.max_exponent;
    let prefix_stop = config.prefix_stop;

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
            effective_sieve_limit: Some(effective_sieve_limit),
            max_exponent,
            exhaustive: !truncated_bounds,
            omitted_tail_coverage: Some(true),
        })
        .unwrap()
    );

    let (euler_num, euler_den) = lean_ffi::get_euler_ceiling();
    println!(
        "Euler Ceiling: {}/{} (proven via manifest)",
        euler_num, euler_den
    );

    let mut skip_cert = config.skip_cert;
    if cfg!(feature = "allow-unverified-stub-fallback") {
        println!(
            "WARNING: Unverified stub fallback active (`allow-unverified-stub-fallback`). \
             Exhaustion certificate signing and emission are disabled."
        );
        skip_cert = true;
    }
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
             (dynamic exponents p^(2e) <= target_bound, prefix primes up to {}, \
             post-order omitted-prime tail pruning & exact ray-casting for all suffixes > {}).",
            target_min_log10, target_max_log10, effective_sieve_limit, effective_sieve_limit
        );
    }
    if custom_bounds {
        println!(
            "WARNING: Immutable Bounds constraint violated. The engine prohibits the generation of a 'Formal' certificate if custom, non-standard search bounds are used. The bound must be 10^{} < N < 10^{}. Certificate generation will be skipped.",
            crate::lean_ffi::get_target_min_log10(),
            crate::lean_ffi::get_target_max_log10()
        );
        skip_cert = true;
    }
    skip_cert
}

struct Phase1Artifacts {
    div3_sieve_result: sieve::SieveResult,
    coprime3_sieve_result: sieve::SieveResult,
    suffix_abundance: Vec<u128>,
    illegal_z_valuations: Vec<(crate::types::Int, crate::types::Int)>,
}

fn run_phase1_and_prepare_bounds(
    config: &policy::EngineConfig,
    bootstrap: &RuntimeBootstrap,
    phase1_trace_path: &str,
    stdout_reporter: Option<&StdoutReporter>,
) -> Phase1Artifacts {
    let phase1_trace_writer = if config.mode != "worker" {
        Some(crate::trace::TraceWriter::new(phase1_trace_path))
    } else {
        None
    };
    let phase1_tx = phase1_trace_writer.as_ref().map(|w| &w.sender);

    let (div3_sieve_result, coprime3_sieve_result) = {
        let _phase1_witness_guard =
            crate::math_utils::CompositenessWitnessRecordingGuard::disable();
        sieve::phase1_dual_partition_sieve_with_trace(
            bootstrap.effective_sieve_limit,
            config.max_exponent,
            bootstrap.target_bound,
            phase1_tx,
            stdout_reporter.map(|(tx, _)| tx),
        )
    };
    if let Some(w) = phase1_trace_writer {
        let _ = w.finish();
    }

    println!("GPU sieve execution disabled (CPU-only verified pipeline active).");

    let mut max_factors_needed = 0;
    let mut p_prod = crate::types::Uint::one();
    for p in primal::Primes::all().skip(1) {
        let p_u = crate::types::Uint::from_u64(p as u64);
        let Some(p_sq) = p_u.checked_mul(p_u) else {
            break;
        };
        if let Some(new_p) = p_prod.checked_mul(p_sq) {
            if new_p <= bootstrap.target_bound {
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

    println!("Executing Startup Invariant Validation checks on FFI bounds sequence...");
    if let Err(err_msg) = validate_suffix_bounds_sequence(&suffix_abundance) {
        eprintln!("{}", err_msg);
        sieve::finalize_sidecar_logger();
        std::process::exit(1);
    }
    println!("Startup Invariant Validation Successful: Monotonicity and fixed-point boundary limits are verified.");

    let raycast_sieve_limit = bootstrap.effective_sieve_limit.min(2000) as u64;
    let raycast_max_e = if config.max_exponent == 0 {
        4
    } else {
        config.max_exponent
    };
    let illegal_z_valuations =
        raycast::generate_illegal_z_valuations(raycast_sieve_limit, raycast_max_e);

    #[cfg(feature = "lattice")]
    crate::lattice::clear_lattice_witnesses();
    crate::math_utils::clear_compositeness_witnesses();

    Phase1Artifacts {
        div3_sieve_result,
        coprime3_sieve_result,
        suffix_abundance,
        illegal_z_valuations,
    }
}

struct ModeExecutionOutcome {
    telemetry_data: dfs_tree::DfsTelemetry,
    explored_ranges_out: Vec<distributed::RangeWorkUnit>,
    controller_is_complete: bool,
    controller_state: Option<crate::distributed::ControllerExecutionState>,
    #[cfg(feature = "signing")]
    merged_trace_hash: Option<String>,
    #[cfg(feature = "signing")]
    distributed_lattice_witnesses: Option<Vec<serde_json::Value>>,
    #[cfg(feature = "signing")]
    distributed_compositeness_witnesses:
        Option<Vec<crate::math::factorization::CompositenessWitness>>,
    worker_error: Option<distributed::WorkerError>,
    worker_interrupted: bool,
    committed_sidecar_paths: Vec<(usize, String)>,
    staging_dir_to_cleanup: Option<std::path::PathBuf>,
}

fn run_controller_mode(
    config: &policy::EngineConfig,
    bootstrap: &RuntimeBootstrap,
    phase1: &Phase1Artifacts,
    handshake_cfg: &distributed::HandshakeConfig,
    shutdown_flag: &Arc<AtomicBool>,
    phase1_trace_path: &str,
    stdout_reporter: &mut Option<StdoutReporter>,
) -> ModeExecutionOutcome {
    join_stdout_reporter(stdout_reporter);
    let depth_limit = 1;
    let work_units = if config.sieve_limit == 0 && config.max_exponent == 0 {
        let mut units = distributed::generate_recursive_work_units(
            &bootstrap.target_bound,
            depth_limit,
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        units.extend(distributed::generate_recursive_work_units(
            &bootstrap.target_bound,
            depth_limit,
            crate::obstruction::Mod3Partition::CoprimeTo3,
        ));
        units
    } else {
        let mut units = distributed::generate_work_units(
            &phase1.div3_sieve_result.components,
            &bootstrap.target_bound,
            depth_limit,
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        units.extend(distributed::generate_work_units(
            &phase1.coprime3_sieve_result.components,
            &bootstrap.target_bound,
            depth_limit,
            crate::obstruction::Mod3Partition::CoprimeTo3,
        ));
        units
    };
    let total_work_units = work_units.len();
    let controller_ckpt_cfg = distributed::ControllerCheckpointConfig {
        checkpoint_path: config.checkpoint_path.clone(),
        no_resume: config.no_resume,
    };

    let ctrl_out = match distributed::run_controller_with_options(
        &config.controller_addr,
        work_units,
        &controller_ckpt_cfg,
        handshake_cfg,
        &config.cluster_token,
        distributed::ControllerRunOptions {
            shutdown_flag: Some(shutdown_flag.as_ref()),
            drain_timeout: std::time::Duration::from_secs(config.drain_timeout_sec),
            status_addr: config.status_addr.as_deref(),
            status_interval_sec: config.status_interval_sec,
            checkpoint_interval_sec: config.checkpoint_interval_sec,
        },
    ) {
        Ok(out) => out,
        Err(e) => {
            eprintln!("Controller initialization or execution failed: {}", e);
            std::process::exit(1);
        }
    };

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
    let merged_trace_hash_val =
        match distributed::merge_committed_traces_with_hash(&all_trace_paths, "trace.jsonl") {
            Ok(hash) => hash,
            Err(e) => {
                eprintln!(
                    "FATAL: Failed to merge committed worker traces into trace.jsonl: {}",
                    e
                );
                std::process::exit(1);
            }
        };
    #[cfg(feature = "signing")]
    let merged_trace_hash = Some(merged_trace_hash_val);
    #[cfg(not(feature = "signing"))]
    let _ = merged_trace_hash_val;
    let _ = fs::remove_file(phase1_trace_path);

    if !ctrl_out.interruption_diagnostics.is_empty() {
        println!(
            "Controller recovered from {} worker interruption(s); all committed units are clean.",
            ctrl_out.interruption_diagnostics.len()
        );
    }
    ranges.sort_by(|a, b| {
        a.partition
            .cmp(&b.partition)
            .then_with(|| a.start_bound.cmp(&b.start_bound))
            .then_with(|| a.end_bound.cmp(&b.end_bound))
    });

    ModeExecutionOutcome {
        telemetry_data: tel,
        explored_ranges_out: ranges,
        controller_is_complete: is_complete,
        controller_state: Some(if is_complete {
            crate::distributed::ControllerExecutionState::Completed
        } else {
            crate::distributed::ControllerExecutionState::Failed
        }),
        #[cfg(feature = "signing")]
        merged_trace_hash,
        #[cfg(feature = "signing")]
        distributed_lattice_witnesses: Some(ctrl_out.lattice_witnesses),
        #[cfg(feature = "signing")]
        distributed_compositeness_witnesses: Some(ctrl_out.compositeness_witnesses),
        worker_error: None,
        worker_interrupted: false,
        committed_sidecar_paths: ctrl_out.committed_sidecar_paths,
        staging_dir_to_cleanup: if is_complete {
            Some(ctrl_out.staging_dir)
        } else {
            None
        },
    }
}

fn run_worker_mode(
    config: &policy::EngineConfig,
    bootstrap: &RuntimeBootstrap,
    phase1: &Phase1Artifacts,
    handshake_cfg: &distributed::HandshakeConfig,
    shutdown_flag: &Arc<AtomicBool>,
) -> ModeExecutionOutcome {
    let div3_components = &phase1.div3_sieve_result.components;
    let coprime3_components = &phase1.coprime3_sieve_result.components;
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
        components: div3_components,
        suffix_abundance: &phase1.suffix_abundance,
        total_weight_scaled: div3_weight_scaled,
        sigma_cache: &phase1.div3_sieve_result.sigma_cache,
        max_idx_3: div3_max_idx_3,
        max_idx_5: div3_max_idx_5,
    };
    let coprime3_ctx = distributed::PartitionWorkerContext {
        components: coprime3_components,
        suffix_abundance: &phase1.suffix_abundance,
        total_weight_scaled: coprime3_weight_scaled,
        sigma_cache: &phase1.coprime3_sieve_result.sigma_cache,
        max_idx_3: 0,
        max_idx_5: coprime3_max_idx_5,
    };

    let (telemetry_data, explored_ranges_out, worker_interrupted, worker_error) =
        match distributed::run_worker(
            &config.controller_addr,
            &div3_ctx,
            &coprime3_ctx,
            &bootstrap.threshold,
            &bootstrap.target_min,
            &bootstrap.target_bound,
            &phase1.illegal_z_valuations,
            handshake_cfg,
            &config.cluster_token,
            shutdown_flag,
        ) {
            Ok(out) => (
                out.telemetry,
                out.explored_ranges,
                out.interrupted_by_signal,
                None,
            ),
            Err(fail) => (
                fail.telemetry,
                fail.explored_ranges,
                false,
                Some(fail.error),
            ),
        };

    ModeExecutionOutcome {
        telemetry_data,
        explored_ranges_out,
        controller_is_complete: true,
        controller_state: None,
        #[cfg(feature = "signing")]
        merged_trace_hash: None,
        #[cfg(feature = "signing")]
        distributed_lattice_witnesses: None,
        #[cfg(feature = "signing")]
        distributed_compositeness_witnesses: None,
        worker_error,
        worker_interrupted,
        committed_sidecar_paths: Vec::new(),
        staging_dir_to_cleanup: None,
    }
}

fn run_standalone_mode(
    config: &policy::EngineConfig,
    bootstrap: &RuntimeBootstrap,
    phase1: &Phase1Artifacts,
    handshake_cfg: &distributed::HandshakeConfig,
    shutdown_flag: &Arc<AtomicBool>,
    phase1_trace_path: &str,
    stdout_reporter: &mut Option<StdoutReporter>,
) -> ModeExecutionOutcome {
    let trace_enabled = cfg!(feature = "signing") || config.enable_trace;
    let standalone_ckpt_cfg = standalone::StandaloneCheckpointConfig {
        checkpoint_path: config.checkpoint_path.clone(),
        checkpoint_interval_sec: config.checkpoint_interval_sec,
        no_resume: config.no_resume,
        trace_enabled,
    };

    let standalone_out = match standalone::run_standalone_with_checkpoint(
        &phase1.div3_sieve_result.components,
        &phase1.div3_sieve_result.sigma_cache,
        &phase1.coprime3_sieve_result.components,
        &phase1.coprime3_sieve_result.sigma_cache,
        &bootstrap.threshold,
        &bootstrap.target_min,
        &bootstrap.target_bound,
        &phase1.illegal_z_valuations,
        &phase1.suffix_abundance,
        stdout_reporter.as_ref().map(|(tx, _)| tx),
        &standalone_ckpt_cfg,
        handshake_cfg,
        shutdown_flag,
    ) {
        Ok(out) => out,
        Err(e) => {
            join_stdout_reporter(stdout_reporter);
            sieve::finalize_sidecar_logger();
            let _ = fs::remove_file(phase1_trace_path);
            eprintln!("FATAL: Standalone checkpointed search failed: {}", e);
            std::process::exit(1);
        }
    };

    if standalone_out.interrupted_by_signal || !standalone_out.is_complete {
        join_stdout_reporter(stdout_reporter);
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

    #[cfg(feature = "signing")]
    let mut merged_trace_hash: Option<String> = None;
    if trace_enabled {
        let mut all_trace_paths = standalone_out.committed_trace_paths.clone();
        if std::path::Path::new(phase1_trace_path).exists() {
            all_trace_paths.push((usize::MAX, phase1_trace_path.to_string()));
        }
        match distributed::merge_committed_traces_with_hash(&all_trace_paths, "trace.jsonl") {
            Ok(hash) => {
                #[cfg(feature = "signing")]
                {
                    merged_trace_hash = Some(hash);
                }
                #[cfg(not(feature = "signing"))]
                let _ = hash;
            }
            Err(e) => {
                eprintln!(
                    "FATAL: Failed to merge committed standalone traces into trace.jsonl: {}",
                    e
                );
                std::process::exit(1);
            }
        }
    }
    let _ = fs::remove_file(phase1_trace_path);

    ModeExecutionOutcome {
        telemetry_data: standalone_out.telemetry,
        explored_ranges_out: standalone_out.completed_ranges,
        controller_is_complete: true,
        controller_state: None,
        #[cfg(feature = "signing")]
        merged_trace_hash,
        #[cfg(feature = "signing")]
        distributed_lattice_witnesses: Some(standalone_out.lattice_witnesses),
        #[cfg(feature = "signing")]
        distributed_compositeness_witnesses: Some(standalone_out.compositeness_witnesses),
        worker_error: None,
        worker_interrupted: false,
        committed_sidecar_paths: standalone_out.committed_sidecar_paths,
        staging_dir_to_cleanup: Some(standalone_out.staging_dir),
    }
}

fn finalize_worker_receipt_and_exit(
    config: &policy::EngineConfig,
    outcome: ModeExecutionOutcome,
    phase2_elapsed_ms: u128,
) {
    let pid = std::process::id();
    let receipt = build_worker_task_receipt(
        pid,
        config.target_min_log10,
        config.target_max_log10,
        &outcome.telemetry_data,
        phase2_elapsed_ms,
        outcome.explored_ranges_out,
        outcome.worker_error.as_ref(),
        outcome.worker_interrupted,
    );
    let receipt_path = match write_worker_task_receipts(&receipt, std::path::Path::new(".")) {
        Ok(path) => path,
        Err(e) => {
            eprintln!("ERROR: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
    };
    if let Some(err) = outcome.worker_error {
        eprintln!("FATAL: Worker execution failed: {}", err);
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }
    if outcome.worker_interrupted {
        eprintln!(
            "Worker interrupted by signal. Wrote receipt to '{}'.",
            receipt_path.display()
        );
        std::process::exit(130);
    }
    println!(
        "=== Worker Task Receipt Generated: {} ===",
        receipt_path.display()
    );
}

#[cfg(feature = "signing")]
#[allow(clippy::too_many_arguments)]
fn emit_formal_certificate(
    config: &policy::EngineConfig,
    bootstrap: RuntimeBootstrap,
    phase1: &Phase1Artifacts,
    outcome: ModeExecutionOutcome,
    sidecar_hash: String,
    bounds_exceeded: bool,
    phase2_elapsed: std::time::Duration,
    total_start: std::time::Instant,
) {
    if let Err(e) = crate::certificate::ensure_certificate_signing_allowed() {
        eprintln!("ERROR: {}", e);
        std::process::exit(EXIT_CONFIG_ERROR);
    }

    if let Err(e) =
        crate::distributed::verify_both_partitions_complete(&outcome.explored_ranges_out)
    {
        eprintln!("ERROR: Refusing to generate formal certificate: {}", e);
        std::process::exit(1);
    }

    let trace_path = "trace.jsonl";
    let trace_hash = match resolve_signing_trace_hash(trace_path, outcome.merged_trace_hash) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("ERROR: {}", e);
            std::process::exit(1);
        }
    };

    let signing_key = match bootstrap.preloaded_signing_key {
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
            &bootstrap.manifest_hash,
            &bootstrap.verified_logic_hash,
            bootstrap.verified_extension_hash.as_deref(),
            outcome.telemetry_data.total_branches,
            config.target_min_log10,
            config.target_max_log10,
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
            serde_json::to_value(&outcome.explored_ranges_out).ok(),
            Some(&config.proof_mode),
            Some(&sidecar_hash),
            Some(outcome.telemetry_data.math_interruptions as u64),
            Some(bounds_exceeded),
        );
        let signature = signing_key.sign(payload_to_sign.as_bytes());
        (
            hex::encode(signature.to_bytes()),
            hex::encode(signing_key.verifying_key().to_bytes()),
        )
    };

    let telemetry = SearchTelemetry {
        target_min_log10: config.target_min_log10,
        target_max_log10: config.target_max_log10,
        sieve_limit: config.sieve_limit,
        max_exponent: config.max_exponent,
        prefix_stop: config.prefix_stop,
        total_branches_searched: outcome.telemetry_data.total_branches,
        abundance_pruned: outcome.telemetry_data.abundance_pruned,
        raycast_pruned: outcome.telemetry_data.raycast_pruned,
        boundary_pruned: outcome.telemetry_data.boundary_pruned,
        phase1_retained: phase1.div3_sieve_result.components.len()
            + phase1.coprime3_sieve_result.components.len(),
        phase1_pruned: phase1.div3_sieve_result.pruned + phase1.coprime3_sieve_result.pruned,
        phase1_trial_only: phase1.div3_sieve_result.trial_only
            + phase1.coprime3_sieve_result.trial_only,
        phase1_ecm_fallback: phase1.div3_sieve_result.ecm_fallback
            + phase1.coprime3_sieve_result.ecm_fallback,
        phase1_execution_time_ms: phase1
            .div3_sieve_result
            .execution_time_ms
            .max(phase1.coprime3_sieve_result.execution_time_ms),
        search_space_density: outcome.telemetry_data.search_space_density,
        math_interruptions: outcome.telemetry_data.math_interruptions,
        phase2_execution_time_ms: phase2_elapsed.as_millis(),
        total_execution_time_ms: total_start.elapsed().as_millis(),
        baseline_min_prime_factors: lean_ffi::get_baseline_min_prime_factors(),
        prasad_sunitha_bound: lean_ffi::get_prasad_sunitha_bound(),
        trace_hash: trace_hash.clone(),
        sidecar_hash: sidecar_hash.clone(),
        factorization_depth: crate::lean_ffi::get_pollard_rho_iteration_limit(),
        bounds_exceeded,
        explored_ranges: outcome.explored_ranges_out,
        verification_profile: config.sampling_rate.map(|rate| VerificationProfile {
            sampling_rate: rate,
            deterministic_seed: config.deterministic_seed.unwrap_or(0),
        }),
    };

    let bounds_manifest_str = include_str!("../../bounds_manifest.json");
    let bounds_json: serde_json::Value =
        serde_json::from_str(bounds_manifest_str).expect("Failed to parse bounds_manifest.json");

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

    let lattice_witnesses = if let Some(witnesses) = outcome.distributed_lattice_witnesses {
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

    let compositeness_witnesses =
        if let Some(witnesses) = outcome.distributed_compositeness_witnesses {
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
        manifest_hash: bootstrap.manifest_hash,
        verified_logic_hash: bootstrap.verified_logic_hash,
        verified_extension_hash: bootstrap.verified_extension_hash,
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

fn write_starter_config_file(path: &std::path::Path, json: &str) -> Result<(), String> {
    use std::io::Write;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| {
            if e.kind() == std::io::ErrorKind::AlreadyExists {
                format!(
                    "Refusing to overwrite existing configuration file '{}'; remove it or choose a different path.",
                    path.display()
                )
            } else {
                format!(
                    "Failed to create starter configuration file '{}': {}",
                    path.display(),
                    e
                )
            }
        })?;
    file.write_all(json.as_bytes())
        .and_then(|_| file.write_all(b"\n"))
        .map_err(|e| {
            format!(
                "Failed to write starter configuration file '{}': {}",
                path.display(),
                e
            )
        })
}

fn run_init_config_mode(target: &str, mode: Option<crate::cli::EngineModeArg>) -> ! {
    let mode_str = mode.map_or("standalone", crate::cli::EngineModeArg::as_str);
    let starter = policy::ConfigFile::starter_for_mode(mode_str);
    let json = match starter.to_json_pretty() {
        Ok(json) => json,
        Err(e) => {
            eprintln!("ERROR: Failed to serialize starter configuration: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
    };

    if target == "-" {
        println!("{}", json);
        std::process::exit(EXIT_SUCCESS);
    }

    let path = std::path::Path::new(target);
    if let Err(err) = write_starter_config_file(path, &json) {
        eprintln!("ERROR: {}", err);
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }
    println!("Wrote starter {} configuration to {}", mode_str, target);
    std::process::exit(EXIT_SUCCESS);
}

pub(crate) fn run_engine(cli: EngineCli) {
    if let Some(init_target) = cli.init_config {
        run_init_config_mode(&init_target, cli.mode);
    }

    if let Some(lean_args) = cli.emit_lean_cert {
        run_lean_cert_emission_mode(lean_args, cli.shard_depth, cli.threads);
    }

    if let Some(bundle_args) = cli.emit_proof_tree_bundle {
        run_proof_tree_bundle_mode(bundle_args, cli.shard_depth, cli.threads);
    }

    if let Some(proof_tree_args) = cli.emit_proof_tree {
        run_proof_tree_mode(proof_tree_args);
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
    let bootstrap = initialize_runtime_and_bounds(config);

    let mode = config.mode.as_str();
    let mut stdout_reporter = if mode != "worker" {
        Some(spawn_stdout_reporter())
    } else {
        None
    };

    let phase1_trace_path = "trace_phase1.jsonl";
    let phase1 = run_phase1_and_prepare_bounds(
        config,
        &bootstrap,
        phase1_trace_path,
        stdout_reporter.as_ref(),
    );

    let handshake_cfg = distributed::HandshakeConfig {
        target_min_log10: config.target_min_log10,
        target_max_log10: config.target_max_log10,
        sieve_limit: config.sieve_limit,
        max_exponent: config.max_exponent,
        prefix_stop: config.prefix_stop,
        proof_mode: config.proof_mode.clone(),
        manifest_hash: bootstrap.manifest_hash.clone(),
        verified_logic_hash: bootstrap.verified_logic_hash.clone(),
    };
    let shutdown_flag = register_shutdown_signals();

    let phase2_start = std::time::Instant::now();
    let mut outcome = match mode {
        "controller" => run_controller_mode(
            config,
            &bootstrap,
            &phase1,
            &handshake_cfg,
            &shutdown_flag,
            phase1_trace_path,
            &mut stdout_reporter,
        ),
        "worker" => run_worker_mode(config, &bootstrap, &phase1, &handshake_cfg, &shutdown_flag),
        _ => run_standalone_mode(
            config,
            &bootstrap,
            &phase1,
            &handshake_cfg,
            &shutdown_flag,
            phase1_trace_path,
            &mut stdout_reporter,
        ),
    };
    join_stdout_reporter(&mut stdout_reporter);
    let phase2_elapsed = phase2_start.elapsed();

    sieve::finalize_sidecar_logger();

    let sidecar_hash = if mode != "worker" {
        if let Err(e) = distributed::merge_committed_sidecars(
            &outcome.committed_sidecar_paths,
            &config.sidecar_path,
        ) {
            eprintln!(
                "FATAL: Failed to merge committed sidecar artifacts into '{}': {}",
                config.sidecar_path, e
            );
            std::process::exit(1);
        }
        if let Some(ref staging_dir) = outcome.staging_dir_to_cleanup {
            checkpoint::cleanup_completed_checkpoint(&config.checkpoint_path, staging_dir);
        }

        let budget = sidecar_resolver::SidecarResolutionBudget::from_env();
        let (summary_opt, hash) = resolve_merged_sidecar_and_hash(
            &config.sidecar_path,
            budget,
            None,
            &mut outcome.telemetry_data,
        );
        if let Some(summary) = summary_opt {
            if summary.total_candidates > 0 {
                println!(
                    "=== Sidecar Post-Pass Summary: total={}, resolved_non_matches={}, matches={}, unresolved={} ===",
                    summary.total_candidates,
                    summary.resolved_non_matches,
                    summary.matches_found,
                    summary.unresolved_count
                );
            }
        }
        hash
    } else {
        String::new()
    };

    #[cfg(not(feature = "signing"))]
    let trace_hash = "unverified_trace_hash".to_string();

    if mode != "worker" {
        println!(
            "=== Search Telemetry Summary: total_branches={}, abundance_pruned={}, raycast_pruned={}, boundary_pruned={}, math_interruptions={} ===",
            outcome.telemetry_data.total_branches,
            outcome.telemetry_data.abundance_pruned,
            outcome.telemetry_data.raycast_pruned,
            outcome.telemetry_data.boundary_pruned,
            outcome.telemetry_data.math_interruptions
        );
    }

    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::Done {
            target_min_log10: config.target_min_log10,
            target_max_log10: config.target_max_log10,
            elapsed_ms: phase2_elapsed.as_millis() as u64,
            exhaustive: !bootstrap.truncated_bounds
                && outcome.telemetry_data.math_interruptions == 0
                && outcome.controller_is_complete,
            sieve_limit: config.sieve_limit,
            effective_sieve_limit: Some(bootstrap.effective_sieve_limit),
            max_exponent: config.max_exponent,
        })
        .unwrap()
    );

    if mode == "worker" {
        finalize_worker_receipt_and_exit(config, outcome, phase2_elapsed.as_millis());
        return;
    }

    if mode == "controller"
        && outcome.controller_state != Some(crate::distributed::ControllerExecutionState::Completed)
    {
        eprintln!(
            "ERROR: Refusing to generate certificate: Controller execution state is not Completed (state: {:?})",
            outcome.controller_state
        );
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }

    let bounds_exceeded = outcome.telemetry_data.math_interruptions > 0;
    if let Err(reason) =
        validate_certificate_readiness(outcome.telemetry_data.math_interruptions, bounds_exceeded)
    {
        eprintln!("ERROR: {}", reason);
        std::process::exit(1);
    }

    if bootstrap.skip_cert {
        if cfg!(feature = "allow-unverified-stub-fallback") {
            println!("=== Certificate Generation Skipped (unverified stub fallback active) ===");
        } else if config.skip_cert {
            println!("=== Certificate Generation Skipped (--skip-cert / UALBF_SKIP_CERT) ===");
        } else {
            println!("=== Certificate Generation Skipped due to custom or truncated bounds ===");
        }
        return;
    }

    if mode == "controller" && !outcome.controller_is_complete {
        println!("=== Certificate Generation Skipped due to incomplete distributed search ===");
        return;
    }

    #[cfg(not(feature = "signing"))]
    {
        let _ = (
            &total_start,
            &bootstrap.verified_extension_hash,
            &sidecar_hash,
            &trace_hash,
            &bootstrap.manifest_hash,
            &bootstrap.verified_logic_hash,
            &bootstrap.custom_bounds,
            &phase1,
        );
        eprintln!("{}", StartupError::SigningUnavailable);
        std::process::exit(EXIT_CONFIG_ERROR);
    }

    #[cfg(feature = "signing")]
    {
        let _ = bootstrap.custom_bounds;
        emit_formal_certificate(
            config,
            bootstrap,
            &phase1,
            outcome,
            sidecar_hash,
            bounds_exceeded,
            phase2_elapsed,
            total_start,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::{send_event, SearchEvent};
    use std::io::{self, Write};
    use std::sync::{Arc, Mutex};

    #[derive(Clone, Default)]
    struct CountingWriterState {
        bytes: Vec<u8>,
        flush_count: usize,
    }

    struct SharedCountingWriter {
        state: Arc<Mutex<CountingWriterState>>,
    }

    impl Write for SharedCountingWriter {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.state.lock().unwrap().bytes.extend_from_slice(buf);
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            self.state.lock().unwrap().flush_count += 1;
            Ok(())
        }
    }

    #[test]
    fn test_buffered_reporter_batches_flushes_and_delivers_all_critical_events() {
        let state = Arc::new(Mutex::new(CountingWriterState::default()));
        let capacity = 8;
        let (tx, rx) = crossbeam_channel::bounded::<SearchEvent>(capacity);

        // Pre-fill bounded channel with a burst of droppable progress events beyond capacity.
        for i in 0..64 {
            send_event(
                &tx,
                SearchEvent::StatusUpdate {
                    c: i,
                    total_weight_scaled: 100,
                    comp: 1,
                    pr: 0,
                    active_str: "3".to_string(),
                    prefixes: i,
                    ap: 0,
                },
            );
        }
        assert_eq!(
            rx.len(),
            capacity,
            "Bounded reporter channel must cap queued progress events at capacity"
        );

        let writer_state = Arc::clone(&state);
        let handle = std::thread::spawn(move || {
            run_buffered_reporter_loop(
                rx,
                || SharedCountingWriter {
                    state: Arc::clone(&writer_state),
                },
                STDOUT_REPORTER_MAX_BATCH,
            );
        });

        let critical_events = vec![
            SearchEvent::SearchScope {
                target_min_log10: 37,
                target_max_log10: 43,
                sieve_limit: 0,
                effective_sieve_limit: None,
                max_exponent: 0,
                exhaustive: true,
                omitted_tail_coverage: Some(true),
            },
            SearchEvent::Phase {
                phase: 2,
                name: "DFS".to_string(),
            },
            SearchEvent::Candidate {
                len: 2,
                factors_str: "225".to_string(),
                rem_str: String::new(),
            },
            SearchEvent::Overflow {
                p: "7".to_string(),
                pow: 2,
            },
            SearchEvent::UnresolvedCandidate {
                n_l: "9".to_string(),
                z: "5".to_string(),
                required_s_r: "19".to_string(),
                reason: "budget".to_string(),
            },
            SearchEvent::DFSInterrupted {
                total_branches: 10,
                ap: 1,
                rp: 2,
                bp: 0,
                math_interruptions: 1,
                error_metadata: "interrupted".to_string(),
                range: crate::distributed::RangeWorkUnit {
                    partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                    start_bound: vec![],
                    end_bound: vec![],
                },
            },
            SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 2,
                bp: 0,
                math_interruptions: 0,
                range: crate::distributed::RangeWorkUnit {
                    partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                    start_bound: vec![],
                    end_bound: vec![],
                },
            },
            SearchEvent::Done {
                target_min_log10: 37,
                target_max_log10: 43,
                elapsed_ms: 42,
                exhaustive: true,
                sieve_limit: 0,
                effective_sieve_limit: None,
                max_exponent: 0,
            },
        ];

        for event in critical_events {
            send_event(&tx, event);
        }

        drop(tx);
        handle.join().expect("Reporter thread must join cleanly");

        let guard = state.lock().unwrap();
        let output = String::from_utf8(guard.bytes.clone()).unwrap();
        let parsed: Vec<SearchEvent> = output
            .lines()
            .map(|line| serde_json::from_str::<SearchEvent>(line).unwrap())
            .collect();

        // At least the 8 pre-filled StatusUpdates + all 8 critical events were written.
        assert!(parsed.len() >= 16);
        // Batched flushing must perform strictly fewer flushes than individual events.
        assert!(
            guard.flush_count < parsed.len(),
            "Expected batched flushing ({} flushes for {} events)",
            guard.flush_count,
            parsed.len()
        );

        assert!(parsed
            .iter()
            .any(|e| matches!(e, SearchEvent::SearchScope { .. })));
        assert!(parsed
            .iter()
            .any(|e| matches!(e, SearchEvent::Phase { .. })));
        assert!(parsed
            .iter()
            .any(|e| matches!(e, SearchEvent::Candidate { .. })));
        assert!(parsed
            .iter()
            .any(|e| matches!(e, SearchEvent::Overflow { .. })));
        assert!(parsed
            .iter()
            .any(|e| matches!(e, SearchEvent::UnresolvedCandidate { .. })));
        assert!(parsed
            .iter()
            .any(|e| matches!(e, SearchEvent::DFSInterrupted { .. })));
        assert!(parsed
            .iter()
            .any(|e| matches!(e, SearchEvent::DFSComplete { .. })));
        assert!(parsed.iter().any(|e| matches!(e, SearchEvent::Done { .. })));
    }

    #[test]
    fn test_write_starter_config_file_creates_new_and_refuses_overwrite() {
        let dir = std::env::temp_dir().join(format!(
            "ualbf_test_init_config_write_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let target = dir.join("starter.json");
        let starter_json = policy::ConfigFile::starter_for_mode("standalone")
            .to_json_pretty()
            .expect("starter config should serialize");

        write_starter_config_file(&target, &starter_json)
            .expect("writing starter config to new path should succeed");
        let written = fs::read_to_string(&target).unwrap();
        assert_eq!(written, format!("{}\n", starter_json));

        let err = write_starter_config_file(&target, r#"{"mode": "worker"}"#)
            .expect_err("writing to an existing path must fail");
        assert!(
            err.contains("Refusing to overwrite existing configuration file"),
            "Unexpected error message: {}",
            err
        );
        assert_eq!(
            fs::read_to_string(&target).unwrap(),
            format!("{}\n", starter_json),
            "Existing configuration file must remain untouched"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_format_sharded_bundle_summary_emits_telemetry() {
        let summary = dfs_tree::ShardedBundleSummary {
            bound: "10000".to_string(),
            shard_count: 2,
            total_nodes: 10,
            total_leaves: 6,
            eliminated_branches: 25,
            manifest_path: std::path::PathBuf::from("/tmp/bundle/bundle_manifest.json"),
            root_sha256: "abc123".to_string(),
            manifest_sha256: "def456".to_string(),
        };
        let rendered = format_sharded_bundle_summary(&summary);
        assert!(rendered.contains("shards=2"));
        assert!(rendered.contains("total_nodes=10"));
        assert!(rendered.contains("total_leaves=6"));
        assert!(rendered.contains("eliminated_branches=25"));
        assert!(rendered.contains("compression_ratio=2.50"));
        assert!(rendered.contains("root_sha256=abc123"));
        assert!(rendered.contains("manifest_sha256=def456"));
    }
}
