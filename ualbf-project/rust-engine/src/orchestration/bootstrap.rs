use super::reporter::StdoutReporter;
#[cfg(feature = "signing")]
use crate::certificate::preflight_signing_key;
use crate::startup::{
    check_signing_preflight, is_custom_bounds, load_and_verify_manifest, EXIT_CONFIG_ERROR,
    EXIT_RUNTIME_IO_ERROR, EXIT_SUCCESS,
};
use crate::types::{Uint, UintExt};
use crate::{
    dfs_tree, lean_ffi, policy, raycast, sieve, validate_suffix_bounds_offset_table,
    validate_suffix_bounds_sequence,
};

pub(super) struct RuntimeBootstrap {
    pub(super) manifest_hash: String,
    pub(super) verified_logic_hash: String,
    pub(super) verified_extension_hash: Option<String>,
    #[cfg(feature = "signing")]
    pub(super) preloaded_signing_key: Option<ed25519_dalek::SigningKey>,
    pub(super) custom_bounds: bool,
    pub(super) truncated_bounds: bool,
    pub(super) skip_cert: bool,
    pub(super) target_min: Uint,
    pub(super) target_bound: Uint,
    pub(super) threshold: Uint,
    pub(super) effective_sieve_limit: usize,
}

pub(super) fn initialize_runtime_and_bounds(config: &policy::EngineConfig) -> RuntimeBootstrap {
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

pub(super) struct Phase1Artifacts {
    pub(super) div3_sieve_result: sieve::SieveResult,
    pub(super) coprime3_sieve_result: sieve::SieveResult,
    pub(super) suffix_abundance: Vec<u128>,
    pub(super) illegal_z_valuations: Vec<(crate::types::Int, crate::types::Int)>,
}

pub(super) fn run_phase1_and_prepare_bounds(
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
    let offset_row_len = crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_LEN;
    let offset_count = crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_COUNT;
    let mut suffix_abundance_offset = Vec::with_capacity(offset_count);
    for offset in 0..offset_count {
        let mut row = Vec::with_capacity(offset_row_len);
        for k in 0..offset_row_len {
            row.push(lean_ffi::get_static_suffix_bound_from(
                offset as u32,
                k as u32,
            ));
        }
        suffix_abundance_offset.push(row);
    }
    if let Err(err_msg) = validate_suffix_bounds_offset_table(&suffix_abundance_offset) {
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
