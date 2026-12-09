#[cfg(feature = "signing")]
use super::bootstrap::{Phase1Artifacts, RuntimeBootstrap};
#[cfg(feature = "signing")]
use super::modes::ModeExecutionOutcome;
use super::reporter::register_shutdown_signals;
#[cfg(feature = "signing")]
use crate::certificate::{
    compute_required_trace_hash, load_signing_key, Certificate, CertificateCitations,
    ConjectureMetadata, SearchTelemetry, VerificationProfile,
};
use crate::startup::{EXIT_CONFIG_ERROR, EXIT_RUNTIME_IO_ERROR, EXIT_SUCCESS};
use crate::types::{Uint, UintExt};
use crate::{dfs_tree, parse_proof_tree_bound, parse_proof_tree_bundle_bound, proof_tree_io};
#[cfg(feature = "signing")]
use crate::{lean_ffi, policy};
#[cfg(feature = "signing")]
use ed25519_dalek::Signer;
#[cfg(feature = "signing")]
use std::fs;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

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

fn run_certificate_emission_mode<T, F, M>(
    mode_label: &str,
    interrupted_suffix: &str,
    bound_log10: u32,
    threads: Option<usize>,
    emit_fn: F,
    finalize_fn: M,
) -> !
where
    F: FnOnce(&Arc<AtomicBool>) -> Result<T, dfs_tree::ProofTreeError>,
    M: FnOnce(T, &Arc<AtomicBool>) -> String,
{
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

    let start = std::time::Instant::now();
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
    let result = match emit_fn(&shutdown_flag) {
        Ok(val) => val,
        Err(dfs_tree::ProofTreeError::Interrupted {
            nodes_visited,
            leaves_pruned,
        }) => {
            eprintln!(
                "{} interrupted by signal (nodes_visited={}, leaves_pruned={}){}",
                mode_label, nodes_visited, leaves_pruned, interrupted_suffix
            );
            std::process::exit(130);
        }
        Err(err) => {
            eprintln!("ERROR: {} failed: {}", mode_label, err);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
    };

    let summary_line = finalize_fn(result, &shutdown_flag);

    println!(
        "{}",
        serde_json::to_string(&crate::events::SearchEvent::Done {
            target_min_log10: 0,
            target_max_log10: bound_log10,
            elapsed_ms: start.elapsed().as_millis() as u64,
            exhaustive: true,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
        })
        .unwrap()
    );
    println!("{}", summary_line);
    std::process::exit(EXIT_SUCCESS);
}

pub(super) fn run_lean_cert_emission_mode(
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
    let bound_log10 = proof_tree_uint_bound_log10(bound);

    run_certificate_emission_mode(
        "Lean certificate emission",
        ".",
        bound_log10,
        threads,
        |shutdown_flag| {
            dfs_tree::emit_lean_sharded_cert(bound, out_dir, shard_depth, Some(shutdown_flag), true)
        },
        |summary, _shutdown_flag| {
            format!(
                "Emitted sharded Lean 4 certificate for N <= {} to {} (shards={}, module={}.{})",
                summary.bound,
                summary.assembly_path.display(),
                summary.shard_count,
                summary.namespace,
                summary.module_prefix
            )
        },
    )
}

pub(super) fn format_sharded_bundle_summary(summary: &dfs_tree::ShardedBundleSummary) -> String {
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

pub(super) fn run_proof_tree_bundle_mode(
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
    let bound_log10 = proof_tree_uint_bound_log10(bound);

    run_certificate_emission_mode(
        "Sharded proof-tree bundle emission",
        ".",
        bound_log10,
        threads,
        |shutdown_flag| {
            dfs_tree::emit_sharded_proof_tree_bundle(
                bound,
                out_dir,
                shard_depth,
                Some(shutdown_flag),
                true,
            )
        },
        |summary, _shutdown_flag| format_sharded_bundle_summary(&summary),
    )
}

pub(super) fn run_proof_tree_mode(proof_tree_args: Vec<String>) -> ! {
    let bound = parse_proof_tree_bound(&proof_tree_args[0]).unwrap_or_else(|msg| {
        eprintln!("ERROR: {}", msg);
        std::process::exit(EXIT_CONFIG_ERROR);
    });
    let out_path = &proof_tree_args[1];
    if let Err(e) = proof_tree_io::preflight_proof_tree_output_path(out_path) {
        eprintln!(
            "ERROR: Cannot write proof-tree certificate to '{}': {}",
            out_path, e
        );
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }

    let bound_log10 = proof_tree_bound_log10(bound);
    run_certificate_emission_mode(
        "Proof-tree emission",
        "; no output file was written.",
        bound_log10,
        None,
        |shutdown_flag| dfs_tree::emit_bounded_proof_tree_checked(bound, Some(shutdown_flag), true),
        |cert, shutdown_flag| {
            if shutdown_flag.load(std::sync::atomic::Ordering::Relaxed) {
                eprintln!(
                    "Proof-tree emission interrupted by signal before write; no output file was written."
                );
                std::process::exit(130);
            }
            if let Err(e) = proof_tree_io::write_proof_tree_certificate(out_path, &cert) {
                eprintln!(
                    "ERROR: Failed to write proof-tree certificate to '{}': {}",
                    out_path, e
                );
                std::process::exit(EXIT_RUNTIME_IO_ERROR);
            }
            format!(
                "Emitted proof-tree certificate for N <= {} to {}",
                bound, out_path
            )
        },
    )
}

#[cfg(feature = "signing")]
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_formal_certificate(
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

    let bounds_manifest_str = include_str!("../../../bounds_manifest.json");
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
