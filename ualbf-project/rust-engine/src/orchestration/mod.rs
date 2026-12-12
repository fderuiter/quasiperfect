mod bootstrap;
mod certificate_emit;
mod init_config;
mod modes;
mod reporter;

#[cfg(test)]
mod tests;

#[cfg(all(feature = "signing", test))]
pub(crate) use certificate_emit::resolve_signing_trace_hash;
pub(crate) use reporter::register_shutdown_signals;

use bootstrap::{initialize_runtime_and_bounds, run_phase1_and_prepare_bounds};
#[cfg(feature = "signing")]
use certificate_emit::emit_formal_certificate;
use init_config::run_init_config_mode;
use modes::{
    finalize_worker_receipt_and_exit, run_controller_mode, run_standalone_mode, run_worker_mode,
};
use reporter::{join_stdout_reporter, spawn_stdout_reporter};

use crate::certificate::{resolve_merged_sidecar_and_hash, validate_certificate_readiness};
use crate::cli::EngineCli;
#[cfg(not(feature = "signing"))]
use crate::startup::StartupError;
use crate::startup::{EXIT_CONFIG_ERROR, EXIT_RUNTIME_IO_ERROR, EXIT_SUCCESS};
use crate::{checkpoint, distributed, policy, sidecar_resolver, sieve};

pub(crate) fn run_engine(mut cli: EngineCli) {
    if let Some(init_target) = cli.init_config {
        run_init_config_mode(&init_target, cli.mode);
    }

    crate::cert_modes::try_run_certificate_emission_mode(&mut cli);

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

    if let Some(bundle_dir) = config.proof_tree_bundle_dir.as_deref() {
        if mode != "worker" {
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
            let shard_depth = config
                .shard_depth
                .unwrap_or(crate::dfs_tree::DEFAULT_SHARD_DEPTH);
            let adaptive_cfg = crate::dfs_tree::AdaptiveShardConfig {
                initial_shard_depth: shard_depth,
                max_shard_nodes: config
                    .max_shard_nodes
                    .unwrap_or(crate::dfs_tree::DEFAULT_MAX_SHARD_NODES),
                max_shard_bytes: config
                    .max_shard_bytes
                    .unwrap_or(crate::dfs_tree::DEFAULT_MAX_SHARD_BYTES),
                split_depth_step: crate::dfs_tree::DEFAULT_ADAPTIVE_SPLIT_DEPTH_STEP,
            };
            let out_dir = std::path::Path::new(bundle_dir);
            let phase2_start = std::time::Instant::now();

            let summary = if mode == "controller" {
                let ctrl_out = match distributed::run_bundle_controller(
                    &config.controller_addr,
                    bootstrap.target_bound,
                    out_dir,
                    &handshake_cfg,
                    &config.cluster_token,
                    distributed::BundleControllerOptions {
                        shutdown_flag: Some(shutdown_flag.as_ref()),
                        drain_timeout: std::time::Duration::from_secs(config.drain_timeout_sec),
                        initial_shard_depth: shard_depth,
                        adaptive_config: adaptive_cfg,
                        no_resume: config.no_resume,
                        #[cfg(test)]
                        heartbeat_timeout_override: None,
                    },
                ) {
                    Ok(out) => out,
                    Err(e) => {
                        eprintln!(
                            "FATAL: Distributed proof-tree bundle controller failed: {}",
                            e
                        );
                        std::process::exit(EXIT_RUNTIME_IO_ERROR);
                    }
                };
                if ctrl_out.interrupted_by_signal || !ctrl_out.is_complete {
                    eprintln!(
                        "Distributed proof-tree bundle controller interrupted by signal ({} completed, {} pending). Checkpoint preserved in '{}'. Re-run with the same parameters to resume.",
                        ctrl_out.total_shards_completed,
                        ctrl_out.pending_shards,
                        out_dir
                            .join(distributed::bundle_controller::DISTRIBUTED_BUNDLE_CHECKPOINT_FILE)
                            .display()
                    );
                    std::process::exit(130);
                }
                ctrl_out
                    .summary
                    .expect("completed bundle controller must produce summary")
            } else {
                match crate::dfs_tree::emit_adaptive_sharded_proof_tree_bundle(
                    bootstrap.target_bound,
                    out_dir,
                    adaptive_cfg,
                    Some(shutdown_flag.as_ref()),
                    true,
                ) {
                    Ok(s) => s,
                    Err(crate::dfs_tree::ProofTreeError::Interrupted {
                        nodes_visited,
                        leaves_pruned,
                    }) => {
                        eprintln!(
                            "Standalone proof-tree bundle emission interrupted by signal (nodes_visited={}, leaves_pruned={}). Checkpoint preserved in '{}'. Re-run to resume.",
                            nodes_visited,
                            leaves_pruned,
                            out_dir.join(".bundle_checkpoint.json").display()
                        );
                        std::process::exit(130);
                    }
                    Err(e) => {
                        eprintln!("FATAL: Standalone proof-tree bundle emission failed: {}", e);
                        std::process::exit(EXIT_RUNTIME_IO_ERROR);
                    }
                }
            };

            println!(
                "{}",
                serde_json::to_string(&crate::events::SearchEvent::Done {
                    target_min_log10: config.target_min_log10,
                    target_max_log10: config.target_max_log10,
                    elapsed_ms: phase2_start.elapsed().as_millis() as u64,
                    exhaustive: true,
                    sieve_limit: config.sieve_limit,
                    effective_sieve_limit: Some(bootstrap.effective_sieve_limit),
                    max_exponent: config.max_exponent,
                })
                .unwrap()
            );
            println!(
                "=== Adaptive Proof-Tree Bundle Emitted: {} (shards={}, sub_skeleton_shards={}, max_level={}, total_nodes={}, total_leaves={}, eliminated_branches={}, root_sha256={}, manifest_sha256={}, elapsed_ms={}) ===",
                summary.manifest_path.display(),
                summary.shard_count,
                summary.sub_skeleton_shards,
                summary.max_level,
                summary.total_nodes,
                summary.total_leaves,
                summary.eliminated_branches,
                summary.root_sha256,
                summary.manifest_sha256,
                total_start.elapsed().as_millis()
            );
            return;
        }
    }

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
    let _phase2_witness_guard = if bootstrap.skip_cert || !cfg!(feature = "signing") {
        Some(crate::math_utils::CompositenessWitnessRecordingGuard::disable())
    } else {
        None
    };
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

    let (sidecar_hash, sidecar_resolution_hash, sidecar_matches_found) = if mode != "worker" {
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
        let resolution_hash = summary_opt
            .as_ref()
            .and_then(|s| s.resolution_bundle_sha256.clone());
        let matches_found = summary_opt.as_ref().map(|s| s.matches_found).unwrap_or(0);
        if let Some(summary) = summary_opt {
            if summary.total_candidates > 0 || summary.overflow_count > 0 {
                println!(
                    "=== Sidecar Post-Pass Summary: total={}, resolved_non_matches={}, matches={}, unresolved={}, overflows={} ===",
                    summary.total_candidates,
                    summary.resolved_non_matches,
                    summary.matches_found,
                    summary.unresolved_count,
                    summary.overflow_count
                );
            }
        }
        (hash, resolution_hash, matches_found)
    } else {
        (String::new(), None, 0)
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
        println!(
            "{}",
            serde_json::to_string(&crate::events::SearchEvent::TelemetrySummary {
                total_branches: outcome.telemetry_data.total_branches,
                abundance_pruned: outcome.telemetry_data.abundance_pruned,
                raycast_pruned: outcome.telemetry_data.raycast_pruned,
                boundary_pruned: outcome.telemetry_data.boundary_pruned,
                math_interruptions: outcome.telemetry_data.math_interruptions,
            })
            .unwrap()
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

    if sidecar_matches_found > 0 {
        eprintln!(
            "ERROR: Refusing to emit non-existence certificate: sidecar resolution discovered {} candidate match(es).",
            sidecar_matches_found
        );
        std::process::exit(1);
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
            &sidecar_resolution_hash,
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
            sidecar_resolution_hash,
            None,
            None,
            bounds_exceeded,
            phase2_elapsed,
            total_start,
        );
    }
}
