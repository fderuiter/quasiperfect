use super::bootstrap::{Phase1Artifacts, RuntimeBootstrap};
use super::reporter::{join_stdout_reporter, StdoutReporter};
use crate::startup::EXIT_RUNTIME_IO_ERROR;
use crate::worker_receipt::{build_worker_task_receipt, write_worker_task_receipts};
use crate::{dfs_tree, distributed, policy, sieve, standalone};
use std::fs;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

pub(super) struct ModeExecutionOutcome {
    pub(super) telemetry_data: dfs_tree::DfsTelemetry,
    pub(super) explored_ranges_out: Vec<distributed::RangeWorkUnit>,
    pub(super) controller_is_complete: bool,
    pub(super) controller_state: Option<crate::distributed::ControllerExecutionState>,
    #[cfg(feature = "signing")]
    pub(super) merged_trace_hash: Option<String>,
    #[cfg(feature = "signing")]
    pub(super) distributed_lattice_witnesses: Option<Vec<serde_json::Value>>,
    #[cfg(feature = "signing")]
    pub(super) distributed_compositeness_witnesses:
        Option<Vec<crate::math::factorization::CompositenessWitness>>,
    pub(super) worker_error: Option<distributed::WorkerError>,
    pub(super) worker_interrupted: bool,
    pub(super) committed_sidecar_paths: Vec<(usize, String)>,
    pub(super) staging_dir_to_cleanup: Option<std::path::PathBuf>,
}

pub(super) fn run_controller_mode(
    config: &policy::EngineConfig,
    bootstrap: &RuntimeBootstrap,
    phase1: &Phase1Artifacts,
    handshake_cfg: &distributed::HandshakeConfig,
    shutdown_flag: &Arc<AtomicBool>,
    phase1_trace_path: &str,
    stdout_reporter: &mut Option<StdoutReporter>,
) -> ModeExecutionOutcome {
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
            event_sender: stdout_reporter.as_ref().map(|(tx, _)| tx),
            #[cfg(test)]
            heartbeat_timeout_override: None,
        },
    ) {
        Ok(out) => out,
        Err(e) => {
            join_stdout_reporter(stdout_reporter);
            eprintln!("Controller initialization or execution failed: {}", e);
            std::process::exit(1);
        }
    };

    if ctrl_out.interrupted_by_signal {
        join_stdout_reporter(stdout_reporter);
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
        join_stdout_reporter(stdout_reporter);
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

pub(super) fn run_worker_mode(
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

pub(super) fn run_standalone_mode(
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

pub(super) fn finalize_worker_receipt_and_exit(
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
