use crate::cli::EngineCli;
use crate::orchestration::register_shutdown_signals;
use crate::startup::{EXIT_CONFIG_ERROR, EXIT_RUNTIME_IO_ERROR, EXIT_SUCCESS};
use crate::types::{Uint, UintExt};
use crate::{
    dfs_tree, parse_proof_tree_bound, parse_proof_tree_bundle_bound, proof_tree_io,
    LEAN_CERT_USAGE_HINT, PROOF_TREE_BUNDLE_USAGE_HINT,
};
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

fn validate_cert_mode_threads(threads: Option<usize>) -> Result<(), String> {
    if threads == Some(0) {
        return Err(
            "Invalid --threads value '0': must be at least 1. Specify a positive integer >= 1 (e.g., --threads=4) or omit --threads to use all available cores."
                .to_string(),
        );
    }
    Ok(())
}

fn validate_omega_max_shard_nodes(max_shard_nodes: Option<usize>) -> Result<(), String> {
    if max_shard_nodes == Some(0) {
        return Err("Invalid --max-shard-nodes value '0': must be at least 1.".to_string());
    }
    Ok(())
}

fn omega_cert_error_exit_code(err: &dfs_tree::OmegaCertError) -> i32 {
    match err {
        dfs_tree::OmegaCertError::Interrupted => 130,
        dfs_tree::OmegaCertError::InvalidConfig(_) => EXIT_CONFIG_ERROR,
        dfs_tree::OmegaCertError::SearchExhausted(_)
        | dfs_tree::OmegaCertError::SelfVerificationFailed(_)
        | dfs_tree::OmegaCertError::IoError(_) => EXIT_RUNTIME_IO_ERROR,
    }
}

fn format_omega_cert_error_message(
    err: &dfs_tree::OmegaCertError,
    out_dir: &std::path::Path,
) -> String {
    match err {
        dfs_tree::OmegaCertError::Interrupted => format!(
            "Omega certificate emission interrupted by signal; completed frontier checkpoints are preserved in '{}'. Re-run with the same arguments to resume.",
            out_dir.join(dfs_tree::OMEGA_CHECKPOINT_DIR_NAME).display()
        ),
        dfs_tree::OmegaCertError::InvalidConfig(msg) => {
            format!("ERROR: Omega certificate configuration error: {}", msg)
        }
        _ => format!("ERROR: Omega certificate emission failed: {}", err),
    }
}

fn init_rayon_pool(threads: Option<usize>) {
    if let Err(msg) = validate_cert_mode_threads(threads) {
        eprintln!("ERROR: {}", msg);
        std::process::exit(EXIT_CONFIG_ERROR);
    }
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
    init_rayon_pool(threads);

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

fn run_lean_cert_emission_mode(
    lean_args: Vec<String>,
    shard_depth: Option<usize>,
    threads: Option<usize>,
) -> ! {
    let bound =
        parse_proof_tree_bundle_bound(&lean_args[0], "--emit-lean-cert", LEAN_CERT_USAGE_HINT)
            .unwrap_or_else(|msg| {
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

fn run_omega_cert_emission_mode(
    omega_args: Vec<String>,
    coprime_3: bool,
    isolate_fermat_high_exp: bool,
    shard_depth: Option<usize>,
    max_shard_nodes: Option<usize>,
    threads: Option<usize>,
) -> ! {
    let omega_max: usize = omega_args[0].parse().unwrap_or_else(|_| {
        eprintln!(
            "ERROR: Invalid --emit-omega-cert OMEGA_MAX '{}': expected integer in 1..={}.",
            omega_args[0],
            dfs_tree::MAX_SUPPORTED_OMEGA
        );
        std::process::exit(EXIT_CONFIG_ERROR);
    });
    if omega_max == 0 || omega_max > dfs_tree::MAX_SUPPORTED_OMEGA {
        eprintln!(
            "ERROR: Invalid --emit-omega-cert OMEGA_MAX '{}': must be in 1..={}.",
            omega_max,
            dfs_tree::MAX_SUPPORTED_OMEGA
        );
        std::process::exit(EXIT_CONFIG_ERROR);
    }
    if let Err(msg) = validate_omega_max_shard_nodes(max_shard_nodes) {
        eprintln!("ERROR: {}", msg);
        std::process::exit(EXIT_CONFIG_ERROR);
    }
    let out_dir = std::path::Path::new(&omega_args[1]);
    let cfg = dfs_tree::OmegaSearchConfig {
        omega_max,
        div3: !coprime_3,
        shard_depth: shard_depth.unwrap_or(dfs_tree::DEFAULT_OMEGA_SHARD_DEPTH),
        max_shard_nodes: max_shard_nodes.unwrap_or(dfs_tree::DEFAULT_OMEGA_MAX_SHARD_NODES),
        isolate_fermat_high_exp,
        ..dfs_tree::OmegaSearchConfig::default()
    };

    init_rayon_pool(threads);

    let start = std::time::Instant::now();
    let shutdown_flag = register_shutdown_signals();
    let summary = match dfs_tree::emit_omega_sharded_cert(&cfg, out_dir, Some(&shutdown_flag), true)
    {
        Ok(summary) => summary,
        Err(err) => {
            eprintln!("{}", format_omega_cert_error_message(&err, out_dir));
            std::process::exit(omega_cert_error_exit_code(&err));
        }
    };

    println!(
        "Emitted sharded {}omega(N) <= {} certificate to {} (shards={}, subcerts={}, nodes={}, fuel={}, module={}.{}, elapsed_ms={})",
        if summary.div3 { "3 | N, " } else { "gcd(N, 3) = 1, " },
        summary.omega_max,
        summary.assembly_path.display(),
        summary.shard_count,
        summary.subcert_count,
        summary.total_nodes,
        summary.root_fuel,
        summary.namespace,
        summary.module_prefix,
        start.elapsed().as_millis()
    );
    std::process::exit(EXIT_SUCCESS);
}

fn format_sharded_bundle_summary(summary: &dfs_tree::ShardedBundleSummary) -> String {
    format!(
        "Emitted sharded proof-tree bundle for N <= {} to {} (shards={}, sub_skeleton_shards={}, max_level={}, total_nodes={}, total_leaves={}, eliminated_branches={}, compression_ratio={:.2}, root_sha256={}, manifest_sha256={})",
        summary.bound,
        summary.manifest_path.display(),
        summary.shard_count,
        summary.sub_skeleton_shards,
        summary.max_level,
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
    max_shard_nodes: Option<usize>,
    max_shard_bytes: Option<u64>,
    threads: Option<usize>,
) -> ! {
    let bound = parse_proof_tree_bundle_bound(
        &bundle_args[0],
        "--emit-proof-tree-bundle",
        PROOF_TREE_BUNDLE_USAGE_HINT,
    )
    .unwrap_or_else(|msg| {
        eprintln!("ERROR: {}", msg);
        std::process::exit(EXIT_CONFIG_ERROR);
    });
    if let Err(msg) = validate_omega_max_shard_nodes(max_shard_nodes) {
        eprintln!("ERROR: {}", msg);
        std::process::exit(EXIT_CONFIG_ERROR);
    }
    if max_shard_bytes == Some(0) {
        eprintln!("ERROR: Invalid --max-shard-bytes value '0': must be at least 1.");
        std::process::exit(EXIT_CONFIG_ERROR);
    }
    let out_dir = std::path::Path::new(&bundle_args[1]);
    let shard_depth = shard_depth.unwrap_or(dfs_tree::DEFAULT_SHARD_DEPTH);
    let adaptive_cfg = dfs_tree::AdaptiveShardConfig {
        initial_shard_depth: shard_depth,
        max_shard_nodes: max_shard_nodes
            .map(|n| n as u64)
            .unwrap_or(dfs_tree::DEFAULT_MAX_SHARD_NODES),
        max_shard_bytes: max_shard_bytes.unwrap_or(dfs_tree::DEFAULT_MAX_SHARD_BYTES),
        split_depth_step: dfs_tree::DEFAULT_ADAPTIVE_SPLIT_DEPTH_STEP,
    };
    let bound_log10 = proof_tree_uint_bound_log10(bound);

    run_certificate_emission_mode(
        "Sharded proof-tree bundle emission",
        ".",
        bound_log10,
        threads,
        |shutdown_flag| {
            dfs_tree::emit_adaptive_sharded_proof_tree_bundle(
                bound,
                out_dir,
                adaptive_cfg,
                Some(shutdown_flag.as_ref()),
                true,
            )
        },
        |summary, _shutdown_flag| format_sharded_bundle_summary(&summary),
    )
}

fn run_proof_tree_mode(proof_tree_args: Vec<String>) -> ! {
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

pub(crate) fn try_run_certificate_emission_mode(cli: &mut EngineCli) {
    if let Some(lean_args) = cli.emit_lean_cert.take() {
        run_lean_cert_emission_mode(lean_args, cli.shard_depth, cli.threads);
    }

    if let Some(omega_args) = cli.emit_omega_cert.take() {
        run_omega_cert_emission_mode(
            omega_args,
            cli.coprime_3,
            cli.isolate_fermat_high_exp,
            cli.shard_depth,
            cli.max_shard_nodes,
            cli.threads,
        );
    }

    if let Some(bundle_args) = cli.emit_proof_tree_bundle.take() {
        run_proof_tree_bundle_mode(
            bundle_args,
            cli.shard_depth,
            cli.max_shard_nodes,
            cli.max_shard_bytes,
            cli.threads,
        );
    }

    if let Some(proof_tree_args) = cli.emit_proof_tree.take() {
        run_proof_tree_mode(proof_tree_args);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_format_sharded_bundle_summary_emits_telemetry() {
        let summary = dfs_tree::ShardedBundleSummary {
            bound: "10000".to_string(),
            shard_count: 2,
            sub_skeleton_shards: 0,
            max_level: 0,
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

    #[test]
    fn test_validate_cert_mode_threads_rejects_zero() {
        assert!(validate_cert_mode_threads(None).is_ok());
        assert!(validate_cert_mode_threads(Some(1)).is_ok());
        assert!(validate_cert_mode_threads(Some(8)).is_ok());

        let err = validate_cert_mode_threads(Some(0)).unwrap_err();
        assert!(err.contains("--threads"));
        assert!(err.contains("at least 1"));
    }

    #[test]
    fn test_validate_omega_max_shard_nodes_rejects_zero() {
        assert!(validate_omega_max_shard_nodes(None).is_ok());
        assert!(validate_omega_max_shard_nodes(Some(1)).is_ok());
        assert!(validate_omega_max_shard_nodes(Some(64)).is_ok());

        let err = validate_omega_max_shard_nodes(Some(0)).unwrap_err();
        assert!(err.contains("--max-shard-nodes"));
        assert!(err.contains("at least 1"));
    }

    #[test]
    fn test_omega_cert_error_exit_code_mapping() {
        assert_eq!(
            omega_cert_error_exit_code(&dfs_tree::OmegaCertError::InvalidConfig(
                "max_shard_nodes must be >= 1".to_string()
            )),
            EXIT_CONFIG_ERROR
        );
        assert_eq!(
            omega_cert_error_exit_code(&dfs_tree::OmegaCertError::Interrupted),
            130
        );
        assert_eq!(
            omega_cert_error_exit_code(&dfs_tree::OmegaCertError::IoError("disk full".to_string())),
            EXIT_RUNTIME_IO_ERROR
        );
        assert_eq!(
            omega_cert_error_exit_code(&dfs_tree::OmegaCertError::SearchExhausted(
                "unclosed".to_string()
            )),
            EXIT_RUNTIME_IO_ERROR
        );
        assert_eq!(
            omega_cert_error_exit_code(&dfs_tree::OmegaCertError::SelfVerificationFailed(
                "mismatch".to_string()
            )),
            EXIT_RUNTIME_IO_ERROR
        );
    }

    #[test]
    fn test_format_omega_cert_error_message() {
        let out_dir = std::path::Path::new("/tmp/omega_out");

        let interrupted =
            format_omega_cert_error_message(&dfs_tree::OmegaCertError::Interrupted, out_dir);
        assert!(interrupted.contains("interrupted by signal"));
        assert!(interrupted.contains(dfs_tree::OMEGA_CHECKPOINT_DIR_NAME));
        assert!(interrupted.contains("Re-run with the same arguments to resume."));

        let invalid_cfg = format_omega_cert_error_message(
            &dfs_tree::OmegaCertError::InvalidConfig("checkpoint config mismatch".to_string()),
            out_dir,
        );
        assert_eq!(
            invalid_cfg,
            "ERROR: Omega certificate configuration error: checkpoint config mismatch"
        );

        let io_err = format_omega_cert_error_message(
            &dfs_tree::OmegaCertError::IoError("disk full".to_string()),
            out_dir,
        );
        assert!(io_err.starts_with("ERROR: Omega certificate emission failed:"));
        assert!(io_err.contains("disk full"));
    }
}
