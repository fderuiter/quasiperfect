use crate::profile::{load_profile, load_profile_readonly, PerformanceProfile};
use std::collections::HashMap;

use super::parse::{explicit_option_source, parse_strict_bool, parse_typed};
use super::{ConfigError, ConfigFile, EngineConfig};

pub fn build_config_from_maps(
    cli_map: &HashMap<String, String>,
    vars_map: &HashMap<String, String>,
) -> Result<EngineConfig, ConfigError> {
    for key in vars_map.keys() {
        if key.contains("GPU") {
            eprintln!(
                "WARNING: Environment variable '{}' is deprecated. The unverified GPU path has been eliminated; all calculations now run securely on the CPU.",
                key
            );
        }
    }
    for removed_var in ["UALBF_ENABLE_DIAGNOSTICS", "UALBF_FP_RATE"] {
        if vars_map.contains_key(removed_var) {
            return Err(ConfigError::RemovedEnvVar {
                env_var: removed_var.to_string(),
            });
        }
    }

    let config_path = if let Some(v) = cli_map.get("--config") {
        Some(v.clone())
    } else {
        vars_map
            .get("UALBF_CONFIG")
            .map(|v| v.trim().to_string())
            .filter(|v| !v.is_empty())
    };
    let config_file = match config_path.as_deref() {
        Some(path) => ConfigFile::load_from_path(path)?,
        None => ConfigFile::default(),
    };
    let file_keys = config_file.explicit_keys();

    let dry_run = match cli_map.get("--dry-run") {
        Some(v) => parse_strict_bool(v, "--dry-run", "(CLI-only)")?,
        None => false,
    };

    let get_opt = |cli_key: &str, env_key: &str| -> Option<String> {
        if let Some(v) = cli_map.get(cli_key) {
            Some(v.clone())
        } else {
            vars_map.get(env_key).cloned()
        }
    };

    let target_min_opt = get_opt("--target-min-log10", "UALBF_TARGET_MIN_LOG10");
    let has_explicit_target_min =
        target_min_opt.is_some() || config_file.target_min_log10.is_some();

    let target_max_log10 = match get_opt("--target-max-log10", "UALBF_TARGET_MAX_LOG10") {
        Some(v) => parse_typed::<u32>(&v, "--target-max-log10", "UALBF_TARGET_MAX_LOG10", "u32")?,
        None => config_file
            .target_max_log10
            .unwrap_or_else(crate::lean_ffi::get_target_max_log10),
    };

    let manifest_min = crate::lean_ffi::get_target_min_log10();
    let allow_sub_manifest_benchmark =
        cfg!(feature = "allow-unverified-stub-fallback") && target_max_log10 < manifest_min;

    let target_min_log10 = match target_min_opt {
        Some(v) => parse_typed::<u32>(&v, "--target-min-log10", "UALBF_TARGET_MIN_LOG10", "u32")?,
        None => config_file.target_min_log10.unwrap_or(
            if allow_sub_manifest_benchmark && !has_explicit_target_min {
                0
            } else {
                manifest_min
            },
        ),
    };

    let sieve_limit = match get_opt("--sieve-limit", "UALBF_SIEVE_LIMIT") {
        Some(v) => parse_typed::<usize>(&v, "--sieve-limit", "UALBF_SIEVE_LIMIT", "usize")?,
        None => config_file
            .sieve_limit
            .unwrap_or_else(crate::lean_ffi::get_sieve_limit),
    };

    let max_exponent = match get_opt("--max-exponent", "UALBF_MAX_EXPONENT") {
        Some(v) => parse_typed::<u32>(&v, "--max-exponent", "UALBF_MAX_EXPONENT", "u32")?,
        None => config_file
            .max_exponent
            .unwrap_or_else(crate::lean_ffi::get_max_exponent),
    };

    let prefix_stop = match get_opt("--prefix-stop", "UALBF_PREFIX_STOP_THRESHOLD") {
        Some(v) => parse_typed::<u64>(&v, "--prefix-stop", "UALBF_PREFIX_STOP_THRESHOLD", "u64")?,
        None => config_file
            .prefix_stop
            .unwrap_or_else(crate::lean_ffi::get_prefix_stop_threshold),
    };

    let proof_manifest = get_opt("--proof-manifest", "UALBF_PROOF_MANIFEST")
        .or(config_file.proof_manifest)
        .unwrap_or_else(|| "../proof_manifest.json".to_string());

    let mode_raw = get_opt("--mode", "UALBF_MODE")
        .or(config_file.mode)
        .unwrap_or_else(|| "standalone".to_string());
    let mode = match mode_raw.to_lowercase().as_str() {
        "standalone" => "standalone".to_string(),
        "controller" => "controller".to_string(),
        "worker" => "worker".to_string(),
        _ => return Err(ConfigError::InvalidMode { value: mode_raw }),
    };

    let controller_addr = get_opt("--controller-addr", "UALBF_CONTROLLER_ADDR")
        .or(config_file.controller_addr)
        .unwrap_or_else(|| "127.0.0.1:8080".to_string());

    let status_addr = get_opt("--status-addr", "UALBF_STATUS_ADDR")
        .or(config_file.status_addr)
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty());

    let status_interval_sec = match get_opt("--status-interval-sec", "UALBF_STATUS_INTERVAL_SEC") {
        Some(v) => parse_typed::<u64>(
            &v,
            "--status-interval-sec",
            "UALBF_STATUS_INTERVAL_SEC",
            "u64",
        )?,
        None => config_file.status_interval_sec.unwrap_or(30),
    };

    let cluster_token = get_opt("--cluster-token", "UALBF_CLUSTER_TOKEN")
        .or(config_file.cluster_token)
        .unwrap_or_default();

    let perf_profile = if let Some(p) = config_file.profile {
        let defaults = PerformanceProfile::default();
        PerformanceProfile {
            pollard_rho_batch_size: p
                .pollard_rho_batch_size
                .unwrap_or(defaults.pollard_rho_batch_size),
            active_prime_slots: p.active_prime_slots.unwrap_or(defaults.active_prime_slots),
            engine_telemetry_interval_ms: p
                .engine_telemetry_interval_ms
                .unwrap_or(defaults.engine_telemetry_interval_ms),
            dashboard_telemetry_interval_ms: p
                .dashboard_telemetry_interval_ms
                .unwrap_or(defaults.dashboard_telemetry_interval_ms),
        }
    } else if dry_run {
        load_profile_readonly()
    } else {
        load_profile()
    };

    let sampling_rate = match get_opt("--sampling-rate", "UALBF_SAMPLING_RATE") {
        Some(v) => Some(parse_typed::<f64>(
            &v,
            "--sampling-rate",
            "UALBF_SAMPLING_RATE",
            "f64",
        )?),
        None => config_file.sampling_rate,
    };

    let deterministic_seed = match get_opt("--deterministic-seed", "UALBF_DETERMINISTIC_SEED") {
        Some(v) => Some(parse_typed::<u64>(
            &v,
            "--deterministic-seed",
            "UALBF_DETERMINISTIC_SEED",
            "u64",
        )?),
        None => config_file.deterministic_seed,
    };

    let trial_division_limit = match get_opt("--trial-division-limit", "UALBF_TRIAL_DIVISION_LIMIT")
    {
        Some(v) => parse_typed::<usize>(
            &v,
            "--trial-division-limit",
            "UALBF_TRIAL_DIVISION_LIMIT",
            "usize",
        )?,
        None => config_file
            .trial_division_limit
            .unwrap_or(crate::manifest_constants::TRIAL_DIVISION_LIMIT),
    };

    if cli_map.contains_key("--proof-mode") && cli_map.contains_key("--pure-proofs") {
        return Err(ConfigError::ConflictingOptions {
            option_a: "--proof-mode".to_string(),
            option_b: "--pure-proofs".to_string(),
            hint: "Use either '--proof-mode=<pure|axiomatic>' or '--pure-proofs', not both."
                .to_string(),
        });
    }

    let proof_mode_raw = if let Some(v) = cli_map.get("--pure-proofs") {
        if parse_strict_bool(v, "--pure-proofs", "(CLI-only)")? {
            "pure".to_string()
        } else {
            get_opt("--proof-mode", "UALBF_PROOF_MODE")
                .or(config_file.proof_mode)
                .unwrap_or_else(|| "pure".to_string())
        }
    } else {
        get_opt("--proof-mode", "UALBF_PROOF_MODE")
            .or(config_file.proof_mode)
            .unwrap_or_else(|| "pure".to_string())
    };
    let proof_mode = match proof_mode_raw.to_lowercase().as_str() {
        "pure" => "pure".to_string(),
        "axiomatic" => "axiomatic".to_string(),
        _ => {
            return Err(ConfigError::InvalidProofMode {
                value: proof_mode_raw,
            });
        }
    };

    let sidecar_path = get_opt("--sidecar-path", "UALBF_SIDECAR_PATH")
        .or(config_file.sidecar_path)
        .unwrap_or_else(|| "overflow_sidecar.log".to_string());

    let heartbeat_timeout_sec =
        match get_opt("--heartbeat-timeout-sec", "UALBF_HEARTBEAT_TIMEOUT_SEC") {
            Some(v) => parse_typed::<u64>(
                &v,
                "--heartbeat-timeout-sec",
                "UALBF_HEARTBEAT_TIMEOUT_SEC",
                "u64",
            )?,
            None => config_file.heartbeat_timeout_sec.unwrap_or(15),
        };

    let heartbeat_interval_sec =
        match get_opt("--heartbeat-interval-sec", "UALBF_HEARTBEAT_INTERVAL_SEC") {
            Some(v) => parse_typed::<u64>(
                &v,
                "--heartbeat-interval-sec",
                "UALBF_HEARTBEAT_INTERVAL_SEC",
                "u64",
            )?,
            None => config_file.heartbeat_interval_sec.unwrap_or(5),
        };

    let drain_timeout_sec = match get_opt("--drain-timeout-sec", "UALBF_DRAIN_TIMEOUT_SEC") {
        Some(v) => parse_typed::<u64>(&v, "--drain-timeout-sec", "UALBF_DRAIN_TIMEOUT_SEC", "u64")?,
        None => config_file.drain_timeout_sec.unwrap_or(30),
    };

    let verify_sidecar =
        get_opt("--verify-sidecar", "UALBF_VERIFY_SIDECAR").or(config_file.verify_sidecar);

    let inspect_checkpoint = cli_map
        .get("--inspect-checkpoint")
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty());

    let signing_key_path = get_opt("--signing-key-path", "UALBF_SIGNING_KEY_PATH")
        .or(config_file.signing_key_path)
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty());

    let allow_ephemeral_signing_key = match cli_map.get("--allow-ephemeral-signing-key") {
        Some(v) => parse_strict_bool(v, "--allow-ephemeral-signing-key", "(CLI-only)")?,
        None => config_file.allow_ephemeral_signing_key.unwrap_or(false),
    };

    let skip_cert = match get_opt("--skip-cert", "UALBF_SKIP_CERT") {
        Some(v) => parse_strict_bool(&v, "--skip-cert", "UALBF_SKIP_CERT")?,
        None => config_file.skip_cert.unwrap_or(false),
    };

    let enable_trace = match get_opt("--enable-trace", "UALBF_ENABLE_TRACE") {
        Some(v) => parse_strict_bool(&v, "--enable-trace", "UALBF_ENABLE_TRACE")?,
        None => config_file.enable_trace.unwrap_or(false),
    };

    let export_components = match get_opt("--export-components", "UALBF_EXPORT_COMPONENTS") {
        Some(v) => parse_strict_bool(&v, "--export-components", "UALBF_EXPORT_COMPONENTS")?,
        None => config_file.export_components.unwrap_or(false),
    };

    let checkpoint_path = get_opt("--checkpoint-path", "UALBF_CHECKPOINT_PATH")
        .or(config_file.checkpoint_path)
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| "checkpoint.json".to_string());

    let checkpoint_interval_sec =
        match get_opt("--checkpoint-interval-sec", "UALBF_CHECKPOINT_INTERVAL_SEC") {
            Some(v) => parse_typed::<u64>(
                &v,
                "--checkpoint-interval-sec",
                "UALBF_CHECKPOINT_INTERVAL_SEC",
                "u64",
            )?,
            None => config_file.checkpoint_interval_sec.unwrap_or(30),
        };

    let no_resume = match get_opt("--no-resume", "UALBF_NO_RESUME") {
        Some(v) => parse_strict_bool(&v, "--no-resume", "UALBF_NO_RESUME")?,
        None => config_file.no_resume.unwrap_or(false),
    };

    let threads = match get_opt("--threads", "UALBF_THREADS") {
        Some(v) => Some(parse_typed::<usize>(
            &v,
            "--threads",
            "UALBF_THREADS",
            "usize",
        )?),
        None => config_file.threads,
    };
    if threads == Some(0) {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_THREADS / --threads".to_string(),
            value: "0".to_string(),
            constraint: "must be at least".to_string(),
            limit: "1".to_string(),
            hint: "Specify a positive integer >= 1 (e.g., --threads=4) or omit --threads to use all available cores.".to_string(),
        });
    }
    let proof_tree_bundle_dir = get_opt("--proof-tree-bundle-dir", "UALBF_PROOF_TREE_BUNDLE_DIR")
        .or(config_file.proof_tree_bundle_dir)
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty());

    let max_shard_nodes = match get_opt("--max-shard-nodes", "UALBF_MAX_SHARD_NODES") {
        Some(v) => Some(parse_typed::<u64>(
            &v,
            "--max-shard-nodes",
            "UALBF_MAX_SHARD_NODES",
            "u64",
        )?),
        None => config_file.max_shard_nodes,
    };
    if max_shard_nodes == Some(0) {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_MAX_SHARD_NODES / --max-shard-nodes".to_string(),
            value: "0".to_string(),
            constraint: "must be at least".to_string(),
            limit: "1".to_string(),
            hint: "Specify a positive integer >= 1 for --max-shard-nodes.".to_string(),
        });
    }

    let max_shard_bytes = match get_opt("--max-shard-bytes", "UALBF_MAX_SHARD_BYTES") {
        Some(v) => Some(parse_typed::<u64>(
            &v,
            "--max-shard-bytes",
            "UALBF_MAX_SHARD_BYTES",
            "u64",
        )?),
        None => config_file.max_shard_bytes,
    };
    if max_shard_bytes == Some(0) {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_MAX_SHARD_BYTES / --max-shard-bytes".to_string(),
            value: "0".to_string(),
            constraint: "must be at least".to_string(),
            limit: "1".to_string(),
            hint: "Specify a positive integer >= 1 for --max-shard-bytes.".to_string(),
        });
    }

    let shard_depth = match get_opt("--shard-depth", "UALBF_SHARD_DEPTH") {
        Some(v) => Some(parse_typed::<usize>(
            &v,
            "--shard-depth",
            "UALBF_SHARD_DEPTH",
            "usize",
        )?),
        None => config_file.shard_depth,
    };

    let config = EngineConfig {
        target_min_log10,
        target_max_log10,
        sieve_limit,
        max_exponent,
        prefix_stop,
        proof_manifest,
        mode,
        controller_addr,
        status_addr,
        status_interval_sec,
        cluster_token,
        perf_profile,
        sampling_rate,
        deterministic_seed,
        trial_division_limit,
        proof_mode,
        sidecar_path,
        heartbeat_timeout_sec,
        heartbeat_interval_sec,
        drain_timeout_sec,
        verify_sidecar,
        inspect_checkpoint,
        signing_key_path,
        allow_ephemeral_signing_key,
        skip_cert,
        enable_trace,
        export_components,
        checkpoint_path,
        checkpoint_interval_sec,
        no_resume,
        threads,
        dry_run,
        proof_tree_bundle_dir,
        max_shard_nodes,
        max_shard_bytes,
        shard_depth,
    };

    if config.target_max_log10 < config.target_min_log10 {
        return Err(ConfigError::EmptySearchRange {
            min: config.target_min_log10,
            max: config.target_max_log10,
        });
    }

    if config.target_min_log10 < manifest_min && !allow_sub_manifest_benchmark {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_TARGET_MIN_LOG10 / --target-min-log10".to_string(),
            value: config.target_min_log10.to_string(),
            constraint: "expands below proven manifest minimum".to_string(),
            limit: manifest_min.to_string(),
            hint: format!(
                "Use a value >= {} or update bounds_manifest.json with a formal proof first.",
                manifest_min
            ),
        });
    }

    let manifest_max = crate::lean_ffi::get_target_max_log10();
    if config.target_max_log10 > manifest_max {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_TARGET_MAX_LOG10 / --target-max-log10".to_string(),
            value: config.target_max_log10.to_string(),
            constraint: "exceeds proven manifest maximum".to_string(),
            limit: manifest_max.to_string(),
            hint: format!(
                "Use a value <= {} or update bounds_manifest.json with a formal proof first.",
                manifest_max
            ),
        });
    }

    let manifest_prefix_stop = crate::lean_ffi::get_prefix_stop_threshold();
    if config.prefix_stop > manifest_prefix_stop {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_PREFIX_STOP_THRESHOLD / --prefix-stop".to_string(),
            value: config.prefix_stop.to_string(),
            constraint: "exceeds proven manifest maximum".to_string(),
            limit: manifest_prefix_stop.to_string(),
            hint: format!(
                "Use a value <= {} or update bounds_manifest.json with a formal proof first.",
                manifest_prefix_stop
            ),
        });
    }

    if config.trial_division_limit > 100_000_000 {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_TRIAL_DIVISION_LIMIT / --trial-division-limit".to_string(),
            value: config.trial_division_limit.to_string(),
            constraint: "exceeds the maximum safe limit allowed".to_string(),
            limit: "100000000".to_string(),
            hint: "Use a value <= 100000000.".to_string(),
        });
    }

    if let Some(rate) = config.sampling_rate {
        if !rate.is_finite() || !(0.0..=1.0).contains(&rate) {
            return Err(ConfigError::BoundOutOfRange {
                parameter: "UALBF_SAMPLING_RATE / --sampling-rate".to_string(),
                value: rate.to_string(),
                constraint: "must be a finite value within".to_string(),
                limit: "[0.0, 1.0]".to_string(),
                hint:
                    "Specify a finite probability between 0.0 and 1.0 (e.g., --sampling-rate 0.25)."
                        .to_string(),
            });
        }
    }

    if config.heartbeat_interval_sec == 0 {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_HEARTBEAT_INTERVAL_SEC / --heartbeat-interval-sec".to_string(),
            value: "0".to_string(),
            constraint: "must be at least".to_string(),
            limit: "1".to_string(),
            hint: "Specify a positive integer >= 1 second (e.g., --heartbeat-interval-sec 5)."
                .to_string(),
        });
    }

    if config.heartbeat_timeout_sec == 0 {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_HEARTBEAT_TIMEOUT_SEC / --heartbeat-timeout-sec".to_string(),
            value: "0".to_string(),
            constraint: "must be at least".to_string(),
            limit: "1".to_string(),
            hint:
                "Specify a positive integer >= 1 second and greater than --heartbeat-interval-sec."
                    .to_string(),
        });
    }

    if config.heartbeat_timeout_sec <= config.heartbeat_interval_sec {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_HEARTBEAT_TIMEOUT_SEC / --heartbeat-timeout-sec".to_string(),
            value: config.heartbeat_timeout_sec.to_string(),
            constraint: "must be strictly greater than heartbeat_interval_sec".to_string(),
            limit: config.heartbeat_interval_sec.to_string(),
            hint: format!(
                "Set --heartbeat-timeout-sec > {} (or reduce --heartbeat-interval-sec).",
                config.heartbeat_interval_sec
            ),
        });
    }

    if config.status_interval_sec == 0 {
        return Err(ConfigError::BoundOutOfRange {
            parameter: "UALBF_STATUS_INTERVAL_SEC / --status-interval-sec".to_string(),
            value: "0".to_string(),
            constraint: "must be at least".to_string(),
            limit: "1".to_string(),
            hint: "Specify a positive integer >= 1 second (e.g., --status-interval-sec 30)."
                .to_string(),
        });
    }

    // Cross-source exclusivity and conflict checks
    if cli_map.contains_key("--verify-sidecar") && cli_map.len() > 1 {
        let mut other_flags: Vec<&String> = cli_map
            .keys()
            .filter(|k| k.as_str() != "--verify-sidecar")
            .collect();
        other_flags.sort();
        return Err(ConfigError::ConflictingOptions {
            option_a: "--verify-sidecar".to_string(),
            option_b: other_flags[0].clone(),
            hint: "--verify-sidecar runs offline verification and cannot be combined with other CLI flags."
                .to_string(),
        });
    }

    if cli_map.contains_key("--inspect-checkpoint") && cli_map.len() > 1 {
        let mut other_flags: Vec<&String> = cli_map
            .keys()
            .filter(|k| k.as_str() != "--inspect-checkpoint")
            .collect();
        other_flags.sort();
        return Err(ConfigError::ConflictingOptions {
            option_a: "--inspect-checkpoint".to_string(),
            option_b: other_flags[0].clone(),
            hint: "--inspect-checkpoint runs offline checkpoint inspection and cannot be combined with other CLI flags."
                .to_string(),
        });
    }

    if config.signing_key_path.is_some() && config.allow_ephemeral_signing_key {
        return Err(ConfigError::ConflictingOptions {
            option_a: "--signing-key-path / UALBF_SIGNING_KEY_PATH".to_string(),
            option_b: "--allow-ephemeral-signing-key".to_string(),
            hint:
                "Choose either a persistent signing key path or an ephemeral signing key, not both."
                    .to_string(),
        });
    }

    if config.signing_key_path.is_some() && config.skip_cert {
        return Err(ConfigError::ConflictingOptions {
            option_a: "--signing-key-path / UALBF_SIGNING_KEY_PATH".to_string(),
            option_b: "--skip-cert / UALBF_SKIP_CERT".to_string(),
            hint: "Unset --signing-key-path / UALBF_SIGNING_KEY_PATH when skipping certificates, or disable --skip-cert."
                .to_string(),
        });
    }

    if config.allow_ephemeral_signing_key && config.skip_cert {
        return Err(ConfigError::ConflictingOptions {
            option_a: "--allow-ephemeral-signing-key".to_string(),
            option_b: "--skip-cert / UALBF_SKIP_CERT".to_string(),
            hint: "Remove --allow-ephemeral-signing-key when skipping certificates, or disable --skip-cert."
                .to_string(),
        });
    }

    if config.proof_tree_bundle_dir.is_some() && config.proof_mode != "pure" {
        return Err(ConfigError::ConflictingOptions {
            option_a: "--proof-tree-bundle-dir / UALBF_PROOF_TREE_BUNDLE_DIR".to_string(),
            option_b: format!("--proof-mode {}", config.proof_mode),
            hint: "Adaptive proof-tree bundle emission requires '--proof-mode pure' (or '--pure-proofs')."
                .to_string(),
        });
    }

    if config.verify_sidecar.is_some() && config.dry_run {
        return Err(ConfigError::ConflictingOptions {
            option_a: "--verify-sidecar / UALBF_VERIFY_SIDECAR".to_string(),
            option_b: "--dry-run".to_string(),
            hint: "Run --verify-sidecar without --dry-run, or remove verify_sidecar for dry-run preflight."
                .to_string(),
        });
    }

    // Mode-compatibility validation for explicitly set options
    const CONTROLLER_ONLY_OPTIONS: &[(&str, Option<&str>, &str)] = &[
        (
            "--drain-timeout-sec",
            Some("UALBF_DRAIN_TIMEOUT_SEC"),
            "drain_timeout_sec",
        ),
        ("--status-addr", Some("UALBF_STATUS_ADDR"), "status_addr"),
        (
            "--status-interval-sec",
            Some("UALBF_STATUS_INTERVAL_SEC"),
            "status_interval_sec",
        ),
    ];

    if config.verify_sidecar.is_none() && config.inspect_checkpoint.is_none() {
        match config.mode.as_str() {
            "standalone" => {
                for &(cli_key, env_key, config_key) in [
                    (
                        "--controller-addr",
                        Some("UALBF_CONTROLLER_ADDR"),
                        "controller_addr",
                    ),
                    (
                        "--cluster-token",
                        Some("UALBF_CLUSTER_TOKEN"),
                        "cluster_token",
                    ),
                    (
                        "--heartbeat-timeout-sec",
                        Some("UALBF_HEARTBEAT_TIMEOUT_SEC"),
                        "heartbeat_timeout_sec",
                    ),
                    (
                        "--heartbeat-interval-sec",
                        Some("UALBF_HEARTBEAT_INTERVAL_SEC"),
                        "heartbeat_interval_sec",
                    ),
                ]
                .iter()
                .chain(CONTROLLER_ONLY_OPTIONS.iter())
                {
                    if let Some(source) = explicit_option_source(
                        cli_map, vars_map, &file_keys, cli_key, env_key, config_key,
                    ) {
                        return Err(ConfigError::IncompatibleModeOption {
                            mode: "standalone".to_string(),
                            option: source.clone(),
                            hint: format!(
                                "Remove '{}' for standalone runs, or switch to '--mode controller' / '--mode worker'.",
                                source
                            ),
                        });
                    }
                }
            }
            "worker" => {
                for &(cli_key, env_key, config_key) in [
                    (
                        "--checkpoint-path",
                        Some("UALBF_CHECKPOINT_PATH"),
                        "checkpoint_path",
                    ),
                    (
                        "--checkpoint-interval-sec",
                        Some("UALBF_CHECKPOINT_INTERVAL_SEC"),
                        "checkpoint_interval_sec",
                    ),
                    ("--no-resume", Some("UALBF_NO_RESUME"), "no_resume"),
                    (
                        "--signing-key-path",
                        Some("UALBF_SIGNING_KEY_PATH"),
                        "signing_key_path",
                    ),
                    (
                        "--allow-ephemeral-signing-key",
                        None,
                        "allow_ephemeral_signing_key",
                    ),
                    ("--skip-cert", Some("UALBF_SKIP_CERT"), "skip_cert"),
                    (
                        "--sampling-rate",
                        Some("UALBF_SAMPLING_RATE"),
                        "sampling_rate",
                    ),
                    (
                        "--deterministic-seed",
                        Some("UALBF_DETERMINISTIC_SEED"),
                        "deterministic_seed",
                    ),
                    (
                        "--proof-tree-bundle-dir",
                        Some("UALBF_PROOF_TREE_BUNDLE_DIR"),
                        "proof_tree_bundle_dir",
                    ),
                ]
                .iter()
                .chain(CONTROLLER_ONLY_OPTIONS.iter())
                {
                    if let Some(source) = explicit_option_source(
                        cli_map, vars_map, &file_keys, cli_key, env_key, config_key,
                    ) {
                        return Err(ConfigError::IncompatibleModeOption {
                            mode: "worker".to_string(),
                            option: source.clone(),
                            hint: format!(
                                "Remove '{}' in worker mode (checkpoints, certificates, and sampling are managed by controller/standalone).",
                                source
                            ),
                        });
                    }
                }
            }
            _ => {}
        }
    }

    Ok(config)
}
