use crate::profile::{load_profile, PerformanceProfile};
use std::collections::HashMap;
use std::env;
use std::sync::OnceLock;

#[derive(Debug, Clone)]
pub struct EngineConfig {
    pub target_min_log10: u32,
    pub target_max_log10: u32,
    pub sieve_limit: usize,
    pub max_exponent: u32,
    pub prefix_stop: u64,
    pub proof_manifest: String,
    pub mode: String,
    pub controller_addr: String,
    pub cluster_token: String,
    #[allow(dead_code)] // Parsed from env/config and verified in policy tests.
    pub perf_profile: PerformanceProfile,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub sampling_rate: Option<f64>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub deterministic_seed: Option<u64>,
    pub trial_division_limit: usize,
    pub proof_mode: String,
    pub sidecar_path: String,
    pub heartbeat_timeout_sec: u64,
    pub heartbeat_interval_sec: u64,
    pub verify_sidecar: Option<String>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub signing_key_path: Option<String>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub allow_ephemeral_signing_key: bool,
    pub enable_trace: bool,
    pub threads: Option<usize>,
}

static CONFIG: OnceLock<EngineConfig> = OnceLock::new();

pub fn get_proof_mode_from<IArgs, IVars>(args: IArgs, vars: IVars) -> String
where
    IArgs: IntoIterator<Item = String>,
    IVars: IntoIterator<Item = (String, String)>,
{
    let args_vec: Vec<String> = args.into_iter().collect();
    let vars_map: HashMap<String, String> = vars.into_iter().collect();

    let mut cli_mode: Option<String> = None;
    let mut i = 0;
    while i < args_vec.len() {
        let arg = &args_vec[i];
        if arg.starts_with("--proof-mode=") {
            cli_mode = Some(arg.trim_start_matches("--proof-mode=").to_string());
        } else if arg == "--proof-mode" && i + 1 < args_vec.len() {
            cli_mode = Some(args_vec[i + 1].clone());
            i += 1;
        } else if arg == "--pure-proofs" {
            cli_mode = Some("pure".to_string());
        }
        i += 1;
    }

    let raw_mode = if let Some(m) = cli_mode {
        m
    } else if let Some(m) = vars_map.get("UALBF_PROOF_MODE") {
        m.clone()
    } else {
        "axiomatic".to_string()
    };

    match raw_mode.to_lowercase().as_str() {
        "pure" => "pure".to_string(),
        "axiomatic" => "axiomatic".to_string(),
        _ => panic!(
            "FATAL: Invalid proof mode '{}'. Allowed values are 'pure' or 'axiomatic'.",
            raw_mode
        ),
    }
}

pub fn get_proof_mode() -> String {
    get_proof_mode_from(env::args(), env::vars())
}

pub fn get_safe_config() -> &'static EngineConfig {
    CONFIG.get_or_init(parse_config)
}

pub fn init_config_from_cli_map<IVars>(
    cli_map: HashMap<String, String>,
    vars: IVars,
) -> &'static EngineConfig
where
    IVars: IntoIterator<Item = (String, String)>,
{
    let vars_map: HashMap<String, String> = vars.into_iter().collect();
    CONFIG.get_or_init(|| build_config_from_maps(&cli_map, &vars_map))
}

pub fn parse_config() -> EngineConfig {
    parse_config_from(env::args(), env::vars())
}

pub fn parse_config_from<IArgs, IVars>(args: IArgs, vars: IVars) -> EngineConfig
where
    IArgs: IntoIterator<Item = String>,
    IVars: IntoIterator<Item = (String, String)>,
{
    let args_vec: Vec<String> = args.into_iter().collect();
    let vars_map: HashMap<String, String> = vars.into_iter().collect();

    // Check for deprecated GPU-related CLI arguments
    for arg in args_vec.iter().skip(1) {
        if arg.contains("gpu") || arg.contains("GPU") {
            eprintln!(
                "WARNING: Runtime flag '{}' is deprecated. The unverified GPU path has been eliminated; all calculations now run securely on the CPU.",
                arg
            );
        }
    }

    let mut cli_map: HashMap<String, String> = HashMap::new();

    let engine_value_flags = [
        "--target-min-log10",
        "--target-max-log10",
        "--sieve-limit",
        "--max-exponent",
        "--prefix-stop",
        "--proof-manifest",
        "--mode",
        "--controller-addr",
        "--cluster-token",
        "--sampling-rate",
        "--deterministic-seed",
        "--trial-division-limit",
        "--proof-mode",
        "--sidecar-path",
        "--heartbeat-timeout-sec",
        "--heartbeat-interval-sec",
        "--verify-sidecar",
        "--signing-key-path",
        "--threads",
    ];

    let harness_value_flags = [
        "--test-threads",
        "--format",
        "--color",
        "--logfile",
        "--shuffle-seed",
        "--skip",
        "--jobs",
        "-j",
    ];

    let mut i = 1;
    while i < args_vec.len() {
        let arg = &args_vec[i];
        if arg.starts_with('-') {
            let (key, val) = if let Some(eq_pos) = arg.find('=') {
                let key = &arg[..eq_pos];
                let val = &arg[eq_pos + 1..];
                (key.to_string(), val.to_string())
            } else if engine_value_flags.contains(&arg.as_str()) {
                if i + 1 < args_vec.len() && !args_vec[i + 1].starts_with('-') {
                    let key = arg.to_string();
                    let val = args_vec[i + 1].to_string();
                    i += 1;
                    (key, val)
                } else {
                    panic!(
                        "FATAL: Missing required value for command-line flag '{}'. Initialization aborted.",
                        arg
                    );
                }
            } else if harness_value_flags.contains(&arg.as_str()) {
                if i + 1 < args_vec.len() && !args_vec[i + 1].starts_with('-') {
                    let key = arg.to_string();
                    let val = args_vec[i + 1].to_string();
                    i += 1;
                    (key, val)
                } else {
                    (arg.to_string(), String::new())
                }
            } else if arg == "--pure-proofs" {
                ("--proof-mode".to_string(), "pure".to_string())
            } else {
                (arg.to_string(), "true".to_string())
            };

            match key.as_str() {
                "--target-min-log10"
                | "--target-max-log10"
                | "--sieve-limit"
                | "--max-exponent"
                | "--prefix-stop"
                | "--proof-manifest"
                | "--mode"
                | "--controller-addr"
                | "--cluster-token"
                | "--sampling-rate"
                | "--deterministic-seed"
                | "--trial-division-limit"
                | "--proof-mode"
                | "--sidecar-path"
                | "--heartbeat-timeout-sec"
                | "--heartbeat-interval-sec"
                | "--verify-sidecar"
                | "--signing-key-path"
                | "--threads"
                | "--allow-ephemeral-signing-key"
                | "--enable-trace" => {
                    cli_map.insert(key, val);
                }
                k if k.contains("gpu") || k.contains("GPU") => {
                    // Deprecated GPU flag, warning already issued
                }
                "--enable-diagnostics" | "--fp-rate" => {
                    panic!(
                        "FATAL: Command-line flag '{}' has been removed and is no longer supported.",
                        key
                    );
                }
                "--nocapture"
                | "--exact"
                | "--test-threads"
                | "--format"
                | "--color"
                | "--show-output"
                | "--bench"
                | "--test"
                | "--ignored"
                | "--include-ignored"
                | "--force-run-ignored"
                | "--quiet"
                | "--list"
                | "--logfile"
                | "--shuffle"
                | "--shuffle-seed"
                | "--ensure-time"
                | "--report-time"
                | "--skip"
                | "--jobs"
                | "-j"
                | "--help"
                | "--version"
                | "--verbose"
                | "-"
                | "--"
                | "-h"
                | "-q"
                | "-v" => {
                    // Ignore cargo test / libtest harness flags
                }
                k if k.starts_with("-Z")
                    || k.starts_with("-C")
                    || k.starts_with("-L")
                    || k.starts_with("--cap-lints") =>
                {
                    // Ignore compiler and unstable test harness flags
                }
                _ => {
                    panic!(
                        "FATAL: Unrecognized command-line flag '{}'. Initialization aborted.",
                        arg
                    );
                }
            }
        }
        i += 1;
    }

    build_config_from_maps(&cli_map, &vars_map)
}

pub fn build_config_from_maps(
    cli_map: &HashMap<String, String>,
    vars_map: &HashMap<String, String>,
) -> EngineConfig {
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
            panic!(
                "FATAL: Environment variable '{}' has been removed and is no longer supported.",
                removed_var
            );
        }
    }

    let get_opt = |cli_key: &str, env_key: &str| -> Option<String> {
        if let Some(v) = cli_map.get(cli_key) {
            Some(v.clone())
        } else {
            vars_map.get(env_key).cloned()
        }
    };

    let target_min_log10 = match get_opt("--target-min-log10", "UALBF_TARGET_MIN_LOG10") {
        Some(v) => v
            .parse::<u32>()
            .expect("FATAL: UALBF_TARGET_MIN_LOG10 / --target-min-log10 must be a valid u32"),
        None => crate::lean_ffi::get_target_min_log10(),
    };

    let target_max_log10 = match get_opt("--target-max-log10", "UALBF_TARGET_MAX_LOG10") {
        Some(v) => v
            .parse::<u32>()
            .expect("FATAL: UALBF_TARGET_MAX_LOG10 / --target-max-log10 must be a valid u32"),
        None => crate::lean_ffi::get_target_max_log10(),
    };

    let sieve_limit = match get_opt("--sieve-limit", "UALBF_SIEVE_LIMIT") {
        Some(v) => v
            .parse::<usize>()
            .expect("FATAL: UALBF_SIEVE_LIMIT / --sieve-limit must be a valid usize"),
        None => crate::lean_ffi::get_sieve_limit(),
    };

    let max_exponent = match get_opt("--max-exponent", "UALBF_MAX_EXPONENT") {
        Some(v) => v
            .parse::<u32>()
            .expect("FATAL: UALBF_MAX_EXPONENT / --max-exponent must be a valid u32"),
        None => crate::lean_ffi::get_max_exponent(),
    };

    let prefix_stop = match get_opt("--prefix-stop", "UALBF_PREFIX_STOP_THRESHOLD") {
        Some(v) => v
            .parse::<u64>()
            .expect("FATAL: UALBF_PREFIX_STOP_THRESHOLD / --prefix-stop must be a valid u64"),
        None => crate::lean_ffi::get_prefix_stop_threshold(),
    };

    let proof_manifest = get_opt("--proof-manifest", "UALBF_PROOF_MANIFEST")
        .unwrap_or_else(|| "../proof_manifest.json".to_string());

    let mode_raw = get_opt("--mode", "UALBF_MODE").unwrap_or_else(|| "standalone".to_string());
    let mode = match mode_raw.to_lowercase().as_str() {
        "standalone" => "standalone".to_string(),
        "controller" => "controller".to_string(),
        "worker" => "worker".to_string(),
        _ => panic!(
            "FATAL: Invalid engine mode '{}'. Allowed values are 'standalone', 'controller', or 'worker'.",
            mode_raw
        ),
    };

    let controller_addr = get_opt("--controller-addr", "UALBF_CONTROLLER_ADDR")
        .unwrap_or_else(|| "127.0.0.1:8080".to_string());

    let cluster_token = get_opt("--cluster-token", "UALBF_CLUSTER_TOKEN").unwrap_or_default();

    let perf_profile = load_profile();

    let sampling_rate = get_opt("--sampling-rate", "UALBF_SAMPLING_RATE").map(|v| {
        v.parse::<f64>()
            .expect("FATAL: UALBF_SAMPLING_RATE / --sampling-rate must be a valid f64")
    });

    let deterministic_seed = get_opt("--deterministic-seed", "UALBF_DETERMINISTIC_SEED").map(|v| {
        v.parse::<u64>()
            .expect("FATAL: UALBF_DETERMINISTIC_SEED / --deterministic-seed must be a valid u64")
    });

    let trial_division_limit = match get_opt("--trial-division-limit", "UALBF_TRIAL_DIVISION_LIMIT")
    {
        Some(v) => v.parse::<usize>().expect(
            "FATAL: UALBF_TRIAL_DIVISION_LIMIT / --trial-division-limit must be a valid usize",
        ),
        None => crate::manifest_constants::TRIAL_DIVISION_LIMIT,
    };

    let proof_mode_raw =
        get_opt("--proof-mode", "UALBF_PROOF_MODE").unwrap_or_else(|| "axiomatic".to_string());
    let proof_mode = match proof_mode_raw.to_lowercase().as_str() {
        "pure" => "pure".to_string(),
        "axiomatic" => "axiomatic".to_string(),
        _ => panic!(
            "FATAL: Invalid proof mode '{}'. Allowed values are 'pure' or 'axiomatic'.",
            proof_mode_raw
        ),
    };

    let sidecar_path = get_opt("--sidecar-path", "UALBF_SIDECAR_PATH")
        .unwrap_or_else(|| "overflow_sidecar.log".to_string());

    let heartbeat_timeout_sec =
        match get_opt("--heartbeat-timeout-sec", "UALBF_HEARTBEAT_TIMEOUT_SEC") {
            Some(v) => v.parse::<u64>().expect(
                "FATAL: UALBF_HEARTBEAT_TIMEOUT_SEC / --heartbeat-timeout-sec must be a valid u64",
            ),
            None => 15,
        };

    let heartbeat_interval_sec = match get_opt(
        "--heartbeat-interval-sec",
        "UALBF_HEARTBEAT_INTERVAL_SEC",
    ) {
        Some(v) => v.parse::<u64>().expect(
            "FATAL: UALBF_HEARTBEAT_INTERVAL_SEC / --heartbeat-interval-sec must be a valid u64",
        ),
        None => 5,
    };

    let verify_sidecar = get_opt("--verify-sidecar", "UALBF_VERIFY_SIDECAR");

    let signing_key_path = get_opt("--signing-key-path", "UALBF_SIGNING_KEY_PATH")
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty());

    let allow_ephemeral_signing_key = cli_map
        .get("--allow-ephemeral-signing-key")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);

    let enable_trace = get_opt("--enable-trace", "UALBF_ENABLE_TRACE")
        .map(|v| {
            let trimmed = v.trim();
            trimmed == "1" || trimmed.eq_ignore_ascii_case("true")
        })
        .unwrap_or(false);

    let threads = get_opt("--threads", "UALBF_THREADS").map(|v| {
        let parsed = v
            .parse::<usize>()
            .expect("FATAL: UALBF_THREADS / --threads must be a valid positive integer");
        if parsed == 0 {
            panic!("FATAL: UALBF_THREADS / --threads must be at least 1 (got 0).");
        }
        parsed
    });

    let config = EngineConfig {
        target_min_log10,
        target_max_log10,
        sieve_limit,
        max_exponent,
        prefix_stop,
        proof_manifest,
        mode,
        controller_addr,
        cluster_token,
        perf_profile,
        sampling_rate,
        deterministic_seed,
        trial_division_limit,
        proof_mode,
        sidecar_path,
        heartbeat_timeout_sec,
        heartbeat_interval_sec,
        verify_sidecar,
        signing_key_path,
        allow_ephemeral_signing_key,
        enable_trace,
        threads,
    };

    if config.target_max_log10 < config.target_min_log10 {
        panic!("FATAL: The runtime search range is empty. target_max_log10 ({}) is less than target_min_log10 ({}).", config.target_max_log10, config.target_min_log10);
    }

    if config.target_min_log10 < crate::lean_ffi::get_target_min_log10() {
        panic!("FATAL: Runtime value for UALBF_TARGET_MIN_LOG10 ({}) expands below proven manifest minimum ({}). The requested bound requires a formal proof in the manifest first.", config.target_min_log10, crate::lean_ffi::get_target_min_log10());
    }

    if config.target_max_log10 > crate::lean_ffi::get_target_max_log10() {
        panic!("FATAL: Runtime value for UALBF_TARGET_MAX_LOG10 ({}) exceeds proven manifest maximum ({}). The requested bound requires a formal proof in the manifest first.", config.target_max_log10, crate::lean_ffi::get_target_max_log10());
    }

    if config.prefix_stop > crate::lean_ffi::get_prefix_stop_threshold() {
        panic!("FATAL: Runtime value for UALBF_PREFIX_STOP_THRESHOLD ({}) exceeds proven manifest maximum ({}). The requested bound requires a formal proof in the manifest first.", config.prefix_stop, crate::lean_ffi::get_prefix_stop_threshold());
    }

    if config.trial_division_limit > 100_000_000 {
        panic!("FATAL: Configured value for UALBF_TRIAL_DIVISION_LIMIT ({}) exceeds the maximum safe limit allowed (100000000).", config.trial_division_limit);
    }

    config
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::env;
    use std::sync::Mutex;

    static TEST_MUTEX: Mutex<()> = Mutex::new(());

    #[test]
    fn test_policy_clamping_max() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TARGET_MAX_LOG10", "100");
        let result = std::panic::catch_unwind(|| {
            parse_config();
        });
        env::remove_var("UALBF_TARGET_MAX_LOG10");
        assert!(
            result.is_err(),
            "Expected panic when TARGET_MAX_LOG10 exceeds limits"
        );
    }

    #[test]
    fn test_policy_clamping_min() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TARGET_MIN_LOG10", "1");
        let result = std::panic::catch_unwind(|| {
            parse_config();
        });
        env::remove_var("UALBF_TARGET_MIN_LOG10");
        assert!(
            result.is_err(),
            "Expected panic when TARGET_MIN_LOG10 expands below limits"
        );

        env::set_var("UALBF_TARGET_MIN_LOG10", "38");
        env::set_var("UALBF_TARGET_MAX_LOG10", "40");
        let result = std::panic::catch_unwind(|| {
            parse_config();
        });
        env::remove_var("UALBF_TARGET_MIN_LOG10");
        env::remove_var("UALBF_TARGET_MAX_LOG10");
        assert!(
            result.is_ok(),
            "Expected success when safely narrowing search space"
        );
    }

    #[test]
    fn test_policy_trial_division_limit_propagation() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TRIAL_DIVISION_LIMIT", "50000000");
        let config = parse_config();
        env::remove_var("UALBF_TRIAL_DIVISION_LIMIT");
        assert_eq!(config.trial_division_limit, 50_000_000);
    }

    #[test]
    fn test_policy_trial_division_limit_safe_bounds() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TRIAL_DIVISION_LIMIT", "100000001");
        let result = std::panic::catch_unwind(|| {
            parse_config();
        });
        env::remove_var("UALBF_TRIAL_DIVISION_LIMIT");
        assert!(
            result.is_err(),
            "Expected panic when TRIAL_DIVISION_LIMIT exceeds limits"
        );
    }

    #[test]
    fn test_get_proof_mode() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_PROOF_MODE", "pure");
        let cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_PROOF_MODE".to_string(), "pure".to_string())],
        );
        assert_eq!(cfg.proof_mode, "pure");

        let cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string())],
        );
        assert_eq!(cfg.proof_mode, "axiomatic");

        let cfg = parse_config_from(vec!["engine".to_string()], Vec::<(String, String)>::new());
        assert_eq!(cfg.proof_mode, "axiomatic");
        env::remove_var("UALBF_PROOF_MODE");
    }

    #[test]
    fn test_cli_overrides_env_precedence() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec![
            "engine".to_string(),
            "--target-min-log10=38".to_string(),
            "--proof-mode=pure".to_string(),
        ];
        let vars = vec![
            ("UALBF_TARGET_MIN_LOG10".to_string(), "35".to_string()),
            ("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string()),
        ];
        let cfg = parse_config_from(args, vars);
        assert_eq!(cfg.target_min_log10, 38);
        assert_eq!(cfg.proof_mode, "pure");
    }

    #[test]
    fn test_invalid_proof_mode_panics() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--proof-mode=puer".to_string()];
        let vars = vec![];
        let res = std::panic::catch_unwind(|| parse_config_from(args, vars));
        assert!(res.is_err(), "Expected panic on invalid proof mode string");
    }

    #[test]
    fn test_invalid_engine_mode_panics() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--mode=invalid_mode".to_string()];
        let vars = vec![];
        let res = std::panic::catch_unwind(|| parse_config_from(args, vars));
        assert!(res.is_err(), "Expected panic on invalid engine mode string");
    }

    #[test]
    fn test_unrecognized_cli_flag_panics() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--prof-mode=pure".to_string()];
        let vars = vec![];
        let res = std::panic::catch_unwind(|| parse_config_from(args, vars));
        assert!(res.is_err(), "Expected panic on unrecognized CLI flag");
    }

    #[test]
    fn test_pure_proofs_flag() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--pure-proofs".to_string()];
        let vars = vec![("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string())];
        let cfg = parse_config_from(args, vars);
        assert_eq!(cfg.proof_mode, "pure");
    }

    #[test]
    fn test_harness_flags_ignored() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec![
            "engine".to_string(),
            "--skip".to_string(),
            "some_test".to_string(),
            "-Zunstable-options".to_string(),
            "--report-time".to_string(),
            "-j".to_string(),
            "4".to_string(),
            "--verbose".to_string(),
        ];
        let vars = vec![];
        let cfg = parse_config_from(args, vars);
        assert_eq!(cfg.proof_mode, "axiomatic");
    }

    #[test]
    fn test_allow_unverified_gpu_flag() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]);

        let flag_res = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string(), "--allow-unverified-gpu".to_string()],
                vec![],
            )
        });
        assert!(
            flag_res.is_ok(),
            "Legacy --allow-unverified-gpu flag should warn without panicking"
        );
        let flag_cfg = flag_res.unwrap();
        assert_eq!(flag_cfg.proof_mode, default_cfg.proof_mode);

        let env_res = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string()],
                vec![("UALBF_ALLOW_UNVERIFIED_GPU".to_string(), "1".to_string())],
            )
        });
        assert!(
            env_res.is_ok(),
            "Legacy UALBF_ALLOW_UNVERIFIED_GPU env var should warn without panicking"
        );
        let env_cfg = env_res.unwrap();
        assert_eq!(env_cfg.proof_mode, default_cfg.proof_mode);
    }

    #[test]
    fn test_controller_addr_defaults_to_loopback_and_cluster_token() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let ctrl_default = parse_config_from(
            vec!["engine".to_string(), "--mode=controller".to_string()],
            vec![],
        );
        assert_eq!(ctrl_default.controller_addr, "127.0.0.1:8080");
        assert_eq!(ctrl_default.cluster_token, "");

        let ctrl_explicit_flag = parse_config_from(
            vec![
                "engine".to_string(),
                "--mode=controller".to_string(),
                "--controller-addr=0.0.0.0:9090".to_string(),
                "--cluster-token=secret-token-123".to_string(),
            ],
            vec![],
        );
        assert_eq!(ctrl_explicit_flag.controller_addr, "0.0.0.0:9090");
        assert_eq!(ctrl_explicit_flag.cluster_token, "secret-token-123");

        let ctrl_explicit_env = parse_config_from(
            vec!["engine".to_string(), "--mode=controller".to_string()],
            vec![
                (
                    "UALBF_CONTROLLER_ADDR".to_string(),
                    "0.0.0.0:9091".to_string(),
                ),
                ("UALBF_CLUSTER_TOKEN".to_string(), "env-secret".to_string()),
            ],
        );
        assert_eq!(ctrl_explicit_env.controller_addr, "0.0.0.0:9091");
        assert_eq!(ctrl_explicit_env.cluster_token, "env-secret");
    }

    #[test]
    fn test_signing_key_path_and_ephemeral_flag_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]);
        assert_eq!(default_cfg.signing_key_path, None);
        assert!(!default_cfg.allow_ephemeral_signing_key);

        let env_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![(
                "UALBF_SIGNING_KEY_PATH".to_string(),
                "/tmp/env_key.hex".to_string(),
            )],
        );
        assert_eq!(
            env_cfg.signing_key_path.as_deref(),
            Some("/tmp/env_key.hex")
        );
        assert!(!env_cfg.allow_ephemeral_signing_key);

        let cli_overrides_env = parse_config_from(
            vec![
                "engine".to_string(),
                "--signing-key-path".to_string(),
                "/tmp/cli_key.bin".to_string(),
                "--allow-ephemeral-signing-key".to_string(),
            ],
            vec![(
                "UALBF_SIGNING_KEY_PATH".to_string(),
                "/tmp/env_key.hex".to_string(),
            )],
        );
        assert_eq!(
            cli_overrides_env.signing_key_path.as_deref(),
            Some("/tmp/cli_key.bin")
        );
        assert!(cli_overrides_env.allow_ephemeral_signing_key);

        let empty_env_ignored = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_SIGNING_KEY_PATH".to_string(), "   ".to_string())],
        );
        assert_eq!(empty_env_ignored.signing_key_path, None);
    }

    #[test]
    fn test_policy_allows_dynamic_and_large_sieve_caps() {
        let _guard = TEST_MUTEX.lock().unwrap();
        // Dynamic defaults (0 = derive from target_bound / prefix_stop) must succeed
        let dynamic_cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--sieve-limit=0".to_string(),
                "--max-exponent=0".to_string(),
            ],
            vec![],
        );
        assert_eq!(dynamic_cfg.sieve_limit, 0);
        assert_eq!(dynamic_cfg.max_exponent, 0);

        // Values above the old fixed prototype caps (250_000 and 4) must no longer panic
        let large_cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--sieve-limit=500000".to_string(),
                "--max-exponent=12".to_string(),
            ],
            vec![],
        );
        assert_eq!(large_cfg.sieve_limit, 500_000);
        assert_eq!(large_cfg.max_exponent, 12);
    }

    #[test]
    fn test_omitted_value_flag_rejected() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let missing_numeric = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string(), "--sieve-limit".to_string()],
                vec![],
            )
        });
        assert!(
            missing_numeric.is_err(),
            "Expected --sieve-limit without value to be rejected"
        );

        let missing_string = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string(), "--sidecar-path".to_string()],
                vec![],
            )
        });
        assert!(
            missing_string.is_err(),
            "Expected --sidecar-path without value to be rejected instead of mapping to 'true'"
        );

        let followed_by_flag = std::panic::catch_unwind(|| {
            parse_config_from(
                vec![
                    "engine".to_string(),
                    "--sieve-limit".to_string(),
                    "--mode".to_string(),
                    "standalone".to_string(),
                ],
                vec![],
            )
        });
        assert!(
            followed_by_flag.is_err(),
            "Expected --sieve-limit followed by another flag to be rejected"
        );
    }

    #[test]
    fn test_build_config_from_maps_precedence() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let mut cli_map = HashMap::new();
        cli_map.insert("--proof-mode".to_string(), "pure".to_string());
        cli_map.insert(
            "--sidecar-path".to_string(),
            "/tmp/cli_sidecar.log".to_string(),
        );

        let mut vars_map = HashMap::new();
        vars_map.insert("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string());
        vars_map.insert(
            "UALBF_SIDECAR_PATH".to_string(),
            "/tmp/env_sidecar.log".to_string(),
        );
        vars_map.insert("UALBF_MODE".to_string(), "worker".to_string());

        let cfg = build_config_from_maps(&cli_map, &vars_map);
        assert_eq!(cfg.proof_mode, "pure");
        assert_eq!(cfg.sidecar_path, "/tmp/cli_sidecar.log");
        assert_eq!(cfg.mode, "worker");
    }

    #[test]
    fn test_removed_noop_flags_and_env_vars_are_rejected() {
        let _guard = TEST_MUTEX.lock().unwrap();

        for flag in [
            "--enable-diagnostics",
            "--enable-diagnostics=true",
            "--fp-rate",
            "--fp-rate=0.05",
        ] {
            let res = std::panic::catch_unwind(|| {
                parse_config_from(vec!["engine".to_string(), flag.to_string()], vec![])
            });
            assert!(
                res.is_err(),
                "Expected removed CLI flag '{}' to fail fast",
                flag
            );
        }

        for env_var in ["UALBF_ENABLE_DIAGNOSTICS", "UALBF_FP_RATE"] {
            let res = std::panic::catch_unwind(|| {
                parse_config_from(
                    vec!["engine".to_string()],
                    vec![(env_var.to_string(), "1".to_string())],
                )
            });
            assert!(
                res.is_err(),
                "Expected removed env var '{}' to fail fast",
                env_var
            );
        }
    }

    #[test]
    fn test_sidecar_path_cli_overrides_env() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--sidecar-path=/tmp/custom_sidecar.log".to_string(),
            ],
            vec![(
                "UALBF_SIDECAR_PATH".to_string(),
                "/tmp/env_sidecar.log".to_string(),
            )],
        );
        assert_eq!(cfg.sidecar_path, "/tmp/custom_sidecar.log");
    }

    #[test]
    fn test_enable_trace_flag_and_env_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]);
        assert!(!default_cfg.enable_trace);

        let cli_flag_cfg = parse_config_from(
            vec!["engine".to_string(), "--enable-trace".to_string()],
            vec![],
        );
        assert!(cli_flag_cfg.enable_trace);

        let cli_eq_true_cfg = parse_config_from(
            vec!["engine".to_string(), "--enable-trace=true".to_string()],
            vec![],
        );
        assert!(cli_eq_true_cfg.enable_trace);

        let cli_eq_one_cfg = parse_config_from(
            vec!["engine".to_string(), "--enable-trace=1".to_string()],
            vec![],
        );
        assert!(cli_eq_one_cfg.enable_trace);

        let env_one_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "1".to_string())],
        );
        assert!(env_one_cfg.enable_trace);

        let env_true_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "true".to_string())],
        );
        assert!(env_true_cfg.enable_trace);

        let env_zero_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "0".to_string())],
        );
        assert!(!env_zero_cfg.enable_trace);

        let cli_overrides_env_false = parse_config_from(
            vec!["engine".to_string(), "--enable-trace=false".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "1".to_string())],
        );
        assert!(!cli_overrides_env_false.enable_trace);

        let cli_overrides_env_true = parse_config_from(
            vec!["engine".to_string(), "--enable-trace".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "0".to_string())],
        );
        assert!(cli_overrides_env_true.enable_trace);
    }

    #[test]
    fn test_threads_flag_and_env_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]);
        assert_eq!(default_cfg.threads, None);

        let cli_space_cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--threads".to_string(),
                "4".to_string(),
            ],
            vec![],
        );
        assert_eq!(cli_space_cfg.threads, Some(4));

        let cli_eq_cfg = parse_config_from(
            vec!["engine".to_string(), "--threads=2".to_string()],
            vec![],
        );
        assert_eq!(cli_eq_cfg.threads, Some(2));

        let env_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_THREADS".to_string(), "6".to_string())],
        );
        assert_eq!(env_cfg.threads, Some(6));

        let cli_overrides_env = parse_config_from(
            vec!["engine".to_string(), "--threads=3".to_string()],
            vec![("UALBF_THREADS".to_string(), "8".to_string())],
        );
        assert_eq!(cli_overrides_env.threads, Some(3));
    }

    #[test]
    fn test_threads_rejects_zero_and_invalid_values() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let cli_zero = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string(), "--threads=0".to_string()],
                vec![],
            )
        });
        assert!(cli_zero.is_err(), "Expected --threads=0 to panic");

        let env_zero = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string()],
                vec![("UALBF_THREADS".to_string(), "0".to_string())],
            )
        });
        assert!(env_zero.is_err(), "Expected UALBF_THREADS=0 to panic");

        let cli_non_int = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string(), "--threads=abc".to_string()],
                vec![],
            )
        });
        assert!(cli_non_int.is_err(), "Expected --threads=abc to panic");

        let env_non_int = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string()],
                vec![("UALBF_THREADS".to_string(), "not-a-number".to_string())],
            )
        });
        assert!(
            env_non_int.is_err(),
            "Expected non-integer UALBF_THREADS to panic"
        );

        let cli_negative = std::panic::catch_unwind(|| {
            parse_config_from(
                vec!["engine".to_string(), "--threads=-2".to_string()],
                vec![],
            )
        });
        assert!(cli_negative.is_err(), "Expected --threads=-2 to panic");

        let cli_missing = std::panic::catch_unwind(|| {
            parse_config_from(vec!["engine".to_string(), "--threads".to_string()], vec![])
        });
        assert!(
            cli_missing.is_err(),
            "Expected --threads without value to panic"
        );
    }
}
