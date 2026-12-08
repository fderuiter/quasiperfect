use crate::profile::{load_profile, load_profile_readonly, PerformanceProfile};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::env;
use std::fmt;
use std::fs;
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConfigError {
    UnrecognizedFlag {
        flag: String,
    },
    MissingValue {
        flag: String,
    },
    RemovedFlag {
        flag: String,
    },
    RemovedEnvVar {
        env_var: String,
    },
    InvalidValue {
        flag: String,
        env_var: String,
        value: String,
        expected: String,
    },
    InvalidMode {
        value: String,
    },
    InvalidProofMode {
        value: String,
    },
    EmptySearchRange {
        min: u32,
        max: u32,
    },
    BoundOutOfRange {
        parameter: String,
        value: String,
        constraint: String,
        limit: String,
        hint: String,
    },
    ConflictingOptions {
        option_a: String,
        option_b: String,
        hint: String,
    },
    IncompatibleModeOption {
        mode: String,
        option: String,
        hint: String,
    },
    ConfigFileRead {
        path: String,
        reason: String,
    },
    ConfigFileParse {
        path: String,
        reason: String,
    },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConfigError::UnrecognizedFlag { flag } => write!(
                f,
                "ERROR: Unrecognized command-line flag '{}'.\n\
                 Hint: Check the flag spelling or remove '{}' before re-running.",
                flag, flag
            ),
            ConfigError::MissingValue { flag } => write!(
                f,
                "ERROR: Missing required value for command-line flag '{}'.\n\
                 Hint: Pass a value after '{}' (e.g. '{}=<value>').",
                flag, flag, flag
            ),
            ConfigError::RemovedFlag { flag } => write!(
                f,
                "ERROR: Command-line flag '{}' has been removed and is no longer supported.\n\
                 Hint: Remove '{}' from your invocation before re-running.",
                flag, flag
            ),
            ConfigError::RemovedEnvVar { env_var } => write!(
                f,
                "ERROR: Environment variable '{}' has been removed and is no longer supported.\n\
                 Hint: Unset '{}' in your environment before re-running.",
                env_var, env_var
            ),
            ConfigError::InvalidValue {
                flag,
                env_var,
                value,
                expected,
            } => write!(
                f,
                "ERROR: Invalid value '{}' for {} / {} (expected {}).\n\
                 Hint: Pass a valid {} value via {} or {}.",
                value, env_var, flag, expected, expected, flag, env_var
            ),
            ConfigError::InvalidMode { value } => write!(
                f,
                "ERROR: Invalid engine mode '{}'. Allowed values are 'standalone', 'controller', or 'worker'.\n\
                 Hint: Pass --mode=standalone, --mode=controller, or --mode=worker (or set UALBF_MODE).",
                value
            ),
            ConfigError::InvalidProofMode { value } => write!(
                f,
                "ERROR: Invalid proof mode '{}'. Allowed values are 'pure' or 'axiomatic'.\n\
                 Hint: Pass --proof-mode=pure, --proof-mode=axiomatic, or --pure-proofs (or set UALBF_PROOF_MODE).",
                value
            ),
            ConfigError::EmptySearchRange { min, max } => write!(
                f,
                "ERROR: The runtime search range is empty: target_max_log10 ({}) is less than target_min_log10 ({}).\n\
                 Hint: Set --target-min-log10 <= --target-max-log10 (or matching UALBF_TARGET_MIN_LOG10 / UALBF_TARGET_MAX_LOG10).",
                max, min
            ),
            ConfigError::BoundOutOfRange {
                parameter,
                value,
                constraint,
                limit,
                hint,
            } => write!(
                f,
                "ERROR: Configured value for {} ({}) {} ({}).\n\
                 Hint: {}",
                parameter, value, constraint, limit, hint
            ),
            ConfigError::ConflictingOptions {
                option_a,
                option_b,
                hint,
            } => write!(
                f,
                "ERROR: Conflicting configuration options: '{}' cannot be used together with '{}'.\n\
                 Hint: {}",
                option_a, option_b, hint
            ),
            ConfigError::IncompatibleModeOption { mode, option, hint } => write!(
                f,
                "ERROR: Configuration option '{}' is not applicable in '--mode {}'.\n\
                 Hint: {}",
                option, mode, hint
            ),
            ConfigError::ConfigFileRead { path, reason } => write!(
                f,
                "ERROR: Failed to read configuration file '{}': {}.\n\
                 Hint: Verify the path passed to --config / UALBF_CONFIG exists and is readable.",
                path, reason
            ),
            ConfigError::ConfigFileParse { path, reason } => write!(
                f,
                "ERROR: Failed to parse JSON configuration file '{}': {}.\n\
                 Hint: Ensure '{}' is valid JSON containing only supported configuration keys.",
                path, reason, path
            ),
        }
    }
}

impl std::error::Error for ConfigError {}

#[derive(Deserialize, Debug, Default)]
#[serde(deny_unknown_fields)]
struct ProfileConfigFile {
    pollard_rho_batch_size: Option<u32>,
    active_prime_slots: Option<usize>,
    engine_telemetry_interval_ms: Option<u64>,
    dashboard_telemetry_interval_ms: Option<u64>,
}

#[derive(Deserialize, Debug, Default)]
#[serde(deny_unknown_fields)]
struct ConfigFile {
    target_min_log10: Option<u32>,
    target_max_log10: Option<u32>,
    sieve_limit: Option<usize>,
    max_exponent: Option<u32>,
    prefix_stop: Option<u64>,
    proof_manifest: Option<String>,
    mode: Option<String>,
    controller_addr: Option<String>,
    status_addr: Option<String>,
    status_interval_sec: Option<u64>,
    cluster_token: Option<String>,
    profile: Option<ProfileConfigFile>,
    sampling_rate: Option<f64>,
    deterministic_seed: Option<u64>,
    trial_division_limit: Option<usize>,
    proof_mode: Option<String>,
    sidecar_path: Option<String>,
    heartbeat_timeout_sec: Option<u64>,
    heartbeat_interval_sec: Option<u64>,
    drain_timeout_sec: Option<u64>,
    verify_sidecar: Option<String>,
    signing_key_path: Option<String>,
    allow_ephemeral_signing_key: Option<bool>,
    skip_cert: Option<bool>,
    enable_trace: Option<bool>,
    checkpoint_path: Option<String>,
    checkpoint_interval_sec: Option<u64>,
    no_resume: Option<bool>,
    threads: Option<usize>,
}

impl ConfigFile {
    fn load_from_path(path: &str) -> Result<Self, ConfigError> {
        let content = fs::read_to_string(path).map_err(|e| ConfigError::ConfigFileRead {
            path: path.to_string(),
            reason: e.to_string(),
        })?;
        serde_json::from_str::<Self>(&content).map_err(|e| ConfigError::ConfigFileParse {
            path: path.to_string(),
            reason: e.to_string(),
        })
    }

    fn explicit_keys(&self) -> HashSet<&'static str> {
        let mut keys = HashSet::new();
        if self
            .controller_addr
            .as_deref()
            .is_some_and(|v| !v.trim().is_empty())
        {
            keys.insert("controller_addr");
        }
        if self
            .status_addr
            .as_deref()
            .is_some_and(|v| !v.trim().is_empty())
        {
            keys.insert("status_addr");
        }
        if self.status_interval_sec.is_some() {
            keys.insert("status_interval_sec");
        }
        if self
            .cluster_token
            .as_deref()
            .is_some_and(|v| !v.trim().is_empty())
        {
            keys.insert("cluster_token");
        }
        if self.heartbeat_timeout_sec.is_some() {
            keys.insert("heartbeat_timeout_sec");
        }
        if self.heartbeat_interval_sec.is_some() {
            keys.insert("heartbeat_interval_sec");
        }
        if self.drain_timeout_sec.is_some() {
            keys.insert("drain_timeout_sec");
        }
        if self
            .checkpoint_path
            .as_deref()
            .is_some_and(|v| !v.trim().is_empty())
        {
            keys.insert("checkpoint_path");
        }
        if self.checkpoint_interval_sec.is_some() {
            keys.insert("checkpoint_interval_sec");
        }
        if self.no_resume.is_some() {
            keys.insert("no_resume");
        }
        if self
            .signing_key_path
            .as_deref()
            .is_some_and(|v| !v.trim().is_empty())
        {
            keys.insert("signing_key_path");
        }
        if self.allow_ephemeral_signing_key.is_some() {
            keys.insert("allow_ephemeral_signing_key");
        }
        if self.skip_cert.is_some() {
            keys.insert("skip_cert");
        }
        if self.sampling_rate.is_some() {
            keys.insert("sampling_rate");
        }
        if self.deterministic_seed.is_some() {
            keys.insert("deterministic_seed");
        }
        keys
    }
}

#[derive(Serialize)]
struct RedactedEngineConfig<'a> {
    target_min_log10: u32,
    target_max_log10: u32,
    sieve_limit: usize,
    max_exponent: u32,
    prefix_stop: u64,
    proof_manifest: &'a str,
    mode: &'a str,
    controller_addr: &'a str,
    status_addr: Option<&'a str>,
    status_interval_sec: u64,
    cluster_token: &'a str,
    profile: &'a PerformanceProfile,
    sampling_rate: Option<f64>,
    deterministic_seed: Option<u64>,
    trial_division_limit: usize,
    proof_mode: &'a str,
    sidecar_path: &'a str,
    heartbeat_timeout_sec: u64,
    heartbeat_interval_sec: u64,
    drain_timeout_sec: u64,
    verify_sidecar: Option<&'a str>,
    inspect_checkpoint: Option<&'a str>,
    signing_key_path: Option<&'a str>,
    allow_ephemeral_signing_key: bool,
    skip_cert: bool,
    enable_trace: bool,
    checkpoint_path: &'a str,
    checkpoint_interval_sec: u64,
    no_resume: bool,
    threads: Option<usize>,
    dry_run: bool,
}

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
    pub status_addr: Option<String>,
    pub status_interval_sec: u64,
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
    pub drain_timeout_sec: u64,
    pub verify_sidecar: Option<String>,
    pub inspect_checkpoint: Option<String>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub signing_key_path: Option<String>,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub allow_ephemeral_signing_key: bool,
    pub skip_cert: bool,
    pub enable_trace: bool,
    pub checkpoint_path: String,
    pub checkpoint_interval_sec: u64,
    pub no_resume: bool,
    pub threads: Option<usize>,
    pub dry_run: bool,
}

impl EngineConfig {
    pub fn to_redacted_json_pretty(&self) -> Result<String, serde_json::Error> {
        let redacted_token = if self.cluster_token.is_empty() {
            ""
        } else {
            "<REDACTED>"
        };
        let view = RedactedEngineConfig {
            target_min_log10: self.target_min_log10,
            target_max_log10: self.target_max_log10,
            sieve_limit: self.sieve_limit,
            max_exponent: self.max_exponent,
            prefix_stop: self.prefix_stop,
            proof_manifest: &self.proof_manifest,
            mode: &self.mode,
            controller_addr: &self.controller_addr,
            status_addr: self.status_addr.as_deref(),
            status_interval_sec: self.status_interval_sec,
            cluster_token: redacted_token,
            profile: &self.perf_profile,
            sampling_rate: self.sampling_rate,
            deterministic_seed: self.deterministic_seed,
            trial_division_limit: self.trial_division_limit,
            proof_mode: &self.proof_mode,
            sidecar_path: &self.sidecar_path,
            heartbeat_timeout_sec: self.heartbeat_timeout_sec,
            heartbeat_interval_sec: self.heartbeat_interval_sec,
            drain_timeout_sec: self.drain_timeout_sec,
            verify_sidecar: self.verify_sidecar.as_deref(),
            inspect_checkpoint: self.inspect_checkpoint.as_deref(),
            signing_key_path: self.signing_key_path.as_deref(),
            allow_ephemeral_signing_key: self.allow_ephemeral_signing_key,
            skip_cert: self.skip_cert,
            enable_trace: self.enable_trace,
            checkpoint_path: &self.checkpoint_path,
            checkpoint_interval_sec: self.checkpoint_interval_sec,
            no_resume: self.no_resume,
            threads: self.threads,
            dry_run: self.dry_run,
        };
        serde_json::to_string_pretty(&view)
    }
}

/// Sorted registry of CLI flags that require a following value argument.
const ENGINE_VALUE_FLAGS: &[&str] = &[
    "--checkpoint-interval-sec",
    "--checkpoint-path",
    "--cluster-token",
    "--config",
    "--controller-addr",
    "--deterministic-seed",
    "--drain-timeout-sec",
    "--heartbeat-interval-sec",
    "--heartbeat-timeout-sec",
    "--inspect-checkpoint",
    "--max-exponent",
    "--mode",
    "--prefix-stop",
    "--proof-manifest",
    "--proof-mode",
    "--sampling-rate",
    "--sidecar-path",
    "--sieve-limit",
    "--signing-key-path",
    "--status-addr",
    "--status-interval-sec",
    "--target-max-log10",
    "--target-min-log10",
    "--threads",
    "--trial-division-limit",
    "--verify-sidecar",
];

/// Sorted registry of boolean/optional-value CLI flags accepted by the engine.
const ENGINE_BOOL_FLAGS: &[&str] = &[
    "--allow-ephemeral-signing-key",
    "--dry-run",
    "--enable-trace",
    "--no-resume",
    "--skip-cert",
];

static CONFIG: OnceLock<EngineConfig> = OnceLock::new();

pub fn get_proof_mode_from<IArgs, IVars>(args: IArgs, vars: IVars) -> Result<String, ConfigError>
where
    IArgs: IntoIterator<Item = String>,
    IVars: IntoIterator<Item = (String, String)>,
{
    let args_vec: Vec<String> = args.into_iter().collect();
    let vars_map: HashMap<String, String> = vars.into_iter().collect();

    let mut cli_mode: Option<String> = None;
    let mut saw_proof_mode = false;
    let mut saw_pure_proofs = false;
    let mut i = 0;
    while i < args_vec.len() {
        let arg = &args_vec[i];
        if arg.starts_with("--proof-mode=") {
            saw_proof_mode = true;
            cli_mode = Some(arg.trim_start_matches("--proof-mode=").to_string());
        } else if arg == "--proof-mode" {
            saw_proof_mode = true;
            if i + 1 < args_vec.len() {
                cli_mode = Some(args_vec[i + 1].clone());
                i += 1;
            } else {
                return Err(ConfigError::InvalidProofMode {
                    value: String::new(),
                });
            }
        } else if arg == "--pure-proofs" {
            saw_pure_proofs = true;
            cli_mode = Some("pure".to_string());
        }
        i += 1;
    }

    if saw_proof_mode && saw_pure_proofs {
        return Err(ConfigError::ConflictingOptions {
            option_a: "--proof-mode".to_string(),
            option_b: "--pure-proofs".to_string(),
            hint: "Use either '--proof-mode=<pure|axiomatic>' or '--pure-proofs', not both."
                .to_string(),
        });
    }

    let raw_mode = if let Some(m) = cli_mode {
        m
    } else if let Some(m) = vars_map.get("UALBF_PROOF_MODE") {
        m.clone()
    } else {
        "axiomatic".to_string()
    };

    match raw_mode.to_lowercase().as_str() {
        "pure" => Ok("pure".to_string()),
        "axiomatic" => Ok("axiomatic".to_string()),
        _ => Err(ConfigError::InvalidProofMode { value: raw_mode }),
    }
}

pub fn get_proof_mode() -> String {
    let args_vec: Vec<String> = env::args().collect();
    let has_cli_override = args_vec
        .iter()
        .any(|a| a == "--proof-mode" || a.starts_with("--proof-mode=") || a == "--pure-proofs");
    let has_env_override = env::var("UALBF_PROOF_MODE").is_ok();
    if !has_cli_override && !has_env_override {
        if let Some(cfg) = CONFIG.get() {
            return cfg.proof_mode.clone();
        }
    }
    get_proof_mode_from(args_vec, env::vars()).unwrap_or_else(|e| panic!("{}", e))
}

#[allow(dead_code)]
pub fn init_safe_config() -> Result<&'static EngineConfig, ConfigError> {
    if let Some(cfg) = CONFIG.get() {
        return Ok(cfg);
    }
    let parsed = parse_config()?;
    let _ = CONFIG.set(parsed);
    Ok(CONFIG.get().expect("CONFIG must be initialized"))
}

pub fn get_safe_config() -> &'static EngineConfig {
    CONFIG.get_or_init(|| parse_config().unwrap_or_else(|e| panic!("{}", e)))
}

pub fn init_config_from_cli_map<IVars>(
    cli_map: HashMap<String, String>,
    vars: IVars,
) -> Result<&'static EngineConfig, ConfigError>
where
    IVars: IntoIterator<Item = (String, String)>,
{
    if let Some(cfg) = CONFIG.get() {
        return Ok(cfg);
    }
    let vars_map: HashMap<String, String> = vars.into_iter().collect();
    let parsed = build_config_from_maps(&cli_map, &vars_map)?;
    crate::profile::init_profile(parsed.perf_profile.clone());
    let _ = CONFIG.set(parsed);
    Ok(CONFIG.get().expect("CONFIG must be initialized"))
}

pub fn parse_config() -> Result<EngineConfig, ConfigError> {
    parse_config_from(env::args(), env::vars())
}

fn parse_typed<T: std::str::FromStr>(
    val: &str,
    flag: &str,
    env_var: &str,
    expected: &str,
) -> Result<T, ConfigError> {
    val.parse::<T>().map_err(|_| ConfigError::InvalidValue {
        flag: flag.to_string(),
        env_var: env_var.to_string(),
        value: val.to_string(),
        expected: expected.to_string(),
    })
}

fn parse_strict_bool(val: &str, flag: &str, env_var: &str) -> Result<bool, ConfigError> {
    let trimmed = val.trim();
    if trimmed == "1" || trimmed.eq_ignore_ascii_case("true") {
        Ok(true)
    } else if trimmed == "0" || trimmed.eq_ignore_ascii_case("false") {
        Ok(false)
    } else {
        Err(ConfigError::InvalidValue {
            flag: flag.to_string(),
            env_var: env_var.to_string(),
            value: val.to_string(),
            expected: "boolean ('0', '1', 'true', or 'false')".to_string(),
        })
    }
}

fn explicit_option_source(
    cli_map: &HashMap<String, String>,
    vars_map: &HashMap<String, String>,
    file_keys: &HashSet<&'static str>,
    cli_key: &str,
    env_key: Option<&str>,
    config_key: &str,
) -> Option<String> {
    if cli_map.contains_key(cli_key) {
        return Some(cli_key.to_string());
    }
    if let Some(env_name) = env_key {
        if vars_map.get(env_name).is_some_and(|v| !v.trim().is_empty()) {
            return Some(env_name.to_string());
        }
    }
    if file_keys.contains(config_key) {
        return Some(format!("config.{}", config_key));
    }
    None
}

pub fn parse_config_from<IArgs, IVars>(
    args: IArgs,
    vars: IVars,
) -> Result<EngineConfig, ConfigError>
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
            } else if ENGINE_VALUE_FLAGS.contains(&arg.as_str()) {
                if i + 1 < args_vec.len()
                    && (!args_vec[i + 1].starts_with('-')
                        || (arg == "--sampling-rate" && args_vec[i + 1].parse::<f64>().is_ok()))
                {
                    let key = arg.to_string();
                    let val = args_vec[i + 1].to_string();
                    i += 1;
                    (key, val)
                } else {
                    return Err(ConfigError::MissingValue {
                        flag: arg.to_string(),
                    });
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
                ("--pure-proofs".to_string(), "true".to_string())
            } else {
                (arg.to_string(), "true".to_string())
            };

            match key.as_str() {
                k if ENGINE_VALUE_FLAGS.contains(&k)
                    || ENGINE_BOOL_FLAGS.contains(&k)
                    || k == "--pure-proofs" =>
                {
                    cli_map.insert(key, val);
                }
                k if k.contains("gpu") || k.contains("GPU") => {
                    // Deprecated GPU flag, warning already issued
                }
                "--enable-diagnostics" | "--fp-rate" => {
                    return Err(ConfigError::RemovedFlag { flag: key });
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
                    return Err(ConfigError::UnrecognizedFlag { flag: arg.clone() });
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

    let target_min_log10 = match get_opt("--target-min-log10", "UALBF_TARGET_MIN_LOG10") {
        Some(v) => parse_typed::<u32>(&v, "--target-min-log10", "UALBF_TARGET_MIN_LOG10", "u32")?,
        None => config_file
            .target_min_log10
            .unwrap_or_else(crate::lean_ffi::get_target_min_log10),
    };

    let target_max_log10 = match get_opt("--target-max-log10", "UALBF_TARGET_MAX_LOG10") {
        Some(v) => parse_typed::<u32>(&v, "--target-max-log10", "UALBF_TARGET_MAX_LOG10", "u32")?,
        None => config_file
            .target_max_log10
            .unwrap_or_else(crate::lean_ffi::get_target_max_log10),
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
                .unwrap_or_else(|| "axiomatic".to_string())
        }
    } else {
        get_opt("--proof-mode", "UALBF_PROOF_MODE")
            .or(config_file.proof_mode)
            .unwrap_or_else(|| "axiomatic".to_string())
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
        checkpoint_path,
        checkpoint_interval_sec,
        no_resume,
        threads,
        dry_run,
    };

    if config.target_max_log10 < config.target_min_log10 {
        return Err(ConfigError::EmptySearchRange {
            min: config.target_min_log10,
            max: config.target_max_log10,
        });
    }

    let manifest_min = crate::lean_ffi::get_target_min_log10();
    if config.target_min_log10 < manifest_min {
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
            "controller" => {
                for (cli_key, env_key, config_key) in [
                    (
                        "--checkpoint-interval-sec",
                        Some("UALBF_CHECKPOINT_INTERVAL_SEC"),
                        "checkpoint_interval_sec",
                    ),
                    ("--no-resume", Some("UALBF_NO_RESUME"), "no_resume"),
                ] {
                    if let Some(source) = explicit_option_source(
                        cli_map, vars_map, &file_keys, cli_key, env_key, config_key,
                    ) {
                        return Err(ConfigError::IncompatibleModeOption {
                            mode: "controller".to_string(),
                            option: source.clone(),
                            hint: format!(
                                "Remove '{}' in controller mode (this option applies only to '--mode standalone').",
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

#[cfg(test)]
#[path = "policy_tests.rs"]
mod tests;
