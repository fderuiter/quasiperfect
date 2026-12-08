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
    if config.verify_sidecar.is_none() && config.inspect_checkpoint.is_none() {
        match config.mode.as_str() {
            "standalone" => {
                for (cli_key, env_key, config_key) in [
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
                    ("--status-addr", Some("UALBF_STATUS_ADDR"), "status_addr"),
                    (
                        "--status-interval-sec",
                        Some("UALBF_STATUS_INTERVAL_SEC"),
                        "status_interval_sec",
                    ),
                ] {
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
                for (cli_key, env_key, config_key) in [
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
                    ("--status-addr", Some("UALBF_STATUS_ADDR"), "status_addr"),
                    (
                        "--status-interval-sec",
                        Some("UALBF_STATUS_INTERVAL_SEC"),
                        "status_interval_sec",
                    ),
                ] {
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
mod tests {
    use super::*;
    use std::env;
    use std::sync::Mutex;

    static TEST_MUTEX: Mutex<()> = Mutex::new(());

    #[test]
    fn test_policy_clamping_max() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TARGET_MAX_LOG10", "100");
        let result = parse_config();
        env::remove_var("UALBF_TARGET_MAX_LOG10");
        assert!(
            matches!(result, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected BoundOutOfRange error when TARGET_MAX_LOG10 exceeds limits, got {:?}",
            result
        );
    }

    #[test]
    fn test_policy_clamping_min() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TARGET_MIN_LOG10", "1");
        let result = parse_config();
        env::remove_var("UALBF_TARGET_MIN_LOG10");
        assert!(
            matches!(result, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected BoundOutOfRange error when TARGET_MIN_LOG10 expands below limits, got {:?}",
            result
        );

        env::set_var("UALBF_TARGET_MIN_LOG10", "38");
        env::set_var("UALBF_TARGET_MAX_LOG10", "40");
        let result = parse_config();
        env::remove_var("UALBF_TARGET_MIN_LOG10");
        env::remove_var("UALBF_TARGET_MAX_LOG10");
        assert!(
            result.is_ok(),
            "Expected success when safely narrowing search space, got {:?}",
            result
        );
    }

    #[test]
    fn test_policy_trial_division_limit_propagation() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TRIAL_DIVISION_LIMIT", "50000000");
        let config = parse_config().expect("valid trial division limit should succeed");
        env::remove_var("UALBF_TRIAL_DIVISION_LIMIT");
        assert_eq!(config.trial_division_limit, 50_000_000);
    }

    #[test]
    fn test_policy_trial_division_limit_safe_bounds() {
        let _guard = TEST_MUTEX.lock().unwrap();
        env::set_var("UALBF_TRIAL_DIVISION_LIMIT", "100000001");
        let result = parse_config();
        env::remove_var("UALBF_TRIAL_DIVISION_LIMIT");
        assert!(
            matches!(result, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected BoundOutOfRange error when TRIAL_DIVISION_LIMIT exceeds limits, got {:?}",
            result
        );
    }

    #[test]
    fn test_get_proof_mode() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_PROOF_MODE".to_string(), "pure".to_string())],
        )
        .expect("pure proof mode should parse");
        assert_eq!(cfg.proof_mode, "pure");

        let cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string())],
        )
        .expect("axiomatic proof mode should parse");
        assert_eq!(cfg.proof_mode, "axiomatic");

        let cfg = parse_config_from(vec!["engine".to_string()], Vec::<(String, String)>::new())
            .expect("default proof mode should parse");
        assert_eq!(cfg.proof_mode, "axiomatic");

        assert_eq!(
            get_proof_mode_from(
                vec!["engine".to_string(), "--proof-mode=pure".to_string()],
                vec![]
            ),
            Ok("pure".to_string())
        );
        assert_eq!(
            get_proof_mode_from(
                vec![
                    "engine".to_string(),
                    "--proof-mode".to_string(),
                    "axiomatic".to_string()
                ],
                vec![]
            ),
            Ok("axiomatic".to_string())
        );
        assert!(matches!(
            get_proof_mode_from(
                vec!["engine".to_string(), "--proof-mode=bogus".to_string()],
                vec![]
            ),
            Err(ConfigError::InvalidProofMode { .. })
        ));
        assert!(matches!(
            get_proof_mode_from(
                vec!["engine".to_string(), "--proof-mode".to_string()],
                vec![]
            ),
            Err(ConfigError::InvalidProofMode { .. })
        ));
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
        let cfg = parse_config_from(args, vars).expect("CLI overrides should parse");
        assert_eq!(cfg.target_min_log10, 38);
        assert_eq!(cfg.proof_mode, "pure");
    }

    #[test]
    fn test_invalid_proof_mode_returns_error() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--proof-mode=puer".to_string()];
        let vars = vec![];
        let res = parse_config_from(args, vars);
        assert_eq!(
            res.unwrap_err(),
            ConfigError::InvalidProofMode {
                value: "puer".to_string()
            }
        );
    }

    #[test]
    fn test_invalid_engine_mode_returns_error() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--mode=invalid_mode".to_string()];
        let vars = vec![];
        let res = parse_config_from(args, vars);
        assert_eq!(
            res.unwrap_err(),
            ConfigError::InvalidMode {
                value: "invalid_mode".to_string()
            }
        );
    }

    #[test]
    fn test_unrecognized_cli_flag_returns_error() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--prof-mode=pure".to_string()];
        let vars = vec![];
        let res = parse_config_from(args, vars);
        assert_eq!(
            res.unwrap_err(),
            ConfigError::UnrecognizedFlag {
                flag: "--prof-mode=pure".to_string()
            }
        );
    }

    #[test]
    fn test_invalid_numeric_values_and_empty_range_return_errors() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let bad_min = parse_config_from(
            vec![
                "engine".to_string(),
                "--target-min-log10=notanumber".to_string(),
            ],
            vec![],
        );
        assert!(matches!(bad_min, Err(ConfigError::InvalidValue { .. })));
        assert!(bad_min.unwrap_err().to_string().contains("notanumber"));

        let empty_range = parse_config_from(
            vec![
                "engine".to_string(),
                "--target-min-log10=40".to_string(),
                "--target-max-log10=38".to_string(),
            ],
            vec![],
        );
        assert_eq!(
            empty_range.unwrap_err(),
            ConfigError::EmptySearchRange { min: 40, max: 38 }
        );
    }

    #[test]
    fn test_config_error_display_messages() {
        let errors = vec![
            ConfigError::UnrecognizedFlag {
                flag: "--bogus".to_string(),
            },
            ConfigError::InvalidValue {
                flag: "--sieve-limit".to_string(),
                env_var: "UALBF_SIEVE_LIMIT".to_string(),
                value: "abc".to_string(),
                expected: "usize".to_string(),
            },
            ConfigError::InvalidMode {
                value: "bad".to_string(),
            },
            ConfigError::InvalidProofMode {
                value: "bad".to_string(),
            },
            ConfigError::EmptySearchRange { min: 40, max: 38 },
            ConfigError::BoundOutOfRange {
                parameter: "UALBF_MAX_EXPONENT / --max-exponent".to_string(),
                value: "99".to_string(),
                constraint: "exceeds proven manifest maximum".to_string(),
                limit: "4".to_string(),
                hint: "Use a value <= 4.".to_string(),
            },
        ];
        for err in errors {
            let rendered = err.to_string();
            assert!(
                rendered.contains("ERROR:"),
                "Missing ERROR prefix: {}",
                rendered
            );
            assert!(
                rendered.contains("Hint:"),
                "Missing Hint guidance: {}",
                rendered
            );
        }
    }

    #[test]
    fn test_pure_proofs_flag() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let args = vec!["engine".to_string(), "--pure-proofs".to_string()];
        let vars = vec![("UALBF_PROOF_MODE".to_string(), "axiomatic".to_string())];
        let cfg = parse_config_from(args, vars).expect("--pure-proofs should parse");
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
        let cfg = parse_config_from(args, vars).expect("harness flags should be ignored");
        assert_eq!(cfg.proof_mode, "axiomatic");
    }

    #[test]
    fn test_allow_unverified_gpu_flag() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();

        let flag_cfg = parse_config_from(
            vec!["engine".to_string(), "--allow-unverified-gpu".to_string()],
            vec![],
        )
        .expect("Legacy --allow-unverified-gpu flag should warn without failing");
        assert_eq!(flag_cfg.proof_mode, default_cfg.proof_mode);

        let env_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_ALLOW_UNVERIFIED_GPU".to_string(), "1".to_string())],
        )
        .expect("Legacy UALBF_ALLOW_UNVERIFIED_GPU env var should warn without failing");
        assert_eq!(env_cfg.proof_mode, default_cfg.proof_mode);
    }

    #[test]
    fn test_controller_addr_defaults_to_loopback_and_cluster_token() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let ctrl_default = parse_config_from(
            vec!["engine".to_string(), "--mode=controller".to_string()],
            vec![],
        )
        .unwrap();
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
        )
        .unwrap();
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
        )
        .unwrap();
        assert_eq!(ctrl_explicit_env.controller_addr, "0.0.0.0:9091");
        assert_eq!(ctrl_explicit_env.cluster_token, "env-secret");
    }

    #[test]
    fn test_signing_key_path_and_ephemeral_flag_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
        assert_eq!(default_cfg.signing_key_path, None);
        assert!(!default_cfg.allow_ephemeral_signing_key);

        let env_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![(
                "UALBF_SIGNING_KEY_PATH".to_string(),
                "/tmp/env_key.hex".to_string(),
            )],
        )
        .unwrap();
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
            ],
            vec![(
                "UALBF_SIGNING_KEY_PATH".to_string(),
                "/tmp/env_key.hex".to_string(),
            )],
        )
        .unwrap();
        assert_eq!(
            cli_overrides_env.signing_key_path.as_deref(),
            Some("/tmp/cli_key.bin")
        );
        assert!(!cli_overrides_env.allow_ephemeral_signing_key);

        let ephemeral_only = parse_config_from(
            vec![
                "engine".to_string(),
                "--allow-ephemeral-signing-key".to_string(),
            ],
            vec![],
        )
        .unwrap();
        assert_eq!(ephemeral_only.signing_key_path, None);
        assert!(ephemeral_only.allow_ephemeral_signing_key);

        let empty_env_ignored = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_SIGNING_KEY_PATH".to_string(), "   ".to_string())],
        )
        .unwrap();
        assert_eq!(empty_env_ignored.signing_key_path, None);
    }

    #[test]
    fn test_skip_cert_flag_and_env_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
        assert!(!default_cfg.skip_cert);
        assert!(!default_cfg.enable_trace);

        let cli_cfg = parse_config_from(
            vec!["engine".to_string(), "--skip-cert".to_string()],
            vec![],
        )
        .unwrap();
        assert!(cli_cfg.skip_cert);

        let env_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_SKIP_CERT".to_string(), "1".to_string())],
        )
        .unwrap();
        assert!(env_cfg.skip_cert);

        let env_true_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_SKIP_CERT".to_string(), "true".to_string())],
        )
        .unwrap();
        assert!(env_true_cfg.skip_cert);

        let cli_override_false = parse_config_from(
            vec!["engine".to_string(), "--skip-cert=false".to_string()],
            vec![("UALBF_SKIP_CERT".to_string(), "1".to_string())],
        )
        .unwrap();
        assert!(!cli_override_false.skip_cert);

        let trace_cfg = parse_config_from(
            vec!["engine".to_string(), "--enable-trace".to_string()],
            vec![],
        )
        .unwrap();
        assert!(trace_cfg.enable_trace);
    }

    #[test]
    fn test_init_safe_config_succeeds() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let cfg = init_safe_config().expect("init_safe_config should succeed with default env");
        assert!(!cfg.mode.is_empty());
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
        )
        .unwrap();
        assert_eq!(dynamic_cfg.sieve_limit, 0);
        assert_eq!(dynamic_cfg.max_exponent, 0);

        // Values above the old fixed prototype caps (250_000 and 4) must no longer fail
        let large_cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--sieve-limit=500000".to_string(),
                "--max-exponent=12".to_string(),
            ],
            vec![],
        )
        .unwrap();
        assert_eq!(large_cfg.sieve_limit, 500_000);
        assert_eq!(large_cfg.max_exponent, 12);
    }

    #[test]
    fn test_omitted_value_flag_rejected() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let missing_numeric = parse_config_from(
            vec!["engine".to_string(), "--sieve-limit".to_string()],
            vec![],
        );
        assert!(
            matches!(missing_numeric, Err(ConfigError::MissingValue { ref flag }) if flag == "--sieve-limit"),
            "Expected --sieve-limit without value to return ConfigError::MissingValue, got {:?}",
            missing_numeric
        );

        let missing_string = parse_config_from(
            vec!["engine".to_string(), "--sidecar-path".to_string()],
            vec![],
        );
        assert!(
            matches!(missing_string, Err(ConfigError::MissingValue { ref flag }) if flag == "--sidecar-path"),
            "Expected --sidecar-path without value to return ConfigError::MissingValue, got {:?}",
            missing_string
        );

        let followed_by_flag = parse_config_from(
            vec![
                "engine".to_string(),
                "--sieve-limit".to_string(),
                "--mode".to_string(),
                "standalone".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(followed_by_flag, Err(ConfigError::MissingValue { ref flag }) if flag == "--sieve-limit"),
            "Expected --sieve-limit followed by another flag to return ConfigError::MissingValue, got {:?}",
            followed_by_flag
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

        let cfg = build_config_from_maps(&cli_map, &vars_map).unwrap();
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
            let res = parse_config_from(vec!["engine".to_string(), flag.to_string()], vec![]);
            assert!(
                matches!(res, Err(ConfigError::RemovedFlag { .. })),
                "Expected removed CLI flag '{}' to return ConfigError::RemovedFlag, got {:?}",
                flag,
                res
            );
        }

        for env_var in ["UALBF_ENABLE_DIAGNOSTICS", "UALBF_FP_RATE"] {
            let res = parse_config_from(
                vec!["engine".to_string()],
                vec![(env_var.to_string(), "1".to_string())],
            );
            assert!(
                matches!(res, Err(ConfigError::RemovedEnvVar { .. })),
                "Expected removed env var '{}' to return ConfigError::RemovedEnvVar, got {:?}",
                env_var,
                res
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
        )
        .unwrap();
        assert_eq!(cfg.sidecar_path, "/tmp/custom_sidecar.log");
    }

    #[test]
    fn test_enable_trace_flag_and_env_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
        assert!(!default_cfg.enable_trace);

        let cli_flag_cfg = parse_config_from(
            vec!["engine".to_string(), "--enable-trace".to_string()],
            vec![],
        )
        .unwrap();
        assert!(cli_flag_cfg.enable_trace);

        let cli_eq_true_cfg = parse_config_from(
            vec!["engine".to_string(), "--enable-trace=true".to_string()],
            vec![],
        )
        .unwrap();
        assert!(cli_eq_true_cfg.enable_trace);

        let cli_eq_one_cfg = parse_config_from(
            vec!["engine".to_string(), "--enable-trace=1".to_string()],
            vec![],
        )
        .unwrap();
        assert!(cli_eq_one_cfg.enable_trace);

        let env_one_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "1".to_string())],
        )
        .unwrap();
        assert!(env_one_cfg.enable_trace);

        let env_true_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "true".to_string())],
        )
        .unwrap();
        assert!(env_true_cfg.enable_trace);

        let env_zero_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "0".to_string())],
        )
        .unwrap();
        assert!(!env_zero_cfg.enable_trace);

        let cli_overrides_env_false = parse_config_from(
            vec!["engine".to_string(), "--enable-trace=false".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "1".to_string())],
        )
        .unwrap();
        assert!(!cli_overrides_env_false.enable_trace);

        let cli_overrides_env_true = parse_config_from(
            vec!["engine".to_string(), "--enable-trace".to_string()],
            vec![("UALBF_ENABLE_TRACE".to_string(), "0".to_string())],
        )
        .unwrap();
        assert!(cli_overrides_env_true.enable_trace);
    }

    #[test]
    fn test_standalone_checkpoint_flags_and_env_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
        assert_eq!(default_cfg.checkpoint_path, "checkpoint.json");
        assert_eq!(default_cfg.checkpoint_interval_sec, 30);
        assert!(!default_cfg.no_resume);

        let env_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![
                (
                    "UALBF_CHECKPOINT_PATH".to_string(),
                    "/tmp/env_ckpt.json".to_string(),
                ),
                (
                    "UALBF_CHECKPOINT_INTERVAL_SEC".to_string(),
                    "12".to_string(),
                ),
                ("UALBF_NO_RESUME".to_string(), "1".to_string()),
            ],
        )
        .unwrap();
        assert_eq!(env_cfg.checkpoint_path, "/tmp/env_ckpt.json");
        assert_eq!(env_cfg.checkpoint_interval_sec, 12);
        assert!(env_cfg.no_resume);

        let cli_override_cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--checkpoint-path".to_string(),
                "/tmp/cli_ckpt.json".to_string(),
                "--checkpoint-interval-sec=5".to_string(),
                "--no-resume=false".to_string(),
            ],
            vec![
                (
                    "UALBF_CHECKPOINT_PATH".to_string(),
                    "/tmp/env_ckpt.json".to_string(),
                ),
                (
                    "UALBF_CHECKPOINT_INTERVAL_SEC".to_string(),
                    "99".to_string(),
                ),
                ("UALBF_NO_RESUME".to_string(), "true".to_string()),
            ],
        )
        .unwrap();
        assert_eq!(cli_override_cfg.checkpoint_path, "/tmp/cli_ckpt.json");
        assert_eq!(cli_override_cfg.checkpoint_interval_sec, 5);
        assert!(!cli_override_cfg.no_resume);

        let cli_flag_no_resume = parse_config_from(
            vec!["engine".to_string(), "--no-resume".to_string()],
            vec![],
        )
        .unwrap();
        assert!(cli_flag_no_resume.no_resume);

        let invalid_interval = parse_config_from(
            vec![
                "engine".to_string(),
                "--checkpoint-interval-sec".to_string(),
                "not_a_number".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(invalid_interval, Err(ConfigError::InvalidValue { .. })),
            "Expected invalid --checkpoint-interval-sec to return InvalidValue, got {:?}",
            invalid_interval
        );
    }

    #[test]
    fn test_threads_flag_and_env_parsing() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let default_cfg = parse_config_from(vec!["engine".to_string()], vec![]).unwrap();
        assert_eq!(default_cfg.threads, None);

        let cli_space_cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--threads".to_string(),
                "4".to_string(),
            ],
            vec![],
        )
        .unwrap();
        assert_eq!(cli_space_cfg.threads, Some(4));

        let cli_eq_cfg = parse_config_from(
            vec!["engine".to_string(), "--threads=2".to_string()],
            vec![],
        )
        .unwrap();
        assert_eq!(cli_eq_cfg.threads, Some(2));

        let env_cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_THREADS".to_string(), "6".to_string())],
        )
        .unwrap();
        assert_eq!(env_cfg.threads, Some(6));

        let cli_overrides_env = parse_config_from(
            vec!["engine".to_string(), "--threads=3".to_string()],
            vec![("UALBF_THREADS".to_string(), "8".to_string())],
        )
        .unwrap();
        assert_eq!(cli_overrides_env.threads, Some(3));
    }

    #[test]
    fn test_threads_rejects_zero_and_invalid_values() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let cli_zero = parse_config_from(
            vec!["engine".to_string(), "--threads=0".to_string()],
            vec![],
        );
        assert!(
            matches!(cli_zero, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected --threads=0 to return BoundOutOfRange, got {:?}",
            cli_zero
        );

        let env_zero = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_THREADS".to_string(), "0".to_string())],
        );
        assert!(
            matches!(env_zero, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected UALBF_THREADS=0 to return BoundOutOfRange, got {:?}",
            env_zero
        );

        let cli_non_int = parse_config_from(
            vec!["engine".to_string(), "--threads=abc".to_string()],
            vec![],
        );
        assert!(
            matches!(cli_non_int, Err(ConfigError::InvalidValue { .. })),
            "Expected --threads=abc to return InvalidValue, got {:?}",
            cli_non_int
        );

        let env_non_int = parse_config_from(
            vec!["engine".to_string()],
            vec![("UALBF_THREADS".to_string(), "not-a-number".to_string())],
        );
        assert!(
            matches!(env_non_int, Err(ConfigError::InvalidValue { .. })),
            "Expected non-integer UALBF_THREADS to return InvalidValue, got {:?}",
            env_non_int
        );

        let cli_negative = parse_config_from(
            vec!["engine".to_string(), "--threads=-2".to_string()],
            vec![],
        );
        assert!(
            matches!(cli_negative, Err(ConfigError::InvalidValue { .. })),
            "Expected --threads=-2 to return InvalidValue, got {:?}",
            cli_negative
        );

        let cli_missing =
            parse_config_from(vec!["engine".to_string(), "--threads".to_string()], vec![]);
        assert!(
            matches!(cli_missing, Err(ConfigError::MissingValue { ref flag }) if flag == "--threads"),
            "Expected --threads without value to return MissingValue, got {:?}",
            cli_missing
        );
    }

    #[test]
    fn test_sampling_rate_bounds_validation() {
        let _guard = TEST_MUTEX.lock().unwrap();

        for valid in ["0.0", "0.25", "1.0"] {
            let cfg = parse_config_from(
                vec![
                    "engine".to_string(),
                    "--sampling-rate".to_string(),
                    valid.to_string(),
                ],
                vec![],
            )
            .unwrap_or_else(|e| panic!("Expected sampling-rate {} to succeed, got {:?}", valid, e));
            assert_eq!(cfg.sampling_rate, Some(valid.parse::<f64>().unwrap()));
        }

        for invalid in ["-0.1", "1.5", "NaN", "inf", "-inf"] {
            let res = parse_config_from(
                vec![
                    "engine".to_string(),
                    "--sampling-rate".to_string(),
                    invalid.to_string(),
                ],
                vec![],
            );
            assert!(
                matches!(res, Err(ConfigError::BoundOutOfRange { .. })),
                "Expected --sampling-rate {} to return BoundOutOfRange, got {:?}",
                invalid,
                res
            );
        }
    }

    #[test]
    fn test_heartbeat_bounds_and_relational_validation() {
        let _guard = TEST_MUTEX.lock().unwrap();

        let valid = parse_config_from(
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--heartbeat-interval-sec".to_string(),
                "5".to_string(),
                "--heartbeat-timeout-sec".to_string(),
                "15".to_string(),
            ],
            vec![],
        )
        .expect("valid heartbeat settings in worker mode should succeed");
        assert_eq!(valid.heartbeat_interval_sec, 5);
        assert_eq!(valid.heartbeat_timeout_sec, 15);

        let zero_interval = parse_config_from(
            vec![
                "engine".to_string(),
                "--heartbeat-interval-sec".to_string(),
                "0".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(zero_interval, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected --heartbeat-interval-sec 0 to return BoundOutOfRange, got {:?}",
            zero_interval
        );

        let zero_timeout = parse_config_from(
            vec![
                "engine".to_string(),
                "--heartbeat-timeout-sec".to_string(),
                "0".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(zero_timeout, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected --heartbeat-timeout-sec 0 to return BoundOutOfRange, got {:?}",
            zero_timeout
        );

        let equal_timeout_interval = parse_config_from(
            vec![
                "engine".to_string(),
                "--heartbeat-timeout-sec".to_string(),
                "5".to_string(),
                "--heartbeat-interval-sec".to_string(),
                "5".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                equal_timeout_interval,
                Err(ConfigError::BoundOutOfRange { .. })
            ),
            "Expected timeout == interval to return BoundOutOfRange, got {:?}",
            equal_timeout_interval
        );

        let timeout_lt_interval = parse_config_from(
            vec![
                "engine".to_string(),
                "--mode=controller".to_string(),
                "--heartbeat-timeout-sec".to_string(),
                "4".to_string(),
                "--heartbeat-interval-sec".to_string(),
                "6".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                timeout_lt_interval,
                Err(ConfigError::BoundOutOfRange { .. })
            ),
            "Expected timeout < interval to return BoundOutOfRange, got {:?}",
            timeout_lt_interval
        );
    }

    #[test]
    fn test_strict_boolean_parsing_rejects_typos() {
        let _guard = TEST_MUTEX.lock().unwrap();

        for (env_var, bad_val) in [
            ("UALBF_SKIP_CERT", "yes"),
            ("UALBF_ENABLE_TRACE", "ture"),
            ("UALBF_NO_RESUME", "on"),
            ("UALBF_SKIP_CERT", "2"),
            ("UALBF_ENABLE_TRACE", ""),
            ("UALBF_NO_RESUME", "off"),
        ] {
            let res = parse_config_from(
                vec!["engine".to_string()],
                vec![(env_var.to_string(), bad_val.to_string())],
            );
            assert!(
                matches!(res, Err(ConfigError::InvalidValue { .. })),
                "Expected {}={} to return InvalidValue, got {:?}",
                env_var,
                bad_val,
                res
            );
            let msg = res.unwrap_err().to_string();
            assert!(msg.contains("'0', '1', 'true', or 'false'"), "msg: {}", msg);
        }

        // Case-insensitive valid booleans still succeed
        let cfg = parse_config_from(
            vec!["engine".to_string()],
            vec![
                ("UALBF_SKIP_CERT".to_string(), "TRUE".to_string()),
                ("UALBF_ENABLE_TRACE".to_string(), "False".to_string()),
                ("UALBF_NO_RESUME".to_string(), "0".to_string()),
            ],
        )
        .expect("case-insensitive 0/1/true/false should succeed");
        assert!(cfg.skip_cert);
        assert!(!cfg.enable_trace);
        assert!(!cfg.no_resume);
    }

    #[test]
    fn test_cross_source_conflicts_rejected() {
        let _guard = TEST_MUTEX.lock().unwrap();

        // --proof-mode + --pure-proofs on CLI
        let proof_conflict = parse_config_from(
            vec![
                "engine".to_string(),
                "--proof-mode".to_string(),
                "axiomatic".to_string(),
                "--pure-proofs".to_string(),
            ],
            vec![],
        );
        assert!(matches!(
            proof_conflict,
            Err(ConfigError::ConflictingOptions { .. })
        ));

        // --signing-key-path + --skip-cert on CLI
        let key_skip_cli = parse_config_from(
            vec![
                "engine".to_string(),
                "--signing-key-path".to_string(),
                "key.pem".to_string(),
                "--skip-cert".to_string(),
            ],
            vec![],
        );
        assert!(matches!(
            key_skip_cli,
            Err(ConfigError::ConflictingOptions { .. })
        ));

        // UALBF_SIGNING_KEY_PATH + --allow-ephemeral-signing-key (cross-source)
        let key_env_ephemeral_cli = parse_config_from(
            vec![
                "engine".to_string(),
                "--allow-ephemeral-signing-key".to_string(),
            ],
            vec![("UALBF_SIGNING_KEY_PATH".to_string(), "key.pem".to_string())],
        );
        assert!(matches!(
            key_env_ephemeral_cli,
            Err(ConfigError::ConflictingOptions { .. })
        ));

        // --signing-key-path + UALBF_SKIP_CERT=1 (cross-source)
        let key_cli_skip_env = parse_config_from(
            vec![
                "engine".to_string(),
                "--signing-key-path".to_string(),
                "key.pem".to_string(),
            ],
            vec![("UALBF_SKIP_CERT".to_string(), "1".to_string())],
        );
        assert!(matches!(
            key_cli_skip_env,
            Err(ConfigError::ConflictingOptions { .. })
        ));

        // --allow-ephemeral-signing-key + UALBF_SKIP_CERT=true (cross-source)
        let ephemeral_cli_skip_env = parse_config_from(
            vec![
                "engine".to_string(),
                "--allow-ephemeral-signing-key".to_string(),
            ],
            vec![("UALBF_SKIP_CERT".to_string(), "true".to_string())],
        );
        assert!(matches!(
            ephemeral_cli_skip_env,
            Err(ConfigError::ConflictingOptions { .. })
        ));

        // --verify-sidecar + --threads
        let verify_conflict = parse_config_from(
            vec![
                "engine".to_string(),
                "--verify-sidecar".to_string(),
                "sidecar.jsonl".to_string(),
                "--threads".to_string(),
                "4".to_string(),
            ],
            vec![],
        );
        assert!(matches!(
            verify_conflict,
            Err(ConfigError::ConflictingOptions { .. })
        ));
    }

    #[test]
    fn test_mode_compatibility_validation() {
        let _guard = TEST_MUTEX.lock().unwrap();

        // Worker-incompatible flags
        for args in [
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--checkpoint-path=ckpt.json".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--checkpoint-interval-sec=10".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--no-resume".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--signing-key-path=key.pem".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--skip-cert".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=worker".to_string(),
                "--sampling-rate=0.5".to_string(),
            ],
        ] {
            let res = parse_config_from(args.clone(), vec![]);
            assert!(
                matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "worker"),
                "Expected {:?} to fail with IncompatibleModeOption(worker), got {:?}",
                args,
                res
            );
        }

        // Standalone-incompatible distributed flags
        for args in [
            vec![
                "engine".to_string(),
                "--mode=standalone".to_string(),
                "--heartbeat-interval-sec=5".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=standalone".to_string(),
                "--heartbeat-timeout-sec=15".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=standalone".to_string(),
                "--controller-addr=127.0.0.1:8080".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=standalone".to_string(),
                "--cluster-token=secret".to_string(),
            ],
        ] {
            let res = parse_config_from(args.clone(), vec![]);
            assert!(
                matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "standalone"),
                "Expected {:?} to fail with IncompatibleModeOption(standalone), got {:?}",
                args,
                res
            );
        }

        // Controller-incompatible standalone-only checkpoint flags
        for args in [
            vec![
                "engine".to_string(),
                "--mode=controller".to_string(),
                "--no-resume".to_string(),
            ],
            vec![
                "engine".to_string(),
                "--mode=controller".to_string(),
                "--checkpoint-interval-sec=10".to_string(),
            ],
        ] {
            let res = parse_config_from(args.clone(), vec![]);
            assert!(
                matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "controller"),
                "Expected {:?} to fail with IncompatibleModeOption(controller), got {:?}",
                args,
                res
            );
        }

        // New error display variants include ERROR: and Hint:
        for err in [
            ConfigError::ConflictingOptions {
                option_a: "--a".to_string(),
                option_b: "--b".to_string(),
                hint: "Pick one.".to_string(),
            },
            ConfigError::IncompatibleModeOption {
                mode: "worker".to_string(),
                option: "--checkpoint-path".to_string(),
                hint: "Remove it.".to_string(),
            },
            ConfigError::ConfigFileRead {
                path: "missing.json".to_string(),
                reason: "not found".to_string(),
            },
            ConfigError::ConfigFileParse {
                path: "bad.json".to_string(),
                reason: "unknown field".to_string(),
            },
        ] {
            let rendered = err.to_string();
            assert!(rendered.contains("ERROR:"));
            assert!(rendered.contains("Hint:"));
        }
    }

    #[test]
    fn test_json_config_loads_all_fields_and_profile() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let dir =
            std::env::temp_dir().join(format!("ualbf_test_json_config_all_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let cfg_path = dir.join("run.json");
        fs::write(
            &cfg_path,
            r#"{
                "target_min_log10": 38,
                "target_max_log10": 40,
                "sieve_limit": 250,
                "max_exponent": 4,
                "prefix_stop": 1000000,
                "proof_manifest": "/tmp/custom_manifest.json",
                "mode": "controller",
                "controller_addr": "0.0.0.0:9090",
                "status_addr": "127.0.0.1:8081",
                "status_interval_sec": 15,
                "cluster_token": "super-secret-token",
                "profile": {
                    "pollard_rho_batch_size": 256,
                    "active_prime_slots": 96,
                    "engine_telemetry_interval_ms": 500,
                    "dashboard_telemetry_interval_ms": 125
                },
                "sampling_rate": 0.5,
                "deterministic_seed": 12345,
                "trial_division_limit": 5000,
                "proof_mode": "pure",
                "sidecar_path": "/tmp/sidecar.log",
                "heartbeat_timeout_sec": 30,
                "heartbeat_interval_sec": 10,
                "signing_key_path": "/tmp/key.hex",
                "enable_trace": true,
                "checkpoint_path": "/tmp/ckpt.json",
                "threads": 4
            }"#,
        )
        .unwrap();

        let cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                cfg_path.to_str().unwrap().to_string(),
                "--dry-run".to_string(),
            ],
            vec![],
        )
        .expect("valid JSON config should parse");

        assert_eq!(cfg.target_min_log10, 38);
        assert_eq!(cfg.target_max_log10, 40);
        assert_eq!(cfg.sieve_limit, 250);
        assert_eq!(cfg.max_exponent, 4);
        assert_eq!(cfg.prefix_stop, 1_000_000);
        assert_eq!(cfg.proof_manifest, "/tmp/custom_manifest.json");
        assert_eq!(cfg.mode, "controller");
        assert_eq!(cfg.controller_addr, "0.0.0.0:9090");
        assert_eq!(cfg.status_addr.as_deref(), Some("127.0.0.1:8081"));
        assert_eq!(cfg.status_interval_sec, 15);
        assert_eq!(cfg.cluster_token, "super-secret-token");
        assert_eq!(cfg.perf_profile.pollard_rho_batch_size, 256);
        assert_eq!(cfg.perf_profile.active_prime_slots, 96);
        assert_eq!(cfg.perf_profile.engine_telemetry_interval_ms, 500);
        assert_eq!(cfg.perf_profile.dashboard_telemetry_interval_ms, 125);
        assert_eq!(cfg.sampling_rate, Some(0.5));
        assert_eq!(cfg.deterministic_seed, Some(12345));
        assert_eq!(cfg.trial_division_limit, 5000);
        assert_eq!(cfg.proof_mode, "pure");
        assert_eq!(cfg.sidecar_path, "/tmp/sidecar.log");
        assert_eq!(cfg.heartbeat_timeout_sec, 30);
        assert_eq!(cfg.heartbeat_interval_sec, 10);
        assert_eq!(cfg.signing_key_path.as_deref(), Some("/tmp/key.hex"));
        assert!(cfg.enable_trace);
        assert_eq!(cfg.checkpoint_path, "/tmp/ckpt.json");
        assert_eq!(cfg.threads, Some(4));
        assert!(cfg.dry_run);

        let redacted_str = cfg
            .to_redacted_json_pretty()
            .expect("redacted JSON serialization should succeed");
        let redacted_val: serde_json::Value = serde_json::from_str(&redacted_str).unwrap();
        assert_eq!(redacted_val["cluster_token"], "<REDACTED>");
        assert!(!redacted_str.contains("super-secret-token"));
        assert_eq!(redacted_val["status_addr"], "127.0.0.1:8081");
        assert_eq!(redacted_val["status_interval_sec"], 15);
        assert_eq!(redacted_val["profile"]["pollard_rho_batch_size"], 256);
        assert_eq!(redacted_val["dry_run"], true);

        let mut empty_tok_cfg = cfg.clone();
        empty_tok_cfg.cluster_token = String::new();
        let empty_val: serde_json::Value =
            serde_json::from_str(&empty_tok_cfg.to_redacted_json_pretty().unwrap()).unwrap();
        assert_eq!(empty_val["cluster_token"], "");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_json_config_precedence_cli_over_env_over_file_over_defaults() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let dir = std::env::temp_dir().join(format!(
            "ualbf_test_json_config_prec_{}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();
        let cfg_path = dir.join("shared.json");
        fs::write(
            &cfg_path,
            r#"{
                "target_min_log10": 38,
                "target_max_log10": 41,
                "sieve_limit": 100,
                "mode": "worker",
                "controller_addr": "10.0.0.1:8080",
                "cluster_token": "file-token",
                "threads": 2
            }"#,
        )
        .unwrap();

        let cfg = parse_config_from(
            vec![
                "engine".to_string(),
                "--threads=8".to_string(),
                "--sieve-limit=300".to_string(),
            ],
            vec![
                (
                    "UALBF_CONFIG".to_string(),
                    cfg_path.to_str().unwrap().to_string(),
                ),
                (
                    "UALBF_CONTROLLER_ADDR".to_string(),
                    "10.0.0.2:9000".to_string(),
                ),
                ("UALBF_THREADS".to_string(), "4".to_string()),
            ],
        )
        .expect("precedence resolution should succeed");

        // CLI > env > file > defaults
        assert_eq!(cfg.threads, Some(8)); // CLI overrides env (4) and file (2)
        assert_eq!(cfg.sieve_limit, 300); // CLI overrides file (100)
        assert_eq!(cfg.controller_addr, "10.0.0.2:9000"); // env overrides file
        assert_eq!(cfg.cluster_token, "file-token"); // file overrides default
        assert_eq!(cfg.target_min_log10, 38); // file overrides Lean default
        assert_eq!(cfg.target_max_log10, 41); // file overrides Lean default
        assert_eq!(cfg.mode, "worker"); // file overrides default
        assert_eq!(cfg.proof_mode, "axiomatic"); // Lean/built-in default

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_json_config_errors_unknown_field_malformed_and_missing() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let dir = std::env::temp_dir().join(format!(
            "ualbf_test_json_config_errs_{}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();

        // 1. Missing file -> ConfigFileRead
        let missing = dir.join("does_not_exist.json");
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                missing.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::ConfigFileRead { .. })));

        // 2. Malformed JSON -> ConfigFileParse
        let malformed = dir.join("malformed.json");
        fs::write(&malformed, "{ not valid json").unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                malformed.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::ConfigFileParse { .. })));

        // 3. Unknown top-level field -> ConfigFileParse
        let unknown = dir.join("unknown.json");
        fs::write(&unknown, r#"{"sieve_limt": 100}"#).unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                unknown.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::ConfigFileParse { .. })));

        // 4. Unknown nested profile field -> ConfigFileParse
        let unknown_profile = dir.join("unknown_profile.json");
        fs::write(
            &unknown_profile,
            r#"{"profile": {"nonexistent_tuning_knob": 42}}"#,
        )
        .unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                unknown_profile.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::ConfigFileParse { .. })));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_json_config_mode_compatibility_and_conflicts() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let dir = std::env::temp_dir().join(format!(
            "ualbf_test_json_config_compat_{}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();

        // 1. no_resume in JSON with controller mode -> IncompatibleModeOption naming config.no_resume
        let ctrl_bad = dir.join("ctrl_bad.json");
        fs::write(&ctrl_bad, r#"{"mode": "controller", "no_resume": true}"#).unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                ctrl_bad.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                res,
                Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
                if mode == "controller" && option == "config.no_resume"
            ),
            "Expected IncompatibleModeOption for config.no_resume, got {:?}",
            res
        );

        // 2. controller_addr in JSON with standalone mode -> IncompatibleModeOption
        let standalone_bad = dir.join("standalone_bad.json");
        fs::write(
            &standalone_bad,
            r#"{"mode": "standalone", "controller_addr": "10.0.0.1:8080"}"#,
        )
        .unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                standalone_bad.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                res,
                Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
                if mode == "standalone" && option == "config.controller_addr"
            ),
            "Expected IncompatibleModeOption for config.controller_addr, got {:?}",
            res
        );

        // 3. signing_key_path in JSON + --skip-cert on CLI -> ConflictingOptions
        let conflict_cfg = dir.join("conflict.json");
        fs::write(&conflict_cfg, r#"{"signing_key_path": "/tmp/key.hex"}"#).unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                conflict_cfg.to_str().unwrap().to_string(),
                "--skip-cert".to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::ConflictingOptions { .. })));

        // 4. threads: 0 in JSON -> BoundOutOfRange
        let zero_threads = dir.join("zero_threads.json");
        fs::write(&zero_threads, r#"{"threads": 0}"#).unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                zero_threads.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::BoundOutOfRange { .. })));

        // 5. verify_sidecar in JSON + --dry-run -> ConflictingOptions
        let verify_dry = dir.join("verify_dry.json");
        fs::write(&verify_dry, r#"{"verify_sidecar": "sidecar.log"}"#).unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                verify_dry.to_str().unwrap().to_string(),
                "--dry-run".to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::ConflictingOptions { .. })));

        // 6. status_addr in JSON with standalone mode -> IncompatibleModeOption naming config.status_addr
        let standalone_status = dir.join("standalone_status.json");
        fs::write(
            &standalone_status,
            r#"{"mode": "standalone", "status_addr": "127.0.0.1:8081"}"#,
        )
        .unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                standalone_status.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                res,
                Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
                if mode == "standalone" && option == "config.status_addr"
            ),
            "Expected IncompatibleModeOption for config.status_addr, got {:?}",
            res
        );

        // 7. status_interval_sec in JSON with worker mode -> IncompatibleModeOption naming config.status_interval_sec
        let worker_status = dir.join("worker_status.json");
        fs::write(
            &worker_status,
            r#"{"mode": "worker", "status_interval_sec": 15}"#,
        )
        .unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                worker_status.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                res,
                Err(ConfigError::IncompatibleModeOption { ref mode, ref option, .. })
                if mode == "worker" && option == "config.status_interval_sec"
            ),
            "Expected IncompatibleModeOption for config.status_interval_sec, got {:?}",
            res
        );

        // 8. status_interval_sec: 0 in JSON -> BoundOutOfRange
        let zero_status_interval = dir.join("zero_status_interval.json");
        fs::write(
            &zero_status_interval,
            r#"{"mode": "controller", "status_interval_sec": 0}"#,
        )
        .unwrap();
        let res = parse_config_from(
            vec![
                "engine".to_string(),
                "--config".to_string(),
                zero_status_interval.to_str().unwrap().to_string(),
            ],
            vec![],
        );
        assert!(matches!(res, Err(ConfigError::BoundOutOfRange { .. })));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_status_and_inspect_checkpoint_policy_validation() {
        let _guard = TEST_MUTEX.lock().unwrap();

        // Defaults in controller mode
        let default_ctrl = parse_config_from(
            vec!["engine".to_string(), "--mode=controller".to_string()],
            vec![],
        )
        .expect("default controller config should parse");
        assert_eq!(default_ctrl.status_addr, None);
        assert_eq!(default_ctrl.status_interval_sec, 30);
        assert_eq!(default_ctrl.inspect_checkpoint, None);

        // Controller accepts --status-addr and --status-interval-sec via CLI and env
        let env_ctrl = parse_config_from(
            vec!["engine".to_string()],
            vec![
                ("UALBF_MODE".to_string(), "controller".to_string()),
                (
                    "UALBF_STATUS_ADDR".to_string(),
                    "127.0.0.1:8081".to_string(),
                ),
                ("UALBF_STATUS_INTERVAL_SEC".to_string(), "15".to_string()),
            ],
        )
        .expect("controller env status options should parse");
        assert_eq!(env_ctrl.status_addr.as_deref(), Some("127.0.0.1:8081"));
        assert_eq!(env_ctrl.status_interval_sec, 15);

        let cli_ctrl = parse_config_from(
            vec![
                "engine".to_string(),
                "--mode=controller".to_string(),
                "--status-addr=127.0.0.1:9090".to_string(),
                "--status-interval-sec=5".to_string(),
            ],
            vec![
                (
                    "UALBF_STATUS_ADDR".to_string(),
                    "127.0.0.1:8081".to_string(),
                ),
                ("UALBF_STATUS_INTERVAL_SEC".to_string(), "15".to_string()),
            ],
        )
        .expect("controller CLI status options should override env");
        assert_eq!(cli_ctrl.status_addr.as_deref(), Some("127.0.0.1:9090"));
        assert_eq!(cli_ctrl.status_interval_sec, 5);

        // Zero status interval rejected with BoundOutOfRange
        let zero_cli = parse_config_from(
            vec![
                "engine".to_string(),
                "--mode=controller".to_string(),
                "--status-interval-sec=0".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(zero_cli, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected --status-interval-sec=0 to fail with BoundOutOfRange, got {:?}",
            zero_cli
        );

        let zero_env = parse_config_from(
            vec!["engine".to_string(), "--mode=controller".to_string()],
            vec![("UALBF_STATUS_INTERVAL_SEC".to_string(), "0".to_string())],
        );
        assert!(
            matches!(zero_env, Err(ConfigError::BoundOutOfRange { .. })),
            "Expected UALBF_STATUS_INTERVAL_SEC=0 to fail with BoundOutOfRange, got {:?}",
            zero_env
        );

        // Reject --status-addr and --status-interval-sec in standalone mode
        for (args, vars) in [
            (
                vec![
                    "engine".to_string(),
                    "--status-addr=127.0.0.1:8081".to_string(),
                ],
                vec![],
            ),
            (
                vec!["engine".to_string(), "--status-interval-sec=10".to_string()],
                vec![],
            ),
            (
                vec!["engine".to_string()],
                vec![(
                    "UALBF_STATUS_ADDR".to_string(),
                    "127.0.0.1:8081".to_string(),
                )],
            ),
            (
                vec!["engine".to_string()],
                vec![("UALBF_STATUS_INTERVAL_SEC".to_string(), "10".to_string())],
            ),
        ] {
            let res = parse_config_from(args.clone(), vars.clone());
            assert!(
                matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "standalone"),
                "Expected ({:?}, {:?}) to fail with IncompatibleModeOption(standalone), got {:?}",
                args,
                vars,
                res
            );
        }

        // Reject --status-addr and --status-interval-sec in worker mode
        for (args, vars) in [
            (
                vec![
                    "engine".to_string(),
                    "--mode=worker".to_string(),
                    "--status-addr=127.0.0.1:8081".to_string(),
                ],
                vec![],
            ),
            (
                vec![
                    "engine".to_string(),
                    "--mode=worker".to_string(),
                    "--status-interval-sec=10".to_string(),
                ],
                vec![],
            ),
            (
                vec!["engine".to_string(), "--mode=worker".to_string()],
                vec![(
                    "UALBF_STATUS_ADDR".to_string(),
                    "127.0.0.1:8081".to_string(),
                )],
            ),
            (
                vec!["engine".to_string(), "--mode=worker".to_string()],
                vec![("UALBF_STATUS_INTERVAL_SEC".to_string(), "10".to_string())],
            ),
        ] {
            let res = parse_config_from(args.clone(), vars.clone());
            assert!(
                matches!(res, Err(ConfigError::IncompatibleModeOption { ref mode, .. }) if mode == "worker"),
                "Expected ({:?}, {:?}) to fail with IncompatibleModeOption(worker), got {:?}",
                args,
                vars,
                res
            );
        }

        // --inspect-checkpoint succeeds alone and rejects other flags
        let inspect_ok = parse_config_from(
            vec![
                "engine".to_string(),
                "--inspect-checkpoint".to_string(),
                "checkpoint.json".to_string(),
            ],
            vec![],
        )
        .expect("--inspect-checkpoint alone should parse");
        assert_eq!(
            inspect_ok.inspect_checkpoint.as_deref(),
            Some("checkpoint.json")
        );

        let inspect_conflict = parse_config_from(
            vec![
                "engine".to_string(),
                "--inspect-checkpoint=checkpoint.json".to_string(),
                "--threads=2".to_string(),
            ],
            vec![],
        );
        assert!(
            matches!(
                inspect_conflict,
                Err(ConfigError::ConflictingOptions { .. })
            ),
            "Expected --inspect-checkpoint + --threads to fail with ConflictingOptions, got {:?}",
            inspect_conflict
        );
    }
}
