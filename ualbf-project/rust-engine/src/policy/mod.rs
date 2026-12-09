use crate::profile::PerformanceProfile;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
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
    target_work_units: Option<usize>,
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
    target_work_units: usize,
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
    pub target_work_units: usize,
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
            target_work_units: self.target_work_units,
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
    "--target-work-units",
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

pub mod parse;
pub mod validate;

#[allow(unused_imports)]
pub use parse::*;
#[allow(unused_imports)]
pub use validate::*;

#[cfg(test)]
mod tests;
