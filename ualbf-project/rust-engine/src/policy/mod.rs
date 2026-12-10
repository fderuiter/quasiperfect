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

#[derive(Serialize, Deserialize, Debug, Default)]
#[serde(deny_unknown_fields)]
pub(crate) struct ProfileConfigFile {
    #[serde(skip_serializing_if = "Option::is_none")]
    pollard_rho_batch_size: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    active_prime_slots: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    engine_telemetry_interval_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    dashboard_telemetry_interval_ms: Option<u64>,
}

impl From<PerformanceProfile> for ProfileConfigFile {
    fn from(profile: PerformanceProfile) -> Self {
        Self {
            pollard_rho_batch_size: Some(profile.pollard_rho_batch_size),
            active_prime_slots: Some(profile.active_prime_slots),
            engine_telemetry_interval_ms: Some(profile.engine_telemetry_interval_ms),
            dashboard_telemetry_interval_ms: Some(profile.dashboard_telemetry_interval_ms),
        }
    }
}

#[derive(Serialize, Deserialize, Debug, Default)]
#[serde(deny_unknown_fields)]
pub(crate) struct ConfigFile {
    #[serde(skip_serializing_if = "Option::is_none")]
    target_min_log10: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    target_max_log10: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    sieve_limit: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_exponent: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prefix_stop: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_manifest: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mode: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    controller_addr: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    status_addr: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    status_interval_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cluster_token: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    profile: Option<ProfileConfigFile>,
    #[serde(skip_serializing_if = "Option::is_none")]
    sampling_rate: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    deterministic_seed: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    trial_division_limit: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_mode: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    sidecar_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    heartbeat_timeout_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    heartbeat_interval_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    drain_timeout_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verify_sidecar: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    signing_key_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    allow_ephemeral_signing_key: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    skip_cert: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    enable_trace: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    export_components: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    checkpoint_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    checkpoint_interval_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    no_resume: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    threads: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_tree_bundle_dir: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_shard_nodes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_shard_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    shard_depth: Option<usize>,
}

impl ConfigFile {
    pub(crate) fn starter_for_mode(mode: &str) -> Self {
        let normalized_mode = match mode.to_ascii_lowercase().as_str() {
            "controller" => "controller",
            "worker" => "worker",
            _ => "standalone",
        };
        let is_standalone = normalized_mode == "standalone";
        let is_controller = normalized_mode == "controller";
        let is_distributed = is_controller || normalized_mode == "worker";
        let uses_checkpoints_and_certs = is_standalone || is_controller;

        Self {
            target_min_log10: Some(crate::manifest_constants::TARGET_MIN_LOG10),
            target_max_log10: Some(crate::manifest_constants::TARGET_MAX_LOG10),
            sieve_limit: Some(crate::manifest_constants::SIEVE_LIMIT),
            max_exponent: Some(crate::manifest_constants::MAX_EXPONENT),
            prefix_stop: Some(crate::manifest_constants::PREFIX_STOP_THRESHOLD),
            proof_manifest: Some("../proof_manifest.json".to_string()),
            mode: Some(normalized_mode.to_string()),
            controller_addr: is_distributed.then(|| "127.0.0.1:8080".to_string()),
            status_addr: None,
            status_interval_sec: is_controller.then_some(30),
            cluster_token: is_distributed.then(String::new),
            profile: Some(ProfileConfigFile::from(PerformanceProfile::default())),
            sampling_rate: None,
            deterministic_seed: None,
            trial_division_limit: Some(crate::manifest_constants::TRIAL_DIVISION_LIMIT),
            proof_mode: Some("pure".to_string()),
            sidecar_path: Some("overflow_sidecar.log".to_string()),
            heartbeat_timeout_sec: is_distributed.then_some(15),
            heartbeat_interval_sec: is_distributed.then_some(5),
            drain_timeout_sec: is_controller.then_some(30),
            verify_sidecar: None,
            signing_key_path: None,
            allow_ephemeral_signing_key: uses_checkpoints_and_certs.then_some(false),
            skip_cert: uses_checkpoints_and_certs.then_some(false),
            enable_trace: Some(false),
            export_components: Some(false),
            checkpoint_path: uses_checkpoints_and_certs.then(|| "checkpoint.json".to_string()),
            checkpoint_interval_sec: uses_checkpoints_and_certs.then_some(30),
            no_resume: uses_checkpoints_and_certs.then_some(false),
            threads: None,
            proof_tree_bundle_dir: None,
            max_shard_nodes: None,
            max_shard_bytes: None,
            shard_depth: None,
        }
    }

    pub(crate) fn to_json_pretty(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string_pretty(self)
    }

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
        if self
            .proof_tree_bundle_dir
            .as_deref()
            .is_some_and(|v| !v.trim().is_empty())
        {
            keys.insert("proof_tree_bundle_dir");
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
    #[serde(skip_serializing_if = "Option::is_none")]
    controller_addr: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    status_addr: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    status_interval_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    cluster_token: Option<&'a str>,
    profile: &'a PerformanceProfile,
    #[serde(skip_serializing_if = "Option::is_none")]
    sampling_rate: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    deterministic_seed: Option<u64>,
    trial_division_limit: usize,
    proof_mode: &'a str,
    sidecar_path: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    heartbeat_timeout_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    heartbeat_interval_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    drain_timeout_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verify_sidecar: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    signing_key_path: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    allow_ephemeral_signing_key: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    skip_cert: Option<bool>,
    enable_trace: bool,
    export_components: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    checkpoint_path: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    checkpoint_interval_sec: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    no_resume: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    threads: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_tree_bundle_dir: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_shard_nodes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_shard_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    shard_depth: Option<usize>,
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
    pub export_components: bool,
    pub checkpoint_path: String,
    pub checkpoint_interval_sec: u64,
    pub no_resume: bool,
    pub threads: Option<usize>,
    pub dry_run: bool,
    pub proof_tree_bundle_dir: Option<String>,
    pub max_shard_nodes: Option<u64>,
    pub max_shard_bytes: Option<u64>,
    pub shard_depth: Option<usize>,
}

impl EngineConfig {
    pub fn to_redacted_json_pretty(&self) -> Result<String, serde_json::Error> {
        let redacted_token = if self.cluster_token.is_empty() {
            ""
        } else {
            "<REDACTED>"
        };
        let is_controller = self.mode == "controller";
        let is_worker = self.mode == "worker";
        let is_distributed = is_controller || is_worker;
        let uses_checkpoints_and_certs = !is_worker;

        let view = RedactedEngineConfig {
            target_min_log10: self.target_min_log10,
            target_max_log10: self.target_max_log10,
            sieve_limit: self.sieve_limit,
            max_exponent: self.max_exponent,
            prefix_stop: self.prefix_stop,
            proof_manifest: &self.proof_manifest,
            mode: &self.mode,
            controller_addr: is_distributed.then_some(self.controller_addr.as_str()),
            status_addr: is_controller
                .then_some(self.status_addr.as_deref())
                .flatten(),
            status_interval_sec: is_controller.then_some(self.status_interval_sec),
            cluster_token: is_distributed.then_some(redacted_token),
            profile: &self.perf_profile,
            sampling_rate: uses_checkpoints_and_certs
                .then_some(self.sampling_rate)
                .flatten(),
            deterministic_seed: uses_checkpoints_and_certs
                .then_some(self.deterministic_seed)
                .flatten(),
            trial_division_limit: self.trial_division_limit,
            proof_mode: &self.proof_mode,
            sidecar_path: &self.sidecar_path,
            heartbeat_timeout_sec: is_distributed.then_some(self.heartbeat_timeout_sec),
            heartbeat_interval_sec: is_distributed.then_some(self.heartbeat_interval_sec),
            drain_timeout_sec: is_controller.then_some(self.drain_timeout_sec),
            verify_sidecar: self.verify_sidecar.as_deref(),
            signing_key_path: uses_checkpoints_and_certs
                .then_some(self.signing_key_path.as_deref())
                .flatten(),
            allow_ephemeral_signing_key: uses_checkpoints_and_certs
                .then_some(self.allow_ephemeral_signing_key),
            skip_cert: uses_checkpoints_and_certs.then_some(self.skip_cert),
            enable_trace: self.enable_trace,
            export_components: self.export_components,
            checkpoint_path: uses_checkpoints_and_certs.then_some(self.checkpoint_path.as_str()),
            checkpoint_interval_sec: uses_checkpoints_and_certs
                .then_some(self.checkpoint_interval_sec),
            no_resume: uses_checkpoints_and_certs.then_some(self.no_resume),
            threads: self.threads,
            proof_tree_bundle_dir: uses_checkpoints_and_certs
                .then_some(self.proof_tree_bundle_dir.as_deref())
                .flatten(),
            max_shard_nodes: self.max_shard_nodes,
            max_shard_bytes: self.max_shard_bytes,
            shard_depth: self.shard_depth,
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
    "--max-shard-bytes",
    "--max-shard-nodes",
    "--mode",
    "--prefix-stop",
    "--proof-manifest",
    "--proof-mode",
    "--proof-tree-bundle-dir",
    "--sampling-rate",
    "--shard-depth",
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
    "--export-components",
    "--no-resume",
    "--skip-cert",
];

static CONFIG: OnceLock<EngineConfig> = OnceLock::new();

pub mod parse;
pub mod validate;

#[cfg(test)]
pub use parse::parse_config_from;
pub use parse::{get_proof_mode, get_safe_config, init_config_from_cli_map, is_pure_proof_mode};

#[cfg(test)]
mod tests;
