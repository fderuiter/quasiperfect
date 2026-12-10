use std::collections::{HashMap, HashSet};
use std::env;

use super::validate::build_config_from_maps;
use super::{ConfigError, EngineConfig, CONFIG, ENGINE_BOOL_FLAGS, ENGINE_VALUE_FLAGS};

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
        "pure".to_string()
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

pub fn is_pure_proof_mode() -> bool {
    #[cfg(test)]
    {
        get_proof_mode() == "pure"
    }
    #[cfg(not(test))]
    {
        static IS_PURE_PROOF_MODE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *IS_PURE_PROOF_MODE.get_or_init(|| get_proof_mode() == "pure")
    }
}

#[cfg(test)]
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

pub(super) fn parse_typed<T: std::str::FromStr>(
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

pub(super) fn parse_strict_bool(val: &str, flag: &str, env_var: &str) -> Result<bool, ConfigError> {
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

pub(super) fn explicit_option_source(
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
