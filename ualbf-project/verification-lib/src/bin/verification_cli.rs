#[cfg(feature = "signing")]
use std::env;
#[cfg(feature = "signing")]
use std::fmt::Display;
#[cfg(feature = "signing")]
use std::path::PathBuf;
#[cfg(feature = "signing")]
use std::str::FromStr;
#[cfg(feature = "signing")]
use verification_lib::{
    compute_verified_core_hash_runtime, compute_verified_extension_hash_runtime, format_payload,
    verify_signature,
};

#[cfg(feature = "signing")]
const FORMAT_PAYLOAD_USAGE: &str = "Usage: verification_cli format-payload <manifest_hash> <logic_hash> <extension_hash_or_none> <branches> <min_log10> <max_log10> <trace_hash> <factorization_depth> [sampling_rate] [deterministic_seed]";

#[cfg(feature = "signing")]
fn parse_arg<T>(raw: &str, name: &str, expected_type: &str, usage: &str) -> Result<T, String>
where
    T: FromStr,
    T::Err: Display,
{
    raw.parse::<T>().map_err(|err| {
        format!(
            "Invalid value '{}' for argument '{}': expected {} ({}).\n{}",
            raw, name, expected_type, err, usage
        )
    })
}

#[cfg(feature = "signing")]
fn run_with_args(args: &[String]) -> Result<(), String> {
    if args.len() < 2 {
        return Err("Usage: verification_cli <command> [args...]".to_string());
    }

    let command = &args[1];
    match command.as_str() {
        "hash-tcb" => {
            if args.len() < 3 || args.len() > 4 {
                return Err(
                    "Usage: verification_cli hash-tcb <repo_root> [--core|--extension]".to_string(),
                );
            }
            let repo_root = PathBuf::from(&args[2]);
            let target = if args.len() == 4 {
                args[3].as_str()
            } else {
                "--core"
            };
            let hash_res = match target {
                "--core" => compute_verified_core_hash_runtime(&repo_root),
                "--extension" => compute_verified_extension_hash_runtime(&repo_root),
                _ => return Err("Invalid flag. Use --core or --extension.".to_string()),
            };

            match hash_res {
                Ok(hash) => {
                    println!("{}", hash);
                    Ok(())
                }
                Err(e) => Err(format!("Error computing TCB hash: {}", e)),
            }
        }
        "format-payload" => {
            if args.len() < 10 || args.len() > 12 {
                return Err(FORMAT_PAYLOAD_USAGE.to_string());
            }
            let ext_hash = if args[4] == "none" {
                None
            } else {
                Some(args[4].as_str())
            };

            let branches: usize = parse_arg(&args[5], "branches", "usize", FORMAT_PAYLOAD_USAGE)?;
            let min_log10: u32 = parse_arg(&args[6], "min_log10", "u32", FORMAT_PAYLOAD_USAGE)?;
            let max_log10: u32 = parse_arg(&args[7], "max_log10", "u32", FORMAT_PAYLOAD_USAGE)?;
            let factorization_depth: u32 =
                parse_arg(&args[9], "factorization_depth", "u32", FORMAT_PAYLOAD_USAGE)?;

            let sampling_rate: Option<f64> = if args.len() >= 11 && args[10] != "none" {
                let rate: f64 = parse_arg(&args[10], "sampling_rate", "f64", FORMAT_PAYLOAD_USAGE)?;
                if !rate.is_finite() {
                    return Err(format!(
                        "Invalid value '{}' for argument 'sampling_rate': expected finite f64.\n{}",
                        args[10], FORMAT_PAYLOAD_USAGE
                    ));
                }
                Some(rate)
            } else {
                None
            };
            let deterministic_seed: Option<u64> = if args.len() >= 12 && args[11] != "none" {
                Some(parse_arg(
                    &args[11],
                    "deterministic_seed",
                    "u64",
                    FORMAT_PAYLOAD_USAGE,
                )?)
            } else {
                None
            };

            let payload = format_payload(
                &args[2],
                &args[3],
                ext_hash,
                branches,
                min_log10,
                max_log10,
                &args[8],
                factorization_depth,
                sampling_rate,
                deterministic_seed,
                None,
                None,
                None,
                None,
                None,
            );
            println!("{}", payload);
            Ok(())
        }
        "verify-signature" => {
            if args.len() != 5 {
                return Err(
                    "Usage: verification_cli verify-signature <pubkey_hex> <sig_hex> <payload>"
                        .to_string(),
                );
            }
            match verify_signature(&args[2], &args[3], &args[4]) {
                Ok(true) => {
                    println!("true");
                    Ok(())
                }
                Ok(false) => {
                    println!("false");
                    Err(String::new())
                }
                Err(e) => Err(format!("Error verifying signature: {}", e)),
            }
        }
        _ => Err(format!("Unknown command: {}", command)),
    }
}

#[cfg(feature = "signing")]
fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    run_with_args(&args)
}

#[cfg(feature = "signing")]
fn main() {
    if let Err(err) = run() {
        if !err.is_empty() {
            eprintln!("{}", err);
        }
        std::process::exit(1);
    }
}

#[cfg(not(feature = "signing"))]
fn main() {
    eprintln!("CLI requires the 'signing' feature.");
    std::process::exit(1);
}
