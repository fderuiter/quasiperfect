use clap::{Parser, Subcommand};
use std::fmt::Display;
use std::path::PathBuf;
use std::str::FromStr;
use verification_lib::{
    compute_core_tcb_file_digests, compute_verified_core_hash_runtime,
    compute_verified_extension_hash_runtime, format_payload, verify_signature,
};

const FORMAT_PAYLOAD_USAGE: &str = "Usage: verification_cli format-payload <manifest_hash> <logic_hash> <extension_hash_or_none> <branches> <min_log10> <max_log10> <trace_hash> <factorization_depth> [sampling_rate] [deterministic_seed]";

#[derive(Parser, Debug)]
#[command(
    name = "verification_cli",
    version,
    about = "UALBF cryptographic verification and TCB hashing utility"
)]
struct VerificationCli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand, Debug)]
enum Commands {
    /// Compute the SHA-256 hash of the verified core or extension TCB files
    HashTcb {
        /// Path to the UALBF project root directory
        repo_root: PathBuf,
        /// Hash the core TCB files (default)
        #[arg(long, conflicts_with = "extension")]
        core: bool,
        /// Hash the extension TCB files
        #[arg(long, conflicts_with = "core")]
        extension: bool,
        /// Output sorted JSON list of core TCB files and per-file SHA-256 checksums
        #[arg(long, conflicts_with = "extension")]
        list_files: bool,
    },
    /// Format a canonical certificate signing payload
    FormatPayload {
        /// SHA-256 digest of proof_manifest.json
        manifest_hash: String,
        /// Verified core TCB logic hash
        logic_hash: String,
        /// Verified extension TCB hash, or "none"
        extension_hash_or_none: String,
        /// Total branches searched
        #[arg(allow_hyphen_values = true)]
        branches: String,
        /// Lower bound log10 exponent
        #[arg(allow_hyphen_values = true)]
        min_log10: String,
        /// Upper bound log10 exponent
        #[arg(allow_hyphen_values = true)]
        max_log10: String,
        /// Trace digest hash
        trace_hash: String,
        /// Factorization depth
        #[arg(allow_hyphen_values = true)]
        factorization_depth: String,
        /// Optional sampling rate float, or "none"
        #[arg(allow_hyphen_values = true)]
        sampling_rate: Option<String>,
        /// Optional deterministic seed integer, or "none"
        #[arg(allow_hyphen_values = true)]
        deterministic_seed: Option<String>,
    },
    /// Verify an Ed25519 signature over a payload string
    VerifySignature {
        /// Hex-encoded Ed25519 public key
        pubkey_hex: String,
        /// Hex-encoded Ed25519 signature
        sig_hex: String,
        /// Canonical payload string that was signed
        payload: String,
    },
}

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

fn parse_optional_arg<T: FromStr>(
    raw: Option<&str>,
    name: &str,
    expected_type: &str,
    usage: &str,
) -> Result<Option<T>, String>
where
    T::Err: Display,
{
    match raw {
        None | Some("none") => Ok(None),
        Some(v) => parse_arg::<T>(v, name, expected_type, usage).map(Some),
    }
}

fn run_with_cli(cli: VerificationCli) -> Result<(), String> {
    match cli.command {
        Commands::HashTcb {
            repo_root,
            core: _,
            extension,
            list_files,
        } => {
            if list_files {
                match compute_core_tcb_file_digests(&repo_root) {
                    Ok(digests) => match serde_json::to_string(&digests) {
                        Ok(json) => {
                            println!("{}", json);
                            Ok(())
                        }
                        Err(e) => Err(format!("Error serializing TCB file digests: {}", e)),
                    },
                    Err(e) => Err(format!("Error listing TCB files: {}", e)),
                }
            } else {
                let hash_res = if extension {
                    compute_verified_extension_hash_runtime(&repo_root)
                } else {
                    compute_verified_core_hash_runtime(&repo_root)
                };

                match hash_res {
                    Ok(hash) => {
                        println!("{}", hash);
                        Ok(())
                    }
                    Err(e) => Err(format!("Error computing TCB hash: {}", e)),
                }
            }
        }
        Commands::FormatPayload {
            manifest_hash,
            logic_hash,
            extension_hash_or_none,
            branches,
            min_log10,
            max_log10,
            trace_hash,
            factorization_depth,
            sampling_rate,
            deterministic_seed,
        } => {
            let ext_hash = if extension_hash_or_none == "none" {
                None
            } else {
                Some(extension_hash_or_none.as_str())
            };

            let parsed_branches: usize =
                parse_arg(&branches, "branches", "usize", FORMAT_PAYLOAD_USAGE)?;
            let parsed_min_log10: u32 =
                parse_arg(&min_log10, "min_log10", "u32", FORMAT_PAYLOAD_USAGE)?;
            let parsed_max_log10: u32 =
                parse_arg(&max_log10, "max_log10", "u32", FORMAT_PAYLOAD_USAGE)?;
            let parsed_factorization_depth: u32 = parse_arg(
                &factorization_depth,
                "factorization_depth",
                "u32",
                FORMAT_PAYLOAD_USAGE,
            )?;

            let parsed_sampling_rate: Option<f64> = parse_optional_arg(
                sampling_rate.as_deref(),
                "sampling_rate",
                "f64",
                FORMAT_PAYLOAD_USAGE,
            )?;
            if let Some(rate) = parsed_sampling_rate {
                if !rate.is_finite() {
                    return Err(format!(
                        "Invalid value '{}' for argument 'sampling_rate': expected finite f64.\n{}",
                        sampling_rate.as_deref().unwrap_or(""),
                        FORMAT_PAYLOAD_USAGE
                    ));
                }
            }

            let parsed_deterministic_seed: Option<u64> = parse_optional_arg(
                deterministic_seed.as_deref(),
                "deterministic_seed",
                "u64",
                FORMAT_PAYLOAD_USAGE,
            )?;

            let payload = format_payload(
                &manifest_hash,
                &logic_hash,
                ext_hash,
                parsed_branches,
                parsed_min_log10,
                parsed_max_log10,
                &trace_hash,
                parsed_factorization_depth,
                parsed_sampling_rate,
                parsed_deterministic_seed,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
            );
            println!("{}", payload);
            Ok(())
        }
        Commands::VerifySignature {
            pubkey_hex,
            sig_hex,
            payload,
        } => match verify_signature(&pubkey_hex, &sig_hex, &payload) {
            Ok(true) => {
                println!("true");
                Ok(())
            }
            Ok(false) => {
                println!("false");
                Err(String::new())
            }
            Err(e) => Err(format!("Error verifying signature: {}", e)),
        },
    }
}

fn main() {
    let cli = VerificationCli::parse();
    if let Err(err) = run_with_cli(cli) {
        if !err.is_empty() {
            eprintln!("{}", err);
        }
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_verification_cli_help_and_version() {
        let help = VerificationCli::try_parse_from(["verification_cli", "--help"]).unwrap_err();
        assert_eq!(help.kind(), clap::error::ErrorKind::DisplayHelp);

        let short_help = VerificationCli::try_parse_from(["verification_cli", "-h"]).unwrap_err();
        assert_eq!(short_help.kind(), clap::error::ErrorKind::DisplayHelp);

        let version =
            VerificationCli::try_parse_from(["verification_cli", "--version"]).unwrap_err();
        assert_eq!(version.kind(), clap::error::ErrorKind::DisplayVersion);
        assert!(version.to_string().contains("verification_cli"));
    }

    #[test]
    fn test_verification_cli_subcommand_help() {
        for sub in ["hash-tcb", "format-payload", "verify-signature"] {
            let err =
                VerificationCli::try_parse_from(["verification_cli", sub, "--help"]).unwrap_err();
            assert_eq!(err.kind(), clap::error::ErrorKind::DisplayHelp);
        }
    }

    #[test]
    fn test_hash_tcb_flags_parsing() {
        let default_cmd =
            VerificationCli::try_parse_from(["verification_cli", "hash-tcb", "/tmp/repo"]).unwrap();
        match default_cmd.command {
            Commands::HashTcb {
                repo_root,
                core,
                extension,
                list_files,
            } => {
                assert_eq!(repo_root, PathBuf::from("/tmp/repo"));
                assert!(!core);
                assert!(!extension);
                assert!(!list_files);
            }
            _ => panic!("Expected HashTcb subcommand"),
        }

        let list_cmd = VerificationCli::try_parse_from([
            "verification_cli",
            "hash-tcb",
            "/tmp/repo",
            "--list-files",
        ])
        .unwrap();
        match list_cmd.command {
            Commands::HashTcb { list_files, .. } => assert!(list_files),
            _ => panic!("Expected HashTcb subcommand"),
        }

        let ext_cmd = VerificationCli::try_parse_from([
            "verification_cli",
            "hash-tcb",
            "/tmp/repo",
            "--extension",
        ])
        .unwrap();
        match ext_cmd.command {
            Commands::HashTcb { extension, .. } => assert!(extension),
            _ => panic!("Expected HashTcb subcommand"),
        }

        let conflict = VerificationCli::try_parse_from([
            "verification_cli",
            "hash-tcb",
            "/tmp/repo",
            "--core",
            "--extension",
        ])
        .unwrap_err();
        assert_eq!(conflict.kind(), clap::error::ErrorKind::ArgumentConflict);
    }

    #[test]
    fn test_parse_optional_arg() {
        assert_eq!(
            parse_optional_arg::<f64>(None, "rate", "f64", FORMAT_PAYLOAD_USAGE).unwrap(),
            None
        );
        assert_eq!(
            parse_optional_arg::<f64>(Some("none"), "rate", "f64", FORMAT_PAYLOAD_USAGE).unwrap(),
            None
        );
        assert_eq!(
            parse_optional_arg::<f64>(Some("0.25"), "rate", "f64", FORMAT_PAYLOAD_USAGE).unwrap(),
            Some(0.25)
        );
        assert!(
            parse_optional_arg::<u64>(Some("abc"), "seed", "u64", FORMAT_PAYLOAD_USAGE).is_err()
        );
    }
}
