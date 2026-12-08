use clap::{Parser, Subcommand};
use std::path::PathBuf;
use verification_lib::{
    compute_verified_core_hash_runtime, compute_verified_extension_hash_runtime, format_payload,
    verify_signature,
};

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
        branches: usize,
        /// Lower bound log10 exponent
        min_log10: u32,
        /// Upper bound log10 exponent
        max_log10: u32,
        /// Trace digest hash
        trace_hash: String,
        /// Factorization depth
        factorization_depth: u32,
        /// Optional sampling rate float, or "none"
        sampling_rate: Option<String>,
        /// Optional deterministic seed integer, or "none"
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

fn parse_optional_arg<T: std::str::FromStr>(
    raw: Option<&str>,
    name: &str,
) -> Result<Option<T>, String>
where
    T::Err: std::fmt::Display,
{
    match raw {
        None | Some("none") => Ok(None),
        Some(v) => v
            .parse::<T>()
            .map(Some)
            .map_err(|e| format!("Invalid {} '{}': {}", name, v, e)),
    }
}

fn main() {
    let cli = VerificationCli::parse();

    match cli.command {
        Commands::HashTcb {
            repo_root,
            core: _,
            extension,
        } => {
            let hash_res = if extension {
                compute_verified_extension_hash_runtime(&repo_root)
            } else {
                compute_verified_core_hash_runtime(&repo_root)
            };

            match hash_res {
                Ok(hash) => println!("{}", hash),
                Err(e) => {
                    eprintln!("Error computing TCB hash: {}", e);
                    std::process::exit(1);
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

            let parsed_sampling_rate: Option<f64> =
                match parse_optional_arg(sampling_rate.as_deref(), "sampling_rate") {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("Error: {}", e);
                        std::process::exit(2);
                    }
                };
            let parsed_deterministic_seed: Option<u64> =
                match parse_optional_arg(deterministic_seed.as_deref(), "deterministic_seed") {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("Error: {}", e);
                        std::process::exit(2);
                    }
                };

            let payload = format_payload(
                &manifest_hash,
                &logic_hash,
                ext_hash,
                branches,
                min_log10,
                max_log10,
                &trace_hash,
                factorization_depth,
                parsed_sampling_rate,
                parsed_deterministic_seed,
                None,
                None,
                None,
                None,
                None,
            );
            println!("{}", payload);
        }
        Commands::VerifySignature {
            pubkey_hex,
            sig_hex,
            payload,
        } => match verify_signature(&pubkey_hex, &sig_hex, &payload) {
            Ok(true) => {
                println!("true");
                std::process::exit(0);
            }
            Ok(false) => {
                println!("false");
                std::process::exit(1);
            }
            Err(e) => {
                eprintln!("Error verifying signature: {}", e);
                std::process::exit(1);
            }
        },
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
            } => {
                assert_eq!(repo_root, PathBuf::from("/tmp/repo"));
                assert!(!core);
                assert!(!extension);
            }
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
        assert_eq!(parse_optional_arg::<f64>(None, "rate").unwrap(), None);
        assert_eq!(
            parse_optional_arg::<f64>(Some("none"), "rate").unwrap(),
            None
        );
        assert_eq!(
            parse_optional_arg::<f64>(Some("0.25"), "rate").unwrap(),
            Some(0.25)
        );
        assert!(parse_optional_arg::<u64>(Some("abc"), "seed").is_err());
    }
}
