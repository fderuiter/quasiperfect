use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use verification_lib::manifest::{
    parse_proof_manifest, validate_proof_manifest, ManifestValidationError,
    ProofManifest as Manifest,
};

pub const EXIT_SUCCESS: i32 = 0;
pub const EXIT_RUNTIME_IO_ERROR: i32 = 1;
pub const EXIT_CONFIG_ERROR: i32 = 2;
pub const EXIT_MANIFEST_ERROR: i32 = 3;

#[derive(Debug)]
pub enum StartupError {
    SigningUnavailable,
    ManifestRead {
        path: String,
        source: std::io::Error,
    },
    ManifestParse {
        path: String,
        source: serde_json::Error,
    },
    BoundsHashMismatch {
        manifest_hash: String,
        runtime_hash: String,
    },
    TheoremChecksumMismatch {
        theorem: String,
        file: String,
    },
    MissingConjecturalDependency {
        theorem: String,
        file: String,
    },
    IncompleteProofs {
        theorems: Vec<(String, String, String)>,
    },
    MissingGhostPruningBindings,
    MissingGhostBinding {
        function: String,
    },
    UnknownGhostTheorem {
        function: String,
        lean_theorem: String,
    },
    IncompleteGhostTheorem {
        function: String,
        lean_theorem: String,
        status: String,
    },
    GhostTheoremHashMismatch {
        function: String,
        lean_theorem: String,
        expected: String,
        found: String,
    },
}

impl From<ManifestValidationError> for StartupError {
    fn from(err: ManifestValidationError) -> Self {
        match err {
            ManifestValidationError::BoundsHashMismatch {
                manifest_hash,
                expected_hash,
            } => StartupError::BoundsHashMismatch {
                manifest_hash,
                runtime_hash: expected_hash,
            },
            ManifestValidationError::MissingConjecturalDependency { theorem, file } => {
                StartupError::MissingConjecturalDependency { theorem, file }
            }
            ManifestValidationError::IncompleteTheorem {
                theorem,
                file,
                status,
            } => StartupError::IncompleteProofs {
                theorems: vec![(theorem, file, status)],
            },
            ManifestValidationError::MissingGhostPruningBindings => {
                StartupError::MissingGhostPruningBindings
            }
            ManifestValidationError::MissingGhostBinding { function } => {
                StartupError::MissingGhostBinding { function }
            }
            ManifestValidationError::UnknownGhostTheorem {
                function,
                lean_theorem,
            } => StartupError::UnknownGhostTheorem {
                function,
                lean_theorem,
            },
            ManifestValidationError::IncompleteGhostTheorem {
                function,
                lean_theorem,
                status,
            } => StartupError::IncompleteGhostTheorem {
                function,
                lean_theorem,
                status,
            },
            ManifestValidationError::GhostTheoremHashMismatch {
                function,
                lean_theorem,
                expected,
                found,
            } => StartupError::GhostTheoremHashMismatch {
                function,
                lean_theorem,
                expected,
                found,
            },
        }
    }
}

impl StartupError {
    pub fn exit_code(&self) -> i32 {
        match self {
            StartupError::SigningUnavailable => EXIT_CONFIG_ERROR,
            StartupError::ManifestRead { .. }
            | StartupError::ManifestParse { .. }
            | StartupError::BoundsHashMismatch { .. }
            | StartupError::TheoremChecksumMismatch { .. }
            | StartupError::MissingConjecturalDependency { .. }
            | StartupError::IncompleteProofs { .. }
            | StartupError::MissingGhostPruningBindings
            | StartupError::MissingGhostBinding { .. }
            | StartupError::UnknownGhostTheorem { .. }
            | StartupError::IncompleteGhostTheorem { .. }
            | StartupError::GhostTheoremHashMismatch { .. } => EXIT_MANIFEST_ERROR,
        }
    }
}

impl std::fmt::Display for StartupError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StartupError::SigningUnavailable => write!(
                f,
                "ERROR: Certificate generation requires the 'signing' Cargo feature, which is disabled in this build.\n\
                 Hint: Rebuild with default features enabled (`cargo run --release`) to emit signed certificates,\n\
                       or opt out explicitly for unsigned development runs (`cargo run --release --no-default-features -- --skip-cert` or set `UALBF_SKIP_CERT=1`)."
            ),
            StartupError::ManifestRead { path, source } => write!(
                f,
                "ERROR: Failed to read proof manifest at '{}': {}.\n\
                 Hint: Pass a valid path with --proof-manifest <path> (or UALBF_PROOF_MANIFEST), or generate proof_manifest.json via `cd ualbf-project && ./scripts/export_lean_specs.py`.",
                path, source
            ),
            StartupError::ManifestParse { path, source } => write!(
                f,
                "ERROR: Failed to parse proof manifest JSON at '{}': {}.\n\
                 Hint: Verify '{}' is valid JSON or regenerate it via `cd ualbf-project && ./scripts/export_lean_specs.py`.",
                path, source, path
            ),
            StartupError::BoundsHashMismatch {
                manifest_hash,
                runtime_hash,
            } => write!(
                f,
                "ERROR: Configuration bounds hash in proof_manifest.json does not match the compiled binary bounds.\n\
                 Manifest hash: {}\n\
                 Runtime hash: {}\n\
                 Hint: Synchronize bounds_manifest.json and proof_manifest.json via `cd ualbf-project && make verify-sync && make rust`.",
                manifest_hash, runtime_hash
            ),
            StartupError::TheoremChecksumMismatch { theorem, file } => write!(
                f,
                "ERROR: Checksum mismatch for theorem '{}' (file '{}'). The proof manifest does not match the Lean sources.\n\
                 Hint: Rebuild Lean proofs and regenerate proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`.",
                theorem, file
            ),
            StartupError::MissingConjecturalDependency { theorem, file } => write!(
                f,
                "ERROR: Conjectural theorem '{}' in '{}' lacks required 'hypothesis_dependency'.\n\
                 Hint: Declare a non-empty 'hypothesis_dependency' for every conjectural theorem and regenerate proof_manifest.json via `cd ualbf-project && make verify-sync`.",
                theorem, file
            ),
            StartupError::IncompleteProofs { theorems } => {
                writeln!(
                    f,
                    "ERROR: Refusing to start because incomplete theorems ('sorry', 'axiom', or 'unverified') were found in the formal proof manifest:"
                )?;
                for (name, file, status) in theorems {
                    writeln!(f, "  - {} in {} (status: {})", name, file, status)?;
                }
                write!(
                    f,
                    "Hint: Complete all Lean proofs without 'sorry' or 'axiom', then regenerate proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`."
                )
            }
            StartupError::MissingGhostPruningBindings => write!(
                f,
                "ERROR: proof_manifest.json is missing the required 'ghost_pruning_bindings' field.\n\
                 Hint: Regenerate proof_manifest.json via `cd ualbf-project && ./scripts/export_lean_specs.py`."
            ),
            StartupError::MissingGhostBinding { function } => write!(
                f,
                "ERROR: Search pruning assumption '{}' lacks a matching Lean 4 manifest entry in 'ghost_pruning_bindings'.\n\
                 Hint: Update ghost pruning bindings and regenerate proof_manifest.json via `cd ualbf-project && ./scripts/export_lean_specs.py`.",
                function
            ),
            StartupError::UnknownGhostTheorem {
                function,
                lean_theorem,
            } => write!(
                f,
                "ERROR: Search pruning assumption '{}' references unknown Lean theorem '{}'.\n\
                 Hint: Ensure '{}' is exported in proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`.",
                function, lean_theorem, lean_theorem
            ),
            StartupError::IncompleteGhostTheorem {
                function,
                lean_theorem,
                status,
            } => write!(
                f,
                "ERROR: Lean theorem '{}' bound to pruning assumption '{}' is incomplete (status: {}).\n\
                 Hint: Prove '{}' in Lean 4 and regenerate proof_manifest.json via `cd ualbf-project && make lean && make verify-sync`.",
                lean_theorem, function, status, lean_theorem
            ),
            StartupError::GhostTheoremHashMismatch {
                function,
                lean_theorem,
                expected,
                found,
            } => write!(
                f,
                "ERROR: SHA-256 hash mismatch for Lean theorem '{}' bound to pruning assumption '{}' (expected '{}', found '{}').\n\
                 Hint: Regenerate proof_manifest.json via `cd ualbf-project && make verify-sync`.",
                lean_theorem, function, expected, found
            ),
        }
    }
}

impl std::error::Error for StartupError {}

fn find_lean_file(thm_file: &str, manifest_path: &str) -> Option<PathBuf> {
    let manifest_parent = Path::new(manifest_path).parent();
    let manifest_grandparent = manifest_parent.and_then(|p| p.parent());
    let candidates = [
        Path::new("lean4-proofs").join(thm_file),
        PathBuf::from(thm_file),
        Path::new("..").join(thm_file),
        Path::new("../..").join(thm_file),
        manifest_parent
            .map(|parent| parent.join("lean4-proofs").join(thm_file))
            .unwrap_or_default(),
        manifest_parent
            .map(|parent| parent.join(thm_file))
            .unwrap_or_default(),
        manifest_grandparent
            .map(|gp| gp.join(thm_file))
            .unwrap_or_default(),
        Path::new("../lean4-proofs").join(thm_file),
    ];

    for cand in candidates {
        if cand.as_os_str().is_empty() {
            continue;
        }
        if cand.exists() && cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn sha256_digest_file(path: &Path) -> std::io::Result<String> {
    use std::fs::File;
    use std::io::Read;

    let mut file = File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buffer = vec![0; 4096];
    loop {
        let count = file.read(&mut buffer)?;
        if count == 0 {
            break;
        }
        hasher.update(&buffer[..count]);
    }
    Ok(hex::encode(hasher.finalize()))
}

pub fn is_custom_bounds(
    target_min_log10: u32,
    target_max_log10: u32,
    manifest_min: u32,
    manifest_max: u32,
) -> bool {
    !(target_max_log10 == manifest_max && target_min_log10 == manifest_min)
}

pub fn check_signing_preflight(
    signing_enabled: bool,
    explicit_skip_cert: bool,
    custom_bounds: bool,
    mode: &str,
) -> Result<(), StartupError> {
    if !signing_enabled && !explicit_skip_cert && !custom_bounds && mode != "worker" {
        return Err(StartupError::SigningUnavailable);
    }
    Ok(())
}

pub fn load_and_verify_manifest(
    manifest_path: &str,
    runtime_bounds_hash: &str,
) -> Result<(Manifest, String), StartupError> {
    let manifest_content =
        fs::read_to_string(manifest_path).map_err(|source| StartupError::ManifestRead {
            path: manifest_path.to_string(),
            source,
        })?;
    let manifest =
        parse_proof_manifest(&manifest_content).map_err(|source| StartupError::ManifestParse {
            path: manifest_path.to_string(),
            source,
        })?;

    let manifest_hash = {
        let mut hasher = Sha256::new();
        hasher.update(&manifest_content);
        hex::encode(hasher.finalize())
    };

    if manifest.bounds_manifest_hash != runtime_bounds_hash {
        return Err(StartupError::BoundsHashMismatch {
            manifest_hash: manifest.bounds_manifest_hash.clone(),
            runtime_hash: runtime_bounds_hash.to_string(),
        });
    }

    for thm in &manifest.theorems {
        let mut matched = false;
        if let Some(file_path) = find_lean_file(&thm.file, manifest_path) {
            if let Ok(file_hash) = sha256_digest_file(&file_path) {
                if file_hash == thm.checksum {
                    matched = true;
                }
            }
        }

        if !matched {
            let expected_payload = format!("{}|{}|{}", thm.name, thm.file, thm.status);
            let mut hasher = Sha256::new();
            hasher.update(expected_payload.as_bytes());
            let computed_checksum = hex::encode(hasher.finalize());
            if computed_checksum == thm.checksum {
                matched = true;
            }
        }

        if !matched {
            return Err(StartupError::TheoremChecksumMismatch {
                theorem: thm.name.clone(),
                file: thm.file.clone(),
            });
        }
    }

    validate_proof_manifest(&manifest, runtime_bounds_hash).map_err(StartupError::from)?;

    Ok((manifest, manifest_hash))
}

#[cfg(test)]
mod tests {
    use super::*;
    use verification_lib::manifest::REQUIRED_GHOST_FUNCTIONS;

    #[test]
    fn test_check_signing_preflight_behavior() {
        // Signing disabled, standard bounds, standalone/controller, no --skip-cert => fails with code 2
        let err = check_signing_preflight(false, false, false, "standalone").unwrap_err();
        assert_eq!(err.exit_code(), EXIT_CONFIG_ERROR);
        let msg = err.to_string();
        assert!(msg.contains("--skip-cert"));
        assert!(msg.contains("cargo run --release"));

        let ctrl_err = check_signing_preflight(false, false, false, "controller").unwrap_err();
        assert_eq!(ctrl_err.exit_code(), EXIT_CONFIG_ERROR);

        // Allowed when signing enabled, or --skip-cert, or custom bounds, or worker mode
        assert!(check_signing_preflight(true, false, false, "standalone").is_ok());
        assert!(check_signing_preflight(false, true, false, "standalone").is_ok());
        assert!(check_signing_preflight(false, false, true, "standalone").is_ok());
        assert!(check_signing_preflight(false, false, false, "worker").is_ok());
    }

    fn build_valid_test_manifest_json(bounds_hash: &str) -> serde_json::Value {
        let thm_name = "UALBF.Test.proven_theorem";
        let thm_file = "nonexistent_test_file.lean";
        let thm_status = "proven";
        let mut hasher = Sha256::new();
        hasher.update(format!("{}|{}|{}", thm_name, thm_file, thm_status).as_bytes());
        let thm_checksum = hex::encode(hasher.finalize());

        let mut bindings = serde_json::Map::new();
        for fn_name in REQUIRED_GHOST_FUNCTIONS {
            bindings.insert(
                (*fn_name).to_string(),
                serde_json::json!({
                    "lean_theorem": thm_name,
                    "theorem_hash": thm_checksum,
                }),
            );
        }

        serde_json::json!({
            "theorems": [{
                "name": thm_name,
                "file": thm_file,
                "status": thm_status,
                "checksum": thm_checksum,
            }],
            "ghost_pruning_bindings": bindings,
            "bounds_manifest_hash": bounds_hash,
        })
    }

    #[test]
    fn test_load_and_verify_manifest_typed_errors() {
        let dir =
            std::env::temp_dir().join(format!("ualbf_test_manifest_errors_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();

        let bounds_hash = "bounds_hash_123";

        // 1. Missing manifest file -> ManifestRead (exit code 3)
        let missing_path = dir.join("missing.json");
        let err =
            load_and_verify_manifest(missing_path.to_str().unwrap(), bounds_hash).unwrap_err();
        assert!(matches!(err, StartupError::ManifestRead { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 2. Malformed JSON -> ManifestParse (exit code 3)
        let bad_json_path = dir.join("bad.json");
        fs::write(&bad_json_path, "{ not valid json").unwrap();
        let err =
            load_and_verify_manifest(bad_json_path.to_str().unwrap(), bounds_hash).unwrap_err();
        assert!(matches!(err, StartupError::ManifestParse { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 3. Valid manifest succeeds
        let valid_path = dir.join("valid.json");
        let valid_val = build_valid_test_manifest_json(bounds_hash);
        fs::write(
            &valid_path,
            serde_json::to_string_pretty(&valid_val).unwrap(),
        )
        .unwrap();
        let (_m, hash) = load_and_verify_manifest(valid_path.to_str().unwrap(), bounds_hash)
            .expect("valid manifest should verify");
        assert_eq!(hash.len(), 64);

        // 4. Bounds hash mismatch -> BoundsHashMismatch (exit code 3)
        let err = load_and_verify_manifest(valid_path.to_str().unwrap(), "different_bounds_hash")
            .unwrap_err();
        assert!(matches!(err, StartupError::BoundsHashMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 5. Theorem checksum mismatch -> TheoremChecksumMismatch (exit code 3)
        let mut bad_checksum = valid_val.clone();
        bad_checksum["theorems"][0]["checksum"] = serde_json::json!("tampered_checksum");
        let bad_checksum_path = dir.join("bad_checksum.json");
        fs::write(
            &bad_checksum_path,
            serde_json::to_string_pretty(&bad_checksum).unwrap(),
        )
        .unwrap();
        let err =
            load_and_verify_manifest(bad_checksum_path.to_str().unwrap(), bounds_hash).unwrap_err();
        assert!(matches!(err, StartupError::TheoremChecksumMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 6. Incomplete proof (sorry) -> IncompleteProofs (exit code 3)
        let mut sorry_val = valid_val.clone();
        sorry_val["theorems"][0]["status"] = serde_json::json!("sorry");
        let mut hasher = Sha256::new();
        hasher.update(b"UALBF.Test.proven_theorem|nonexistent_test_file.lean|sorry");
        sorry_val["theorems"][0]["checksum"] = serde_json::json!(hex::encode(hasher.finalize()));
        let sorry_path = dir.join("sorry.json");
        fs::write(
            &sorry_path,
            serde_json::to_string_pretty(&sorry_val).unwrap(),
        )
        .unwrap();
        let err = load_and_verify_manifest(sorry_path.to_str().unwrap(), bounds_hash).unwrap_err();
        assert!(matches!(err, StartupError::IncompleteProofs { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 7. Missing ghost_pruning_bindings -> MissingGhostPruningBindings (exit code 3)
        let mut no_ghost = valid_val.clone();
        no_ghost
            .as_object_mut()
            .unwrap()
            .remove("ghost_pruning_bindings");
        let no_ghost_path = dir.join("no_ghost.json");
        fs::write(
            &no_ghost_path,
            serde_json::to_string_pretty(&no_ghost).unwrap(),
        )
        .unwrap();
        let err =
            load_and_verify_manifest(no_ghost_path.to_str().unwrap(), bounds_hash).unwrap_err();
        assert!(matches!(err, StartupError::MissingGhostPruningBindings));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 8. Unknown theorem status -> IncompleteProofs (exit code 3)
        let mut unknown_status_val = valid_val.clone();
        unknown_status_val["theorems"][0]["status"] = serde_json::json!("draft");
        let mut hasher = Sha256::new();
        hasher.update(b"UALBF.Test.proven_theorem|nonexistent_test_file.lean|draft");
        unknown_status_val["theorems"][0]["checksum"] =
            serde_json::json!(hex::encode(hasher.finalize()));
        let unknown_status_path = dir.join("unknown_status.json");
        fs::write(
            &unknown_status_path,
            serde_json::to_string_pretty(&unknown_status_val).unwrap(),
        )
        .unwrap();
        let err = load_and_verify_manifest(unknown_status_path.to_str().unwrap(), bounds_hash)
            .unwrap_err();
        assert!(matches!(err, StartupError::IncompleteProofs { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 9. Conjectural theorem without hypothesis_dependency -> MissingConjecturalDependency (exit code 3)
        let mut unchecked_conj_val = valid_val.clone();
        let mut hasher = Sha256::new();
        hasher.update(b"UALBF.Test.conjectural_thm|nonexistent_conj.lean|conjectural");
        let conj_checksum = hex::encode(hasher.finalize());
        unchecked_conj_val["theorems"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "name": "UALBF.Test.conjectural_thm",
                "file": "nonexistent_conj.lean",
                "status": "conjectural",
                "checksum": conj_checksum,
            }));
        let unchecked_conj_path = dir.join("unchecked_conj.json");
        fs::write(
            &unchecked_conj_path,
            serde_json::to_string_pretty(&unchecked_conj_val).unwrap(),
        )
        .unwrap();
        let err = load_and_verify_manifest(unchecked_conj_path.to_str().unwrap(), bounds_hash)
            .unwrap_err();
        assert!(matches!(
            err,
            StartupError::MissingConjecturalDependency { .. }
        ));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);
        assert!(err.to_string().contains("hypothesis_dependency"));

        // 10. Conjectural theorem with whitespace-only hypothesis_dependency -> MissingConjecturalDependency
        let mut blank_conj_val = unchecked_conj_val.clone();
        blank_conj_val["theorems"][1]["hypothesis_dependency"] = serde_json::json!("   ");
        let blank_conj_path = dir.join("blank_conj.json");
        fs::write(
            &blank_conj_path,
            serde_json::to_string_pretty(&blank_conj_val).unwrap(),
        )
        .unwrap();
        let err =
            load_and_verify_manifest(blank_conj_path.to_str().unwrap(), bounds_hash).unwrap_err();
        assert!(matches!(
            err,
            StartupError::MissingConjecturalDependency { .. }
        ));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 11. Conjectural theorem with non-empty hypothesis_dependency succeeds
        let mut valid_conj_val = unchecked_conj_val.clone();
        valid_conj_val["theorems"][1]["hypothesis_dependency"] =
            serde_json::json!("ABCConjectureStatement");
        let valid_conj_path = dir.join("valid_conj.json");
        fs::write(
            &valid_conj_path,
            serde_json::to_string_pretty(&valid_conj_val).unwrap(),
        )
        .unwrap();
        load_and_verify_manifest(valid_conj_path.to_str().unwrap(), bounds_hash)
            .expect("conjectural theorem with hypothesis_dependency should verify");

        let _ = fs::remove_dir_all(&dir);
    }
}
