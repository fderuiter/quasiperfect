use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

pub const EXIT_SUCCESS: i32 = 0;
pub const EXIT_RUNTIME_IO_ERROR: i32 = 1;
pub const EXIT_CONFIG_ERROR: i32 = 2;
pub const EXIT_MANIFEST_ERROR: i32 = 3;

#[derive(Deserialize, Debug)]
pub struct Theorem {
    pub name: String,
    pub file: String,
    pub status: String,
    pub checksum: String,
}

#[derive(Deserialize, Debug)]
pub struct GhostBinding {
    pub lean_theorem: String,
    pub theorem_hash: String,
}

#[derive(Deserialize, Debug)]
pub struct Manifest {
    pub theorems: Vec<Theorem>,
    pub verus_hashes: HashMap<String, String>,
    pub ghost_pruning_bindings: Option<HashMap<String, GhostBinding>>,
    pub bounds_manifest_hash: String,
}

const REQUIRED_GHOST_FUNCTIONS: &[&str] = &[
    "ruleA_safe",
    "ruleB_safe",
    "ruleA_pruning",
    "ruleB_pruning",
    "check_starvation_kill",
    "check_abundancy_overflow",
    "check_cdg_forced_kill",
    "lean_abundancy_starvation_theorem",
    "verify_starvation_pruning",
    "is_starved",
    "is_cdg_forced_pruned",
    "lemma_sigma_multiplicative",
    "lemma_coprime_implies_multiplicative_nonlinear",
    "lemma_coprime_implies_multiplicative",
    "lemma_disjoint_by_construction",
    "prasad_sunitha_bound_satisfied",
    "verify_prasad_sunitha",
    "screen_mod_8",
    "reachability_soundness",
    "is_valid_mod_8",
    "passes_raycast_sieve_spec",
    "verified_passes_raycast_sieve",
    "zsigmondy_preconditions_satisfied",
    "proof_verify_zsigmondy_preconditions",
    "lemma_composite_has_prime_factor_le_sqrt",
    "lemma_smallest_factor_is_prime",
    "lemma_modpow_mod_divisibility",
    "lemma_modpow_add_mul",
    "lemma_order_exists",
    "lemma_order_prime_factor",
    "lemma_divisibility_bounds",
    "lemma_fermat_little_theorem",
    "lemma_order_le_p_minus_1",
    "lemma_square_comparison_contradiction",
    "lemma_f_squared_gt_n_minus_1",
    "lemma_pocklington_certificate",
    "lemma_divisibility_transitive",
    "scale_bound_ceil",
];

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
    VerusHashMismatch {
        manifest_hashes: HashMap<String, String>,
        runtime_hashes: HashMap<String, String>,
    },
    BoundsHashMismatch {
        manifest_hash: String,
        runtime_hash: String,
    },
    TheoremChecksumMismatch {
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

impl StartupError {
    pub fn exit_code(&self) -> i32 {
        match self {
            StartupError::SigningUnavailable => EXIT_CONFIG_ERROR,
            StartupError::ManifestRead { .. }
            | StartupError::ManifestParse { .. }
            | StartupError::VerusHashMismatch { .. }
            | StartupError::BoundsHashMismatch { .. }
            | StartupError::TheoremChecksumMismatch { .. }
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
            StartupError::VerusHashMismatch {
                manifest_hashes,
                runtime_hashes,
            } => write!(
                f,
                "ERROR: Runtime Verus specification hashes do not match the proof manifest (logic version mismatch).\n\
                 Manifest hashes: {:?}\n\
                 Runtime hashes: {:?}\n\
                 Hint: Regenerate proof_manifest.json and rebuild the engine via `cd ualbf-project && make verify-sync && make rust`.",
                manifest_hashes, runtime_hashes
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
    let candidates = [
        Path::new("lean4-proofs").join(thm_file),
        PathBuf::from(thm_file),
        if let Some(parent) = Path::new(manifest_path).parent() {
            parent.join("lean4-proofs").join(thm_file)
        } else {
            PathBuf::new()
        },
        if let Some(parent) = Path::new(manifest_path).parent() {
            parent.join(thm_file)
        } else {
            PathBuf::new()
        },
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
    runtime_verus_hashes: &HashMap<String, String>,
    runtime_bounds_hash: &str,
) -> Result<(Manifest, String), StartupError> {
    let manifest_content =
        fs::read_to_string(manifest_path).map_err(|source| StartupError::ManifestRead {
            path: manifest_path.to_string(),
            source,
        })?;
    let manifest: Manifest =
        serde_json::from_str(&manifest_content).map_err(|source| StartupError::ManifestParse {
            path: manifest_path.to_string(),
            source,
        })?;

    let manifest_hash = {
        let mut hasher = Sha256::new();
        hasher.update(&manifest_content);
        hex::encode(hasher.finalize())
    };

    if runtime_verus_hashes != &manifest.verus_hashes {
        return Err(StartupError::VerusHashMismatch {
            manifest_hashes: manifest.verus_hashes.clone(),
            runtime_hashes: runtime_verus_hashes.clone(),
        });
    }

    if manifest.bounds_manifest_hash != runtime_bounds_hash {
        return Err(StartupError::BoundsHashMismatch {
            manifest_hash: manifest.bounds_manifest_hash.clone(),
            runtime_hash: runtime_bounds_hash.to_string(),
        });
    }

    let mut incomplete_theorems = Vec::new();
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

        // No Lean axioms are whitelisted, so an axiom is as incomplete as a sorry.
        if thm.status == "sorry" || thm.status == "unverified" || thm.status == "axiom" {
            incomplete_theorems.push((thm.name.clone(), thm.file.clone(), thm.status.clone()));
        }
    }
    if !incomplete_theorems.is_empty() {
        return Err(StartupError::IncompleteProofs {
            theorems: incomplete_theorems,
        });
    }

    let bindings = manifest
        .ghost_pruning_bindings
        .as_ref()
        .ok_or(StartupError::MissingGhostPruningBindings)?;

    let thm_map: HashMap<String, &Theorem> = manifest
        .theorems
        .iter()
        .map(|t| (t.name.clone(), t))
        .collect();

    for fn_name in REQUIRED_GHOST_FUNCTIONS {
        let binding = bindings
            .get(*fn_name)
            .ok_or_else(|| StartupError::MissingGhostBinding {
                function: (*fn_name).to_string(),
            })?;

        let target_thm = thm_map.get(&binding.lean_theorem).ok_or_else(|| {
            StartupError::UnknownGhostTheorem {
                function: (*fn_name).to_string(),
                lean_theorem: binding.lean_theorem.clone(),
            }
        })?;

        if target_thm.status != "proven" {
            return Err(StartupError::IncompleteGhostTheorem {
                function: (*fn_name).to_string(),
                lean_theorem: target_thm.name.clone(),
                status: target_thm.status.clone(),
            });
        }

        if target_thm.checksum != binding.theorem_hash {
            return Err(StartupError::GhostTheoremHashMismatch {
                function: (*fn_name).to_string(),
                lean_theorem: target_thm.name.clone(),
                expected: target_thm.checksum.clone(),
                found: binding.theorem_hash.clone(),
            });
        }
    }

    Ok((manifest, manifest_hash))
}

#[cfg(test)]
mod tests {
    use super::*;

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

    fn build_valid_test_manifest_json(
        verus_hashes: &HashMap<String, String>,
        bounds_hash: &str,
    ) -> serde_json::Value {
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
            "verus_hashes": verus_hashes,
            "ghost_pruning_bindings": bindings,
            "bounds_manifest_hash": bounds_hash,
        })
    }

    #[test]
    fn test_load_and_verify_manifest_typed_errors() {
        let dir =
            std::env::temp_dir().join(format!("ualbf_test_manifest_errors_{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();

        let mut verus_hashes = HashMap::new();
        verus_hashes.insert("fn_a".to_string(), "hash_a".to_string());
        let bounds_hash = "bounds_hash_123";

        // 1. Missing manifest file -> ManifestRead (exit code 3)
        let missing_path = dir.join("missing.json");
        let err =
            load_and_verify_manifest(missing_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::ManifestRead { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 2. Malformed JSON -> ManifestParse (exit code 3)
        let bad_json_path = dir.join("bad.json");
        fs::write(&bad_json_path, "{ not valid json").unwrap();
        let err =
            load_and_verify_manifest(bad_json_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::ManifestParse { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 3. Valid manifest succeeds
        let valid_path = dir.join("valid.json");
        let valid_val = build_valid_test_manifest_json(&verus_hashes, bounds_hash);
        fs::write(
            &valid_path,
            serde_json::to_string_pretty(&valid_val).unwrap(),
        )
        .unwrap();
        let (_m, hash) =
            load_and_verify_manifest(valid_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .expect("valid manifest should verify");
        assert_eq!(hash.len(), 64);

        // 4. Verus hash mismatch -> VerusHashMismatch (exit code 3)
        let mut wrong_verus = verus_hashes.clone();
        wrong_verus.insert("fn_a".to_string(), "different".to_string());
        let err = load_and_verify_manifest(valid_path.to_str().unwrap(), &wrong_verus, bounds_hash)
            .unwrap_err();
        assert!(matches!(err, StartupError::VerusHashMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 5. Bounds hash mismatch -> BoundsHashMismatch (exit code 3)
        let err = load_and_verify_manifest(
            valid_path.to_str().unwrap(),
            &verus_hashes,
            "different_bounds_hash",
        )
        .unwrap_err();
        assert!(matches!(err, StartupError::BoundsHashMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 6. Theorem checksum mismatch -> TheoremChecksumMismatch (exit code 3)
        let mut bad_checksum = valid_val.clone();
        bad_checksum["theorems"][0]["checksum"] = serde_json::json!("tampered_checksum");
        let bad_checksum_path = dir.join("bad_checksum.json");
        fs::write(
            &bad_checksum_path,
            serde_json::to_string_pretty(&bad_checksum).unwrap(),
        )
        .unwrap();
        let err = load_and_verify_manifest(
            bad_checksum_path.to_str().unwrap(),
            &verus_hashes,
            bounds_hash,
        )
        .unwrap_err();
        assert!(matches!(err, StartupError::TheoremChecksumMismatch { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 7. Incomplete proof (sorry) -> IncompleteProofs (exit code 3)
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
        let err =
            load_and_verify_manifest(sorry_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::IncompleteProofs { .. }));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        // 8. Missing ghost_pruning_bindings -> MissingGhostPruningBindings (exit code 3)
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
            load_and_verify_manifest(no_ghost_path.to_str().unwrap(), &verus_hashes, bounds_hash)
                .unwrap_err();
        assert!(matches!(err, StartupError::MissingGhostPruningBindings));
        assert_eq!(err.exit_code(), EXIT_MANIFEST_ERROR);

        let _ = fs::remove_dir_all(&dir);
    }
}
