// build.rs exposes build-time helpers and main() not all invoked by integration tests.
#[allow(dead_code)]
#[path = "../build.rs"]
mod build_script;

use build_script::*;

fn sample_valid_bounds_manifest_json() -> &'static str {
    r#"{
        "omega_bounds": {
            "prasad_sunitha": {
                "proof_bound": 15,
                "engine_justified_gap": 0,
                "is_axiomatic": false,
                "citation": null
            },
            "div_5_coprime_3": null,
            "hagis1982": {
                "proof_bound": 7,
                "engine_justified_gap": 0,
                "is_axiomatic": false,
                "citation": null
            }
        },
        "search_bounds": {
            "target_min_log10": { "value": 35, "is_axiomatic": false, "citation": null },
            "target_max_log10": { "value": 43, "is_axiomatic": false, "citation": null },
            "sieve_limit": { "value": 250000, "is_axiomatic": false, "citation": null },
            "max_exponent": { "value": 4, "is_axiomatic": false, "citation": null },
            "prefix_stop_threshold": { "value": 10000, "is_axiomatic": false, "citation": null },
            "pollard_rho": { "iteration_limit": 1000, "batch_size": 100, "is_axiomatic": false, "citation": null },
            "raycast": { "chunk_size": 10000, "is_axiomatic": false },
            "prime_split_threshold": { "value": 61, "is_axiomatic": false, "citation": null }
        },
        "euler_ceiling": { "num": 20442, "den": 10000, "is_axiomatic": false, "citation": null },
        "overflow_threshold": { "num": 2, "den": 1, "is_axiomatic": false },
        "conjectural_bounds": null
    }"#
}

fn sample_valid_proof_manifest_json(bounds_hash: &str) -> String {
    let mut thms_json = Vec::new();
    let mut bindings_json = Vec::new();

    for fn_name in verification_lib::manifest::REQUIRED_GHOST_FUNCTIONS {
        let thm_name = format!("{}_thm", fn_name);
        let hash = format!("hash_{}", fn_name);
        thms_json.push(format!(
            r#"{{ "name": "{}", "file": "UALBF/Engine/Bipartition.lean", "status": "proven", "checksum": "{}" }}"#,
            thm_name, hash
        ));
        bindings_json.push(format!(
            r#""{}": {{ "lean_theorem": "{}", "theorem_hash": "{}" }}"#,
            fn_name, thm_name, hash
        ));
    }

    format!(
        r#"{{
            "theorems": [ {} ],
            "verified_logic_hash": "0000000000000000000000000000000000000000000000000000000000000000",
            "verified_extension_hash": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "ghost_pruning_bindings": {{ {} }},
            "proof_files": [],
            "bounds_manifest_hash": "{}"
        }}"#,
        thms_json.join(", "),
        bindings_json.join(", "),
        bounds_hash
    )
}

// =========================================================================
// BoundsManifest Unit Tests
// =========================================================================

#[test]
fn test_parse_bounds_manifest_valid() {
    let json = sample_valid_bounds_manifest_json();
    let manifest = parse_bounds_manifest(json).expect("Should parse valid bounds manifest");
    assert_eq!(manifest.search_bounds.target_min_log10.value, 35);
    assert_eq!(manifest.search_bounds.target_max_log10.value, 43);
    assert!(validate_bounds_manifest(&manifest).is_ok());
}

#[test]
fn test_parse_bounds_manifest_malformed() {
    let json = r#"{ "omega_bounds": { "invalid_json": true }"#;
    let err = parse_bounds_manifest(json).expect_err("Should fail on malformed JSON");
    assert!(err.contains("Failed to parse bounds_manifest.json"));
}

#[test]
fn test_validate_bounds_manifest_invalid_prime_split_threshold() {
    let json = sample_valid_bounds_manifest_json().replace("\"value\": 61", "\"value\": 60");
    let manifest = parse_bounds_manifest(&json).unwrap();
    let err =
        validate_bounds_manifest(&manifest).expect_err("Should fail when split threshold != 61");
    assert!(err.contains("configured prime split threshold (60) does not equal the baseline of 61"));
}

#[test]
fn test_validate_bounds_manifest_missing_prime_split_threshold() {
    let mut manifest = parse_bounds_manifest(sample_valid_bounds_manifest_json()).unwrap();
    manifest.search_bounds.prime_split_threshold = None;
    let err =
        validate_bounds_manifest(&manifest).expect_err("Should fail when split threshold is None");
    assert!(err.contains("prime_split_threshold not found"));
}

#[test]
fn test_validate_bounds_manifest_inverted_log10_range() {
    let mut manifest = parse_bounds_manifest(sample_valid_bounds_manifest_json()).unwrap();
    manifest.search_bounds.target_min_log10.value = 40;
    manifest.search_bounds.target_max_log10.value = 35;
    let err = validate_bounds_manifest(&manifest).expect_err("Should fail when min > max");
    assert!(err.contains("exceeds target_max_log10"));
}

#[test]
fn test_validate_bounds_manifest_conjectural_ceiling_conflict() {
    let mut manifest = parse_bounds_manifest(sample_valid_bounds_manifest_json()).unwrap();
    manifest.conjectural_bounds = Some(ConjecturalBounds {
        active: true,
        conjecture_name: "test_conjecture".to_string(),
        target_max_log10_ceiling: 30,
    });
    manifest.search_bounds.target_min_log10.value = 35;
    let err = validate_bounds_manifest(&manifest)
        .expect_err("Should fail when conjectural ceiling < min floor");
    assert!(err.contains("Conflicting bounds parameters detected"));
}

#[test]
fn test_validate_bounds_manifest_missing_citation_for_axiomatic() {
    let mut manifest = parse_bounds_manifest(sample_valid_bounds_manifest_json()).unwrap();
    manifest.omega_bounds.hagis1982.is_axiomatic = true;
    manifest.omega_bounds.hagis1982.citation = None;
    let err = validate_bounds_manifest(&manifest)
        .expect_err("Should fail when axiomatic bound lacks citation");
    assert!(err.contains("baseline bound marked axiomatic but lacks citation metadata"));
}

#[test]
fn test_validate_bounds_manifest_target_min_log10_axiomatic() {
    let mut manifest = parse_bounds_manifest(sample_valid_bounds_manifest_json()).unwrap();
    manifest.search_bounds.target_min_log10.is_axiomatic = true;
    let err = validate_bounds_manifest(&manifest)
        .expect_err("Should fail when target_min_log10 is axiomatic");
    assert!(
        err.contains("search engine floor (target_min_log10) cannot rely on axiomatic assumptions")
    );
}

// =========================================================================
// ProofManifest Unit Tests
// =========================================================================

#[test]
fn test_parse_proof_manifest_valid() {
    let json = sample_valid_proof_manifest_json("test_bounds_hash");
    let manifest = parse_proof_manifest(&json).expect("Should parse valid proof manifest");
    assert_eq!(manifest.bounds_manifest_hash, "test_bounds_hash");
    assert!(validate_proof_manifest(&manifest, "test_bounds_hash").is_ok());
}

#[test]
fn test_parse_proof_manifest_malformed() {
    let json = r#"{ "theorems": "not_an_array" }"#;
    let err = parse_proof_manifest(json).expect_err("Should fail on malformed proof manifest");
    assert!(err.contains("Failed to parse proof_manifest.json"));
}

#[test]
fn test_validate_proof_manifest_bounds_hash_mismatch() {
    let manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    let err = validate_proof_manifest(&manifest, "hash_B")
        .expect_err("Should fail on bounds hash mismatch");
    assert!(err.contains("Configuration mismatch"));
}

#[test]
fn test_validate_proof_manifest_unproven_theorem() {
    let json = sample_valid_proof_manifest_json("hash_A")
        .replace("\"status\": \"proven\"", "\"status\": \"unproven\"");
    let manifest = parse_proof_manifest(&json).unwrap();
    let err =
        validate_proof_manifest(&manifest, "hash_A").expect_err("Should fail on unproven theorem");
    assert!(err.contains("is incomplete (status: unproven)"));
}

#[test]
fn test_validate_proof_manifest_rejects_formerly_whitelisted_axiom() {
    // qpn_div_5_coprime_3_omega_bound is now proved, so no axiom is whitelisted.
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    manifest.theorems.push(Theorem {
        name: "UALBF.QPN.PrasadSunitha.qpn_div_5_coprime_3_omega_bound".to_string(),
        file: "UALBF/QPN/PrasadSunitha.lean".to_string(),
        status: "axiom".to_string(),
        checksum: "hash_axiom".to_string(),
        hypothesis_dependency: None,
    });
    assert!(validate_proof_manifest(&manifest, "hash_A").is_err());
}

#[test]
fn test_validate_proof_manifest_non_whitelisted_axiom() {
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    manifest.theorems.push(Theorem {
        name: "unauthorized_axiom".to_string(),
        file: "UALBF/Bad.lean".to_string(),
        status: "axiom".to_string(),
        checksum: "hash_bad".to_string(),
        hypothesis_dependency: None,
    });
    let err = validate_proof_manifest(&manifest, "hash_A")
        .expect_err("Should fail on non-whitelisted axiom");
    assert!(err.contains(
        "Theorem 'unauthorized_axiom' in 'UALBF/Bad.lean' is incomplete (status: axiom)"
    ));
}

#[test]
fn test_validate_proof_manifest_conjectural_theorem_valid() {
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    manifest.theorems.push(Theorem {
        name: "UALBF.Pure.ABCConjecture.derive_conjectural_ceiling".to_string(),
        file: "UALBF/Pure/ABCConjecture.lean".to_string(),
        status: "conjectural".to_string(),
        checksum: "hash_conj".to_string(),
        hypothesis_dependency: Some("ABCConjectureStatement".to_string()),
    });
    assert!(validate_proof_manifest(&manifest, "hash_A").is_ok());
}

#[test]
fn test_validate_proof_manifest_conjectural_theorem_missing_dependency_fails() {
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    manifest.theorems.push(Theorem {
        name: "UALBF.Pure.ABCConjecture.derive_conjectural_ceiling".to_string(),
        file: "UALBF/Pure/ABCConjecture.lean".to_string(),
        status: "conjectural".to_string(),
        checksum: "hash_conj".to_string(),
        hypothesis_dependency: None,
    });
    let err = validate_proof_manifest(&manifest, "hash_A")
        .expect_err("Should fail when hypothesis_dependency is missing");
    assert!(err.contains("lacks required 'hypothesis_dependency'"));
}

#[test]
fn test_validate_proof_manifest_missing_ghost_bindings() {
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    manifest.ghost_pruning_bindings = None;
    let err = validate_proof_manifest(&manifest, "hash_A")
        .expect_err("Should fail when ghost_pruning_bindings is None");
    assert!(err.contains("missing required 'ghost_pruning_bindings' field"));
}

#[test]
fn test_validate_proof_manifest_missing_required_ghost_fn() {
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    if let Some(ref mut bindings) = manifest.ghost_pruning_bindings {
        bindings.remove("lemma_disjoint_by_construction");
    }
    let err = validate_proof_manifest(&manifest, "hash_A")
        .expect_err("Should fail when required ghost binding is missing");
    assert!(err.contains("lacks a matching Lean 4 manifest entry in ghost_pruning_bindings"));
}

#[test]
fn test_validate_proof_manifest_unknown_lean_theorem() {
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    if let Some(ref mut bindings) = manifest.ghost_pruning_bindings {
        bindings.insert(
            "check_starvation_kill".to_string(),
            GhostBinding {
                lean_theorem: "non_existent_thm".to_string(),
                theorem_hash: "hash_starvation".to_string(),
            },
        );
    }
    let err = validate_proof_manifest(&manifest, "hash_A")
        .expect_err("Should fail when binding references missing theorem");
    assert!(err.contains("references unknown Lean theorem 'non_existent_thm'"));
}

#[test]
fn test_validate_proof_manifest_ghost_binding_hash_mismatch() {
    let mut manifest = parse_proof_manifest(&sample_valid_proof_manifest_json("hash_A")).unwrap();
    if let Some(ref mut bindings) = manifest.ghost_pruning_bindings {
        bindings.insert(
            "check_starvation_kill".to_string(),
            GhostBinding {
                lean_theorem: "check_starvation_kill_thm".to_string(),
                theorem_hash: "wrong_hash".to_string(),
            },
        );
    }
    let err = validate_proof_manifest(&manifest, "hash_A")
        .expect_err("Should fail on ghost binding hash mismatch");
    assert!(err.contains("SHA-256 hash mismatch for Lean theorem 'check_starvation_kill_thm'"));
}

// =========================================================================
// Hash Synchronization & Lean Artifact Reuse Tests
// =========================================================================

struct TempTestDir(std::path::PathBuf);

impl TempTestDir {
    fn new(prefix: &str) -> Self {
        use std::sync::atomic::{AtomicU64, Ordering};
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ualbf_build_script_test_{}_{}_{}",
            prefix,
            std::process::id(),
            id
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("Failed to create temp test directory");
        Self(dir)
    }

    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempTestDir {
    fn drop(&mut self) {
        ensure_lake_build_writable(&self.0);
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn populate_sample_lean_project(root: &std::path::Path) {
    std::fs::create_dir_all(root.join("include")).unwrap();
    std::fs::create_dir_all(root.join("UALBF/Pure")).unwrap();
    std::fs::create_dir_all(root.join(".lake/build/ir/UALBF")).unwrap();
    std::fs::create_dir_all(root.join(".lake/build/lib")).unwrap();

    std::fs::write(root.join("UALBF.lean"), "import UALBF.FFI\n").unwrap();
    std::fs::write(root.join("lakefile.lean"), "package ualbf\n").unwrap();
    std::fs::write(root.join("lake-manifest.json"), "{}\n").unwrap();
    std::fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.30.0\n").unwrap();
    std::fs::write(root.join("ffi.c"), "int ualbf_ffi(void) { return 0; }\n").unwrap();
    std::fs::write(root.join("include/verification_lib.h"), "#pragma once\n").unwrap();
    std::fs::write(root.join("UALBF/FFI.lean"), "def x := 1\n").unwrap();
    std::fs::write(root.join("UALBF/Pure/Arithmetic.lean"), "def y := 2\n").unwrap();
    std::fs::write(root.join(".lake/build/ir/UALBF/FFI.c"), "/* ir */\n").unwrap();
    std::fs::write(root.join(".lake/build/lib/libualbf_UALBF.a"), "!<arch>\n").unwrap();
}

#[test]
fn test_validate_bounds_hash_sync_success() {
    use sha2::{Digest, Sha256};
    let manifest = r#"{"omega_bounds": {}}"#;
    let hash = hex::encode(Sha256::digest(manifest.as_bytes()));
    let constants = format!(
        "pub const PRIME_SPLIT_THRESHOLD: u64 = 61;\npub const MANIFEST_HASH: &str = \"{}\";\n",
        hash
    );
    assert!(validate_bounds_hash_sync(manifest, &constants).is_ok());
}

#[test]
fn test_validate_bounds_hash_sync_mismatch() {
    let manifest = r#"{"omega_bounds": {}}"#;
    let constants =
        "pub const PRIME_SPLIT_THRESHOLD: u64 = 61;\npub const MANIFEST_HASH: &str = \"deadbeef\";\n";
    let err = validate_bounds_hash_sync(manifest, constants)
        .expect_err("Should fail when MANIFEST_HASH does not match bounds_manifest.json");
    assert!(err.contains("Mathematical Bound Synchronization Guardrail Triggered"));
    assert!(err.contains("deadbeef"));
}

#[test]
fn test_validate_bounds_hash_sync_missing_constant() {
    let manifest = r#"{"omega_bounds": {}}"#;
    let constants = "pub const PRIME_SPLIT_THRESHOLD: u64 = 61;\n";
    let err = validate_bounds_hash_sync(manifest, constants)
        .expect_err("Should fail when MANIFEST_HASH is missing");
    assert!(err.contains("MANIFEST_HASH"));
}

#[test]
fn test_validate_schema_hash_sync() {
    use sha2::{Digest, Sha256};

    let schema_manifest = r#"{"schema": 1}"#;
    let schema_hash = hex::encode(Sha256::digest(schema_manifest.as_bytes()));
    let valid_schema_rs = format!(
        "pub const EXPORTED_SCHEMA_MANIFEST_HASH: &str = \"{}\";\n",
        schema_hash
    );
    assert!(
        validate_schema_hash_sync(schema_manifest, &valid_schema_rs, "schema mismatch").is_ok()
    );

    let stale_schema_rs = "pub const EXPORTED_SCHEMA_MANIFEST_HASH: &str = \"0000\";\n";
    let err = validate_schema_hash_sync(schema_manifest, stale_schema_rs, "schema mismatch")
        .expect_err("Should fail on stale schema manifest hash");
    assert!(err.contains("schema mismatch"));
}

#[test]
fn test_compute_lean_input_fingerprint_deterministic_and_sensitive() {
    let tmp = TempTestDir::new("fingerprint");
    populate_sample_lean_project(tmp.path());

    let fp1 = compute_lean_input_fingerprint(tmp.path(), "Lean (version 4.30.0)").unwrap();
    let fp2 = compute_lean_input_fingerprint(tmp.path(), "Lean (version 4.30.0)").unwrap();
    assert_eq!(fp1.len(), 64);
    assert_eq!(fp1, fp2);

    // Changing lean --version must change the fingerprint.
    let fp_ver = compute_lean_input_fingerprint(tmp.path(), "Lean (version 4.31.0)").unwrap();
    assert_ne!(fp1, fp_ver);

    // Editing any tracked Lean/FFI input must change the fingerprint.
    for rel in [
        "UALBF.lean",
        "lakefile.lean",
        "lake-manifest.json",
        "lean-toolchain",
        "ffi.c",
        "include/verification_lib.h",
        "UALBF/Pure/Arithmetic.lean",
    ] {
        let p = tmp.path().join(rel);
        let orig = std::fs::read(&p).unwrap();
        let mut modified = orig.clone();
        modified.extend_from_slice(b"\n// edited\n");
        std::fs::write(&p, &modified).unwrap();

        let fp_mod = compute_lean_input_fingerprint(tmp.path(), "Lean (version 4.30.0)").unwrap();
        assert_ne!(fp1, fp_mod, "Editing {} must invalidate fingerprint", rel);

        std::fs::write(&p, &orig).unwrap();
        let fp_restored =
            compute_lean_input_fingerprint(tmp.path(), "Lean (version 4.30.0)").unwrap();
        assert_eq!(fp1, fp_restored);
    }
}

#[test]
fn test_can_reuse_prebuilt_lean_artifacts_cases() {
    let tmp = TempTestDir::new("reuse");
    let lean_proj = tmp.path().join("lean4-proofs");
    populate_sample_lean_project(&lean_proj);
    let stamp = tmp.path().join(LEAN_FINGERPRINT_STAMP_FILE);
    let fp = compute_lean_input_fingerprint(&lean_proj, "Lean (version 4.30.0)").unwrap();

    // Without a stamp: local build must NOT reuse, CI/Nix sandbox MAY reuse.
    assert!(!can_reuse_prebuilt_lean_artifacts(
        &lean_proj, &stamp, &fp, false, false
    ));
    assert!(can_reuse_prebuilt_lean_artifacts(
        &lean_proj, &stamp, &fp, false, true
    ));

    // With matching stamp: local build reuses.
    std::fs::write(&stamp, &fp).unwrap();
    assert!(can_reuse_prebuilt_lean_artifacts(
        &lean_proj, &stamp, &fp, false, false
    ));

    // Mock builds never reuse.
    assert!(!can_reuse_prebuilt_lean_artifacts(
        &lean_proj, &stamp, &fp, true, true
    ));

    // With mismatched stamp: neither local nor CI reuses.
    assert!(!can_reuse_prebuilt_lean_artifacts(
        &lean_proj,
        &stamp,
        "different_fingerprint",
        false,
        false
    ));
    assert!(!can_reuse_prebuilt_lean_artifacts(
        &lean_proj,
        &stamp,
        "different_fingerprint",
        false,
        true
    ));

    // Missing archive disables reuse.
    let archive = lean_proj.join(".lake/build/lib/libualbf_UALBF.a");
    std::fs::remove_file(&archive).unwrap();
    assert!(!can_reuse_prebuilt_lean_artifacts(
        &lean_proj, &stamp, &fp, false, true
    ));
    std::fs::write(&archive, "!<arch>\n").unwrap();

    // Empty IR directory disables reuse.
    std::fs::remove_file(lean_proj.join(".lake/build/ir/UALBF/FFI.c")).unwrap();
    assert!(!can_reuse_prebuilt_lean_artifacts(
        &lean_proj, &stamp, &fp, false, true
    ));
}

#[test]
fn test_ensure_lake_build_writable_restores_permissions_without_mutating_mtime() {
    let tmp = TempTestDir::new("readonly");
    let build_dir = tmp.path().join(".lake/build");
    let artifact = build_dir.join("ir/UALBF/FFI.c");
    std::fs::create_dir_all(artifact.parent().unwrap()).unwrap();
    std::fs::write(&artifact, "/* ir */\n").unwrap();

    let fixed_time =
        std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_700_000_000);
    let file = std::fs::OpenOptions::new()
        .write(true)
        .open(&artifact)
        .unwrap();
    file.set_times(std::fs::FileTimes::new().set_modified(fixed_time))
        .unwrap();
    drop(file);

    // Mark file and build directory read-only.
    let mut f_perms = std::fs::metadata(&artifact).unwrap().permissions();
    f_perms.set_readonly(true);
    std::fs::set_permissions(&artifact, f_perms).unwrap();

    let mut d_perms = std::fs::metadata(&build_dir).unwrap().permissions();
    d_perms.set_readonly(true);
    std::fs::set_permissions(&build_dir, d_perms).unwrap();

    ensure_lake_build_writable(&build_dir);

    assert!(!std::fs::metadata(&build_dir)
        .unwrap()
        .permissions()
        .readonly());
    assert!(!std::fs::metadata(&artifact)
        .unwrap()
        .permissions()
        .readonly());
    let mtime_after = std::fs::metadata(&artifact).unwrap().modified().unwrap();
    assert_eq!(mtime_after, fixed_time);
}

#[test]
fn test_audit_nm_symbol_table_detects_shadowing_and_missing() {
    let mut valid_nm = String::from("FFI.o:\n");
    for sym in REQUIRED_LEAN_SYMBOLS {
        valid_nm.push_str(&format!("0000000000000000 T {}\n", sym));
    }
    valid_nm.push_str("c_shims.o:\n0000000000000000 T rs_lean_dec\n");
    assert!(audit_nm_symbol_table(&valid_nm).is_ok());

    let shadowed_nm = format!("{}\n0000000000000000 T ualbf_compute_sigma\n", valid_nm);
    let err = audit_nm_symbol_table(&shadowed_nm).expect_err("Should reject c_shims shadowing");
    assert!(err.contains("shadowed by C shim"));

    let missing_nm = "FFI.o:\n0000000000000000 T ualbf_compute_sigma\n";
    let err = audit_nm_symbol_table(missing_nm).expect_err("Should reject missing symbols");
    assert!(err.contains("missing from linked archive"));
}

#[test]
fn test_generate_dynamic_stubs_source_deterministic_order() {
    let tmp = TempTestDir::new("dynamic_stubs");
    let ir_file = tmp.path().join("Sample.c");
    std::fs::write(
        &ir_file,
        "lean_object* initialize_Z_Mod(uint8_t builtin);\n\
         lean_object* initialize_A_Mod(uint8_t builtin);\n\
         extern lean_object* lp_z_fn(lean_object* x);\n\
         extern lean_object* lp_a_fn(lean_object* x);\n",
    )
    .unwrap();

    let stubs = generate_dynamic_stubs_source(&[ir_file]);
    let pos_init_a = stubs.find("initialize_A_Mod").expect("A_Mod stub missing");
    let pos_init_z = stubs.find("initialize_Z_Mod").expect("Z_Mod stub missing");
    let pos_lp_a = stubs.find("lp_a_fn").expect("lp_a_fn stub missing");
    let pos_lp_z = stubs.find("lp_z_fn").expect("lp_z_fn stub missing");
    assert!(pos_init_a < pos_init_z);
    assert!(pos_lp_a < pos_lp_z);
}

// =========================================================================
// Verified FFI Hygiene Regression Tests
// =========================================================================

#[test]
fn test_c_shims_has_no_dummy_stubs_or_lean_shims_impl() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let c_shims_path = manifest_dir.join("src/c_shims.c");
    let content = std::fs::read_to_string(&c_shims_path).expect("Failed to read src/c_shims.c");

    assert!(
        !content.contains("LEAN_SHIMS_IMPL"),
        "src/c_shims.c must not define or reference LEAN_SHIMS_IMPL"
    );
    assert!(
        !content.contains("rs_lean_register_external_class"),
        "src/c_shims.c must not contain unused rs_lean_register_external_class wrapper"
    );
    assert!(
        !content.contains("rs_lean_inc"),
        "src/c_shims.c must not contain unused rs_lean_inc wrapper"
    );

    // Ensure the lean_string_cstr macro rename around <lean/lean.h> is preserved.
    assert!(
        content.contains("#define lean_string_cstr ualbf_lean_string_cstr_inline"),
        "src/c_shims.c must preserve lean_string_cstr macro rename"
    );
    assert!(
        content.contains("#include <lean/lean.h>"),
        "src/c_shims.c must include <lean/lean.h>"
    );
    assert!(
        content.contains("#undef lean_string_cstr"),
        "src/c_shims.c must undef lean_string_cstr after including <lean/lean.h>"
    );

    // Ensure the 11 active out-of-line wrappers are present.
    let expected_wrappers = [
        "extern bool rs_lean_is_scalar(",
        "extern void* rs_lean_ctor_get(",
        "extern void* rs_lean_alloc_external(",
        "extern void* rs_lean_get_external_data(",
        "extern void rs_lean_dec(",
        "extern bool ualbf_mod_inverse_raw(",
        "extern const char* lean_string_cstr(",
        "extern void* rs_lean_io_result_mk_ok(",
        "extern void* rs_lean_box_uint32(",
        "extern void* rs_lean_box_bool(",
        "extern void* rs_lean_box_unit(",
    ];
    for wrapper in expected_wrappers {
        assert!(
            content.contains(wrapper),
            "src/c_shims.c is missing required active wrapper: {}",
            wrapper
        );
    }

    // Minimal C-comment stripping helper for inspecting src/c_shims.c.
    fn strip_c_comments(src: &str) -> String {
        let mut out = String::with_capacity(src.len());
        let bytes = src.as_bytes();
        let mut i = 0;
        let mut in_string = false;
        let mut in_char = false;
        while i < bytes.len() {
            if in_string {
                let c = bytes[i] as char;
                out.push(c);
                if c == '\\' && i + 1 < bytes.len() {
                    out.push(bytes[i + 1] as char);
                    i += 2;
                    continue;
                }
                if c == '"' {
                    in_string = false;
                }
                i += 1;
            } else if in_char {
                let c = bytes[i] as char;
                out.push(c);
                if c == '\\' && i + 1 < bytes.len() {
                    out.push(bytes[i + 1] as char);
                    i += 2;
                    continue;
                }
                if c == '\'' {
                    in_char = false;
                }
                i += 1;
            } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
                i = (i + 2).min(bytes.len());
            } else {
                let c = bytes[i] as char;
                if c == '"' {
                    in_string = true;
                } else if c == '\'' {
                    in_char = true;
                }
                out.push(c);
                i += 1;
            }
        }
        out
    }

    fn count_c_braces(line: &str) -> (i32, i32) {
        let (mut open, mut close) = (0, 0);
        let bytes = line.as_bytes();
        let mut i = 0;
        let mut in_string = false;
        let mut in_char = false;
        while i < bytes.len() {
            if in_string {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                } else if bytes[i] == b'"' {
                    in_string = false;
                }
            } else if in_char {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                } else if bytes[i] == b'\'' {
                    in_char = false;
                }
            } else {
                match bytes[i] {
                    b'"' => in_string = true,
                    b'\'' => in_char = true,
                    b'{' => open += 1,
                    b'}' => close += 1,
                    _ => {}
                }
            }
            i += 1;
        }
        (open, close)
    }

    // Ensure ualbf_mod_inverse_opt is declared extern (not a stub body), returned Lean objects
    // are released with lean_dec(opt), and the legacy 9-call limb exports are no longer used.
    let cleaned = strip_c_comments(&content);
    assert!(
        cleaned.contains("extern lean_object* ualbf_mod_inverse_opt("),
        "src/c_shims.c must contain extern declaration: extern lean_object* ualbf_mod_inverse_opt("
    );
    assert!(
        cleaned.contains("lean_dec(opt)"),
        "src/c_shims.c must release the returned Option U512 object with lean_dec(opt)"
    );
    assert!(
        !cleaned.contains("ualbf_mod_inverse_ok_limbs"),
        "src/c_shims.c must not declare or call legacy ualbf_mod_inverse_ok_limbs"
    );
    assert!(
        !cleaned.contains("ualbf_mod_inverse_limb"),
        "src/c_shims.c must not declare or call legacy ualbf_mod_inverse_limb"
    );

    // Inspect top-level definitions (brace depth 0) to guarantee no dummy lean_* or ualbf_*
    // runtime/constant/function stubs are defined in c_shims.c.
    let mut brace_depth: i32 = 0;
    let mut current_stmt = String::new();
    for raw_line in cleaned.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }

        if brace_depth == 0 {
            current_stmt.push(' ');
            current_stmt.push_str(line);

            if line.contains('{') {
                let header = current_stmt.split('{').next().unwrap_or("").trim();
                let is_allowed_fn = header.contains("rs_lean_")
                    || header.contains("ualbf_mod_inverse_raw(")
                    || header.contains("lean_string_cstr(");
                assert!(
                    is_allowed_fn,
                    "src/c_shims.c contains unexpected function definition: {}",
                    header
                );
                current_stmt.clear();
            } else if line.ends_with(';') {
                let stmt = current_stmt.trim();
                assert!(
                    !stmt.contains('='),
                    "src/c_shims.c must not define stub globals/constants: {}",
                    stmt
                );
                assert!(
                    stmt.starts_with("extern "),
                    "Top-level declarations in src/c_shims.c must be extern: {}",
                    stmt
                );
                current_stmt.clear();
            }
        }

        let (open, close) = count_c_braces(line);
        brace_depth = brace_depth + open - close;
    }
}

#[test]
fn test_rogue_lean_h_stub_header_absent() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let include_dir = manifest_dir.join("../lean4-proofs/include");
    let rogue_header = include_dir.join("lean/lean.h");
    let rogue_dir = include_dir.join("lean");
    let verification_header = include_dir.join("verification_lib.h");

    assert!(
        !rogue_header.exists(),
        "Rogue stub header must not exist at {}",
        rogue_header.display()
    );
    assert!(
        !rogue_dir.exists(),
        "Empty stub header directory must not exist at {}",
        rogue_dir.display()
    );
    assert!(
        verification_header.exists(),
        "Authoritative header must remain intact at {}",
        verification_header.display()
    );
}

#[test]
fn test_compile_time_and_runtime_tcb_hash_match_byte_for_byte() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.join("..");

    let compile_time_hash = include_str!(concat!(env!("OUT_DIR"), "/verified_logic_hash.txt"));
    assert_eq!(
        compile_time_hash.len(),
        64,
        "Compile-time TCB hash must be a 64-character hex SHA-256 digest"
    );

    let runtime_hash = verification_lib::compute_verified_core_hash_runtime(&repo_root)
        .expect("Runtime TCB hash computation must succeed");
    assert_eq!(
        compile_time_hash, runtime_hash,
        "Compile-time TCB hash embedded by build.rs must match runtime hash byte-for-byte"
    );

    let (helper_hash, directives) = compute_compile_time_tcb_directives(&repo_root)
        .expect("compute_compile_time_tcb_directives must succeed");
    assert_eq!(helper_hash, runtime_hash);
    assert!(directives.contains(&"cargo:rerun-if-changed=../rust-engine/build".to_string()));
    assert!(
        directives.contains(&"cargo:rerun-if-changed=../rust-engine/build/bounds.rs".to_string())
    );
    assert!(directives.contains(&"cargo:rerun-if-changed=../rust-engine/build/c_ir.rs".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../rust-engine/build/lean.rs".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../rust-engine/build/link.rs".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../rust-engine/src".to_string()));
    assert!(
        directives.contains(&"cargo:rerun-if-changed=../rust-engine/ualbf-macros/src".to_string())
    );
    assert!(directives
        .contains(&"cargo:rerun-if-changed=../rust-engine/ualbf-macros/src/lib.rs".to_string()));
    assert!(directives
        .contains(&"cargo:rerun-if-changed=../rust-engine/src/obstruction.rs".to_string()));
    assert!(directives
        .contains(&"cargo:rerun-if-changed=../rust-engine/src/math/factorization.rs".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../rust-engine/Cargo.toml".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../rust-engine/build.rs".to_string()));
    assert!(directives
        .contains(&"cargo:rerun-if-changed=../verification-lib/src/manifest.rs".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../proof_manifest.json".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../bounds_manifest.json".to_string()));
    assert!(!directives
        .contains(&"cargo:rerun-if-changed=../rust-engine/src/math/tests/mod.rs".to_string()));
}
