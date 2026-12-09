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
            "raycast": { "gpu_threshold": 1000, "chunk_size": 10000, "is_axiomatic": false },
            "prime_split_threshold": { "value": 61, "is_axiomatic": false, "citation": null }
        },
        "euler_ceiling": { "num": 20442, "den": 10000, "is_axiomatic": false, "citation": null },
        "overflow_threshold": { "num": 2, "den": 1, "is_axiomatic": false },
        "conjectural_bounds": null
    }"#
}

fn sample_valid_proof_manifest_json(bounds_hash: &str) -> String {
    let fns = [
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

    let mut thms_json = Vec::new();
    let mut bindings_json = Vec::new();

    for fn_name in fns {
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
// Source Cleaning, Brace Counting & Verus Hash Computation Unit Tests
// =========================================================================

#[test]
fn test_clean_source_comments_and_strings() {
    let code = r#"
        // This is a line comment with { braces }
        /* This is a block
           comment with { braces } */
        let str = "string with { braces } // and comment markers";
        let ch = '{';
        pub fn foo() {}
    "#;
    let cleaned = clean_source(code);
    assert!(!cleaned.contains("This is a line comment"));
    assert!(!cleaned.contains("This is a block"));
    assert!(cleaned.contains(r#""string with { braces } // and comment markers""#));
    assert!(cleaned.contains("'{'"));
    assert!(cleaned.contains("pub fn foo() {}"));
}

#[test]
fn test_count_non_literal_braces() {
    let line1 = r#"let s = "{ }"; let c = '{'; if true { return; }"#;
    let (open, close) = count_non_literal_braces(line1);
    assert_eq!(open, 1);
    assert_eq!(close, 1);

    let line2 = r#"pub open spec fn test_fn(x: u32) -> bool {"#;
    let (open2, close2) = count_non_literal_braces(line2);
    assert_eq!(open2, 1);
    assert_eq!(close2, 0);
}

// =========================================================================
// Constant & Spec Equivalence and Hash Synchronization Tests
// =========================================================================

#[test]
fn test_validate_constant_spec_equivalence_success() {
    let constants = r#"
        pub const PRIME_SPLIT_THRESHOLD: u64 = 61;
        pub const PRASAD_SUNITHA_PROOF_BOUND: u64 = 15;
        pub const PRASAD_SUNITHA_BOUND_NO_3_5: u64 = 15;
        pub const DIV_5_COPRIME_3_PROOF_BOUND: u64 = 11;
        pub const DIV_5_COPRIME_3_BOUND: u64 = 11;
        pub const BASELINE_MIN_PRIME_FACTORS: u64 = 7;
        pub const EULER_CEILING_NUM: u64 = 20442;
        pub const EULER_CEILING_DEN: u64 = 10000;
        pub const TARGET_MIN_LOG10: u32 = 35;
        pub const TARGET_MAX_LOG10: u32 = 37;
        pub const SIEVE_LIMIT: usize = 250000;
        pub const TRIAL_DIVISION_LIMIT: usize = 10000000;
        pub const MAX_EXPONENT: u32 = 4;
        pub const PREFIX_STOP_THRESHOLD: u64 = 10000;
        pub const POLLARD_RHO_ITERATION_LIMIT: u32 = 1000;
        pub const POLLARD_RHO_BATCH_SIZE: u32 = 100;
        pub const OVERFLOW_THRESHOLD_NUM: u64 = 2;
        pub const OVERFLOW_THRESHOLD_DEN: u64 = 1;
        pub const RAYCAST_GPU_THRESHOLD: usize = 1000;
        pub const RAYCAST_CHUNK_SIZE: usize = 10000;
        pub const CONJECTURAL_ACTIVE: bool = false;
        pub const CONJECTURAL_MAX_LOG10_CEILING: u32 = 37;
    "#;

    let specs = r#"
        pub open spec fn lean_prime_split_threshold() -> u64 { 61 }
        pub open spec fn lean_prasad_sunitha_bound() -> u64 { 15 }
        pub open spec fn lean_prasad_sunitha_combined() -> u64 { 15 }
        pub open spec fn lean_div_5_coprime_3_bound() -> u64 { 11 }
        pub open spec fn lean_div_5_coprime_3_combined() -> u64 { 11 }
        pub open spec fn lean_hagis1982_combined() -> u64 { 7 }
        pub open spec fn lean_qpn_totient_bound_num() -> u64 { 20442 }
        pub open spec fn lean_qpn_totient_bound_den() -> u64 { 10000 }
        pub open spec fn lean_target_min_log10() -> u32 { 35 }
        pub open spec fn lean_target_max_log10() -> u32 { 37 }
        pub open spec fn lean_sieve_limit() -> usize { 250000 }
        pub open spec fn lean_trial_division_limit() -> usize { 10000000 }
        pub open spec fn lean_max_exponent() -> u32 { 4 }
        pub open spec fn lean_prefix_stop_threshold() -> u64 { 10000 }
        pub open spec fn lean_pollard_rho_iteration_limit() -> u32 { 1000 }
        pub open spec fn lean_pollard_rho_batch_size() -> u32 { 100 }
        pub open spec fn lean_overflow_threshold_num() -> u64 { 2 }
        pub open spec fn lean_overflow_threshold_den() -> u64 { 1 }
        pub open spec fn lean_raycast_gpu_threshold() -> usize { 1000 }
        pub open spec fn lean_raycast_chunk_size() -> usize { 10000 }
        pub open spec fn lean_conjectural_active() -> bool { false }
        pub open spec fn lean_conjectural_max_log10_ceiling() -> u32 { 37 }
    "#;

    assert!(validate_constant_spec_equivalence(constants, specs).is_ok());
}

#[test]
fn test_validate_constant_spec_equivalence_mismatch() {
    let constants = r#"
        pub const PRIME_SPLIT_THRESHOLD: u64 = 60;
    "#;
    let specs = r#"
        pub open spec fn lean_prime_split_threshold() -> u64 { 61 }
    "#;
    let err = validate_constant_spec_equivalence(constants, specs)
        .expect_err("Should fail when split threshold constant != spec");
    assert!(err.contains(
        "PRIME_SPLIT_THRESHOLD' (60) does not equal the baseline Lean split threshold (61)"
    ));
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

    // Ensure ualbf_mod_inverse_opt is declared extern (not a stub body), returned Lean objects
    // are released with lean_dec(opt), and the legacy 9-call limb exports are no longer used.
    let cleaned = clean_source(&content);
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

        let (open, close) = count_non_literal_braces(line);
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
    assert!(directives.contains(&"cargo:rerun-if-changed=../proof_manifest.json".to_string()));
    assert!(directives.contains(&"cargo:rerun-if-changed=../bounds_manifest.json".to_string()));
    assert!(!directives
        .contains(&"cargo:rerun-if-changed=../rust-engine/src/math/tests/mod.rs".to_string()));
}
