use super::certificate::*;
use super::*;
#[cfg(feature = "signing")]
use ed25519_dalek::SigningKey;
use sha2::{Digest, Sha256};
#[cfg(feature = "signing")]
use std::fs;

use serde_json::Value;

/// Serializes tests that observe or toggle the global compositeness witness recording
/// flag (`COMPOSITENESS_WITNESS_RECORDING_ENABLED` / `COMPOSITENESS_WITNESS_DISABLE_DEPTH`).
///
/// Tests asserting the value of `is_compositeness_witness_recording_enabled()` acquire an
/// exclusive write lock, while tests that invoke `CompositenessWitnessRecordingGuard::disable()`
/// (directly or via proof-tree builders) acquire a shared read lock so they remain parallel
/// with each other while never overlapping with flag-observing assertions.
pub(crate) static WITNESS_RECORDING_LOCK: std::sync::RwLock<()> = std::sync::RwLock::new(());

fn sample_telemetry(baseline: usize, ps_bound: usize) -> SearchTelemetry {
    crate::lean_ffi::initialize_lean_runtime();
    SearchTelemetry {
        target_min_log10: crate::lean_ffi::get_target_min_log10(),
        target_max_log10: crate::lean_ffi::get_target_max_log10(),
        sieve_limit: 1000,
        max_exponent: 4,
        prefix_stop: 100_000_000_000,
        total_branches_searched: 42,
        abundance_pruned: 10,
        raycast_pruned: 0,
        boundary_pruned: 0,
        phase1_retained: 0,
        phase1_pruned: 0,
        phase1_trial_only: 0,
        phase1_ecm_fallback: 0,
        phase1_execution_time_ms: 0,
        search_space_density: 0.5,
        math_interruptions: 0,
        phase2_execution_time_ms: 1234,
        total_execution_time_ms: 1234,
        explored_ranges: vec![],
        baseline_min_prime_factors: baseline,
        prasad_sunitha_bound: ps_bound,
        trace_hash: "dummy_hash".to_string(),
        sidecar_hash: "dummy_sidecar_hash".to_string(),
        sidecar_resolution_hash: None,
        proof_tree_sha256: None,
        bundle_manifest_sha256: None,
        factorization_depth: crate::lean_ffi::get_pollard_rho_iteration_limit(),
        bounds_exceeded: false,
        verification_profile: None,
    }
}

/// SearchTelemetry must serialise the new baseline_min_prime_factors field.
#[test]
fn test_validate_certificate_readiness_fail_closed() {
    assert!(validate_certificate_readiness(0, false).is_ok());
    assert!(validate_certificate_readiness(1, false).is_err());
    assert!(validate_certificate_readiness(0, true).is_err());
    assert!(validate_certificate_readiness(3, true).is_err());
}

#[test]
fn test_telemetry_serialises_baseline_min_prime_factors() {
    let tel = sample_telemetry(
        7,
        crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
    );
    let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
    assert!(
        json.get("baseline_min_prime_factors").is_some(),
        "JSON must contain 'baseline_min_prime_factors' key"
    );
    assert_eq!(
        json["baseline_min_prime_factors"].as_u64().unwrap(),
        7,
        "baseline_min_prime_factors must serialise as 7"
    );
}

/// SearchTelemetry must serialise the new boundary_pruned field.
#[test]
fn test_telemetry_serialises_boundary_pruned() {
    let mut tel = sample_telemetry(
        7,
        crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
    );
    tel.boundary_pruned = 123;
    let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
    assert!(
        json.get("boundary_pruned").is_some(),
        "JSON must contain 'boundary_pruned' key"
    );
    assert_eq!(
        json["boundary_pruned"].as_u64().unwrap(),
        123,
        "boundary_pruned must serialise as 123"
    );
}

/// SearchTelemetry must serialise the new prasad_sunitha_bound field.
#[test]
fn test_telemetry_serialises_prasad_sunitha_bound() {
    let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
    let tel = sample_telemetry(7, ps_bound as usize);
    let json: Value = serde_json::to_value(&tel).expect("serialisation must succeed");
    assert!(
        json.get("prasad_sunitha_bound").is_some(),
        "JSON must contain 'prasad_sunitha_bound' key"
    );
    assert_eq!(
        json["prasad_sunitha_bound"].as_u64().unwrap(),
        ps_bound,
        "prasad_sunitha_bound must serialise correctly"
    );
}

/// Both new fields must survive a round-trip through JSON deserialisation.
#[test]
fn test_telemetry_new_fields_round_trip() {
    let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
    let tel = sample_telemetry(7, ps_bound as usize);
    let json_str = serde_json::to_string(&tel).expect("serialisation must succeed");
    let decoded: Value = serde_json::from_str(&json_str).expect("deserialisation must succeed");
    assert_eq!(decoded["baseline_min_prime_factors"], 7);
    assert_eq!(decoded["prasad_sunitha_bound"], ps_bound);
}

/// The Prasad-Sunitha bound stored in the telemetry must exceed the baseline.
#[test]
fn test_telemetry_ps_bound_exceeds_baseline() {
    let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
    let tel = sample_telemetry(7, ps_bound as usize);
    assert!(
        tel.prasad_sunitha_bound > tel.baseline_min_prime_factors,
        "prasad_sunitha_bound ({}) must exceed baseline_min_prime_factors ({})",
        tel.prasad_sunitha_bound,
        tel.baseline_min_prime_factors
    );
}

/// Verify neither new field is accidentally zero, which would indicate a
/// failed FFI resolution.
#[test]
fn test_telemetry_new_fields_nonzero() {
    let tel = sample_telemetry(
        7,
        crate::lean_ffi::get_prasad_sunitha_bound() as u64 as usize,
    );
    assert!(
        tel.baseline_min_prime_factors > 0,
        "baseline_min_prime_factors must be > 0"
    );
    assert!(
        tel.prasad_sunitha_bound > 0,
        "prasad_sunitha_bound must be > 0"
    );
}

#[test]
fn test_certificate_verification_mode_serialization() {
    let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound() as u64;
    let tel = sample_telemetry(7, ps_bound as usize);
    let cert_citations = CertificateCitations {
        target_min_log10: None,
        baseline_min_prime_factors: None,
        prasad_sunitha_bound: None,
        euler_ceiling: None,
    };
    let cert = Certificate {
        manifest_hash: "dummy_manifest_hash".to_string(),
        verified_logic_hash: "dummy_logic_hash".to_string(),
        verified_extension_hash: None,
        is_conditional: false,
        conjecture: None,
        telemetry: tel,
        citations: cert_citations,
        signature: "dummy_sig".to_string(),
        public_key: "dummy_pub".to_string(),
        engine_version: "1.0.0".to_string(),
        commit_hash: "dummy_commit".to_string(),
        verification_mode: "pure".to_string(),
        lattice_witnesses: None,
        compositeness_witnesses: None,
        proof_tree_sha256: None,
        bundle_manifest_sha256: None,
    };
    let json_val: serde_json::Value = serde_json::to_value(&cert).unwrap();
    assert_eq!(json_val["verification_mode"], "pure");
}

#[test]
fn test_validate_suffix_bounds_valid() {
    let expected_k0 = 1u128 << 64;
    let expected_k1 = (1u128 << 64) * 3 / 2;
    let valid_seq = vec![expected_k0, expected_k1, expected_k1 + 10, expected_k1 + 20];
    assert!(validate_suffix_bounds_sequence(&valid_seq).is_ok());
}

#[test]
fn test_validate_suffix_bounds_invalid_k0() {
    let invalid_seq = vec![0, 100];
    assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
}

#[test]
fn test_validate_suffix_bounds_invalid_k1() {
    let expected_k0 = 1u128 << 64;
    let invalid_seq = vec![expected_k0, 100];
    assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
}

#[test]
fn test_validate_suffix_bounds_non_monotonic() {
    let expected_k0 = 1u128 << 64;
    let expected_k1 = (1u128 << 64) * 3 / 2;
    let invalid_seq = vec![expected_k0, expected_k1, expected_k1 - 1];
    assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
}

#[test]
fn test_validate_suffix_bounds_empty() {
    let invalid_seq = vec![];
    assert!(validate_suffix_bounds_sequence(&invalid_seq).is_err());
}

#[test]
fn test_validate_suffix_bounds_offset_table_valid_from_ffi() {
    let offset_count = crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_COUNT;
    let offset_len = crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_LEN;
    let rows: Vec<Vec<u128>> = (0..offset_count)
        .map(|off| {
            (0..offset_len)
                .map(|k| crate::lean_ffi::get_static_suffix_bound_from(off as u32, k as u32))
                .collect()
        })
        .collect();
    assert!(validate_suffix_bounds_offset_table(&rows).is_ok());
}

#[test]
fn test_validate_suffix_bounds_offset_table_rejects_violations() {
    let k0 = 1u128 << 64;
    let row0_k1 = (k0 * 3).div_ceil(2);
    let row1_k1 = (k0 * 5).div_ceil(4);

    assert!(validate_suffix_bounds_offset_table(&[]).is_err());
    assert!(validate_suffix_bounds_offset_table(&[vec![]]).is_err());
    // Wrong k0
    assert!(validate_suffix_bounds_offset_table(&[vec![0, row0_k1]]).is_err());
    // Wrong k1
    assert!(validate_suffix_bounds_offset_table(&[vec![k0, row0_k1 + 1]]).is_err());
    // Non-monotonic within row
    assert!(validate_suffix_bounds_offset_table(&[vec![k0, row0_k1, row0_k1 - 1]]).is_err());
    // Cross-row ordering violation (row 1 > row 0 at k=2)
    assert!(validate_suffix_bounds_offset_table(&[
        vec![k0, row0_k1, row0_k1 + 10],
        vec![k0, row1_k1, row0_k1 + 11],
    ])
    .is_err());
}

#[cfg(feature = "signing")]
#[test]
fn test_preflight_signing_key_gating_and_preload() {
    // Standalone & controller without skip_cert require a signing key at startup
    let err = preflight_signing_key(false, "standalone", None, false).unwrap_err();
    assert!(err.contains("no Ed25519 signing key configured"));

    let ctrl_err = preflight_signing_key(false, "controller", None, false).unwrap_err();
    assert!(ctrl_err.contains("no Ed25519 signing key configured"));

    // Worker mode and skip_cert runs do not require a signing key
    assert!(preflight_signing_key(false, "worker", None, false)
        .unwrap()
        .is_none());
    assert!(preflight_signing_key(true, "standalone", None, false)
        .unwrap()
        .is_none());

    // Ephemeral opt-in preloads a valid key at startup
    let ephemeral = preflight_signing_key(false, "standalone", None, true)
        .unwrap()
        .expect("expected preloaded ephemeral signing key");
    assert_eq!(ephemeral.verifying_key().to_bytes().len(), 32);

    // Persistent key file is validated and preloaded at startup
    let seed = [0x24u8; 32];
    let expected_pub = SigningKey::from_bytes(&seed).verifying_key().to_bytes();
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_preflight_signing_key_{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    let key_path = dir.join("key.bin");
    fs::write(&key_path, seed).unwrap();
    let loaded =
        preflight_signing_key(false, "standalone", Some(key_path.to_str().unwrap()), false)
            .unwrap()
            .expect("expected preloaded persistent signing key");
    assert_eq!(loaded.verifying_key().to_bytes(), expected_pub);
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(feature = "signing")]
#[test]
fn test_load_signing_key_fails_closed_when_unconfigured() {
    let err = load_signing_key(None, false).unwrap_err();
    assert!(
        err.contains("no Ed25519 signing key configured"),
        "Unexpected error: {}",
        err
    );
}

#[cfg(feature = "signing")]
#[test]
fn test_load_signing_key_ephemeral_opt_in_succeeds() {
    let key = load_signing_key(None, true).expect("ephemeral opt-in should succeed");
    assert_eq!(key.verifying_key().to_bytes().len(), 32);
}

#[cfg(feature = "signing")]
#[test]
fn test_load_signing_key_raw_and_hex_formats_match_public_key() {
    let seed = [0x42u8; 32];
    let expected_pub = SigningKey::from_bytes(&seed).verifying_key().to_bytes();

    let dir = std::env::temp_dir().join(format!("ualbf_test_signing_key_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let raw_path = dir.join("signing_key.bin");
    fs::write(&raw_path, seed).unwrap();
    let raw_loaded = load_signing_key(Some(raw_path.to_str().unwrap()), false).unwrap();
    assert_eq!(raw_loaded.verifying_key().to_bytes(), expected_pub);

    let hex_path = dir.join("signing_key.hex");
    let hex_content = format!("{}\n", hex::encode(seed));
    fs::write(&hex_path, &hex_content).unwrap();
    let hex_loaded = load_signing_key(Some(hex_path.to_str().unwrap()), false).unwrap();
    assert_eq!(hex_loaded.verifying_key().to_bytes(), expected_pub);

    let bad_path = dir.join("bad_key.txt");
    let secret_sentinel = "super_secret_invalid_material_12345";
    fs::write(&bad_path, secret_sentinel).unwrap();
    let err = load_signing_key(Some(bad_path.to_str().unwrap()), false).unwrap_err();
    assert!(err.contains("invalid Ed25519 signing key format"));
    assert!(
        !err.contains(secret_sentinel),
        "Error message must never leak key material"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(feature = "signing")]
#[test]
fn test_compute_required_trace_hash_fails_when_missing_and_hashes_when_present() {
    let dir = std::env::temp_dir().join(format!("ualbf_test_trace_hash_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let missing_path = dir.join("missing_trace.jsonl");
    let err = compute_required_trace_hash(missing_path.to_str().unwrap()).unwrap_err();
    assert!(err.contains("missing"));

    let trace_path = dir.join("trace.jsonl");
    let line = r#"{"work_unit_id":0,"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","event_kind":"prune","verification_status":"lean: UALBF.Engine.ruleA_safe"}"#;
    fs::write(&trace_path, format!("{}\n", line)).unwrap();

    let digest = compute_required_trace_hash(trace_path.to_str().unwrap()).unwrap();
    assert_eq!(digest.len(), 64);
    let mut hasher = Sha256::new();
    hasher.update(format!("{}\n", line).as_bytes());
    assert_eq!(digest, hex::encode(hasher.finalize()));
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(feature = "signing")]
#[test]
fn test_signed_orchestration_reuses_merged_trace_digest_without_second_canonicalize_pass() {
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_single_pass_signing_{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();

    let u0_path = dir.join("unit_0.jsonl");
    let u1_path = dir.join("unit_1.jsonl");
    let merged_path = dir.join("trace.jsonl");

    fs::write(
        &u1_path,
        "{\"partition\":\"coprime_to_3\",\"work_unit_id\":1,\"step_index\":0,\"reason\":\"target_bound\"}\n",
    )
    .unwrap();
    fs::write(
        &u0_path,
        "{\"partition\":\"divisible_by_3\",\"work_unit_id\":0,\"step_index\":0,\"reason\":\"touchard\"}\n",
    )
    .unwrap();

    crate::trace::reset_canonicalize_pass_count();
    let merged_digest = crate::distributed::merge_committed_traces_with_hash(
        &[
            (1, u1_path.to_str().unwrap().to_string()),
            (0, u0_path.to_str().unwrap().to_string()),
        ],
        merged_path.to_str().unwrap(),
    )
    .unwrap();
    assert_eq!(
        crate::trace::canonicalize_pass_count(),
        1,
        "merge_committed_traces_with_hash must perform exactly one canonicalization pass"
    );

    let signing_digest = crate::orchestration::resolve_signing_trace_hash(
        merged_path.to_str().unwrap(),
        Some(merged_digest.clone()),
    )
    .unwrap();
    assert_eq!(signing_digest, merged_digest);
    assert_eq!(
        crate::trace::canonicalize_pass_count(),
        1,
        "signed orchestration must reuse the merged trace digest without a second canonicalization pass"
    );

    // Confirm on-disk file bytes hash to the exact same digest.
    let disk_digest = hex::encode(Sha256::digest(fs::read(&merged_path).unwrap()));
    assert_eq!(signing_digest, disk_digest);

    // Direct signing path without a precomputed digest falls back to one single-pass canonicalize+hash.
    let direct_digest =
        crate::orchestration::resolve_signing_trace_hash(merged_path.to_str().unwrap(), None)
            .unwrap();
    assert_eq!(direct_digest, merged_digest);
    assert_eq!(
        crate::trace::canonicalize_pass_count(),
        2,
        "direct compute_required_trace_hash fallback should perform exactly one canonicalization pass"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_validate_certificate_eligibility_gating() {
    assert!(
        validate_certificate_eligibility(0, false).is_ok(),
        "Zero math_interruptions and bounds_exceeded=false must be eligible for signing"
    );
    let err_interruptions = validate_certificate_eligibility(1, false).unwrap_err();
    assert!(
        err_interruptions.contains("math_interruptions"),
        "Expected math_interruptions error, got: {}",
        err_interruptions
    );
    let err_bounds = validate_certificate_eligibility(0, true).unwrap_err();
    assert!(
        err_bounds.contains("bounds_exceeded"),
        "Expected bounds_exceeded error, got: {}",
        err_bounds
    );
    assert!(
        validate_certificate_eligibility(2, true).is_err(),
        "Both math_interruptions > 0 and bounds_exceeded=true must block certificate signing"
    );
}

#[test]
fn test_engine_cli_help_and_version() {
    let help_err = EngineCli::try_parse_from(["ualbf_engine", "--help"]).unwrap_err();
    assert_eq!(help_err.kind(), clap::error::ErrorKind::DisplayHelp);

    let short_help = EngineCli::try_parse_from(["ualbf_engine", "-h"]).unwrap_err();
    assert_eq!(short_help.kind(), clap::error::ErrorKind::DisplayHelp);

    let ver_err = EngineCli::try_parse_from(["ualbf_engine", "--version"]).unwrap_err();
    assert_eq!(ver_err.kind(), clap::error::ErrorKind::DisplayVersion);
    assert!(ver_err.to_string().contains("ualbf_engine"));
}

#[test]
fn test_engine_cli_rejects_missing_value_and_unknown_flag() {
    let missing = EngineCli::try_parse_from(["ualbf_engine", "--sieve-limit"]).unwrap_err();
    assert_eq!(missing.kind(), clap::error::ErrorKind::InvalidValue);

    let unknown = EngineCli::try_parse_from(["ualbf_engine", "--unknown-flag"]).unwrap_err();
    assert_eq!(unknown.kind(), clap::error::ErrorKind::UnknownArgument);

    for removed in ["--enable-diagnostics", "--fp-rate"] {
        let err = EngineCli::try_parse_from(["ualbf_engine", removed]).unwrap_err();
        assert_eq!(err.kind(), clap::error::ErrorKind::UnknownArgument);
    }
}

#[test]
fn test_engine_cli_emit_proof_tree_validation() {
    let ok = EngineCli::try_parse_from(["ualbf_engine", "--emit-proof-tree", "1000", "tree.json"])
        .unwrap();
    assert_eq!(
        ok.emit_proof_tree,
        Some(vec!["1000".to_string(), "tree.json".to_string()])
    );

    let too_few =
        EngineCli::try_parse_from(["ualbf_engine", "--emit-proof-tree", "1000"]).unwrap_err();
    assert_eq!(too_few.kind(), clap::error::ErrorKind::WrongNumberOfValues);

    let no_args = EngineCli::try_parse_from(["ualbf_engine", "--emit-proof-tree"]).unwrap_err();
    assert_eq!(no_args.kind(), clap::error::ErrorKind::InvalidValue);

    let conflict = EngineCli::try_parse_from([
        "ualbf_engine",
        "--emit-proof-tree",
        "1000",
        "tree.json",
        "--pure-proofs",
    ])
    .unwrap_err();
    assert_eq!(conflict.kind(), clap::error::ErrorKind::ArgumentConflict);

    let help = <EngineCli as clap::CommandFactory>::command()
        .render_long_help()
        .to_string();
    assert!(help.contains("1000000000000000000"));
    assert!(help.contains("base-10"));
}

#[test]
fn test_parse_proof_tree_bound_accepts_valid_and_rejects_invalid_or_unsafe() {
    assert_eq!(parse_proof_tree_bound("0").unwrap(), 0);
    assert_eq!(parse_proof_tree_bound("1000").unwrap(), 1000);
    assert_eq!(
        parse_proof_tree_bound(&dfs_tree::PROOF_TREE_MAX_BOUND.to_string()).unwrap(),
        dfs_tree::PROOF_TREE_MAX_BOUND
    );

    for invalid in ["", "abc", "-1", "+1000", "1e9", "0x10", "1_000"] {
        let err = parse_proof_tree_bound(invalid).unwrap_err();
        assert!(
            err.contains("base-10") && err.contains("Usage:"),
            "Expected clear message and usage hint for '{}', got: {}",
            invalid,
            err
        );
        assert!(
            !err.contains("invalid digit found in string"),
            "Should not leak raw ParseIntError for '{}': {}",
            invalid,
            err
        );
    }

    let above_max = (dfs_tree::PROOF_TREE_MAX_BOUND + 1).to_string();
    for too_large in [
        above_max.as_str(),
        "10000000000000000000000000000000000000",
        "99999999999999999999999999999999999999999999999999",
    ] {
        let err = parse_proof_tree_bound(too_large).unwrap_err();
        assert!(
            err.contains("exceeds the maximum supported safe bound") && err.contains("Usage:"),
            "Expected safe-ceiling message and usage hint for '{}', got: {}",
            too_large,
            err
        );
    }
}

#[test]
fn test_parse_proof_tree_bundle_bound_uses_caller_flag_and_usage_hint() {
    assert_eq!(
        parse_proof_tree_bundle_bound("10000", "--emit-lean-cert", LEAN_CERT_USAGE_HINT)
            .unwrap()
            .to_string(),
        "10000"
    );

    let lean_invalid =
        parse_proof_tree_bundle_bound("not_a_number", "--emit-lean-cert", LEAN_CERT_USAGE_HINT)
            .unwrap_err();
    assert!(
        lean_invalid.contains("--emit-lean-cert") && lean_invalid.contains(LEAN_CERT_USAGE_HINT),
        "Expected --emit-lean-cert error and usage hint, got: {}",
        lean_invalid
    );
    assert!(
        !lean_invalid.contains("--emit-proof-tree-bundle"),
        "--emit-lean-cert error must not mention --emit-proof-tree-bundle: {}",
        lean_invalid
    );

    let too_large = format!(
        "1{}",
        "0".repeat((dfs_tree::PROOF_TREE_BUNDLE_MAX_LOG10 as usize) + 1)
    );
    let lean_overflow =
        parse_proof_tree_bundle_bound(&too_large, "--emit-lean-cert", LEAN_CERT_USAGE_HINT)
            .unwrap_err();
    assert!(
        lean_overflow.contains("--emit-lean-cert") && lean_overflow.contains(LEAN_CERT_USAGE_HINT),
        "Expected --emit-lean-cert overflow error and usage hint, got: {}",
        lean_overflow
    );
    assert!(
        !lean_overflow.contains("--emit-proof-tree-bundle"),
        "--emit-lean-cert overflow error must not mention --emit-proof-tree-bundle: {}",
        lean_overflow
    );

    let bundle_invalid = parse_proof_tree_bundle_bound(
        "abc",
        "--emit-proof-tree-bundle",
        PROOF_TREE_BUNDLE_USAGE_HINT,
    )
    .unwrap_err();
    assert!(
        bundle_invalid.contains("--emit-proof-tree-bundle")
            && bundle_invalid.contains(PROOF_TREE_BUNDLE_USAGE_HINT),
        "Expected --emit-proof-tree-bundle error and usage hint, got: {}",
        bundle_invalid
    );
}

#[test]
fn test_engine_cli_into_cli_map_and_deprecated_gpu() {
    let cli = EngineCli::try_parse_from([
        "ualbf_engine",
        "--mode",
        "controller",
        "--pure-proofs",
        "--allow-unverified-gpu",
        "--allow-ephemeral-signing-key",
        "--threads",
        "4",
    ])
    .unwrap();
    assert!(cli.allow_unverified_gpu);
    assert_eq!(cli.threads, Some(4));
    let map = cli.into_cli_map();
    assert_eq!(map.get("--mode").map(String::as_str), Some("controller"));
    assert_eq!(map.get("--proof-mode").map(String::as_str), Some("pure"));
    assert_eq!(
        map.get("--allow-ephemeral-signing-key").map(String::as_str),
        Some("true")
    );
    assert_eq!(map.get("--threads").map(String::as_str), Some("4"));
}

#[test]
fn test_compute_sidecar_hash_uses_configured_cli_sidecar_path() {
    let unique = format!(
        "ualbf_sidecar_hash_test_{}_{}.log",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    let custom_path = std::env::temp_dir().join(&unique);
    let payload = b"overflow_entry_1\noverflow_entry_2\n";
    std::fs::write(&custom_path, payload).expect("failed to write temp sidecar log");

    let config = policy::parse_config_from(
        vec![
            "ualbf_engine".to_string(),
            format!("--sidecar-path={}", custom_path.display()),
        ],
        vec![(
            "UALBF_SIDECAR_PATH".to_string(),
            "/tmp/ignored_env_sidecar.log".to_string(),
        )],
    )
    .unwrap();
    assert_eq!(config.sidecar_path, custom_path.display().to_string());

    let actual_hash = compute_sidecar_hash(&config.sidecar_path);
    let mut expected_hasher = Sha256::new();
    expected_hasher.update(payload);
    let expected_hash = hex::encode(expected_hasher.finalize());

    let _ = std::fs::remove_file(&custom_path);
    assert_eq!(actual_hash, expected_hash);
}
