use crate::certificate::validate_telemetry_numbers;
#[cfg(feature = "signing")]
use crate::certificate::{verify_certificate_core, CertificateValidationError};
use crate::*;

#[test]
fn test_strip_comments_simple() {
    let code = "fn main() {\n  // comment here\n  let x = 1; /* block comment */\n}";
    let cleaned = clean_source(code);
    assert!(!cleaned.contains("comment here"));
    assert!(!cleaned.contains("block comment"));
    assert!(cleaned.contains("fn main() {"));
    assert!(cleaned.contains("let x = 1;"));
}

#[test]
fn test_clean_source_nested_comments_and_literals() {
    let code = r#"
        // Line comment with { braces }
        /* Outer comment
           /* Nested comment */
        */
        let s = "String with // not a comment and /* block */";
        let c = '/';
    "#;
    let cleaned = clean_source(code);
    assert!(!cleaned.contains("Line comment"));
    assert!(!cleaned.contains("Outer comment"));
    assert!(!cleaned.contains("Nested comment"));
    assert!(cleaned.contains(r#"let s = "String with // not a comment and /* block */";"#));
    assert!(cleaned.contains("let c = '/';"));
}

#[test]
fn test_path_continuity_contiguous() {
    let input = r#"[
        {"start_bound": [], "end_bound": [10]},
        {"start_bound": [10], "end_bound": [20]},
        {"start_bound": [20], "end_bound": []}
    ]"#;
    let res_json = compute_path_continuity(input).expect("Should parse");
    let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
    assert!(res.is_continuous);
    assert!(res.gaps.is_empty());
}

#[test]
fn test_path_continuity_out_of_order() {
    let input = r#"[
        {"start_bound": [10], "end_bound": [20]},
        {"start_bound": [], "end_bound": [10]},
        {"start_bound": [20], "end_bound": []}
    ]"#;
    let res_json = compute_path_continuity(input).expect("Should parse");
    let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
    assert!(res.is_continuous);
    assert!(res.gaps.is_empty());
}

#[test]
fn test_path_continuity_overlapping() {
    let input = r#"[
        {"start_bound": [], "end_bound": [15]},
        {"start_bound": [10], "end_bound": []}
    ]"#;
    let res_json = compute_path_continuity(input).expect("Should parse");
    let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
    assert!(!res.is_continuous);
}

#[test]
fn test_path_continuity_gap_recovery() {
    // Gap in middle
    let input_mid_gap = r#"[
        {"start_bound": [], "end_bound": [10]},
        {"start_bound": [15], "end_bound": []}
    ]"#;
    let res_json = compute_path_continuity(input_mid_gap).expect("Should parse");
    let res: ContinuityResult = serde_json::from_str(&res_json).unwrap();
    assert!(!res.is_continuous);
    assert_eq!(res.gaps.len(), 1);
    assert_eq!(res.gaps[0].start_bound, vec![10]);
    assert_eq!(res.gaps[0].end_bound, vec![15]);

    // Empty input
    let empty_json = compute_path_continuity("[]").expect("Should parse");
    let res_empty: ContinuityResult = serde_json::from_str(&empty_json).unwrap();
    assert!(!res_empty.is_continuous);
    assert_eq!(res_empty.gaps.len(), 1);
}

#[test]
fn test_path_continuity_rejects_math_interruptions() {
    let input_with_interruptions = r#"[
        {"start_bound": [], "end_bound": [10], "math_interruptions": 1}
    ]"#;
    let res = compute_path_continuity(input_with_interruptions);
    assert!(res.is_err());
    assert!(res.unwrap_err().contains("non-zero math_interruptions"));
}

#[test]
fn test_path_continuity_dual_mod3_partitions() {
    let both_complete = r#"[
        {"partition": "divisible_by_3", "start_bound": [], "end_bound": [3, 5]},
        {"partition": "divisible_by_3", "start_bound": [3, 5], "end_bound": []},
        {"partition": "coprime_to_3", "start_bound": [], "end_bound": [5, 7]},
        {"partition": "coprime_to_3", "start_bound": [5, 7], "end_bound": []}
    ]"#;
    let res_ok: ContinuityResult =
        serde_json::from_str(&compute_path_continuity(both_complete).unwrap()).unwrap();
    assert!(res_ok.is_continuous);
    assert!(res_ok.gaps.is_empty());

    // Single partition only -> must fail with gap for missing partition
    let only_div3 = r#"[
        {"partition": "divisible_by_3", "start_bound": [], "end_bound": []}
    ]"#;
    let res_missing: ContinuityResult =
        serde_json::from_str(&compute_path_continuity(only_div3).unwrap()).unwrap();
    assert!(!res_missing.is_continuous);
    assert_eq!(res_missing.gaps.len(), 1);
    assert_eq!(
        res_missing.gaps[0].partition.as_deref(),
        Some("coprime_to_3")
    );

    // Unknown partition -> error
    let unknown = r#"[
        {"partition": "mod_7", "start_bound": [], "end_bound": []}
    ]"#;
    assert!(compute_path_continuity(unknown).is_err());
}

#[test]
fn test_validate_telemetry_numbers_valid() {
    let v1 = serde_json::json!(100);
    let v2 = serde_json::json!(-500);
    let v3 = serde_json::json!(9223372036854775807u64);
    let v4 = serde_json::json!({"branches": 1000, "depths": [1, 2, 3]});
    assert!(validate_telemetry_numbers(&v1).is_ok());
    assert!(validate_telemetry_numbers(&v2).is_ok());
    assert!(validate_telemetry_numbers(&v3).is_ok());
    assert!(validate_telemetry_numbers(&v4).is_ok());
}

#[test]
fn test_validate_telemetry_numbers_exceeds_limits() {
    // Number exceeding 64-bit integer limits
    let v_huge = serde_json::json!(1e25);
    assert!(validate_telemetry_numbers(&v_huge).is_err());
}

fn create_minimal_tcb_fixture(root: &std::path::Path) {
    let files = [
        "bounds_manifest.json",
        "proof_manifest.json",
        "rust-engine/Cargo.toml",
        "rust-engine/build.rs",
        "rust-engine/build/bounds.rs",
        "rust-engine/src/backbone.rs",
        "rust-engine/src/biguint_verify.rs",
        "rust-engine/src/pruning_dispatch.rs",
        "rust-engine/src/dfs_tree.rs",
        "rust-engine/src/lattice.rs",
        "rust-engine/src/math/factorization.rs",
        "rust-engine/src/math/modular.rs",
        "rust-engine/src/math/tests/mod.rs",
        "rust-engine/src/obstruction.rs",
        "rust-engine/src/raycast.rs",
        "rust-engine/src/sidecar_resolver.rs",
        "rust-engine/src/universal_bounds.rs",
        "rust-engine/ualbf-macros/src/lib.rs",
        "verification-lib/src/manifest.rs",
    ];
    for rel in files {
        let path = root.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        let content = if rel == "proof_manifest.json" {
            "{\n  \"theorems\": [],\n  \"proof_files\": [],\n  \"bounds_manifest_hash\": \"0000000000000000000000000000000000000000000000000000000000000000\"\n}\n"
        } else {
            "// baseline fixture content\n"
        };
        std::fs::write(&path, content).unwrap();
    }
}

#[test]
fn test_hash_tcb_runtime() {
    let temp_dir = std::env::temp_dir().join(format!("ualbf_tcb_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&temp_dir);
    create_minimal_tcb_fixture(&temp_dir);

    let discovery = discover_core_tcb_files(&temp_dir).expect("discovery should succeed");
    assert!(discovery
        .files
        .contains(&"rust-engine/src/biguint_verify.rs".to_string()));
    assert!(discovery
        .files
        .contains(&"rust-engine/src/sidecar_resolver.rs".to_string()));
    assert!(discovery
        .files
        .contains(&"rust-engine/ualbf-macros/src/lib.rs".to_string()));
    assert!(discovery
        .files
        .contains(&"rust-engine/build/bounds.rs".to_string()));
    assert!(discovery
        .files
        .contains(&"verification-lib/src/manifest.rs".to_string()));
    assert!(!discovery
        .files
        .contains(&"rust-engine/src/math/tests/mod.rs".to_string()));

    let hash = compute_verified_core_hash_runtime(&temp_dir).unwrap();
    assert_eq!(hash.len(), 64);

    let digests = compute_core_tcb_file_digests(&temp_dir).unwrap();
    assert!(!digests.iter().any(|d| d.file == "proof_manifest.json"));
    assert!(digests
        .iter()
        .any(|d| d.file == "rust-engine/ualbf-macros/src/lib.rs"));

    let hash_ext_res = compute_verified_extension_hash_runtime(&temp_dir);
    assert!(hash_ext_res.is_ok());

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn test_single_byte_edit_changes_core_tcb_hash_for_all_critical_modules() {
    let temp_dir =
        std::env::temp_dir().join(format!("ualbf_tcb_sensitivity_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&temp_dir);
    create_minimal_tcb_fixture(&temp_dir);

    let baseline = compute_verified_core_hash_runtime(&temp_dir).unwrap();

    let critical_modules = [
        "rust-engine/build/bounds.rs",
        "rust-engine/src/obstruction.rs",
        "rust-engine/src/raycast.rs",
        "rust-engine/src/backbone.rs",
        "rust-engine/src/math/factorization.rs",
        "rust-engine/src/math/modular.rs",
        "rust-engine/src/universal_bounds.rs",
        "rust-engine/src/pruning_dispatch.rs",
        "rust-engine/src/lattice.rs",
        "rust-engine/ualbf-macros/src/lib.rs",
        "verification-lib/src/manifest.rs",
    ];

    for rel in critical_modules {
        let path = temp_dir.join(rel);
        let orig = std::fs::read(&path).unwrap();
        let mut modified = orig.clone();
        modified.push(b' ');
        std::fs::write(&path, &modified).unwrap();

        let mutated = compute_verified_core_hash_runtime(&temp_dir).unwrap();
        assert_ne!(
            baseline, mutated,
            "Single-byte edit in {} must change compute_verified_core_hash_runtime",
            rel
        );

        std::fs::write(&path, &orig).unwrap();
        assert_eq!(
            baseline,
            compute_verified_core_hash_runtime(&temp_dir).unwrap()
        );
    }

    // Editing an explicitly excluded test-only file must NOT change the core TCB hash
    let excluded_path = temp_dir.join("rust-engine/src/math/tests/mod.rs");
    std::fs::write(&excluded_path, b"// edited test-only file\n").unwrap();
    assert_eq!(
        baseline,
        compute_verified_core_hash_runtime(&temp_dir).unwrap()
    );

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn test_tcb_length_prefixed_framing_prevents_boundary_collision() {
    let dir_a = std::env::temp_dir().join(format!("ualbf_tcb_framing_a_{}", std::process::id()));
    let dir_b = std::env::temp_dir().join(format!("ualbf_tcb_framing_b_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir_a);
    let _ = std::fs::remove_dir_all(&dir_b);
    create_minimal_tcb_fixture(&dir_a);
    create_minimal_tcb_fixture(&dir_b);

    // Same concatenated bytes ("ab" + "c" == "a" + "bc"), different file boundaries
    std::fs::write(dir_a.join("rust-engine/src/backbone.rs"), b"ab").unwrap();
    std::fs::write(dir_a.join("rust-engine/src/pruning_dispatch.rs"), b"c").unwrap();

    std::fs::write(dir_b.join("rust-engine/src/backbone.rs"), b"a").unwrap();
    std::fs::write(dir_b.join("rust-engine/src/pruning_dispatch.rs"), b"bc").unwrap();

    let hash_a = compute_verified_core_hash_runtime(&dir_a).unwrap();
    let hash_b = compute_verified_core_hash_runtime(&dir_b).unwrap();
    assert_ne!(hash_a, hash_b);

    let _ = std::fs::remove_dir_all(&dir_a);
    let _ = std::fs::remove_dir_all(&dir_b);
}

#[cfg(feature = "signing")]
#[test]
fn test_rust_free_string_and_sha256() {
    let temp_path = std::env::temp_dir().join("test_sha256_file.txt");
    let _ = std::fs::write(&temp_path, b"hello world");

    let c_path = std::ffi::CString::new(temp_path.to_str().unwrap()).unwrap();
    let ptr = rust_sha256_file(c_path.as_ptr());
    assert!(!ptr.is_null());

    let c_str = unsafe { std::ffi::CStr::from_ptr(ptr) };
    assert_eq!(
        c_str.to_str().unwrap(),
        "b94d27b9934d3e08a52e52d7da7dabfac484efe37a5380ee9088f7ace2efcde9"
    );

    // Safe free pointer
    rust_free_string(ptr);

    // Safe free null pointer
    rust_free_string(std::ptr::null_mut());

    let _ = std::fs::remove_file(&temp_path);
}

#[cfg(feature = "signing")]
#[test]
fn test_rust_sha256_file_non_null_terminated() {
    let no_null_path = vec![b'a'; MAX_PATH_LEN];
    let ptr = rust_sha256_file(no_null_path.as_ptr() as *const std::ffi::c_char);
    assert!(ptr.is_null());
}

#[cfg(feature = "signing")]
#[test]
fn test_verify_certificate_non_null_terminated() {
    let no_null_json = vec![b'{'; MAX_CERT_JSON_LEN];
    let valid_key = b"pubkey\0";
    let mut is_valid = true;
    let mut err_buf = [0i8; 256];

    let res = verify_certificate(
        no_null_json.as_ptr() as *const std::ffi::c_char,
        valid_key.as_ptr() as *const std::ffi::c_char,
        &mut is_valid,
        err_buf.as_mut_ptr(),
        256,
    );
    assert!(res.is_null());
    assert!(!is_valid);

    let valid_json = b"{}\0";
    let no_null_key = vec![b'k'; MAX_PUB_KEY_LEN];
    let res2 = verify_certificate(
        valid_json.as_ptr() as *const std::ffi::c_char,
        no_null_key.as_ptr() as *const std::ffi::c_char,
        &mut is_valid,
        err_buf.as_mut_ptr(),
        256,
    );
    assert!(res2.is_null());
    assert!(!is_valid);
}

#[test]
fn test_proof_manifest_hashed_raw_byte_for_byte() {
    let temp_dir = std::env::temp_dir().join(format!(
        "ualbf_tcb_raw_manifest_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&temp_dir);
    create_minimal_tcb_fixture(&temp_dir);

    let baseline = compute_verified_core_hash_runtime(&temp_dir).unwrap();

    // Even a change on a line containing "verified_logic_hash" must change the digest
    // because proof_manifest.json is hashed raw byte-for-byte without normalization.
    let manifest_path = temp_dir.join("proof_manifest.json");
    std::fs::write(
        &manifest_path,
        "{\n  \"verified_logic_hash\": \"1111111111111111111111111111111111111111111111111111111111111111\"\n}\n",
    )
    .unwrap();
    let hash_a = compute_verified_core_hash_runtime(&temp_dir).unwrap();
    assert_ne!(baseline, hash_a);

    std::fs::write(
        &manifest_path,
        "{\n  \"verified_logic_hash\": \"2222222222222222222222222222222222222222222222222222222222222222\"\n}\n",
    )
    .unwrap();
    let hash_b = compute_verified_core_hash_runtime(&temp_dir).unwrap();
    assert_ne!(hash_a, hash_b);

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[cfg(feature = "signing")]
#[test]
fn test_verify_certificate_core_and_ffi_upfront_checks_and_valid_flow() {
    use ed25519_dalek::{Signer, SigningKey};
    use sha2::{Digest, Sha256};

    // 1. Upfront empty field checks before runtime manifest or signature verification
    let base_telemetry = serde_json::json!({
        "total_branches_searched": 42,
        "target_min_log10": 35,
        "target_max_log10": 37,
        "trace_hash": "",
        "factorization_depth": 0,
        "math_interruptions": 0
    });

    let empty_manifest_cert = serde_json::json!({
        "manifest_hash": "",
        "verified_logic_hash": "abcd",
        "public_key": "00",
        "signature": "00",
        "telemetry": base_telemetry
    })
    .to_string();
    let err = verify_certificate_core(&empty_manifest_cert, "00", None).unwrap_err();
    assert!(matches!(err, CertificateValidationError::Input(_)));
    assert_eq!(err.message(), "Missing manifest_hash");

    let empty_pubkey_cert = serde_json::json!({
        "manifest_hash": "abcd",
        "verified_logic_hash": "abcd",
        "public_key": "",
        "signature": "00",
        "telemetry": base_telemetry
    })
    .to_string();
    let err = verify_certificate_core(&empty_pubkey_cert, "", None).unwrap_err();
    assert!(matches!(err, CertificateValidationError::Input(_)));
    assert_eq!(err.message(), "Missing public_key");

    let empty_sig_cert = serde_json::json!({
        "manifest_hash": "abcd",
        "verified_logic_hash": "abcd",
        "public_key": "00",
        "signature": "",
        "telemetry": base_telemetry
    })
    .to_string();
    let err = verify_certificate_core(&empty_sig_cert, "00", None).unwrap_err();
    assert!(matches!(err, CertificateValidationError::Input(_)));
    assert_eq!(err.message(), "Missing signature");

    // Verify C FFI also reports upfront empty-field error before signature verification
    let c_empty_sig = std::ffi::CString::new(empty_sig_cert).unwrap();
    let c_pub_dummy = std::ffi::CString::new("00").unwrap();
    let mut is_valid = true;
    let mut out_buf = [0i8; 256];
    let ptr = verify_certificate(
        c_empty_sig.as_ptr(),
        c_pub_dummy.as_ptr(),
        &mut is_valid,
        out_buf.as_mut_ptr(),
        out_buf.len(),
    );
    assert!(ptr.is_null());
    assert!(!is_valid);
    let ffi_err = unsafe { std::ffi::CStr::from_ptr(out_buf.as_ptr()) }
        .to_str()
        .unwrap();
    assert_eq!(ffi_err, "Missing signature");

    // 2. End-to-end valid certificate via both verify_certificate_core and C FFI
    let temp_manifest = std::env::temp_dir().join("ualbf_verify_cert_core_test_manifest.json");
    let manifest_content = br#"{"theorems":[],"proof_files":[]}"#;
    std::fs::write(&temp_manifest, manifest_content).unwrap();
    let manifest_hash = hex::encode(Sha256::digest(manifest_content));

    let prev_env = std::env::var("UALBF_PROOF_MANIFEST").ok();
    std::env::set_var("UALBF_PROOF_MANIFEST", &temp_manifest);

    let signing_key = SigningKey::from_bytes(&[7u8; 32]);
    let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
    let verified_logic_hash = "deadbeef";
    let payload = format_payload(
        &manifest_hash,
        verified_logic_hash,
        None,
        42,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(0),
        None,
        None,
        None,
        None,
    );
    let sig_hex = hex::encode(signing_key.sign(payload.as_bytes()).to_bytes());
    let valid_cert_json = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": sig_hex,
        "telemetry": base_telemetry
    })
    .to_string();

    let verified = verify_certificate_core(&valid_cert_json, &pub_hex, None)
        .expect("Valid signed certificate should pass core validator");
    assert_eq!(verified.manifest_hash, manifest_hash);

    let c_valid_json = std::ffi::CString::new(valid_cert_json).unwrap();
    let c_pub_hex = std::ffi::CString::new(pub_hex).unwrap();
    let mut ffi_valid = false;
    let mut hash_buf = [0i8; 256];
    let cert_ptr = verify_certificate(
        c_valid_json.as_ptr(),
        c_pub_hex.as_ptr(),
        &mut ffi_valid,
        hash_buf.as_mut_ptr(),
        hash_buf.len(),
    );
    assert!(!cert_ptr.is_null());
    assert!(ffi_valid);
    let out_hash = unsafe { std::ffi::CStr::from_ptr(hash_buf.as_ptr()) }
        .to_str()
        .unwrap();
    assert_eq!(out_hash, manifest_hash);
    free_certificate(cert_ptr);

    match prev_env {
        Some(v) => std::env::set_var("UALBF_PROOF_MANIFEST", v),
        None => std::env::remove_var("UALBF_PROOF_MANIFEST"),
    }
    let _ = std::fs::remove_file(&temp_manifest);
}

#[cfg(feature = "signing")]
#[test]
fn test_verify_certificate_core_rejects_bounds_exceeded_and_binds_fields() {
    use ed25519_dalek::{Signer, SigningKey};

    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let discovery = discover_core_tcb_files(&repo_root).unwrap();
    assert!(discovery
        .files
        .contains(&"rust-engine/src/biguint_verify.rs".to_string()));
    assert!(discovery
        .files
        .contains(&"rust-engine/src/sidecar_resolver.rs".to_string()));

    let manifest_hash = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

    let signing_key = SigningKey::from_bytes(&[9u8; 32]);
    let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
    let sidecar_hash = "ab".repeat(32);

    // 1. bounds_exceeded = true must be rejected even with valid signature
    let bad_payload = format_payload(
        manifest_hash,
        "logic_hash",
        None,
        10,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(&sidecar_hash),
        Some(0),
        Some(true),
        None,
        None,
        None,
    );
    let bad_sig = hex::encode(signing_key.sign(bad_payload.as_bytes()).to_bytes());
    let bad_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": "logic_hash",
        "public_key": pub_hex,
        "signature": bad_sig,
        "telemetry": {
            "total_branches_searched": 10,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "sidecar_hash": sidecar_hash,
            "math_interruptions": 0,
            "bounds_exceeded": true
        }
    })
    .to_string();
    let err = verify_certificate_core(&bad_cert, &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(err.message().contains("bounds_exceeded"));

    // 2. Valid certificate with math_interruptions = 0, bounds_exceeded = false, sidecar_hash & sidecar_resolution_hash bound
    let sidecar_resolution_hash = "ef".repeat(32);
    let good_payload = format_payload(
        manifest_hash,
        "logic_hash",
        None,
        10,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(&sidecar_hash),
        Some(0),
        Some(false),
        Some(&sidecar_resolution_hash),
        None,
        None,
    );
    assert!(good_payload.contains("\"math_interruptions\":0"));
    assert!(good_payload.contains("\"bounds_exceeded\":false"));
    assert!(good_payload.contains(&sidecar_hash));
    assert!(good_payload.contains(&sidecar_resolution_hash));

    let good_sig = hex::encode(signing_key.sign(good_payload.as_bytes()).to_bytes());
    let good_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": "logic_hash",
        "public_key": pub_hex,
        "signature": good_sig,
        "telemetry": {
            "total_branches_searched": 10,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "sidecar_hash": sidecar_hash,
            "sidecar_resolution_hash": sidecar_resolution_hash,
            "math_interruptions": 0,
            "bounds_exceeded": false
        }
    })
    .to_string();
    assert!(verify_certificate_core(&good_cert, &pub_hex, Some(manifest_hash)).is_ok());

    // 3. Tampering sidecar_hash or sidecar_resolution_hash invalidates signature
    let tampered_cert = good_cert.replace(&sidecar_hash, &"cd".repeat(32));
    let tamper_err =
        verify_certificate_core(&tampered_cert, &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(tamper_err
        .message()
        .contains("Invalid cryptographic signature"));
    let tampered_res_cert = good_cert.replace(&sidecar_resolution_hash, &"12".repeat(32));
    let tamper_res_err =
        verify_certificate_core(&tampered_res_cert, &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(tamper_res_err
        .message()
        .contains("Invalid cryptographic signature"));

    // 4. Non-empty sidecar_hash without sidecar_resolution_hash must be rejected
    let missing_res_payload = format_payload(
        manifest_hash,
        "logic_hash",
        None,
        10,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(&sidecar_hash),
        Some(0),
        Some(false),
        None,
        None,
        None,
    );
    let missing_res_sig = hex::encode(signing_key.sign(missing_res_payload.as_bytes()).to_bytes());
    let missing_res_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": "logic_hash",
        "public_key": pub_hex,
        "signature": missing_res_sig,
        "telemetry": {
            "total_branches_searched": 10,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "sidecar_hash": sidecar_hash,
            "math_interruptions": 0,
            "bounds_exceeded": false
        }
    })
    .to_string();
    let missing_res_err =
        verify_certificate_core(&missing_res_cert, &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(missing_res_err
        .message()
        .contains("sidecar_resolution_hash"));

    // 5. Empty sidecar digest (SHA-256 of "") without sidecar_resolution_hash remains valid
    let empty_sidecar_hash = crate::certificate::EMPTY_SIDECAR_SHA256;
    let empty_sc_payload = format_payload(
        manifest_hash,
        "logic_hash",
        None,
        10,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(empty_sidecar_hash),
        Some(0),
        Some(false),
        None,
        None,
        None,
    );
    let empty_sc_sig = hex::encode(signing_key.sign(empty_sc_payload.as_bytes()).to_bytes());
    let empty_sc_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": "logic_hash",
        "public_key": pub_hex,
        "signature": empty_sc_sig,
        "telemetry": {
            "total_branches_searched": 10,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "sidecar_hash": empty_sidecar_hash,
            "math_interruptions": 0,
            "bounds_exceeded": false
        }
    })
    .to_string();
    assert!(verify_certificate_core(&empty_sc_cert, &pub_hex, Some(manifest_hash)).is_ok());
}

#[cfg(feature = "signing")]
#[test]
fn test_verify_certificate_core_with_expected_manifest_hash_skips_disk_read() {
    use ed25519_dalek::{Signer, SigningKey};

    let base_telemetry = serde_json::json!({
        "total_branches_searched": 42,
        "target_min_log10": 35,
        "target_max_log10": 37,
        "trace_hash": "",
        "factorization_depth": 0,
        "math_interruptions": 0
    });

    let manifest_hash = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let verified_logic_hash = "deadbeef";
    let signing_key = SigningKey::from_bytes(&[9u8; 32]);
    let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
    let payload = format_payload(
        manifest_hash,
        verified_logic_hash,
        None,
        42,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(0),
        None,
        None,
        None,
        None,
    );
    let sig_hex = hex::encode(signing_key.sign(payload.as_bytes()).to_bytes());
    let valid_cert_json = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": sig_hex,
        "telemetry": base_telemetry
    })
    .to_string();

    // manifest_hash is synthetic and matches no file on disk; succeeding with Some(...)
    // proves verify_certificate_core uses the pre-verified digest instead of reading disk.
    let verified = verify_certificate_core(&valid_cert_json, &pub_hex, Some(manifest_hash))
        .expect("Pre-verified manifest digest should bypass runtime disk read");
    assert_eq!(verified.manifest_hash, manifest_hash);

    let err = verify_certificate_core(&valid_cert_json, &pub_hex, Some("wrong_manifest_hash"))
        .unwrap_err();
    assert!(matches!(err, CertificateValidationError::Runtime(_)));
    assert_eq!(
        err.message(),
        "Manifest hash mismatch in core verification engine!"
    );
}

#[cfg(feature = "signing")]
#[test]
fn test_verify_certificate_core_binds_is_synthetic() {
    use crate::certificate::format_payload_with_synthetic;
    use ed25519_dalek::{Signer, SigningKey};

    let manifest_hash = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let verified_logic_hash = "deadbeef";
    let signing_key = SigningKey::from_bytes(&[11u8; 32]);
    let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
    let payload = format_payload_with_synthetic(
        manifest_hash,
        verified_logic_hash,
        None,
        1000,
        37,
        43,
        "",
        0,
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
        None,
        None,
        Some(true),
    );
    assert!(payload.contains("\"is_synthetic\":true"));
    let sig_hex = hex::encode(signing_key.sign(payload.as_bytes()).to_bytes());

    let synthetic_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": sig_hex,
        "is_synthetic": true,
        "telemetry": {
            "total_branches_searched": 1000,
            "target_min_log10": 37,
            "target_max_log10": 43,
            "trace_hash": "",
            "factorization_depth": 0
        }
    });
    assert!(
        verify_certificate_core(&synthetic_cert.to_string(), &pub_hex, Some(manifest_hash)).is_ok()
    );

    // Stripping is_synthetic must invalidate the signature
    let mut stripped = synthetic_cert.clone();
    stripped.as_object_mut().unwrap().remove("is_synthetic");
    let stripped_err =
        verify_certificate_core(&stripped.to_string(), &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(stripped_err
        .message()
        .contains("Invalid cryptographic signature"));

    // Flipping is_synthetic to false must also invalidate the signature
    let mut flipped = synthetic_cert;
    flipped["is_synthetic"] = serde_json::Value::Bool(false);
    let flipped_err =
        verify_certificate_core(&flipped.to_string(), &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(flipped_err
        .message()
        .contains("Invalid cryptographic signature"));
}

#[cfg(feature = "signing")]
#[test]
fn test_verify_certificate_core_binds_proof_tree_and_bundle_manifest_digests() {
    use ed25519_dalek::{Signer, SigningKey};

    let manifest_hash = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let verified_logic_hash = "deadbeef";
    let signing_key = SigningKey::from_bytes(&[13u8; 32]);
    let pub_hex = hex::encode(signing_key.verifying_key().to_bytes());
    let proof_tree_sha = "11".repeat(32);
    let bundle_manifest_sha = "22".repeat(32);

    // 1. Legacy certificate omitting proof_tree_sha256 and bundle_manifest_sha256 still verifies
    let legacy_payload = format_payload(
        manifest_hash,
        verified_logic_hash,
        None,
        10,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(0),
        Some(false),
        None,
        None,
        None,
    );
    assert!(!legacy_payload.contains("proof_tree_sha256"));
    assert!(!legacy_payload.contains("bundle_manifest_sha256"));
    let legacy_sig = hex::encode(signing_key.sign(legacy_payload.as_bytes()).to_bytes());
    let legacy_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": legacy_sig,
        "telemetry": {
            "total_branches_searched": 10,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "math_interruptions": 0,
            "bounds_exceeded": false
        }
    });
    assert!(
        verify_certificate_core(&legacy_cert.to_string(), &pub_hex, Some(manifest_hash)).is_ok()
    );

    // 2. Certificate binding proof_tree_sha256 verifies and rejects tampering or stripping
    let pt_payload = format_payload(
        manifest_hash,
        verified_logic_hash,
        None,
        10,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(0),
        Some(false),
        None,
        Some(&proof_tree_sha),
        None,
    );
    assert!(pt_payload.contains(&proof_tree_sha));
    assert!(!pt_payload.contains("bundle_manifest_sha256"));
    let pt_sig = hex::encode(signing_key.sign(pt_payload.as_bytes()).to_bytes());
    let pt_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": pt_sig,
        "proof_tree_sha256": proof_tree_sha,
        "telemetry": {
            "total_branches_searched": 10,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "math_interruptions": 0,
            "bounds_exceeded": false,
            "proof_tree_sha256": proof_tree_sha
        }
    });
    assert!(verify_certificate_core(&pt_cert.to_string(), &pub_hex, Some(manifest_hash)).is_ok());

    let tampered_pt = pt_cert
        .to_string()
        .replace(&proof_tree_sha, &"33".repeat(32));
    let err = verify_certificate_core(&tampered_pt, &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(err.message().contains("Invalid cryptographic signature"));

    let mut stripped_pt = pt_cert.clone();
    stripped_pt
        .as_object_mut()
        .unwrap()
        .remove("proof_tree_sha256");
    stripped_pt["telemetry"]
        .as_object_mut()
        .unwrap()
        .remove("proof_tree_sha256");
    let strip_err =
        verify_certificate_core(&stripped_pt.to_string(), &pub_hex, Some(manifest_hash))
            .unwrap_err();
    assert!(strip_err
        .message()
        .contains("Invalid cryptographic signature"));

    // Conflicting top-level vs telemetry proof_tree_sha256 fails closed
    let mut conflicting_pt = pt_cert;
    conflicting_pt["proof_tree_sha256"] = serde_json::Value::String("44".repeat(32));
    let conflict_err =
        verify_certificate_core(&conflicting_pt.to_string(), &pub_hex, Some(manifest_hash))
            .unwrap_err();
    assert!(conflict_err
        .message()
        .contains("Conflicting 'proof_tree_sha256'"));

    // 3. Certificate binding bundle_manifest_sha256 verifies and rejects tampering or stripping
    let bm_payload = format_payload(
        manifest_hash,
        verified_logic_hash,
        None,
        10,
        35,
        37,
        "",
        0,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        Some(0),
        Some(false),
        None,
        None,
        Some(&bundle_manifest_sha),
    );
    assert!(bm_payload.contains(&bundle_manifest_sha));
    assert!(!bm_payload.contains("proof_tree_sha256"));
    let bm_sig = hex::encode(signing_key.sign(bm_payload.as_bytes()).to_bytes());
    let bm_cert = serde_json::json!({
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": bm_sig,
        "bundle_manifest_sha256": bundle_manifest_sha,
        "telemetry": {
            "total_branches_searched": 10,
            "target_min_log10": 35,
            "target_max_log10": 37,
            "trace_hash": "",
            "factorization_depth": 0,
            "math_interruptions": 0,
            "bounds_exceeded": false
        }
    });
    assert!(verify_certificate_core(&bm_cert.to_string(), &pub_hex, Some(manifest_hash)).is_ok());

    let tampered_bm = bm_cert
        .to_string()
        .replace(&bundle_manifest_sha, &"55".repeat(32));
    let bm_err = verify_certificate_core(&tampered_bm, &pub_hex, Some(manifest_hash)).unwrap_err();
    assert!(bm_err.message().contains("Invalid cryptographic signature"));

    let mut conflicting_bm = bm_cert;
    conflicting_bm["telemetry"]["bundle_manifest_sha256"] =
        serde_json::Value::String("66".repeat(32));
    let bm_conflict_err =
        verify_certificate_core(&conflicting_bm.to_string(), &pub_hex, Some(manifest_hash))
            .unwrap_err();
    assert!(bm_conflict_err
        .message()
        .contains("Conflicting 'bundle_manifest_sha256'"));
}

#[test]
fn test_core_tcb_excluded_files_covers_all_test_modules() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");

    // 1. Exclusion list must stay strictly sorted to prevent merge churn.
    for pair in CORE_TCB_EXCLUDED_FILES.windows(2) {
        assert!(
            pair[0] < pair[1],
            "CORE_TCB_EXCLUDED_FILES must be strictly sorted: {:?} >= {:?}",
            pair[0],
            pair[1]
        );
    }

    // 2. Every excluded path must exist on disk (no stale entries after refactors).
    for excluded in CORE_TCB_EXCLUDED_FILES {
        assert!(
            repo_root.join(excluded).is_file(),
            "Stale entry in CORE_TCB_EXCLUDED_FILES: {excluded}"
        );
    }

    // 3. No #[cfg(test)]-only Rust module should silently leak into core TCB discovery
    //    and churn proof_manifest.json / verified_logic_hash.
    let discovery = discover_core_tcb_files(&repo_root).expect("TCB discovery should succeed");
    let leaked_tests: Vec<&String> = discovery
        .files
        .iter()
        .filter(|path| {
            path.contains("/tests/")
                || path.contains("/standalone_tests/")
                || path.ends_with("_tests.rs")
                || path.ends_with("/tests.rs")
        })
        .collect();
    assert!(
        leaked_tests.is_empty(),
        "Test-only Rust files leaked into CORE TCB discovery (add to CORE_TCB_EXCLUDED_FILES and TCB.md): {:?}",
        leaked_tests
    );
}
