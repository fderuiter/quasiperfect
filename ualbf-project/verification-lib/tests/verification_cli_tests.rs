#![cfg(feature = "cli")]

use std::process::Command;

const VALID_ARGS: [&str; 11] = [
    "format-payload",
    "manifest_hash_abc",
    "logic_hash_def",
    "none",
    "100",
    "10",
    "45",
    "trace_hash_123",
    "5",
    "0.5",
    "42",
];

#[test]
fn format_payload_valid_args_succeeds() {
    let output = Command::new(env!("CARGO_BIN_EXE_verification_cli"))
        .args(VALID_ARGS)
        .output()
        .expect("failed to execute verification_cli");

    assert!(
        output.status.success(),
        "expected exit 0, got {:?}; stderr: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let parsed: serde_json::Value =
        serde_json::from_str(stdout.trim()).expect("stdout should be valid JSON");
    assert_eq!(parsed["total_branches_searched"], 100);
    assert_eq!(parsed["target_min_log10"], 10);
    assert_eq!(parsed["target_max_log10"], 45);
    assert_eq!(parsed["factorization_depth"], 5);
    assert_eq!(parsed["sampling_rate"], 0.5);
    assert_eq!(parsed["deterministic_seed"], 42);
}

#[test]
fn format_payload_rejects_non_numeric_args_without_panic() {
    let cases: &[(usize, &str, &str, &str)] = &[
        (4, "not_a_usize", "branches", "usize"),
        (5, "not_a_u32", "min_log10", "u32"),
        (6, "-5", "max_log10", "u32"),
        (8, "depth_xyz", "factorization_depth", "u32"),
        (9, "not_a_float", "sampling_rate", "f64"),
        (9, "NaN", "sampling_rate", "f64"),
        (10, "not_a_u64", "deterministic_seed", "u64"),
    ];

    for &(arg_index, bad_value, expected_name, expected_type) in cases {
        let mut args: Vec<&str> = VALID_ARGS.to_vec();
        args[arg_index] = bad_value;

        let output = Command::new(env!("CARGO_BIN_EXE_verification_cli"))
            .args(&args)
            .output()
            .expect("failed to execute verification_cli");

        assert_eq!(
            output.status.code(),
            Some(1),
            "expected exit code 1 for {}={}",
            expected_name,
            bad_value
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains(expected_name),
            "stderr missing argument name '{}': {}",
            expected_name,
            stderr
        );
        assert!(
            stderr.contains(expected_type),
            "stderr missing expected type '{}': {}",
            expected_type,
            stderr
        );
        assert!(
            stderr.contains("Usage: verification_cli format-payload"),
            "stderr missing usage hint: {}",
            stderr
        );
        assert!(
            !stderr.contains("panicked at"),
            "stderr must not contain Rust panic output: {}",
            stderr
        );
    }
}

#[test]
fn hash_tcb_and_list_files_succeed() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("verification-lib parent directory");

    let hash_output = Command::new(env!("CARGO_BIN_EXE_verification_cli"))
        .args(["hash-tcb", &repo_root.to_string_lossy()])
        .output()
        .expect("failed to execute verification_cli hash-tcb");
    assert!(
        hash_output.status.success(),
        "hash-tcb failed: {}",
        String::from_utf8_lossy(&hash_output.stderr)
    );
    let hash_stdout = String::from_utf8_lossy(&hash_output.stdout);
    let hash_hex = hash_stdout.trim();
    assert_eq!(hash_hex.len(), 64);
    assert!(hash_hex.chars().all(|c| c.is_ascii_hexdigit()));

    let list_output = Command::new(env!("CARGO_BIN_EXE_verification_cli"))
        .args(["hash-tcb", &repo_root.to_string_lossy(), "--list-files"])
        .output()
        .expect("failed to execute verification_cli hash-tcb --list-files");
    assert!(
        list_output.status.success(),
        "hash-tcb --list-files failed: {}",
        String::from_utf8_lossy(&list_output.stderr)
    );
    let list_stdout = String::from_utf8_lossy(&list_output.stdout);
    let parsed: serde_json::Value =
        serde_json::from_str(list_stdout.trim()).expect("list-files stdout should be JSON");
    let entries = parsed
        .as_array()
        .expect("list-files output should be array");
    assert!(entries.len() >= 35);
    assert!(entries
        .iter()
        .any(|e| e["file"] == "rust-engine/ualbf-macros/src/lib.rs"));
}
