use super::*;
use crate::proof_tree_io::{
    preflight_proof_tree_output_path, write_proof_tree_certificate, CertLeafReason, CertTreeNode,
    ProofTreeCertificate, TEMP_FILE_SEQ,
};
use crate::types::UintExt;
use std::sync::atomic::Ordering;

#[test]
fn test_trace_canonicalization_determinism() {
    let temp_dir = std::env::temp_dir();
    let trace_path = temp_dir.join("test_trace.jsonl");
    let path_str = trace_path.to_str().unwrap();

    let uncanonical_content = r#"{"work_unit_id": 2, "step_index": 0, "n_l": "100", "reason": "raycast"}
{"work_unit_id": 0, "step_index": 1, "n_l": "200", "reason": "target_bound"}
{"work_unit_id": 0, "step_index": 0, "n_l": "150", "reason": "touchard"}
{"work_unit_id": 1, "step_index": 0, "n_l": "300", "reason": "min_factors"}
"#;
    std::fs::write(path_str, uncanonical_content).unwrap();

    canonicalize_trace_file(path_str).unwrap();

    let canonical_content = std::fs::read_to_string(path_str).unwrap();
    let expected = r#"{"work_unit_id": 0, "step_index": 0, "n_l": "150", "reason": "touchard"}
{"work_unit_id": 0, "step_index": 1, "n_l": "200", "reason": "target_bound"}
{"work_unit_id": 1, "step_index": 0, "n_l": "300", "reason": "min_factors"}
{"work_unit_id": 2, "step_index": 0, "n_l": "100", "reason": "raycast"}
"#;
    assert_eq!(canonical_content, expected);

    canonicalize_trace_file(path_str).unwrap();
    let re_canonical_content = std::fs::read_to_string(path_str).unwrap();
    assert_eq!(re_canonical_content, expected);

    let _ = std::fs::remove_file(path_str);
}

#[test]
fn test_trace_writer_default_and_custom_capacity() {
    let temp_dir = std::env::temp_dir();
    let path_default = temp_dir.join("test_trace_default.jsonl");
    let path_custom = temp_dir.join("test_trace_custom.jsonl");

    let tw_default = TraceWriter::new(path_default.to_str().unwrap());
    assert_eq!(tw_default.sender.capacity(), Some(10_000));
    let _ = tw_default.finish();
    let _ = std::fs::remove_file(path_default);

    let tw_custom = TraceWriter::with_capacity(path_custom.to_str().unwrap(), 500);
    assert_eq!(tw_custom.sender.capacity(), Some(500));
    let _ = tw_custom.finish();
    let _ = std::fs::remove_file(path_custom);
}

#[test]
fn test_bounded_channel_backpressure_and_critical_events() {
    let temp_dir = std::env::temp_dir();
    let path = temp_dir.join("test_trace_backpressure.jsonl");
    let path_str = path.to_str().unwrap();

    // Small capacity channel to test backpressure
    let writer = TraceWriter::with_capacity(path_str, 5);
    let sender = writer.sender.clone();

    let num_events = 50;
    let sender_handle = std::thread::spawn(move || {
        for i in 0..num_events {
            let reason = if i == 25 {
                PruneReason::OverflowKill {
                    s_l_mul: Uint::from_u64(10),
                    n_l_mul: Uint::from_u64(20),
                }
            } else {
                PruneReason::TargetBound
            };

            let event = TraceEvent {
                work_unit_id: 0,
                step_index: i as u64,
                partition: None,
                factors: SmallVec::new(),
                n_l: Uint::from_u64(100),
                s_l: Uint::from_u64(200),
                reason,
                verification_status: if i == 25 {
                    "unverified_critical"
                } else {
                    "lean: UALBF.Engine.ruleA_safe"
                },
            };

            if i == 25 {
                assert!(event.is_critical());
            }

            send_trace_event(&sender, event).unwrap();
        }
    });

    sender_handle.join().unwrap();
    let _ = writer.finish();

    // Verify output written correctly
    let content = std::fs::read_to_string(path_str).unwrap();
    let lines: Vec<&str> = content.lines().filter(|l| !l.is_empty()).collect();
    assert_eq!(lines.len(), num_events);

    // Verify critical event (step 25) was written
    assert!(content.contains("overflow_kill"));

    let _ = std::fs::remove_file(path_str);
}

#[test]
fn test_write_proof_tree_certificate_roundtrip() {
    let temp_dir = std::env::temp_dir();
    let path = temp_dir.join("test_proof_tree_cert.json");
    let path_str = path.to_str().unwrap();

    let cert = ProofTreeCertificate {
        bound: "100".to_string(),
        tree: CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        },
    };
    write_proof_tree_certificate(path_str, &cert).unwrap();
    let raw = std::fs::read_to_string(path_str).unwrap();
    let decoded: ProofTreeCertificate = serde_json::from_str(&raw).unwrap();
    assert_eq!(cert, decoded);
    let _ = std::fs::remove_file(path_str);
}

#[test]
fn test_preflight_proof_tree_output_path_checks_parent_dir_and_staging() {
    let unique = format!(
        "ualbf_preflight_test_{}_{}",
        std::process::id(),
        TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let dir = std::env::temp_dir().join(&unique);
    std::fs::create_dir_all(&dir).unwrap();

    // Valid target in existing writable directory succeeds and leaves no probe files.
    let ok_target = dir.join("tree.json");
    preflight_proof_tree_output_path(ok_target.to_str().unwrap()).unwrap();
    let remaining: Vec<_> = std::fs::read_dir(&dir).unwrap().collect();
    assert!(
        remaining.is_empty(),
        "Preflight probe must not leave temp files"
    );

    // Directory target is rejected.
    assert!(preflight_proof_tree_output_path(dir.to_str().unwrap()).is_err());

    // Non-existent parent directory is rejected.
    let missing_parent = dir.join("nonexistent_subdir").join("tree.json");
    assert!(preflight_proof_tree_output_path(missing_parent.to_str().unwrap()).is_err());

    // Empty path is rejected.
    assert!(preflight_proof_tree_output_path("").is_err());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn test_write_proof_tree_certificate_atomic_replace_and_preserves_existing_on_staging_failure() {
    let unique = format!(
        "ualbf_atomic_cert_test_{}_{}",
        std::process::id(),
        TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let dir = std::env::temp_dir().join(&unique);
    std::fs::create_dir_all(&dir).unwrap();

    let target = dir.join("proof_tree.json");
    let target_str = target.to_str().unwrap();

    let initial_cert = ProofTreeCertificate {
        bound: "100".to_string(),
        tree: CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        },
    };
    write_proof_tree_certificate(target_str, &initial_cert).unwrap();

    // Atomic replacement updates the target cleanly and leaves no sibling temp files.
    let updated_cert = ProofTreeCertificate {
        bound: "250".to_string(),
        tree: CertTreeNode::Leaf {
            reason: CertLeafReason::TouchardMod24,
        },
    };
    write_proof_tree_certificate(target_str, &updated_cert).unwrap();
    let entries: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(entries, vec!["proof_tree.json".to_string()]);
    let decoded: ProofTreeCertificate =
        serde_json::from_str(&std::fs::read_to_string(&target).unwrap()).unwrap();
    assert_eq!(decoded, updated_cert);

    // When staging fails in an unwritable directory, the existing target file is preserved.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let original_bytes = std::fs::read(&target).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();

        let failed_cert = ProofTreeCertificate {
            bound: "999".to_string(),
            tree: CertTreeNode::Leaf {
                reason: CertLeafReason::DirectCheck,
            },
        };
        let write_res = write_proof_tree_certificate(target_str, &failed_cert);
        let preflight_res = preflight_proof_tree_output_path(target_str);

        // Restore permissions before asserting so cleanup always succeeds.
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();

        assert!(
            write_res.is_err(),
            "Expected staging failure in read-only directory"
        );
        assert!(
            preflight_res.is_err(),
            "Expected preflight failure in read-only directory"
        );
        assert_eq!(
            std::fs::read(&target).unwrap(),
            original_bytes,
            "Existing certificate file must be preserved when staging fails"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn test_event_kind_distinguishes_diagnostic_from_prune() {
    let euler_event = TraceEvent {
        work_unit_id: 0,
        step_index: 1,
        partition: Some(crate::obstruction::Mod3Partition::DivisibleBy3),
        factors: SmallVec::new(),
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(13),
        reason: PruneReason::EulerCeiling {
            num: Uint::from_u64(3),
            den: Uint::from_u64(2),
            euler_num: Uint::from_u64(2),
            euler_den: Uint::from_u64(1),
        },
        verification_status: "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
    };
    assert!(!euler_event.is_critical());
    let euler_json: serde_json::Value =
        serde_json::from_str(&serialize_trace_event_to_json_line(&euler_event).unwrap()).unwrap();
    assert_eq!(euler_json["event_kind"], "prune");

    let raycast_event = TraceEvent {
        work_unit_id: 0,
        step_index: 2,
        partition: None,
        factors: SmallVec::new(),
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(13),
        reason: PruneReason::Raycast,
        verification_status: "diagnostic: handed off to ray casting (non-pruning)",
    };
    assert!(!raycast_event.is_critical());
    let raycast_json: serde_json::Value =
        serde_json::from_str(&serialize_trace_event_to_json_line(&raycast_event).unwrap()).unwrap();
    assert_eq!(raycast_json["event_kind"], "diagnostic");

    let overflow_event = TraceEvent {
        work_unit_id: 0,
        step_index: 3,
        partition: None,
        factors: SmallVec::new(),
        n_l: Uint::from_u64(9),
        s_l: Uint::from_u64(13),
        reason: PruneReason::OverflowKill {
            s_l_mul: Uint::from_u64(26),
            n_l_mul: Uint::from_u64(18),
        },
        verification_status: "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
    };
    let overflow_json: serde_json::Value =
        serde_json::from_str(&serialize_trace_event_to_json_line(&overflow_event).unwrap())
            .unwrap();
    assert_eq!(overflow_json["event_kind"], "prune");
    assert!(overflow_json["verification_status"]
        .as_str()
        .unwrap()
        .starts_with("lean: "));
}

#[test]
fn test_direct_trace_sink_matches_trace_writer_byte_for_byte() {
    let unique = format!(
        "ualbf_direct_sink_{}_{}",
        std::process::id(),
        TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let dir = std::env::temp_dir().join(&unique);
    std::fs::create_dir_all(&dir).unwrap();
    let writer_path = dir.join("writer.jsonl");
    let direct_path = dir.join("direct.jsonl");

    let make_events = || {
        vec![
            TraceEvent {
                work_unit_id: 3,
                step_index: 0,
                partition: Some(crate::obstruction::Mod3Partition::DivisibleBy3),
                factors: SmallVec::from_slice(&[3, 5]),
                n_l: Uint::from_u64(225),
                s_l: Uint::from_u64(403),
                reason: PruneReason::TargetBound,
                verification_status: "lean: UALBF.Engine.ruleA_safe",
            },
            TraceEvent {
                work_unit_id: 3,
                step_index: 1,
                partition: Some(crate::obstruction::Mod3Partition::CoprimeTo3),
                factors: SmallVec::from_slice(&[5, 7]),
                n_l: Uint::from_u64(1225),
                s_l: Uint::from_u64(1767),
                reason: PruneReason::OverflowKill {
                    s_l_mul: Uint::from_u64(100),
                    n_l_mul: Uint::from_u64(50),
                },
                verification_status: "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
            },
            TraceEvent {
                work_unit_id: 3,
                step_index: 2,
                partition: None,
                factors: SmallVec::new(),
                n_l: Uint::from_u64(9),
                s_l: Uint::from_u64(13),
                reason: PruneReason::Raycast,
                verification_status: "diagnostic: handed off to ray casting (non-pruning)",
            },
        ]
    };

    let tw = TraceWriter::new(writer_path.to_str().unwrap());
    for ev in make_events() {
        send_trace_event(&tw.sender, ev).unwrap();
    }
    tw.finish().unwrap();

    let sink = TraceSink::open_direct(&direct_path).unwrap();
    for ev in make_events() {
        sink.emit(ev).unwrap();
    }
    sink.finish().unwrap();

    assert_eq!(
        std::fs::read(&writer_path).unwrap(),
        std::fs::read(&direct_path).unwrap(),
        "Direct TraceSink output must match TraceWriter byte-for-byte"
    );

    let captured = std::rc::Rc::new(RefCell::new(Vec::<String>::new()));
    let captured_cb = std::rc::Rc::clone(&captured);
    let callback_sink = TraceSink::from_line_callback(move |line| {
        captured_cb.borrow_mut().push(line);
        Ok(())
    });
    for ev in make_events() {
        callback_sink.emit(ev).unwrap();
    }
    callback_sink.finish().unwrap();

    let callback_bytes: Vec<u8> = captured
        .borrow()
        .iter()
        .flat_map(|line| {
            let mut b = line.as_bytes().to_vec();
            b.push(b'\n');
            b
        })
        .collect();
    assert_eq!(
        std::fs::read(&writer_path).unwrap(),
        callback_bytes,
        "LineCallback TraceSink output must match TraceWriter byte-for-byte"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

fn reference_two_pass_canonicalize_and_hash(content: &str) -> (String, String) {
    if content.trim().is_empty() {
        return (String::new(), hex::encode(Sha256::digest(b"")));
    }

    struct RefRecord {
        partition_rank: u8,
        work_unit_id: usize,
        step_index: u64,
        line: String,
    }

    let mut records: Vec<RefRecord> = Vec::new();
    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(v) = serde_json::from_str::<serde_json::Value>(trimmed) {
            let partition_rank = match v.get("partition").and_then(|p| p.as_str()) {
                Some("divisible_by_3") => 0,
                Some("coprime_to_3") => 1,
                _ => 2,
            };
            let work_unit_id = v.get("work_unit_id").and_then(|w| w.as_u64()).unwrap_or(0) as usize;
            let step_index = v.get("step_index").and_then(|s| s.as_u64()).unwrap_or(0);
            records.push(RefRecord {
                partition_rank,
                work_unit_id,
                step_index,
                line: trimmed.to_string(),
            });
        }
    }

    records.sort_by(|a, b| {
        a.partition_rank
            .cmp(&b.partition_rank)
            .then_with(|| a.work_unit_id.cmp(&b.work_unit_id))
            .then_with(|| a.step_index.cmp(&b.step_index))
            .then_with(|| a.line.cmp(&b.line))
    });

    let mut out = String::new();
    for r in records {
        out.push_str(&r.line);
        out.push('\n');
    }
    let digest = hex::encode(Sha256::digest(out.as_bytes()));
    (out, digest)
}

#[test]
fn test_single_pass_canonicalize_and_merge_parity_with_reference_and_python_verifier() {
    const EMPTY_SHA256: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

    let unique = format!(
        "ualbf_single_pass_parity_{}_{}",
        std::process::id(),
        TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let dir = std::env::temp_dir().join(&unique);
    std::fs::create_dir_all(&dir).unwrap();

    // 1. Unsorted mixed-partition records across multiple per-unit files (valid JSON objects
    //    so Python verifier_lib/trace.py can also canonicalize and hash the exact same file).
    let unit1_content = concat!(
        "  {\"partition\":\"coprime_to_3\",\"work_unit_id\":2,\"step_index\":1,\"reason\":\"target_bound\"}  \n",
        "\n",
        "{\"partition\":\"divisible_by_3\",\"work_unit_id\":1,\"step_index\":2,\"reason\":\"touchard\"}\n",
        "{\"partition\":\"unknown_part\",\"work_unit_id\":0,\"step_index\":0,\"reason\":\"b_tie\"}\n",
        "{\"partition\":null,\"work_unit_id\":0,\"step_index\":0,\"reason\":\"a_tie\"}" // intentionally no trailing newline
    );
    let unit0_content = concat!(
        "{\"partition\":\"divisible_by_3\",\"work_unit_id\":0,\"step_index\":0,\"reason\":\"min_factors\"}\n",
        "{\"work_unit_id\":3,\"step_index\":4,\"reason\":\"no_partition\"}\n",
        "{\"partition\":\"coprime_to_3\",\"work_unit_id\":1,\"step_index\":0,\"reason\":\"raycast\"}\n",
        "{\"partition\":123,\"reason\":\"non_string_partition_missing_ids\"}\n"
    );
    let combined_valid = format!("{}\n{}", unit0_content, unit1_content);

    let u0_path = dir.join("unit_0.jsonl");
    let u1_path = dir.join("unit_1.jsonl");
    let missing_path = dir.join("missing_unit.jsonl");
    std::fs::write(&u0_path, unit0_content).unwrap();
    std::fs::write(&u1_path, unit1_content).unwrap();

    let (ref_content, ref_digest) = reference_two_pass_canonicalize_and_hash(&combined_valid);

    let single_file = dir.join("single.jsonl");
    std::fs::write(&single_file, &combined_valid).unwrap();
    let single_digest = canonicalize_trace_file_with_hash(single_file.to_str().unwrap()).unwrap();
    let single_content = std::fs::read_to_string(&single_file).unwrap();
    assert_eq!(single_content, ref_content);
    assert_eq!(single_digest, ref_digest);

    let merged_file = dir.join("merged.jsonl");
    let missing_err = crate::distributed::merge_committed_traces_with_hash(
        &[
            (1, u1_path.to_str().unwrap().to_string()),
            (2, missing_path.to_str().unwrap().to_string()),
            (0, u0_path.to_str().unwrap().to_string()),
        ],
        merged_file.to_str().unwrap(),
    )
    .expect_err("missing committed trace artifact must fail closed");
    assert_eq!(missing_err.kind(), std::io::ErrorKind::NotFound);

    let merged_digest = crate::distributed::merge_committed_traces_with_hash(
        &[
            (1, u1_path.to_str().unwrap().to_string()),
            (0, u0_path.to_str().unwrap().to_string()),
        ],
        merged_file.to_str().unwrap(),
    )
    .unwrap();
    let merged_content = std::fs::read_to_string(&merged_file).unwrap();
    assert_eq!(merged_content, ref_content);
    assert_eq!(merged_digest, ref_digest);

    // Verify parity against offline Python verifier_lib/trace.py when python3 is available.
    let ualbf_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("rust-engine parent should be ualbf-project");
    let py_check = std::process::Command::new("python3")
        .arg("-c")
        .arg(
            "import json, sys; \
             sys.path.insert(0, sys.argv[1]); \
             from verifier_lib.trace import _canonicalize_and_parse_trace; \
             content, digest, _ = _canonicalize_and_parse_trace(sys.argv[2]); \
             print(json.dumps({'content': content, 'digest': digest}))",
        )
        .arg(ualbf_root)
        .arg(&merged_file)
        .output();
    if let Ok(output) = py_check {
        assert!(
            output.status.success(),
            "Python verifier_lib/trace.py failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let parsed: serde_json::Value =
            serde_json::from_slice(&output.stdout).expect("valid JSON from python verifier");
        assert_eq!(parsed["content"].as_str().unwrap(), merged_content);
        assert_eq!(parsed["digest"].as_str().unwrap(), merged_digest);
    }

    // 2. Malformed field types, duplicate keys, non-object JSON, and invalid JSON lines.
    let malformed_content = concat!(
        "{\"partition\":\"divisible_by_3\",\"work_unit_id\":\"bad\",\"step_index\":-3,\"extra\":{\"a\":[1,2]}}\n",
        "{\"partition\":[\"divisible_by_3\"],\"work_unit_id\":1.5,\"step_index\":null}\n",
        "{\"partition\":\"divisible_by_3\",\"partition\":\"coprime_to_3\",\"work_unit_id\":9,\"work_unit_id\":1,\"step_index\":8,\"step_index\":2}\n",
        "[1, 2, 3]\n",
        "\"scalar_string\"\n",
        "42\n",
        "true\n",
        "null\n",
        "{invalid json line\n",
        "{\"work_unit_id\":1} trailing_garbage\n"
    );
    let (ref_malformed_content, ref_malformed_digest) =
        reference_two_pass_canonicalize_and_hash(malformed_content);
    let malformed_file = dir.join("malformed.jsonl");
    std::fs::write(&malformed_file, malformed_content).unwrap();
    let malformed_digest =
        canonicalize_trace_file_with_hash(malformed_file.to_str().unwrap()).unwrap();
    let malformed_actual = std::fs::read_to_string(&malformed_file).unwrap();
    assert_eq!(malformed_actual, ref_malformed_content);
    assert_eq!(malformed_digest, ref_malformed_digest);

    // 3. Empty and whitespace-only inputs produce an empty file and SHA-256 of empty bytes.
    let empty_file = dir.join("empty.jsonl");
    std::fs::write(&empty_file, "   \n\t \n").unwrap();
    let empty_digest = canonicalize_trace_file_with_hash(empty_file.to_str().unwrap()).unwrap();
    assert_eq!(std::fs::read_to_string(&empty_file).unwrap(), "");
    assert_eq!(empty_digest, EMPTY_SHA256);

    let empty_merged = dir.join("empty_merged.jsonl");
    let empty_merged_digest =
        crate::distributed::merge_committed_traces_with_hash(&[], empty_merged.to_str().unwrap())
            .unwrap();
    assert_eq!(std::fs::read_to_string(&empty_merged).unwrap(), "");
    assert_eq!(empty_merged_digest, EMPTY_SHA256);

    let _ = std::fs::remove_dir_all(&dir);
}
