use super::omega_cert::*;
use super::TempTestDir;
use sha2::{Digest, Sha256};
use std::path::Path;
use std::sync::atomic::AtomicBool;

fn sha256_hex_for_test(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

#[test]
fn test_emit_coprime3_omega7_complete_sharded() {
    let dir = TempTestDir::new("omega_cert_coprime3_k7");
    let cfg = OmegaSearchConfig {
        omega_max: 7,
        div3: false,
        shard_depth: 2,
        max_shard_nodes: 16,
        ..OmegaSearchConfig::default()
    };
    let summary = emit_omega_sharded_cert(&cfg, dir.path(), None, false)
        .expect("coprime3 omega<=7 certificate emission should succeed");
    assert_eq!(summary.module_prefix, "Coprime3Omega8Cert");
    assert!(summary.shard_count >= 1);
    assert!(summary.assembly_path.exists());
    assert!(summary.manifest_path.as_ref().is_some_and(|p| p.exists()));

    for sp in &summary.shard_paths {
        let text = std::fs::read_to_string(sp).expect("shard readable");
        let imports: Vec<&str> = text
            .lines()
            .filter(|l| l.trim_start().starts_with("import "))
            .collect();
        assert_eq!(imports, vec!["import UALBF.QPN.HagisCohenCore"]);
        let (_, body) = text
            .split_once("\nnamespace ")
            .expect("shard should have namespace");
        assert!(!body.contains("native_decide"));
        assert!(!body.contains("sorry"));
        assert!(body.contains(":= by\n  decide\n"));
    }

    let assembly = std::fs::read_to_string(&summary.assembly_path).expect("assembly readable");
    assert!(assembly.contains("import UALBF.QPN.HagisCohenVerifier\n"));
    assert!(assembly.contains("theorem qpn_coprime_3_omega_ge_8"));
    let (_, assembly_body) = assembly
        .split_once("\nnamespace ")
        .expect("assembly should have namespace");
    assert!(!assembly_body.contains("native_decide"));
    assert!(!assembly_body.contains("sorry"));

    // Verify SHA-256 hashes in manifest.json match emitted files
    let manifest_text = std::fs::read_to_string(summary.manifest_path.as_ref().unwrap()).unwrap();
    let manifest: OmegaBundleManifest = serde_json::from_str(&manifest_text).unwrap();
    assert_eq!(manifest.omega_max, 7);
    assert!(!manifest.div3);
    assert_eq!(manifest.total_shards, summary.shard_count);
    for entry in &manifest.shards {
        let lean_bytes = std::fs::read(dir.path().join(&entry.lean_file)).unwrap();
        assert_eq!(sha256_hex_for_test(&lean_bytes), entry.lean_sha256);
        let json_bytes = std::fs::read(dir.path().join(entry.json_file.as_ref().unwrap())).unwrap();
        assert_eq!(
            sha256_hex_for_test(&json_bytes),
            *entry.json_sha256.as_ref().unwrap()
        );
    }
}

#[test]
fn test_emit_div3_omega5_complete_sharded() {
    let dir = TempTestDir::new("omega_cert_div3_k5");
    let cfg = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        shard_depth: 2,
        max_shard_nodes: 16,
        emit_json_bundle: false,
        ..OmegaSearchConfig::default()
    };
    let summary = emit_omega_sharded_cert(&cfg, dir.path(), None, false)
        .expect("div3 omega<=5 certificate emission should succeed");
    assert_eq!(summary.module_prefix, "Div3Omega6Cert");
    assert!(summary.shard_count >= 1);
    assert!(summary.assembly_path.exists());
    assert!(summary.manifest_path.is_none());

    let assembly = std::fs::read_to_string(&summary.assembly_path).expect("assembly readable");
    assert!(assembly.contains("theorem qpn_div_3_omega_ge_6"));
    assert!(assembly.contains("qpn_div_3_omega_bound_of_cert_k h_qpn h3 5 h_le"));
}

#[test]
fn test_module_prefix_and_namespace_defaults() {
    let cfg7 = OmegaSearchConfig::default();
    assert_eq!(cfg7.omega_max, 7);
    assert!(cfg7.div3);
    assert_eq!(cfg7.max_recursion_depth, DEFAULT_OMEGA_MAX_RECURSION_DEPTH);
    assert_eq!(cfg7.resolved_module_prefix(), "Div3Omega8Cert");
    assert_eq!(
        infer_omega_lean_namespace(Path::new("lean4-proofs/UALBF/QPN")),
        "UALBF.QPN"
    );
    assert_eq!(
        infer_omega_lean_namespace(Path::new("/tmp/out")),
        "UALBF.QPN"
    );
}

#[test]
fn test_write_nat_safe_and_lean_rendering_all_variants() {
    let mut s = String::new();
    write_nat_safe(&mut s, 43);
    assert_eq!(s, "(42 + 1)");
    s.clear();
    write_nat_safe(&mut s, 41);
    assert_eq!(s, "41");

    let cfg = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        ..OmegaSearchConfig::default()
    };
    let es = vec![
        OmegaEntry {
            p: 43,
            e: 2,
            fixed: false,
        },
        OmegaEntry {
            p: 3,
            e: 4,
            fixed: true,
        },
    ];
    let subcerts = vec![
        SolvedSubCert {
            id: 0,
            es: es.clone(),
            last_p: 43,
            rem: 1,
            fuel: 2,
            node_count: 1,
            cert: OmegaCert::LastPrimeRange {
                lo: 43,
                hi: 47,
                wits: vec![
                    (43, P6Witness::MinExp),
                    (44, P6Witness::Comp { d: 2 }),
                    (45, P6Witness::Split2),
                    (46, P6Witness::ModM),
                    (
                        47,
                        P6Witness::Disc {
                            s: "123".to_string(),
                        },
                    ),
                ],
            },
        },
        SolvedSubCert {
            id: 1,
            es: es.clone(),
            last_p: 7,
            rem: 2,
            fuel: 2,
            node_count: 3,
            cert: OmegaCert::P5Sweep {
                ln: "10".to_string(),
                ld: "7".to_string(),
                un: "11".to_string(),
                ud: "7".to_string(),
                lo: 11,
                hi: 43,
                depth: 1,
                exceptions: Box::new(CertBTree::from_sorted_slice(vec![(
                    43,
                    (
                        4,
                        vec![
                            (2, ExpWitness::Mod8),
                            (4, ExpWitness::Mod3),
                            (6, ExpWitness::Cattaneo { q: 43 }),
                            (8, ExpWitness::Coprime { q: 3 }),
                        ],
                        OmegaCert::MultilinearResolve {
                            lifts: vec![(0, 6, vec![(2, ExpWitness::Mod8)])],
                        },
                    ),
                )])),
            },
        },
    ];
    let shard_lean = render_omega_shard_module("TestPrefix", 0, &cfg, &subcerts);
    assert!(shard_lean.contains("(42 + 1)"));
    assert!(shard_lean.contains("wM"));
    assert!(shard_lean.contains("(wC 2)"));
    assert!(shard_lean.contains("w2"));
    assert!(shard_lean.contains("wQ"));
    assert!(shard_lean.contains("(wD 123)"));
    assert!(shard_lean.contains("(ct (42 + 1))"));
    assert!(shard_lean.contains("(cp 3)"));
    assert!(shard_lean.contains("(M [(0, 6, [(2, m8)])])"));

    // Render assembly with both SplitExp and chunked BranchNext (total_steps > 30)
    let skel = SkeletonTree::SplitExp {
        idx: 0,
        e_next: 4,
        wits: vec![(2, ExpWitness::Mod8)],
        es: es.clone(),
        last_p: 3,
        rem: 2,
        c_eq: Box::new(SkeletonTree::BranchNext {
            ps: vec![(5, 2, vec![], SkeletonTree::Leaf(0))],
            t: 43, // 43 - 3 - 1 = 39 > 30 -> triggers chunked checkCompOutside_add
            es: es.clone(),
            last_p: 3,
            rem: 2,
            c_tail: Box::new(SkeletonTree::Leaf(1)),
        }),
        c_ge: Box::new(SkeletonTree::Leaf(1)),
    };
    let assembly_lean = render_omega_assembly_module(
        "UALBF.QPN",
        "TestPrefix",
        &cfg,
        &["TestPrefixShard0".to_string()],
        &skel,
        4,
    );
    assert!(assembly_lean.contains("checkCompOutside_add"));
    assert!(assembly_lean.contains("verifyCert_splitExp_ok"));
    assert!(assembly_lean.contains("verifyCert_branchNext_ok"));
}

#[test]
fn test_emit_omega_sharded_cert_error_and_interruption_paths() {
    let dir = TempTestDir::new("omega_cert_errors");

    let cfg_zero = OmegaSearchConfig {
        omega_max: 0,
        ..OmegaSearchConfig::default()
    };
    assert!(matches!(
        emit_omega_sharded_cert(&cfg_zero, dir.path(), None, false),
        Err(OmegaCertError::InvalidConfig(_))
    ));

    let cfg_too_big = OmegaSearchConfig {
        omega_max: MAX_SUPPORTED_OMEGA + 1,
        ..OmegaSearchConfig::default()
    };
    assert!(matches!(
        emit_omega_sharded_cert(&cfg_too_big, dir.path(), None, false),
        Err(OmegaCertError::InvalidConfig(_))
    ));

    let cfg_zero_nodes = OmegaSearchConfig {
        max_shard_nodes: 0,
        ..OmegaSearchConfig::default()
    };
    assert!(matches!(
        emit_omega_sharded_cert(&cfg_zero_nodes, dir.path(), None, false),
        Err(OmegaCertError::InvalidConfig(_))
    ));

    // Interrupted via pre-set shutdown flag
    let cfg_ok = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        ..OmegaSearchConfig::default()
    };
    let flag = AtomicBool::new(true);
    assert_eq!(
        emit_omega_sharded_cert(&cfg_ok, dir.path(), Some(&flag), false),
        Err(OmegaCertError::Interrupted)
    );

    // IoError when out_dir is an existing regular file
    let file_path = dir.path().join("not_a_dir");
    std::fs::write(&file_path, "block").unwrap();
    assert!(matches!(
        emit_omega_sharded_cert(&cfg_ok, &file_path, None, false),
        Err(OmegaCertError::IoError(_))
    ));

    // Direct test of shared proof_tree_io::write_text_atomic_with_sha256
    let text_path = dir.path().join("sample.lean");
    let digest = crate::proof_tree_io::write_text_atomic_with_sha256(&text_path, "hello\n")
        .expect("atomic text write should succeed");
    assert_eq!(digest, sha256_hex_for_test(b"hello\n"));
    assert_eq!(std::fs::read_to_string(&text_path).unwrap(), "hello\n");
}

#[test]
fn test_frontier_checkpoint_interrupt_resume_single_verify_and_compact_json() {
    let dir_full = TempTestDir::new("omega_ckpt_full");
    let dir_resume = TempTestDir::new("omega_ckpt_resume");

    let cfg = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        shard_depth: 2,
        max_shard_nodes: 16,
        ..OmegaSearchConfig::default()
    };

    // 1. Uninterrupted baseline run
    let (summary_full, stats_full) =
        emit_omega_sharded_cert_with_stats(&cfg, dir_full.path(), None, false)
            .expect("uninterrupted div3 omega<=5 should succeed");
    assert!(stats_full.frontier_total >= 2);
    assert_eq!(stats_full.resumed_frontiers, 0);
    assert_eq!(stats_full.solved_frontiers, stats_full.frontier_total);
    // Self-verification executes exactly once per active sub-certificate
    assert_eq!(stats_full.verify_calls, summary_full.subcert_count);
    // Checkpoints cleaned up on successful completion
    assert!(!dir_full.path().join(OMEGA_CHECKPOINT_DIR_NAME).exists());

    // Verify shard JSON files are compact (no pretty-print newlines)
    let manifest_full_text =
        std::fs::read_to_string(summary_full.manifest_path.as_ref().unwrap()).unwrap();
    let manifest_full: OmegaBundleManifest = serde_json::from_str(&manifest_full_text).unwrap();
    for entry in &manifest_full.shards {
        let jtext =
            std::fs::read_to_string(dir_full.path().join(entry.json_file.as_ref().unwrap()))
                .unwrap();
        assert!(
            !jtext.contains('\n'),
            "shard JSON {} should be compact single-line JSON",
            entry.shard_id
        );
    }

    // 2. Simulate a mid-frontier interruption:
    // First trigger an immediate interrupt to verify meta.json is written and Interrupted is returned.
    let shutdown = AtomicBool::new(true);
    let interrupted =
        emit_omega_sharded_cert_with_stats(&cfg, dir_resume.path(), Some(&shutdown), false);
    assert_eq!(interrupted.unwrap_err(), OmegaCertError::Interrupted);
    let ckpt_dir = dir_resume.path().join(OMEGA_CHECKPOINT_DIR_NAME);
    assert!(ckpt_dir.join("meta.json").exists());

    // Now populate half of the frontier checkpoints as if completed prior to SIGINT
    let table = OmegaPrimeTable::new();
    let (init_es, init_last_p, init_rem) = cfg.initial_state();
    let init_state = AbundancyState::from_entries(&init_es);
    let mut pending = Vec::new();
    let _ = build_skeleton(
        &init_es,
        &init_state,
        init_last_p,
        init_rem,
        0,
        &cfg,
        &table,
        &mut pending,
    );
    let pre_solved = pending.len() / 2;
    assert!(pre_solved >= 1);
    let digest = cfg.checkpoint_fingerprint();
    for p in &pending[..pre_solved] {
        let cert = build_omega_cert(&p.es, p.last_p, p.rem, &cfg, &table, None).unwrap();
        let sc = SolvedSubCert {
            id: p.id,
            es: p.es.clone(),
            last_p: p.last_p,
            rem: p.rem,
            fuel: cert.required_fuel(),
            node_count: cert.node_count(),
            cert,
        };
        write_frontier_checkpoint(&ckpt_dir, &digest, &sc).unwrap();
    }

    // 3. Mismatched config must be cleanly rejected with InvalidConfig
    let bad_cfg = OmegaSearchConfig {
        max_exp: cfg.max_exp + 2,
        ..cfg.clone()
    };
    let mismatch = emit_omega_sharded_cert_with_stats(&bad_cfg, dir_resume.path(), None, false);
    assert!(
        matches!(mismatch, Err(OmegaCertError::InvalidConfig(ref msg)) if msg.contains("checkpoint config mismatch")),
        "expected checkpoint config mismatch error, got {mismatch:?}"
    );

    // 4. Resume with matching config: solves only remaining frontiers and produces exact same manifest SHA-256 hashes
    let (summary_resume, stats_resume) =
        emit_omega_sharded_cert_with_stats(&cfg, dir_resume.path(), None, false)
            .expect("resumed div3 omega<=5 should succeed");
    assert_eq!(stats_resume.resumed_frontiers, pre_solved);
    assert_eq!(stats_resume.solved_frontiers, pending.len() - pre_solved);
    assert_eq!(stats_resume.verify_calls, summary_resume.subcert_count);
    assert!(!ckpt_dir.exists());

    let manifest_resume_text =
        std::fs::read_to_string(summary_resume.manifest_path.as_ref().unwrap()).unwrap();
    assert_eq!(
        manifest_full_text, manifest_resume_text,
        "resumed run must produce exact same manifest.json and SHA-256 hashes as uninterrupted run"
    );
}
