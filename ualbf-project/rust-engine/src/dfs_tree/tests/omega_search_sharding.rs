use super::omega_cert::*;
use std::sync::atomic::AtomicBool;

#[test]
fn test_div3_omega7_subtree_and_shard_budget() {
    // Test a representative 3 | N, omega(N) <= 7 (rem = 6) branch after fixing
    // 3^4 * 5^6 * 17^2 * 19^16 -> rem = 3 remaining primes, verifying both build_omega_cert
    // and verify_cert mirror pass with zero TCB expansion.
    let table = OmegaPrimeTable::new();
    let cfg = OmegaSearchConfig {
        omega_max: 7,
        div3: true,
        shard_depth: 2,
        max_shard_nodes: 32,
        ..OmegaSearchConfig::default()
    };
    // Branch: 3^4 (fixed), 5^6, 17^2, 37^22, rem = 3 (total 7 primes!)
    let es = vec![
        OmegaEntry {
            p: 37,
            e: 22,
            fixed: false,
        },
        OmegaEntry {
            p: 17,
            e: 2,
            fixed: false,
        },
        OmegaEntry {
            p: 5,
            e: 6,
            fixed: false,
        },
        OmegaEntry {
            p: 3,
            e: 4,
            fixed: true,
        },
    ];
    let cert = build_omega_cert(&es, 37, 3, &cfg, &table, None)
        .expect("7-prime branch should close completely");
    let fuel = cert.required_fuel();
    assert!(
        verify_cert(fuel, &cert, &es, 37, 3),
        "generated 7-prime certificate must pass HagisCohenCore verifyCert mirror"
    );
}

#[test]
fn test_classify_branch_step_parity_and_decisions() {
    let table = OmegaPrimeTable::new();
    let cfg = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        ..OmegaSearchConfig::default()
    };

    // 1. Deficient state: both skeleton (allow_special_rem=false) and search (true) agree
    let es_def = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: true,
    }];
    let st_def = AbundancyState::from_entries(&es_def);
    let d_skel = classify_branch_step(&es_def, &st_def, 100, 2, &cfg, &table, false);
    let d_search = classify_branch_step(&es_def, &st_def, 100, 2, &cfg, &table, true);
    assert!(matches!(d_skel, BranchDecision::Deficient { .. }));
    assert!(matches!(d_search, BranchDecision::Deficient { .. }));

    // 2. Abundant state: 3^4 * 5^2 * 7^2 has abundancy > 2
    let es_ab = vec![
        OmegaEntry {
            p: 7,
            e: 2,
            fixed: true,
        },
        OmegaEntry {
            p: 5,
            e: 2,
            fixed: true,
        },
        OmegaEntry {
            p: 3,
            e: 4,
            fixed: true,
        },
    ];
    let st_ab = AbundancyState::from_entries(&es_ab);
    assert!(matches!(
        classify_branch_step(&es_ab, &st_ab, 7, 2, &cfg, &table, false),
        BranchDecision::Abundant
    ));
    assert!(matches!(
        classify_branch_step(&es_ab, &st_ab, 7, 2, &cfg, &table, true),
        BranchDecision::Abundant
    ));

    // 3. Upper abundancy >= 2 with liftable exponents -> Split in skeleton mode,
    //    MultilinearResolve in full search mode
    let es_lift = vec![
        OmegaEntry {
            p: 11,
            e: 2,
            fixed: false,
        },
        OmegaEntry {
            p: 5,
            e: 2,
            fixed: false,
        },
        OmegaEntry {
            p: 3,
            e: 2,
            fixed: false,
        },
    ];
    let st_lift = AbundancyState::from_entries(&es_lift);
    assert!(matches!(
        classify_branch_step(&es_lift, &st_lift, 11, 2, &cfg, &table, false),
        BranchDecision::Split(_)
    ));
    assert!(matches!(
        classify_branch_step(&es_lift, &st_lift, 11, 2, &cfg, &table, true),
        BranchDecision::MultilinearResolve { .. }
    ));

    // 3b. Fallback Split parity when BranchNext exceeds max_branch_primes
    let mut cfg_split = cfg.clone();
    cfg_split.max_branch_primes = 0;
    let es_split = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: false,
    }];
    let st_split = AbundancyState::from_entries(&es_split);
    assert!(matches!(
        classify_branch_step(&es_split, &st_split, 3, 4, &cfg_split, &table, false),
        BranchDecision::Split(_)
    ));
    assert!(matches!(
        classify_branch_step(&es_split, &st_split, 3, 4, &cfg_split, &table, true),
        BranchDecision::Split(_)
    ));

    // 4. General BranchNext parity: initial div3 state with omega_max=5 (rem=4)
    let (init_es, init_last_p, init_rem) = cfg.initial_state();
    let init_st = AbundancyState::from_entries(&init_es);
    let b_skel = classify_branch_step(
        &init_es,
        &init_st,
        init_last_p,
        init_rem,
        &cfg,
        &table,
        false,
    );
    let b_search = classify_branch_step(
        &init_es,
        &init_st,
        init_last_p,
        init_rem,
        &cfg,
        &table,
        true,
    );
    match (b_skel, b_search) {
        (
            BranchDecision::BranchNext {
                t: t1,
                candidates: c1,
                ..
            },
            BranchDecision::BranchNext {
                t: t2,
                candidates: c2,
                ..
            },
        ) => {
            assert_eq!(t1, t2);
            assert_eq!(c1.len(), c2.len());
            assert_eq!(
                c1.iter().map(|c| (c.p, c.e_init)).collect::<Vec<_>>(),
                c2.iter().map(|c| (c.p, c.e_init)).collect::<Vec<_>>()
            );
        }
        other => panic!("expected matching BranchNext decisions, got {:?}", other),
    }

    // 5. NoSplitAvailable when upper abundancy >= 2 and all entries are fixed
    let es_fixed_high = vec![
        OmegaEntry {
            p: 7,
            e: 2,
            fixed: true,
        },
        OmegaEntry {
            p: 5,
            e: 2,
            fixed: true,
        },
        OmegaEntry {
            p: 3,
            e: 2,
            fixed: true,
        },
    ];
    // 3^2 * 5^2 * 7^2 is abundant, so test rem=0 with u_num >= 2*u_den via unfixed? No, fixed entries with sigma/n >= 2 are already abundant unless p_min fails; test rem=0 with a state whose exact abundancy is 2 is impossible, so test via small max_branch_primes=0 and fixed entries
    let mut cfg_no_branch = cfg.clone();
    cfg_no_branch.max_branch_primes = 0;
    let es_fixed = vec![
        OmegaEntry {
            p: 5,
            e: 2,
            fixed: true,
        },
        OmegaEntry {
            p: 3,
            e: 4,
            fixed: true,
        },
    ];
    let _ = es_fixed_high;
    let st_fixed = AbundancyState::from_entries(&es_fixed);
    assert!(matches!(
        classify_branch_step(&es_fixed, &st_fixed, 5, 3, &cfg_no_branch, &table, false),
        BranchDecision::NoSplitAvailable
    ));
}

#[test]
fn test_build_omega_cert_interruption_and_error_display() {
    let table = OmegaPrimeTable::new();
    let cfg = OmegaSearchConfig::default();
    let (es, last_p, rem) = cfg.initial_state();
    let flag = AtomicBool::new(true);
    let err = build_omega_cert(&es, last_p, rem, &cfg, &table, Some(&flag))
        .expect_err("interrupted search must fail");
    assert_eq!(err, OmegaCertError::Interrupted);

    // Exercise Display on all OmegaCertError variants
    assert!(OmegaCertError::InvalidConfig("bad".into())
        .to_string()
        .contains("invalid omega-cert config"));
    assert!(OmegaCertError::SearchExhausted("stuck".into())
        .to_string()
        .contains("could not close branch"));
    assert!(OmegaCertError::SelfVerificationFailed("bad".into())
        .to_string()
        .contains("failed verifier mirror"));
    assert!(OmegaCertError::Interrupted
        .to_string()
        .contains("interrupted"));
    assert!(OmegaCertError::IoError("disk".into())
        .to_string()
        .contains("I/O error"));

    // Custom module prefix override
    let cfg_custom = OmegaSearchConfig {
        module_prefix: Some("CustomPrefix".to_string()),
        ..OmegaSearchConfig::default()
    };
    assert_eq!(cfg_custom.resolved_module_prefix(), "CustomPrefix");
}

#[test]
fn test_skeleton_split_oversized_fuel_and_pack_shards() {
    let es = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: false,
    }];
    // Construct an oversized SplitExp containing a BranchNext
    let big_cert = OmegaCert::SplitExp {
        idx: 0,
        e_next: 6,
        wits: vec![],
        c_eq: Box::new(OmegaCert::BranchNext {
            ps: vec![BranchChild {
                p: 5,
                e_init: 2,
                wits: vec![],
                child: OmegaCert::Abundant,
            }],
            t: 6,
            c_tail: Box::new(OmegaCert::Deficient { qs: vec![7], t: 8 }),
        }),
        c_ge: Box::new(OmegaCert::Abundant),
    };
    let mut solved = vec![Some(SolvedSubCert {
        id: 0,
        es: es.clone(),
        last_p: 3,
        rem: 1,
        fuel: big_cert.required_fuel(),
        node_count: big_cert.node_count(),
        cert: big_cert,
    })];
    let skel = split_oversized_skeleton(SkeletonTree::Leaf(0), &mut solved, 1);
    assert!(matches!(skel, SkeletonTree::SplitExp { .. }));

    let min_fuels: Vec<usize> = solved
        .iter()
        .map(|s| s.as_ref().map_or(0, |sc| sc.fuel))
        .collect();
    let root_fuel = skeleton_fuel(&skel, &min_fuels);
    assert_eq!(root_fuel, 3);

    let mut assigned = vec![0usize; solved.len()];
    assign_uniform_fuels(&skel, root_fuel, &mut assigned);
    // Every active leaf must get at least its required fuel
    for (id, slot) in solved.iter().enumerate() {
        if let Some(sc) = slot {
            assert!(assigned[id] >= sc.fuel);
        }
    }

    // Also test atomic leaf restoration when node_count > max_nodes on non-splittable cert
    let mut solved_atomic = vec![Some(SolvedSubCert {
        id: 0,
        es: es.clone(),
        last_p: 3,
        rem: 1,
        fuel: 1,
        node_count: 5,
        cert: OmegaCert::Abundant,
    })];
    let atomic_skel = split_oversized_skeleton(SkeletonTree::Leaf(0), &mut solved_atomic, 1);
    assert!(matches!(atomic_skel, SkeletonTree::Leaf(0)));
    assert!(solved_atomic[0].is_some());

    // Test push_pending_leaf & build_skeleton
    let mut pending = Vec::new();
    let leaf = push_pending_leaf(&mut pending, &es, 3, 1);
    assert!(matches!(leaf, SkeletonTree::Leaf(0)));
    assert_eq!(pending.len(), 1);

    let table = OmegaPrimeTable::new();
    let cfg = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        shard_depth: 1,
        ..OmegaSearchConfig::default()
    };
    let (init_es, init_last_p, init_rem) = cfg.initial_state();
    let init_st = AbundancyState::from_entries(&init_es);
    let mut pending2 = Vec::new();
    let built = build_skeleton(
        &init_es,
        &init_st,
        init_last_p,
        init_rem,
        0,
        &cfg,
        &table,
        &mut pending2,
    );
    assert!(matches!(built, SkeletonTree::BranchNext { .. }));
    assert!(!pending2.is_empty());

    // Test pack_into_shards
    let make_sc = |id: usize, node_count: usize| SolvedSubCert {
        id,
        es: vec![],
        last_p: 3,
        rem: 0,
        fuel: 1,
        node_count,
        cert: OmegaCert::Abundant,
    };
    let packed = pack_into_shards(
        vec![make_sc(0, 3), make_sc(1, 2), make_sc(2, 4), make_sc(3, 5)],
        5,
    );
    assert_eq!(packed.len(), 3);
    assert_eq!(packed[0].len(), 2);
    assert_eq!(packed[1].len(), 1);
    assert_eq!(packed[2].len(), 1);
    assert!(pack_into_shards(vec![], 5).is_empty());
}

#[test]
fn test_configurable_max_recursion_depth_and_nested_work_stealing_determinism() {
    let table = OmegaPrimeTable::new();
    let es = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: false,
    }];

    // Very low recursion depth must fail with SearchExhausted
    let cfg_shallow = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        max_recursion_depth: 1,
        ..OmegaSearchConfig::default()
    };
    let err = build_omega_cert(&es, 3, 4, &cfg_shallow, &table, None)
        .expect_err("max_recursion_depth=1 should exhaust");
    assert!(
        matches!(err, OmegaCertError::SearchExhausted(ref msg) if msg.contains("max recursion depth (1)")),
        "unexpected error: {err:?}"
    );

    // Sequential (parallel_max_depth = 0) vs nested work-stealing (parallel_max_depth = 12)
    // must produce byte-for-byte identical OmegaCert ASTs.
    let cfg_seq = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        parallel_max_depth: 0,
        ..OmegaSearchConfig::default()
    };
    let cfg_par = OmegaSearchConfig {
        omega_max: 5,
        div3: true,
        parallel_max_depth: 12,
        ..OmegaSearchConfig::default()
    };
    let cert_seq = build_omega_cert(&es, 3, 4, &cfg_seq, &table, None)
        .expect("sequential build should succeed");
    let cert_par =
        build_omega_cert(&es, 3, 4, &cfg_par, &table, None).expect("parallel build should succeed");
    assert_eq!(cert_seq, cert_par);
    assert!(cert_par.node_count() > 10);
    assert!(verify_cert(cert_par.required_fuel(), &cert_par, &es, 3, 4));
}
