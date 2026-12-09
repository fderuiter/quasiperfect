use super::omega_cert::*;
use num_bigint::BigUint;
use num_traits::One;
use rayon::prelude::*;

#[test]
fn test_verifier_mirror_primality_and_exp_witnesses() {
    assert!(is_prime_check(2));
    assert!(is_prime_check(7));
    assert!(is_prime_check(1093));
    assert!(!is_prime_check(1));
    assert!(!is_prime_check(15));
    assert!(!is_prime_check(CATTANEO_PRIME_CHECK_BOUND));

    assert!(!is_composite(2));
    assert!(!is_composite(3));
    assert!(!is_composite(769));
    assert!(is_composite(0));
    assert!(is_composite(1));
    assert!(is_composite(4));
    assert!(is_composite(9));
    assert!(is_composite(769 * 769));

    assert!(!is_small_comp(13));
    assert!(is_small_comp(14));
    assert!(is_small_comp(15));
    assert!(is_small_comp(25));
    assert!(is_small_comp(49));
    assert!(is_small_comp(121));
    assert!(is_small_comp(169));
    assert!(!is_small_comp(17));

    assert!(!is_small_comp_wheel(13));
    assert!(is_small_comp_wheel(49));
    assert!(is_small_comp_wheel(121));
    assert!(is_small_comp_wheel(169));
    assert!(!is_small_comp_wheel(17));

    assert_eq!(sigma_pp_mod(3, 4, 1), 0);
    assert_eq!(sigma_pp_mod(3, 4, 0), 0);
    assert_eq!(sigma_pp_mod(3, 2, 13), 0);
    assert!(check_div6(35, 5));
    assert!(check_div6(49, 5));
    assert!(!check_div6(25, 7));
    assert!(!has_div_tree(29, 2, 5));

    let es = vec![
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
    assert!(check_exp_wit(&es, 11, 2, &ExpWitness::Mod8));
    assert!(check_exp_wit(&es, 7, 2, &ExpWitness::Mod3));
    assert!(check_exp_wit(&es, 11, 4, &ExpWitness::Coprime { q: 5 }));
    assert!(check_exp_wit(&es, 23, 2, &ExpWitness::Cattaneo { q: 7 }));
    assert!(!check_exp_wit(&es, 7, 4, &ExpWitness::Mod3));
    assert!(has_prime(3, &es));
    assert!(!has_prime(7, &es));
    assert!(!all_fixed(&es));
    assert_eq!(
        sigma_mod_list(7, &es),
        (sigma_pp_mod(5, 6, 7) * sigma_pp_mod(3, 4, 7)) % 7
    );
}

#[test]
fn test_cert_btree_and_ast_metrics() {
    let empty: CertBTree<u32> = CertBTree::from_sorted_slice(vec![]);
    assert_eq!(empty.lookup(7), None);

    let tree = CertBTree::from_sorted_slice(vec![(5, "a"), (11, "b"), (17, "c"), (23, "d")]);
    assert_eq!(tree.lookup(5), Some(&"a"));
    assert_eq!(tree.lookup(11), Some(&"b"));
    assert_eq!(tree.lookup(17), Some(&"c"));
    assert_eq!(tree.lookup(23), Some(&"d"));
    assert_eq!(tree.lookup(1), None);
    assert_eq!(tree.lookup(13), None);
    assert_eq!(tree.lookup(99), None);

    assert_eq!(OmegaCert::Abundant.node_count(), 1);
    assert_eq!(OmegaCert::Abundant.required_fuel(), 1);

    let split = OmegaCert::SplitExp {
        idx: 0,
        e_next: 4,
        wits: vec![],
        c_eq: Box::new(OmegaCert::Abundant),
        c_ge: Box::new(OmegaCert::Deficient { qs: vec![], t: 4 }),
    };
    assert_eq!(split.node_count(), 3);
    assert_eq!(split.required_fuel(), 2);

    let branch = OmegaCert::BranchNext {
        ps: vec![BranchChild {
            p: 5,
            e_init: 2,
            wits: vec![],
            child: split.clone(),
        }],
        t: 6,
        c_tail: Box::new(OmegaCert::MultilinearResolve { lifts: vec![] }),
    };
    assert_eq!(branch.node_count(), 5);
    assert_eq!(branch.required_fuel(), 3);

    let p5 = OmegaCert::P5Sweep {
        ln: "1".to_string(),
        ld: "1".to_string(),
        un: "1".to_string(),
        ud: "1".to_string(),
        lo: 7,
        hi: 11,
        depth: 0,
        exceptions: Box::new(CertBTree::from_sorted_slice(vec![
            (7, (2, vec![], OmegaCert::Abundant)),
            (11, (2, vec![], split)),
        ])),
    };
    assert_eq!(p5.node_count(), 7);
    assert_eq!(p5.required_fuel(), 3);
}

#[test]
fn test_verify_cert_negative_paths() {
    let es_base = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: false,
    }];
    // fuel == 0 always fails
    assert!(!verify_cert(0, &OmegaCert::Abundant, &es_base, 3, 1));
    // Abundant on non-abundant state fails
    assert!(!verify_cert(1, &OmegaCert::Abundant, &es_base, 3, 1));

    // Deficient negative paths: wrong qs len, last_p >= t, out-of-range q, missing prime
    assert!(!verify_cert(
        1,
        &OmegaCert::Deficient { qs: vec![5], t: 6 },
        &es_base,
        3,
        2
    ));
    assert!(!verify_cert(
        1,
        &OmegaCert::Deficient { qs: vec![], t: 3 },
        &es_base,
        3,
        0
    ));
    assert!(!verify_cert(
        1,
        &OmegaCert::Deficient { qs: vec![3], t: 6 },
        &es_base,
        3,
        1
    ));
    assert!(!verify_cert(
        1,
        &OmegaCert::Deficient { qs: vec![7], t: 8 },
        &es_base,
        3,
        1
    ));

    // SplitExp negative paths: out-of-bounds idx, already fixed, odd e_next, e >= e_next, missing wit
    assert!(!verify_cert(
        2,
        &OmegaCert::SplitExp {
            idx: 5,
            e_next: 6,
            wits: vec![],
            c_eq: Box::new(OmegaCert::Abundant),
            c_ge: Box::new(OmegaCert::Abundant),
        },
        &es_base,
        3,
        1
    ));
    assert!(!verify_cert(
        2,
        &OmegaCert::SplitExp {
            idx: 0,
            e_next: 5,
            wits: vec![],
            c_eq: Box::new(OmegaCert::Abundant),
            c_ge: Box::new(OmegaCert::Abundant),
        },
        &es_base,
        3,
        1
    ));
    assert!(!verify_cert(
        2,
        &OmegaCert::SplitExp {
            idx: 0,
            e_next: 8,
            wits: vec![], // missing witness for k=6
            c_eq: Box::new(OmegaCert::Abundant),
            c_ge: Box::new(OmegaCert::Abundant),
        },
        &es_base,
        3,
        1
    ));

    // BranchNext negative paths: rem == 0, last_p >= t, missing prime in check_comp_outside, bad child e_init
    assert!(!verify_cert(
        2,
        &OmegaCert::BranchNext {
            ps: vec![],
            t: 6,
            c_tail: Box::new(OmegaCert::Abundant),
        },
        &es_base,
        3,
        0
    ));
    assert!(!verify_cert(
        2,
        &OmegaCert::BranchNext {
            ps: vec![],
            t: 6,
            c_tail: Box::new(OmegaCert::Abundant),
        },
        &es_base,
        3,
        1
    ));
    assert!(!verify_cert(
        2,
        &OmegaCert::BranchNext {
            ps: vec![BranchChild {
                p: 5,
                e_init: 3, // odd e_init invalid
                wits: vec![],
                child: OmegaCert::Abundant,
            }],
            t: 6,
            c_tail: Box::new(OmegaCert::Abundant),
        },
        &es_base,
        3,
        1
    ));

    // LastPrimeRange negative paths: rem > 1, last_p >= lo, invalid P6Witness::Disc
    assert!(!verify_cert(
        1,
        &OmegaCert::LastPrimeRange {
            lo: 5,
            hi: 7,
            wits: vec![],
        },
        &es_base,
        3,
        2
    ));
    assert!(!verify_cert(
        1,
        &OmegaCert::LastPrimeRange {
            lo: 3,
            hi: 7,
            wits: vec![],
        },
        &es_base,
        3,
        1
    ));
    assert!(!verify_cert(
        1,
        &OmegaCert::LastPrimeRange {
            lo: 5,
            hi: 5,
            wits: vec![(
                5,
                P6Witness::Disc {
                    s: "not_a_num".to_string()
                }
            )],
        },
        &es_base,
        3,
        1
    ));

    // P5Sweep negative paths: non-numeric bounds, zero denom, lo < 7
    assert!(!verify_cert(
        1,
        &OmegaCert::P5Sweep {
            ln: "bad".to_string(),
            ld: "1".to_string(),
            un: "1".to_string(),
            ud: "1".to_string(),
            lo: 7,
            hi: 11,
            depth: 0,
            exceptions: Box::new(CertBTree::Empty),
        },
        &es_base,
        3,
        2
    ));
    assert!(!verify_cert(
        1,
        &OmegaCert::P5Sweep {
            ln: "1".to_string(),
            ld: "0".to_string(),
            un: "1".to_string(),
            ud: "1".to_string(),
            lo: 7,
            hi: 11,
            depth: 0,
            exceptions: Box::new(CertBTree::Empty),
        },
        &es_base,
        3,
        2
    ));

    // MultilinearResolve negative paths: bad idx, bad exponent, not abundant after lift
    assert!(!verify_cert(
        1,
        &OmegaCert::MultilinearResolve {
            lifts: vec![(9, 6, vec![])],
        },
        &es_base,
        3,
        1
    ));
    assert!(!verify_cert(
        1,
        &OmegaCert::MultilinearResolve {
            lifts: vec![(0, 6, vec![(4, ExpWitness::Mod8)])],
        },
        &es_base,
        3,
        1
    ));
}

#[test]
fn test_p5_helpers_and_prime_table_witness_discovery() {
    assert_eq!(p5_pmin_cap(&BigUint::from(100u64)), BigUint::one());
    assert_eq!(
        p5_pmin_cap(&BigUint::from(3_000_000u64)),
        BigUint::from(2_000_000u64)
    );
    assert_eq!(
        p5_pmin_cap(&BigUint::from(2_000_000_000_000u64)),
        BigUint::from(1_000_000_000_000u64)
    );
    assert_eq!(
        p5_pmin_cap(&BigUint::from(2_000_000_000_000_000_000u64)),
        BigUint::from(1_000_000_000_000_000_000u64)
    );

    assert!(check_p5_fast(
        true,
        &BigUint::from(3u64),
        &BigUint::from(2u64),
        &BigUint::from(3u64),
        &BigUint::from(2u64),
        &BigUint::from(10u64),
        49
    ));

    let table = OmegaPrimeTable::default();
    assert!(table.is_prime(2));
    let big_prime = table.next_prime_gt(CATTANEO_PRIME_CHECK_BOUND);
    assert!(big_prime > CATTANEO_PRIME_CHECK_BOUND);
    assert!(table.is_prime(big_prime));
    assert!(!table.is_prime(big_prime + 2 * 3 * 5));
    assert_eq!(table.next_prime_gt(0), 2);
    assert_eq!(table.next_prime_gt(1), 2);
    assert_eq!(table.next_prime_gt(2), 3);
    assert_eq!(table.next_prime_gt(3), 5);
    assert_eq!(table.next_prime_gt(4), 5);
    assert_eq!(table.first_k_primes_gt(3, 3), vec![5, 7, 11]);
    assert_eq!(table.primes_in_open(3, 12), vec![5, 7, 11]);

    assert_eq!(table.find_smallest_divisor(2), None);
    assert_eq!(table.find_smallest_divisor(17), None);
    assert_eq!(table.find_smallest_divisor(91), Some(7));

    let es = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: true,
    }];
    assert_eq!(table.find_exp_witness(&es, 11, 2), Some(ExpWitness::Mod8));
    assert_eq!(table.find_exp_witness(&es, 7, 2), Some(ExpWitness::Mod3));
    let (e_min, wits) = table.find_min_valid_exp(&es, 11, 2, 20);
    assert!(e_min >= 4);
    assert!(!wits.is_empty());

    let l_num = l_num_of(&es);
    let l_den = l_den_of(&es);
    let u_num = u_num_of(&es);
    let u_den = u_den_of(&es);
    assert_eq!(
        table.find_p6_witness(&es, &l_num, &l_den, &u_num, &u_den, 91),
        Some(P6Witness::Comp { d: 7 })
    );
    assert_eq!(
        table.find_p6_witness(&es, &l_num, &l_den, &u_num, &u_den, 11),
        Some(P6Witness::ModM)
    );
}

#[test]
fn test_abundancy_state_incremental_matches_full_folds_on_all_transitions() {
    let assert_matches = |label: &str, es: &[OmegaEntry], st: &AbundancyState| {
        assert_eq!(st.l_num, l_num_of(es), "{label}: l_num mismatch");
        assert_eq!(st.l_den, l_den_of(es), "{label}: l_den mismatch");
        assert_eq!(st.u_num, u_num_of(es), "{label}: u_num mismatch");
        assert_eq!(st.u_den, u_den_of(es), "{label}: u_den mismatch");
        assert_eq!(st.factors.len(), es.len(), "{label}: factors len mismatch");
    };

    // Initial state
    let mut es = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: false,
    }];
    let mut st = AbundancyState::from_entries(&es);
    assert_matches("initial", &es, &st);

    // BranchNext / P5Sweep prepend transitions
    for (p, e) in [(5u64, 6u32), (17, 2), (37, 22), (73, 4)] {
        let entry = OmegaEntry { p, e, fixed: false };
        es.insert(0, entry.clone());
        st = st.with_prepended(&entry);
        assert_matches(&format!("prepend p={p}^{e}"), &es, &st);
    }

    // SplitExp c_eq (fix entry at idx = 2)
    let idx_fix = 2;
    let es_eq = update_entry(&es, idx_fix, es[idx_fix].e, true);
    let st_eq = st.with_updated(idx_fix, &es_eq[idx_fix]);
    assert_matches("split_exp c_eq", &es_eq, &st_eq);

    // SplitExp c_ge (lift unfixed exponent at idx = 2)
    let es_ge = update_entry(&es, idx_fix, es[idx_fix].e + 4, false);
    let st_ge = st.with_updated(idx_fix, &es_ge[idx_fix]);
    assert_matches("split_exp c_ge", &es_ge, &st_ge);

    // MultilinearResolve sequential in-place lifts on multiple unfixed entries
    let mut ml_es = es.clone();
    let mut ml_st = st.clone();
    for (idx, delta) in [(0usize, 2u32), (1, 4), (3, 2)] {
        let updated = OmegaEntry {
            p: ml_es[idx].p,
            e: ml_es[idx].e + delta,
            fixed: false,
        };
        ml_es[idx] = updated.clone();
        ml_st.update_in_place(idx, &updated);
        assert_matches(&format!("multilinear idx={idx}"), &ml_es, &ml_st);
    }

    // Empty state (coprime to 3 initial state)
    let empty_es: Vec<OmegaEntry> = Vec::new();
    let empty_st = AbundancyState::from_entries(&empty_es);
    assert_matches("empty", &empty_es, &empty_st);
}

#[test]
fn test_cattaneo_witness_cache_parity_and_es_independence() {
    let cached = OmegaPrimeTable::with_caching(true);
    let uncached = OmegaPrimeTable::with_caching(false);

    let es_div3 = vec![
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
    let es_no5 = vec![OmegaEntry {
        p: 3,
        e: 4,
        fixed: true,
    }];
    let es_empty: Vec<OmegaEntry> = Vec::new();

    let primes = [7u64, 11, 13, 17, 19, 23, 29, 31, 37, 41, 53, 61, 73, 101];
    let exps = [2u32, 4, 6, 8, 10, 12, 14, 16, 18, 22];

    // Query twice across varying `es` slices to exercise both cache misses and cache hits
    // while confirming `es`-dependent `Coprime` and `Mod3` checks are never cached across `es`.
    for _pass in 0..2 {
        for &p in &primes {
            for &k in &exps {
                for es in [&es_div3[..], &es_no5[..], &es_empty[..]] {
                    let w_cached = cached.find_exp_witness(es, p, k);
                    let w_uncached = uncached.find_exp_witness(es, p, k);
                    assert_eq!(
                        w_cached, w_uncached,
                        "witness mismatch for p={p}, k={k}, es={es:?}"
                    );
                    if let Some(ref w) = w_cached {
                        assert!(
                            check_exp_wit(es, p, k, w),
                            "returned witness {w:?} failed check_exp_wit for p={p}, k={k}"
                        );
                    }
                }
            }
        }
    }

    // Specifically verify Coprime witness for (p=11, k=4) depends on whether 5 is in `es`
    assert_eq!(
        cached.find_exp_witness(&es_div3, 11, 4),
        Some(ExpWitness::Coprime { q: 5 })
    );
    assert_eq!(
        cached.find_exp_witness(&es_no5, 11, 4),
        uncached.find_exp_witness(&es_no5, 11, 4)
    );
    assert_ne!(
        cached.find_exp_witness(&es_no5, 11, 4),
        Some(ExpWitness::Coprime { q: 5 })
    );

    // Concurrent Rayon lookup parity
    let pairs: Vec<(u64, u32)> = primes
        .iter()
        .flat_map(|&p| exps.iter().map(move |&k| (p, k)))
        .collect();
    let par_results: Vec<Option<ExpWitness>> = pairs
        .par_iter()
        .map(|&(p, k)| cached.find_exp_witness(&es_empty, p, k))
        .collect();
    for (&(p, k), w_par) in pairs.iter().zip(par_results.iter()) {
        assert_eq!(*w_par, uncached.find_exp_witness(&es_empty, p, k));
        if let Some(w) = w_par {
            assert!(check_exp_wit(&es_empty, p, k, w));
        }
    }
}
