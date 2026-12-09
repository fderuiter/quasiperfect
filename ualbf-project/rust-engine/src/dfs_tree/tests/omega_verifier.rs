use super::omega_cert::*;
use num_bigint::BigUint;
use num_traits::One;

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
