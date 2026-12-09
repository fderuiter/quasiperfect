use super::*;

#[test]
fn test_expand_work_units_skips_sigma_overflow_and_restores_state() {
    let comp_overflow = PrimePower {
        p: 5,
        two_e: 2,
        val: Uint::from_u64(25),
        sigma: Uint::from_u64(31),
        sigma_factors: vec![Uint::from_u64(31)],
        needs_rho: vec![],
        abundance_fp: 0,
    };
    let comp_safe = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(1),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: 0,
    };
    let components = vec![comp_overflow, comp_safe];

    let initial_s_l = Uint::MAX;
    let mut curr = WorkUnitExpansionState {
        n_l: Uint::from_u64(9),
        s_l: initial_s_l,
        last_idx: 0,
        factors: vec![3],
    };
    let target_bound = Uint::from_u128(u128::MAX);
    let mut paths = Vec::new();

    expand_work_units(&mut curr, &components, &target_bound, 1, 0, &mut paths);

    // Overflowing branch (p=5, sigma=31) must be skipped; safe branch (p=7, sigma=1) succeeds.
    assert_eq!(paths, vec![vec![3, 7]]);

    // Parent WorkUnitExpansionState must be restored cleanly after expand_work_units returns.
    let expected_state = WorkUnitExpansionState {
        n_l: Uint::from_u64(9),
        s_l: initial_s_l,
        last_idx: 0,
        factors: vec![3],
    };
    assert_eq!(curr, expected_state.clone());
    assert!(!format!("{:?}", curr).is_empty());
}

fn reference_expand_work_units_with_backbone(
    curr: &mut Prefix,
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    depth: usize,
    units: &mut Vec<Prefix>,
    backbone: &crate::backbone::SearchBackbone,
) {
    if curr.n_l > *target_bound {
        return;
    }
    if depth >= depth_limit {
        units.push(curr.clone());
        return;
    }

    for i in curr.last_idx..components.len() {
        let comp = &components[i];
        if !curr.factors.contains(&comp.p) {
            let row = &backbone.compatibility_matrix[i];
            let mut undo_buf = vec![0u64; curr.active_mask.len()];
            let saved_state = curr.capture_state_and_intersect(row, &mut undo_buf);
            if let Some(next_n_l) = saved_state.n_l.checked_mul(comp.val) {
                if next_n_l <= *target_bound {
                    if let Some(next_s_l) = saved_state.s_l.checked_mul(comp.sigma) {
                        curr.n_l = next_n_l;
                        curr.s_l = next_s_l;
                        curr.last_idx = i + 1;
                        curr.factors.push(comp.p);
                        curr.sigma_factors.extend_from_slice(&comp.sigma_factors);
                        for sf in &comp.sigma_factors {
                            if *sf <= Uint::from_u128(u64::MAX as u128) {
                                curr.sigma_factors_u64.push(sf.as_u64());
                            }
                        }

                        reference_expand_work_units_with_backbone(
                            curr,
                            components,
                            target_bound,
                            depth_limit,
                            depth + 1,
                            units,
                            backbone,
                        );
                    }
                }
            }
            curr.restore_state(&saved_state, &undo_buf);
        }
    }
}

fn reference_generate_work_units_with_backbone(
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(components.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(components, &lazy_cache);

    let mut units = Vec::new();
    for (i, comp) in components.iter().enumerate() {
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 && comp.p != 3 {
            continue;
        }
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
            continue;
        }
        let mut curr = Prefix {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
            sigma_factors_u64: {
                let mut su = Vec::new();
                for sf in &comp.sigma_factors {
                    if *sf <= Uint::from_u128(u64::MAX as u128) {
                        su.push(sf.as_u64());
                    }
                }
                su
            },
            sigma_factors: comp.sigma_factors.clone(),
            active_mask: backbone.compatibility_matrix[i].clone().into(),
            sigma_mod24: (comp.sigma % Uint::from_u64(24)).as_u32(),
            sigma_mod72: (comp.sigma % Uint::from_u64(72)).as_u32() as u8,
            sigma_mod5: (comp.sigma % Uint::from_u64(5)).as_u32() as u8,
            special_factor_parity: 0,
            euler_num: Uint::from_u64(comp.p),
            euler_den: Uint::from_u64(comp.p - 1),
            euler_overflowed: false,
        };
        reference_expand_work_units_with_backbone(
            &mut curr,
            components,
            target_bound,
            depth_limit,
            0,
            &mut units,
            &backbone,
        );
    }

    let mut paths: Vec<Vec<u64>> = units.into_iter().map(|u| u.factors).collect();
    paths.sort();
    paths.dedup();

    let mut ranges = Vec::new();
    if paths.is_empty() {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: paths[0].clone(),
        });
        for i in 0..paths.len() - 1 {
            ranges.push(RangeWorkUnit {
                partition,
                start_bound: paths[i].clone(),
                end_bound: paths[i + 1].clone(),
            });
        }
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: paths.last().unwrap().clone(),
            end_bound: vec![],
        });
    }
    ranges
}

#[test]
fn test_generate_work_units_matches_backbone_reference_across_partitions_and_edge_cases() {
    let partitions = [
        crate::obstruction::Mod3Partition::DivisibleBy3,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ];

    // 1. Empty component slice
    let empty: Vec<PrimePower> = Vec::new();
    let default_bound = Uint::from_u128(10u128.pow(12));
    for &partition in &partitions {
        for depth_limit in 0..=2 {
            assert_eq!(
                generate_work_units(&empty, &default_bound, depth_limit, partition),
                reference_generate_work_units_with_backbone(
                    &empty,
                    &default_bound,
                    depth_limit,
                    partition
                ),
            );
        }
    }

    // 2. Synthetic edge cases: duplicate primes, n_l overflow, n_l > target_bound,
    //    sigma overflow, and needs_rho cofactors.
    let synthetic = vec![
        PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 3,
            two_e: 4,
            val: Uint::from_u64(81),
            sigma: Uint::MAX,
            sigma_factors: vec![Uint::from_u64(11)],
            needs_rho: vec![Uint::from_u128(1_000_000_007u128 * 1_000_000_009u128)],
            abundance_fp: 0,
        },
        PrimePower {
            p: 5,
            two_e: 2,
            val: Uint::from_u64(25),
            sigma: Uint::from_u64(31),
            sigma_factors: vec![Uint::from_u64(31)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 5,
            two_e: 4,
            val: Uint::MAX,
            sigma: Uint::from_u64(781),
            sigma_factors: vec![Uint::from_u64(11), Uint::from_u64(71)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(1),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 11,
            two_e: 2,
            val: Uint::from_u64(121),
            sigma: Uint::from_u64(133),
            sigma_factors: vec![Uint::from_u64(7), Uint::from_u64(19)],
            needs_rho: vec![Uint::from_u128(1_000_000_033u128 * 1_000_000_087u128)],
            abundance_fp: 0,
        },
        PrimePower {
            p: 13,
            two_e: 2,
            val: Uint::from_u64(169),
            sigma: Uint::from_u64(183),
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(61)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
    ];

    for bound in [Uint::from_u64(50), Uint::from_u64(5_000), Uint::MAX] {
        for &partition in &partitions {
            for depth_limit in 0..=2 {
                assert_eq!(
                    generate_work_units(&synthetic, &bound, depth_limit, partition),
                    reference_generate_work_units_with_backbone(
                        &synthetic,
                        &bound,
                        depth_limit,
                        partition,
                    ),
                    "mismatch for partition={:?} depth_limit={} bound={}",
                    partition,
                    depth_limit,
                    bound,
                );
            }
        }
    }

    // 3. Realistic Phase 1 sieved components for both partitions
    let sieve_bound = Uint::from_u128(10u128.pow(20));
    let (div3_res, cop3_res) =
        crate::sieve::phase1_dual_partition_sieve_with_trace(60, 4, sieve_bound, None, None);
    for &partition in &partitions {
        let sieve_res = match partition {
            crate::obstruction::Mod3Partition::DivisibleBy3 => &div3_res,
            crate::obstruction::Mod3Partition::CoprimeTo3 => &cop3_res,
        };
        for depth_limit in 0..=2 {
            assert_eq!(
                generate_work_units(&sieve_res.components, &sieve_bound, depth_limit, partition),
                reference_generate_work_units_with_backbone(
                    &sieve_res.components,
                    &sieve_bound,
                    depth_limit,
                    partition,
                ),
                "sieve mismatch for partition={:?} depth_limit={}",
                partition,
                depth_limit,
            );
        }
    }
}

#[test]
fn test_work_unit_generation_avoids_backbone_and_standalone_builds_once_per_partition() {
    let checkpoint_src = include_str!("../checkpoint.rs");
    assert!(
        !checkpoint_src.contains("SearchBackbone::new"),
        "distributed/checkpoint.rs must not construct SearchBackbone during work-unit generation"
    );
    assert!(
        !checkpoint_src.contains("LazyFactorCache"),
        "distributed/checkpoint.rs must not allocate LazyFactorCache during work-unit generation"
    );

    let standalone_src = include_str!("../../standalone.rs");
    let standalone_prod = standalone_src
        .split("#[cfg(test)]\nmod tests")
        .next()
        .expect("standalone.rs must contain #[cfg(test)] mod tests");
    assert_eq!(
        standalone_prod.matches("SearchBackbone::new").count(),
        1,
        "standalone.rs must construct SearchBackbone::new via a single sequential per-partition slot"
    );
}

#[test]
fn test_phase2_init_benchmark_with_needs_rho_cofactors() {
    // Build a component list with 64-bit+ composite needs_rho cofactors so SearchBackbone::new
    // executes Pollard's rho factorization and verified primality proofs.
    let rho_cofactors: Vec<Uint> = [
        (1_000_000_007u128, 1_000_000_009u128),
        (1_000_000_021u128, 1_000_000_033u128),
        (1_000_000_087u128, 1_000_000_093u128),
        (1_000_000_097u128, 1_000_000_103u128),
        (1_000_000_123u128, 1_000_000_181u128),
        (1_000_000_207u128, 1_000_000_223u128),
        (1_000_000_241u128, 1_000_000_271u128),
        (1_000_000_289u128, 1_000_000_297u128),
        (1_000_000_321u128, 1_000_000_349u128),
        (1_000_000_363u128, 1_000_000_403u128),
        (1_000_000_409u128, 1_000_000_411u128),
        (1_000_000_427u128, 1_000_000_433u128),
    ]
    .into_iter()
    .map(|(a, b)| Uint::from_u128(a * b))
    .collect();

    let mut components: Vec<PrimePower> = primal::Primes::all()
        .skip(1)
        .take(rho_cofactors.len())
        .zip(rho_cofactors)
        .map(|(p, cofactor)| {
            let p_u64 = p as u64;
            let p_u = Uint::from_u64(p_u64);
            let val = p_u * p_u;
            let sigma = val + p_u + Uint::one();
            PrimePower {
                p: p_u64,
                two_e: 2,
                val,
                sigma,
                sigma_factors: vec![],
                needs_rho: vec![cofactor],
                abundance_fp: 0,
            }
        })
        .collect();
    // Ensure both partitions have components
    assert_eq!(components[0].p, 3);
    assert!(components.len() >= 12);

    let target_bound = Uint::from_u128(10u128.pow(24));
    let partition = crate::obstruction::Mod3Partition::DivisibleBy3;

    // Before: controller/work-unit generation with SearchBackbone::new
    let before_ctrl_start = Instant::now();
    let before_units =
        reference_generate_work_units_with_backbone(&components, &target_bound, 1, partition);
    let before_ctrl_elapsed = before_ctrl_start.elapsed();

    // Standalone Phase 2 backbone build (always required once for DFS)
    let standalone_bb_start = Instant::now();
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(components.len())
            .collect(),
    );
    let _backbone = crate::backbone::SearchBackbone::new(&components, &lazy_cache);
    let standalone_bb_elapsed = standalone_bb_start.elapsed();

    // After: lightweight work-unit generation without SearchBackbone::new
    let after_ctrl_start = Instant::now();
    let after_units = generate_work_units(&components, &target_bound, 1, partition);
    let after_ctrl_elapsed = after_ctrl_start.elapsed();

    assert_eq!(after_units, before_units);
    let before_standalone_total = before_ctrl_elapsed + standalone_bb_elapsed;
    let after_standalone_total = after_ctrl_elapsed + standalone_bb_elapsed;
    println!(
        "Phase 2 init benchmark ({} needs_rho components): controller_before={:?} controller_after={:?} standalone_before={:?} standalone_after={:?}",
        components.len(),
        before_ctrl_elapsed,
        after_ctrl_elapsed,
        before_standalone_total,
        after_standalone_total,
    );
    // Keep components alive across timing scope
    components.clear();
}

#[test]
fn test_build_range_work_units_sorts_dedups_and_handles_empty() {
    let part = crate::obstruction::Mod3Partition::DivisibleBy3;

    // Empty paths produce a single unbounded work unit.
    let empty = build_range_work_units(part, vec![]);
    assert_eq!(
        empty,
        vec![RangeWorkUnit {
            partition: part,
            start_bound: vec![],
            end_bound: vec![],
        }]
    );

    // Unsorted and duplicate paths produce a sorted, deduplicated contiguous chain.
    let ranges =
        build_range_work_units(part, vec![vec![3, 7], vec![3, 5], vec![3, 7], vec![3, 11]]);
    assert_eq!(
        ranges,
        vec![
            RangeWorkUnit {
                partition: part,
                start_bound: vec![],
                end_bound: vec![3, 5],
            },
            RangeWorkUnit {
                partition: part,
                start_bound: vec![3, 5],
                end_bound: vec![3, 7],
            },
            RangeWorkUnit {
                partition: part,
                start_bound: vec![3, 7],
                end_bound: vec![3, 11],
            },
            RangeWorkUnit {
                partition: part,
                start_bound: vec![3, 11],
                end_bound: vec![],
            },
        ]
    );
}

#[test]
fn test_is_small_odd_prime_and_recursive_work_units_complete_coverage() {
    assert!(!is_small_odd_prime(0));
    assert!(!is_small_odd_prime(1));
    assert!(is_small_odd_prime(2));
    assert!(is_small_odd_prime(3));
    assert!(!is_small_odd_prime(4));
    assert!(is_small_odd_prime(5));
    assert!(!is_small_odd_prime(9));
    assert!(!is_small_odd_prime(15));
    assert!(is_small_odd_prime(17));
    assert!(!is_small_odd_prime(25));
    assert!(is_small_odd_prime(97));
    assert!(!is_small_odd_prime(100));

    // Tiny bound (< 9) produces a single unbounded unit for DivisibleBy3.
    let tiny = generate_recursive_work_units(
        &Uint::from_u64(8),
        1,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    assert_eq!(tiny.len(), 1);
    assert!(tiny[0].start_bound.is_empty() && tiny[0].end_bound.is_empty());

    // Normal bound across both partitions produces a complete verified partition cover.
    let bound = Uint::from_u128(10u128.pow(12));
    let mut all_ranges =
        generate_recursive_work_units(&bound, 1, crate::obstruction::Mod3Partition::DivisibleBy3);
    all_ranges.extend(generate_recursive_work_units(
        &bound,
        1,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ));
    assert!(all_ranges.len() > 2);
    verify_both_partitions_complete(&all_ranges)
        .expect("recursive work units must form a complete partition cover");

    // Exercise even min_next_prime and max_branch_primes cap in expand_recursive_subtree_paths.
    let mut prefix = Vec::new();
    let mut paths = Vec::new();
    expand_recursive_subtree_paths(&mut prefix, Uint::one(), 4, &bound, 0, 2, &mut paths);
    assert_eq!(paths, vec![vec![5], vec![7]]);

    // Exercise prefix_prod > target_bound early exit.
    let mut over_paths = Vec::new();
    expand_recursive_subtree_paths(
        &mut prefix,
        Uint::from_u64(100),
        3,
        &Uint::from_u64(50),
        0,
        2,
        &mut over_paths,
    );
    assert!(over_paths.is_empty());

    // Ensure work_units.rs itself never constructs SearchBackbone or LazyFactorCache.
    let work_units_src = include_str!("../work_units.rs");
    assert!(!work_units_src.contains("SearchBackbone::new"));
    assert!(!work_units_src.contains("LazyFactorCache"));
}
