use super::*;

#[test]
fn test_emit_bounded_proof_tree_deterministic_and_sound_schema() {
    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());
    let cert1 = emit_bounded_proof_tree(10_000);
    let cert2 = emit_bounded_proof_tree(10_000);
    assert_eq!(cert1, cert2, "Proof-tree emission must be deterministic");
    assert_eq!(cert1.bound, "10000");

    let json = serde_json::to_string(&cert1).unwrap();
    assert!(
        !json.contains("cdg_forced_cascade"),
        "Emitted proof tree must never contain unsound cdg_forced_cascade"
    );
    assert!(
        !json.contains("ruleB_pruning"),
        "Emitted proof tree must never contain unverified ruleB_pruning"
    );
    assert!(
        json.contains("abundancy_tail_bound"),
        "Bound 10,000 should be refuted directly by abundancy_tail_bound"
    );

    let cert_100k = emit_bounded_proof_tree(100_000);
    let json_100k = serde_json::to_string(&cert_100k).unwrap();
    assert!(
        json_100k.contains("split_prime_power")
            && (json_100k.contains("split_min_prime")
                || json_100k.contains("abundancy_tail_bound")),
        "Emitted proof tree at 100,000 should exercise both prime-power splits and complete recursive tail/min-prime rules"
    );
    assert!(
        json_100k.contains("mod8_exp_bound"),
        "Emitted proof tree at 100,000 should exercise mod8_exp_bound before bipartition fallback"
    );
}

#[test]
fn test_forced_div_overflow_returns_none_and_terminates_at_u128_max() {
    use crate::proof_tree_io::{CertLeafReason, CertTreeNode};

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    // 3^324 > Uint::MAX (512-bit), so checked_pow overflows and forced_div returns None.
    let mut overflow_pow_state = CertBranchState::root();
    overflow_pow_state.higher_divs.push((3, 324));
    assert_eq!(overflow_pow_state.forced_div(), None);

    // Even when bound == Uint::MAX, build_proof_tree_node terminates immediately with TargetBound.
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let node = build_proof_tree_node(&overflow_pow_state, Uint::MAX, &mut ctx).unwrap();
    assert_eq!(
        node,
        CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        }
    );

    // Multiplication overflow in forced_div also returns None and terminates with TargetBound.
    let mut overflow_mul_state = CertBranchState::root();
    overflow_mul_state.prefix_prod = Uint::MAX / Uint::from_u64(2);
    overflow_mul_state.higher_divs.push((3, 2));
    assert_eq!(overflow_mul_state.forced_div(), None);
    let node_mul = build_proof_tree_node(&overflow_mul_state, Uint::MAX, &mut ctx).unwrap();
    assert_eq!(
        node_mul,
        CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        }
    );
}

#[test]
fn test_with_exact_and_bipartition_checked_arithmetic_no_panic_or_wrap() {
    // with_exact returns structured ArithmeticOverflow when prefix_prod * p^(2e) overflows U512.
    let mut large_state = CertBranchState::root();
    large_state.prefix_prod = Uint::MAX / Uint::from_u64(2);
    let err = large_state.with_exact(3, 1).unwrap_err();
    assert!(matches!(err, ProofTreeError::ArithmeticOverflow { .. }));
    assert!(err.to_string().contains("overflow"));

    // Bipartition: 2 * z^2 * prefix_prod + 1 overflow returns ArithmeticOverflow.
    let err_two_n =
        cert_bipartition_leaf_reason(3, Uint::MAX / Uint::from_u64(4), Uint::from_u64(13))
            .unwrap_err();
    assert!(matches!(
        err_two_n,
        ProofTreeError::ArithmeticOverflow { .. }
    ));

    // Bipartition: sigma_prefix * sigma(z^2) overflow returns ArithmeticOverflow.
    let prefix_prod = (Uint::MAX / Uint::from_u64(18)) - Uint::one();
    let sigma_prefix = Uint::from_u64(18) * prefix_prod + Uint::one();
    let err_sigma = cert_bipartition_leaf_reason(3, prefix_prod, sigma_prefix).unwrap_err();
    assert!(matches!(
        err_sigma,
        ProofTreeError::ArithmeticOverflow {
            context: "bipartition sigma_prefix * sigma(z^2)"
        }
    ));
}

#[test]
fn test_emit_bounded_proof_tree_checked_respects_cancellation_flag() {
    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());
    let shutdown = std::sync::atomic::AtomicBool::new(true);
    let err = emit_bounded_proof_tree_checked(10_000, Some(&shutdown), false).unwrap_err();
    assert!(matches!(err, ProofTreeError::Interrupted { .. }));
    assert!(err.to_string().contains("interrupted"));
}

#[test]
fn test_complete_recursive_proof_tree_scales_past_10e12_deterministically() {
    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());
    let bound_13: u128 = 10_000_000_000_000;
    let cert_a = emit_bounded_proof_tree(bound_13);
    let cert_b = emit_bounded_proof_tree(bound_13);
    assert_eq!(cert_a, cert_b, "Proof-tree emission must be deterministic");
    assert_eq!(cert_a.bound, bound_13.to_string());

    let bound_14: u128 = 100_000_000_000_000;
    let cert_14 = emit_bounded_proof_tree(bound_14);
    let mut max_exp = std::collections::HashMap::new();
    let mut saw_tail = false;
    let mut saw_split_min = false;
    collect_tree_stats(
        &cert_14.tree,
        &mut max_exp,
        &mut saw_tail,
        &mut saw_split_min,
    );

    assert!(
        saw_tail,
        "Expected AbundancyTailBound leaves in complete recursive proof tree"
    );
    assert!(
        saw_split_min,
        "Expected SplitMinPrime dynamic next-prime bound nodes in complete recursive proof tree"
    );
    // Unbounded even exponents: 3^(2e) must exceed 2e = 8 (i.e. e >= 5, 2e >= 10) at bound 10^14.
    let max_e_3 = max_exp.get(&3).copied().unwrap_or(0);
    assert!(
        max_e_3 >= 10,
        "Expected unbounded even exponents for p=3 (e >= 10, 2e >= 20), got max e={}",
        max_e_3
    );
    // Prime p=5 has mod-8 obstructions at 5^2 (sigma=31) and 5^4 (sigma=781=11*71),
    // yet its higher exponents 5^6, 5^8, 5^10... must still be explored rather than dropped.
    let max_e_5 = max_exp.get(&5).copied().unwrap_or(0);
    assert!(
        max_e_5 >= 5,
        "Expected p=5 higher exponents (e >= 5, 2e >= 10) to be explored despite low-power mod-8 obstructions, got max e={}",
        max_e_5
    );
}

#[test]
fn test_single_prime_quadratic_and_two_prime_terminal_helpers() {
    // At prefix 3^2 = 9 (sigma = 13), min_prime = 5, bound = 100:
    // 9 * 5^4 = 5625 > 100, so SinglePrimeQuadratic must refute the entire tail.
    let state_3 = CertBranchState::root().with_exact(3, 1).unwrap();
    assert!(
        cert_check_single_prime_quadratic(&state_3, Uint::from_u64(100)),
        "SinglePrimeQuadratic should refute prefix=9, min_prime=5 for bound=100"
    );
    // For bound = 10^14 and min_prime = 320_001 (> 316,227), 9 * 320001^4 > 10^14,
    // so SinglePrimeQuadratic refutes all primes q >= 320,001 without any sieve cap.
    let state_high_min = state_3.with_min_prime(320_001);
    assert!(
        cert_check_single_prime_quadratic(&state_high_min, Uint::from_u128(100_000_000_000_000)),
        "SinglePrimeQuadratic must handle primes above 316,227 without truncation"
    );
    // At prefix 3^2 = 9, min_prime = 5, bound = 100_000:
    // 9 * 5^6 = 140,625 > 100,000, so TwoPrimeTerminal should refute the branch.
    let p_max = cert_check_two_prime_terminal(&state_3, Uint::from_u64(100_000), 2000);
    assert!(
        p_max.is_some(),
        "TwoPrimeTerminal should refute prefix=9, min_prime=5 for bound=100_000"
    );
}

#[test]
fn test_generate_recursive_work_units_covers_both_partitions_without_components() {
    let target_bound = Uint::from_u128(100_000_000_000_000);
    let mut ranges = crate::distributed::generate_recursive_work_units(
        &target_bound,
        1,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    );
    ranges.extend(crate::distributed::generate_recursive_work_units(
        &target_bound,
        1,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ));
    assert!(
        ranges.len() >= 4,
        "Expected multiple recursive subtree work units, got {}",
        ranges.len()
    );
    crate::distributed::verify_both_partitions_complete(&ranges).expect(
        "Recursive work units must form a complete continuous cover for both mod-3 partitions",
    );
}

#[test]
fn test_emit_bounded_proof_tree_emits_new_leaf_reasons() {
    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());
    fn collect_reasons(node: &crate::proof_tree_io::CertTreeNode, out: &mut Vec<String>) {
        match node {
            crate::proof_tree_io::CertTreeNode::Leaf { reason } => {
                let v = serde_json::to_value(reason).expect("serialize leaf reason");
                if let Some(kind) = v.get("kind").and_then(|k| k.as_str()) {
                    out.push(kind.to_string());
                }
            }
            crate::proof_tree_io::CertTreeNode::SplitPrimePower {
                not_div,
                exact,
                higher,
                ..
            } => {
                collect_reasons(not_div, out);
                collect_reasons(exact, out);
                collect_reasons(higher, out);
            }
            crate::proof_tree_io::CertTreeNode::SplitMinPrime {
                no_more,
                children,
                tail,
                ..
            } => {
                collect_reasons(no_more, out);
                for ch in children {
                    collect_reasons(&ch.tree, out);
                }
                collect_reasons(tail, out);
            }
            crate::proof_tree_io::CertTreeNode::SplitBipartition { children, .. } => {
                for ch in children {
                    collect_reasons(&ch.tree, out);
                }
            }
            crate::proof_tree_io::CertTreeNode::BranchNextPrime {
                no_more,
                children,
                tail,
                ..
            } => {
                collect_reasons(no_more, out);
                for ch in children {
                    collect_reasons(&ch.tree, out);
                }
                collect_reasons(tail, out);
            }
            crate::proof_tree_io::CertTreeNode::ShardRef { .. } => {}
        }
    }

    // Bound 1_000_000 exercises Mod8ExpBound and AbundancyTailBound in a single emitted proof tree.
    let cert = emit_bounded_proof_tree(1_000_000);
    let mut kinds = Vec::new();
    collect_reasons(&cert.tree, &mut kinds);
    assert!(
        kinds.iter().any(|k| k == "mod8_exp_bound"),
        "expected mod8_exp_bound leaf in tree, got: {:?}",
        kinds
    );
    assert!(
        kinds.iter().any(|k| k == "abundancy_tail_bound"),
        "expected abundancy_tail_bound leaf in tree, got: {:?}",
        kinds
    );

    // Direct Div3Omega7 leaf emission on 3^4 * 5^6 (abundancy ~1.867, k_max=1 -> 1.867*7/6 > 2,
    // so AbundancyTailBound does not fire, while z_max=13 leaves only 5 odd primes <= 13 < 7).
    let div3_state = CertBranchState::root()
        .with_exact(3, 2)
        .unwrap()
        .with_exact(5, 3)
        .unwrap();
    let div3_bound = div3_state.prefix_prod * Uint::from_u64(13 * 13);
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let div3_node = build_proof_tree_node(&div3_state, div3_bound, &mut ctx)
        .expect("build_proof_tree_node should succeed for Div3Omega7");
    match div3_node {
        crate::proof_tree_io::CertTreeNode::Leaf {
            reason: crate::proof_tree_io::CertLeafReason::Div3Omega7 { .. },
        } => {}
        other => panic!("expected Leaf(Div3Omega7), got: {:?}", other),
    }

    // Direct Coprime3Omega8 leaf emission on 3 ∤ N with 5^6 * 7^2 * 11^16 * 13^6 * 17^2 * 31^2
    // (prefix_prod ~4.7e34, bound = prefix_prod * 19^2 ~1.7e37;
    // abundancy ~1.902, min_prime=19, k_max=1 -> 1.902*19/18 ~2.008 > 2, euler ~1.909 < 2.0442,
    // while z_max=19 leaves only 7 odd primes coprime to 3 < 8).
    let cop3_state = CertBranchState::root()
        .with_excluded(3)
        .with_exact(5, 3)
        .unwrap()
        .with_exact(7, 1)
        .unwrap()
        .with_exact(11, 8)
        .unwrap()
        .with_exact(13, 3)
        .unwrap()
        .with_exact(17, 1)
        .unwrap()
        .with_exact(31, 1)
        .unwrap();
    let cop3_bound = cop3_state.prefix_prod * Uint::from_u64(19 * 19);
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let cop3_node = build_proof_tree_node(&cop3_state, cop3_bound, &mut ctx)
        .expect("build_proof_tree_node should succeed for Coprime3Omega8");
    match cop3_node {
        crate::proof_tree_io::CertTreeNode::Leaf {
            reason: crate::proof_tree_io::CertLeafReason::Coprime3Omega8 { .. },
        } => {}
        other => panic!("expected Leaf(Coprime3Omega8), got: {:?}", other),
    }

    // Direct EulerCeiling leaf emission on a branch with [3, 5, 7, 11] (Euler prod = 2.40625 >= 2.0522).
    let state = CertBranchState::root()
        .with_higher(3, 1)
        .unwrap()
        .with_higher(5, 1)
        .unwrap()
        .with_higher(7, 1)
        .unwrap()
        .with_higher(11, 1)
        .unwrap();
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let node = build_proof_tree_node(&state, Uint::from_u128(10u128.pow(14)), &mut ctx)
        .expect("build_proof_tree_node should succeed");
    match node {
        crate::proof_tree_io::CertTreeNode::Leaf {
            reason: crate::proof_tree_io::CertLeafReason::EulerCeiling,
        } => {}
        other => panic!("expected Leaf(EulerCeiling), got: {:?}", other),
    }
}

#[test]
fn test_emit_sharded_proof_tree_bundle_determinism_and_u512_support() {
    use sha2::{Digest, Sha256};

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    let bound_45 = proof_tree_bundle_max_bound();
    assert_eq!(bound_45.to_string().len(), 46); // 10^45 has 46 digits

    // Verify U512 arithmetic handles prime powers > u128::MAX without overflow.
    let big_state = CertBranchState::root().with_exact(3, 45).unwrap();
    assert!(big_state.prefix_prod > Uint::from_u128(u128::MAX));
    assert_eq!(big_state.to_cert_branch_ctx().exact_vals, vec![(3, 45)]);

    // Emit a sharded bundle for N <= 10^12 at shard_depth = 2 twice and verify determinism.
    let pid = std::process::id();
    let dir1 = std::env::temp_dir().join(format!("ualbf_sharded_test1_{}", pid));
    let dir2 = std::env::temp_dir().join(format!("ualbf_sharded_test2_{}", pid));
    let _ = std::fs::remove_dir_all(&dir1);
    let _ = std::fs::remove_dir_all(&dir2);

    let bound_12 = Uint::from_u128(1_000_000_000_000);
    let sum1 = emit_sharded_proof_tree_bundle(bound_12, &dir1, 2, None, false)
        .expect("first sharded bundle emission should succeed");
    let sum2 = emit_sharded_proof_tree_bundle(bound_12, &dir2, 2, None, false)
        .expect("second sharded bundle emission should succeed");

    assert!(sum1.shard_count > 0, "expected at least one shard");
    assert_eq!(sum1.shard_count, sum2.shard_count);
    assert_eq!(sum1.total_nodes, sum2.total_nodes);
    assert_eq!(sum1.total_leaves, sum2.total_leaves);
    assert_eq!(sum1.eliminated_branches, sum2.eliminated_branches);
    assert!(sum1.total_nodes > 0);
    assert!(sum1.total_leaves > 0);
    assert!(sum1.eliminated_branches >= sum1.total_leaves);
    assert_eq!(sum1.root_sha256, sum2.root_sha256);
    assert_eq!(sum1.manifest_sha256, sum2.manifest_sha256);

    let manifest_bytes = std::fs::read(&sum1.manifest_path).unwrap();
    let manifest: crate::proof_tree_io::ProofTreeBundleManifest =
        serde_json::from_slice(&manifest_bytes).unwrap();
    assert_eq!(manifest.bound, "1000000000000");
    assert_eq!(manifest.root_file, "root.json");
    assert_eq!(manifest.shards.len(), sum1.shard_count);

    let root_bytes = std::fs::read(dir1.join(&manifest.root_file)).unwrap();
    assert_eq!(
        hex::encode(Sha256::digest(&root_bytes)),
        manifest.root_sha256
    );
    let root_cert: crate::proof_tree_io::ProofTreeCertificate =
        serde_json::from_slice(&root_bytes).unwrap();
    let (mut json_nodes, mut json_leaves) = count_cert_tree_nodes_and_leaves(&root_cert.tree);

    for spec in &manifest.shards {
        let shard_bytes = std::fs::read(dir1.join(&spec.file)).unwrap();
        assert_eq!(hex::encode(Sha256::digest(&shard_bytes)), spec.sha256);
        assert!(
            shard_bytes.ends_with(b"\n") && !shard_bytes[..shard_bytes.len() - 1].contains(&b'\n'),
            "shard JSON '{}' must be compact single-line JSON",
            spec.file
        );
        let shard: crate::proof_tree_io::ProofTreeShardFile =
            serde_json::from_slice(&shard_bytes).unwrap();
        assert_eq!(shard.shard_id, spec.shard_id);
        assert_eq!(shard.bound, manifest.bound);
        assert_eq!(shard.ctx, spec.expected_ctx);
        let (sn, sl) = count_cert_tree_nodes_and_leaves(&shard.tree);
        json_nodes += sn;
        json_leaves += sl;
    }
    assert_eq!(sum1.total_nodes, json_nodes);
    assert_eq!(sum1.total_leaves, json_leaves);

    let _ = std::fs::remove_dir_all(&dir1);
    let _ = std::fs::remove_dir_all(&dir2);
}

#[test]
fn test_cert_find_bad_mod8_prime_factor_large_prime_powers() {
    use crate::math::factorization::{
        is_compositeness_witness_recording_enabled, quick_factor_u256,
        reset_witness_shard_mutex_acquisitions, witness_shard_mutex_acquisitions,
    };

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .write()
        .unwrap_or_else(|e| e.into_inner());
    let was_enabled = is_compositeness_witness_recording_enabled();
    reset_witness_shard_mutex_acquisitions();

    for (p, two_e) in [(11u64, 16u32), (23u64, 12u32), (3u64, 36u32)] {
        let s = cert_sigma_prime_pow(p, two_e)
            .unwrap_or_else(|| panic!("sigma({}^{}) should fit in Uint", p, two_e));
        let got = cert_find_bad_mod8_prime_factor(s);

        let expected = {
            let _guard = crate::math::factorization::CompositenessWitnessRecordingGuard::disable();
            quick_factor_u256(s)
                .factors()
                .iter()
                .filter_map(|f| f.try_as_u64())
                .filter(|&q| q != 2 && (q % 8 == 5 || q % 8 == 7))
                .min()
        };
        assert_eq!(
            got, expected,
            "unexpected bad mod-8 prime factor for sigma({}^{}) = {}",
            p, two_e, s
        );

        if let Some(q) = got {
            assert!(cert_is_prime(q), "returned factor {} must be prime", q);
            assert!(
                q != 2 && (q % 8 == 5 || q % 8 == 7),
                "returned factor {} must satisfy q != 2 and q % 8 in {{5, 7}}",
                q
            );
            assert_eq!(
                s % Uint::from_u64(q),
                Uint::zero(),
                "returned factor {} must divide sigma({}^{}) = {}",
                q,
                p,
                two_e,
                s
            );
        }
    }

    assert_eq!(
        is_compositeness_witness_recording_enabled(),
        was_enabled,
        "witness recording flag must be restored after cert_find_bad_mod8_prime_factor"
    );
    assert_eq!(
        witness_shard_mutex_acquisitions(),
        0,
        "cert_find_bad_mod8_prime_factor must not leak compositeness witnesses globally"
    );
}

#[test]
fn test_proof_tree_sieve_cache_reuse_across_descendants() {
    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());
    // Full proof tree emission should populate and reuse the (p, e) sieve cache across descendants.
    let mut tree_ctx = ProofTreeBuildCtx::new(None, false);
    let _tree = build_proof_tree_node(
        &CertBranchState::root(),
        Uint::from_u128(1_000_000_000_000),
        &mut tree_ctx,
    )
    .expect("build_proof_tree_node should succeed");
    assert!(
        tree_ctx.sieve_cache_len() > 0,
        "expected sieve_cache to be populated during proof-tree emission"
    );
    assert!(
        tree_ctx.sieve_cache_hits() > 0,
        "expected descendant nodes to reuse cached (p, e) sieve entries"
    );

    // Explicitly verify that an ancestor (11, 8) (sigma(11^16)) is cached once and reused by a descendant.
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let parent = CertBranchState::root()
        .with_excluded(3)
        .with_exact(11, 8)
        .expect("11^16 should fit in Uint");
    let big_bound = parent.prefix_prod * Uint::from_u64(17 * 17);
    let _parent_node = build_proof_tree_node(&parent, big_bound, &mut ctx)
        .expect("parent node evaluation should succeed");
    let len_after_parent = ctx.sieve_cache_len();
    let hits_after_parent = ctx.sieve_cache_hits();
    assert!(
        len_after_parent >= 1,
        "expected (11, 8) to be inserted into sieve_cache"
    );

    let child = parent.with_excluded(5);
    let _child_node = build_proof_tree_node(&child, big_bound, &mut ctx)
        .expect("child node evaluation should succeed");
    assert!(
        ctx.sieve_cache_hits() > hits_after_parent,
        "expected descendant visiting (11, 8) to hit sieve_cache (before={}, after={})",
        hits_after_parent,
        ctx.sieve_cache_hits()
    );
}

#[test]
fn test_proof_tree_sieve_mod3_evaluation_when_3_divides_branch() {
    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());
    // sigma(7^2) = 57 = 3 * 19: not divisible by 5, divisible by 3, and no prime factor 5 or 7 mod 8.
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let bound = Uint::from_u128(1_000_000_000_000);

    // 1. In a branch where 3 does NOT divide N, (7, 1) must be cached without triggering SieveMod3.
    let coprime3_state = CertBranchState::root()
        .with_excluded(3)
        .with_exact(7, 1)
        .expect("7^2 should fit in Uint");
    let coprime3_node = build_proof_tree_node(&coprime3_state, Uint::from_u64(49 * 25), &mut ctx)
        .expect("coprime-to-3 branch should succeed");
    assert!(
        !matches!(
            coprime3_node,
            crate::proof_tree_io::CertTreeNode::Leaf {
                reason: crate::proof_tree_io::CertLeafReason::SieveMod3 { .. }
            }
        ),
        "SieveMod3 must not fire when 3 does not divide the branch; got {:?}",
        coprime3_node
    );
    let hits_before = ctx.sieve_cache_hits();

    // 2. In a branch where 3 | N (via higher_divs), reusing the same ctx hits the cached (7, 1)
    //    entry and immediately prunes with SieveMod3 { p: 7, e: 1 }.
    let div3_higher_state = CertBranchState::root()
        .with_higher(3, 1)
        .expect("3^4 higher_div should succeed")
        .with_exact(7, 1)
        .expect("7^2 should fit in Uint");
    let div3_higher_node = build_proof_tree_node(&div3_higher_state, bound, &mut ctx)
        .expect("div-by-3 (higher) branch should succeed");
    assert!(
        matches!(
            div3_higher_node,
            crate::proof_tree_io::CertTreeNode::Leaf {
                reason: crate::proof_tree_io::CertLeafReason::SieveMod3 { p: 7, e: 1 }
            }
        ),
        "expected Leaf(SieveMod3 {{ p: 7, e: 1 }}), got {:?}",
        div3_higher_node
    );
    assert!(
        ctx.sieve_cache_hits() > hits_before,
        "expected SieveMod3 check to reuse cached (7, 1) entry"
    );

    // 3. In a branch where 3 | N via exact_vals (3^4, sigma(3^4) = 121 = 11^2 has no mod5/mod3/mod8 kill),
    //    (7, 1) also triggers SieveMod3 { p: 7, e: 1 }.
    let div3_exact_state = CertBranchState::root()
        .with_exact(3, 2)
        .expect("3^4 should fit in Uint")
        .with_exact(7, 1)
        .expect("7^2 should fit in Uint");
    let div3_exact_node = build_proof_tree_node(&div3_exact_state, bound, &mut ctx)
        .expect("div-by-3 (exact) branch should succeed");
    assert!(
        matches!(
            div3_exact_node,
            crate::proof_tree_io::CertTreeNode::Leaf {
                reason: crate::proof_tree_io::CertLeafReason::SieveMod3 { p: 7, e: 1 }
            }
        ),
        "expected Leaf(SieveMod3 {{ p: 7, e: 1 }}), got {:?}",
        div3_exact_node
    );
}

fn count_cert_tree_nodes_and_leaves(node: &crate::proof_tree_io::CertTreeNode) -> (u64, u64) {
    use crate::proof_tree_io::CertTreeNode;

    match node {
        CertTreeNode::Leaf { .. } => (1, 1),
        CertTreeNode::ShardRef { .. } => (1, 0),
        CertTreeNode::SplitPrimePower {
            not_div,
            exact,
            higher,
            ..
        } => {
            let (n1, l1) = count_cert_tree_nodes_and_leaves(not_div);
            let (n2, l2) = count_cert_tree_nodes_and_leaves(exact);
            let (n3, l3) = count_cert_tree_nodes_and_leaves(higher);
            (1 + n1 + n2 + n3, l1 + l2 + l3)
        }
        CertTreeNode::SplitMinPrime {
            no_more,
            children,
            tail,
            ..
        }
        | CertTreeNode::BranchNextPrime {
            no_more,
            children,
            tail,
            ..
        } => {
            let (mut nodes, mut leaves) = (1, 0);
            let (n0, l0) = count_cert_tree_nodes_and_leaves(no_more);
            nodes += n0;
            leaves += l0;
            for ch in children {
                let (nc, lc) = count_cert_tree_nodes_and_leaves(&ch.tree);
                nodes += nc;
                leaves += lc;
            }
            let (nt, lt) = count_cert_tree_nodes_and_leaves(tail);
            (nodes + nt, leaves + lt)
        }
        CertTreeNode::SplitBipartition { children, .. } => {
            let (mut nodes, mut leaves) = (1, 0);
            for ch in children {
                let (nc, lc) = count_cert_tree_nodes_and_leaves(&ch.tree);
                nodes += nc;
                leaves += lc;
            }
            (nodes, leaves)
        }
    }
}

#[test]
fn test_emit_sharded_proof_tree_bundle_telemetry_at_10000() {
    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());
    let pid = std::process::id();
    let dir_10k = std::env::temp_dir().join(format!("ualbf_bundle_telemetry_10k_{}", pid));
    let _ = std::fs::remove_dir_all(&dir_10k);

    let summary_10k =
        emit_sharded_proof_tree_bundle(Uint::from_u64(10_000), &dir_10k, 2, None, false)
            .expect("sharded bundle emission at 10000 should succeed");

    assert!(
        summary_10k.total_nodes > 0,
        "expected non-zero total_nodes at bound 10000"
    );
    assert!(
        summary_10k.total_leaves > 0,
        "expected non-zero total_leaves at bound 10000"
    );
    assert!(
        summary_10k.eliminated_branches >= summary_10k.total_leaves,
        "expected eliminated_branches ({}) >= total_leaves ({})",
        summary_10k.eliminated_branches,
        summary_10k.total_leaves
    );
    assert!(
        summary_10k.compression_ratio() > 0.0,
        "expected positive compression_ratio at bound 10000"
    );

    // Verify bundle_manifest.json schema is unchanged (only bound, root_file, root_sha256, shards).
    let manifest_raw: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&summary_10k.manifest_path).unwrap()).unwrap();
    let manifest_obj = manifest_raw
        .as_object()
        .expect("bundle_manifest.json must be a JSON object");
    let mut keys: Vec<&str> = manifest_obj.keys().map(String::as_str).collect();
    keys.sort_unstable();
    assert_eq!(
        keys,
        vec!["bound", "root_file", "root_sha256", "shards"],
        "bundle_manifest.json schema must remain unchanged"
    );

    let manifest: crate::proof_tree_io::ProofTreeBundleManifest =
        serde_json::from_value(manifest_raw).unwrap();
    let root_cert: crate::proof_tree_io::ProofTreeCertificate =
        serde_json::from_slice(&std::fs::read(dir_10k.join(&manifest.root_file)).unwrap()).unwrap();
    let (mut json_nodes, mut json_leaves) = count_cert_tree_nodes_and_leaves(&root_cert.tree);
    for spec in &manifest.shards {
        let shard: crate::proof_tree_io::ProofTreeShardFile =
            serde_json::from_slice(&std::fs::read(dir_10k.join(&spec.file)).unwrap()).unwrap();
        let (sn, sl) = count_cert_tree_nodes_and_leaves(&shard.tree);
        json_nodes += sn;
        json_leaves += sl;
    }
    assert_eq!(summary_10k.total_nodes, json_nodes);
    assert_eq!(summary_10k.total_leaves, json_leaves);

    let _ = std::fs::remove_dir_all(&dir_10k);
}

#[test]
fn test_eliminated_branches_counts_algebraic_terminal_leaves_and_zero_node_ratio() {
    use crate::proof_tree_io::CertLeafReason;

    // SinglePrimeQuadratic: prefix 3^2 * 5^2 = 225, min_prime = 7, bound = 225 * 7^4 - 1 = 540224.
    // z_max = isqrt(540224 / 225) = isqrt(2400) = 48 -> odd candidates in [7, 48] = 21, plus z=1 => 22.
    let state_spq = CertBranchState::root()
        .with_exact(3, 1)
        .unwrap()
        .with_exact(5, 1)
        .unwrap();
    let bound_spq = Uint::from_u64(540_224);
    assert!(cert_check_single_prime_quadratic(&state_spq, bound_spq));
    let mut ctx_spq = ProofTreeBuildCtx::new(None, false);
    let spq_count = count_leaf_eliminated_branches(
        &state_spq,
        bound_spq,
        &CertLeafReason::SinglePrimeQuadratic,
    );
    assert!(
        spq_count > 1,
        "SinglePrimeQuadratic should eliminate multiple candidate branches, got {}",
        spq_count
    );
    ctx_spq.record_eliminated_branches(spq_count);
    assert_eq!(ctx_spq.eliminated_branches(), spq_count);

    // TwoPrimeTerminal: prefix 3^2 = 9, min_prime = 5, bound = 100_000.
    let state_tpt = CertBranchState::root().with_exact(3, 1).unwrap();
    let bound_tpt = Uint::from_u64(100_000);
    let p_max = cert_check_two_prime_terminal(&state_tpt, bound_tpt, 2000)
        .expect("TwoPrimeTerminal should fire");
    let tpt_count = count_leaf_eliminated_branches(
        &state_tpt,
        bound_tpt,
        &CertLeafReason::TwoPrimeTerminal { p_max },
    );
    assert!(
        tpt_count > 1,
        "TwoPrimeTerminal should eliminate multiple candidate branches, got {}",
        tpt_count
    );

    // Compression ratio gracefully returns 0.0 when total_nodes == 0.
    let empty_summary = ShardedBundleSummary {
        bound: "0".to_string(),
        shard_count: 0,
        sub_skeleton_shards: 0,
        max_level: 0,
        total_nodes: 0,
        total_leaves: 0,
        eliminated_branches: 0,
        manifest_path: std::path::PathBuf::from("bundle_manifest.json"),
        root_sha256: String::new(),
        manifest_sha256: String::new(),
    };
    assert_eq!(empty_summary.compression_ratio(), 0.0);
}

#[test]
fn test_mod8_exp_bound_p_1_mod_8_emits_without_factorization() {
    use crate::proof_tree_io::{CertLeafReason, CertTreeNode};

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    // p = 17 ≡ 1 (mod 8): Cattaneo allows 2e ≡ 0 or 2 (mod 8), i.e., e ≡ 0 or 1 (mod 4).
    // Invalid exponents e = 2 (2e = 4) and e = 3 (2e = 6) must close immediately as
    // Mod8ExpBound without populating sieve_cache (no sigma/factorization fallback).
    let bound = Uint::from_u128(100_000_000_000_000_000_000u128);
    for e in [2u32, 3u32] {
        let state = CertBranchState::root()
            .with_exact(17, e)
            .expect("17^(2e) should fit in Uint");
        let mut ctx = ProofTreeBuildCtx::new(None, false);
        for _ in 0..2 {
            let node = build_proof_tree_node(&state, bound, &mut ctx)
                .expect("build_proof_tree_node should succeed for p=17 invalid exponent");
            assert_eq!(
                node,
                CertTreeNode::Leaf {
                    reason: CertLeafReason::Mod8ExpBound { p: 17, e },
                },
                "expected Leaf(Mod8ExpBound {{ p: 17, e: {} }}), got {:?}",
                e,
                node
            );
        }
        assert_eq!(
            ctx.sieve_cache_hits(),
            0,
            "Mod8ExpBound for p=17, e={} must fire before cert_sigma_prime_pow/cert_find_bad_mod8_prime_factor",
            e
        );
    }

    // Valid exponents e = 1 (2e = 2) and e = 4 (2e = 8) must NOT close as Mod8ExpBound.
    for e in [1u32, 4u32] {
        let state = CertBranchState::root()
            .with_exact(17, e)
            .expect("17^(2e) should fit in Uint");
        // Bound = prefix_prod * 4 ensures immediate termination without hitting target_bound
        // on the prefix itself (forced_div == prefix_prod <= bound).
        let tight_bound = state.prefix_prod * Uint::from_u64(4);
        let mut ctx = ProofTreeBuildCtx::new(None, false);
        let node = build_proof_tree_node(&state, tight_bound, &mut ctx)
            .expect("build_proof_tree_node should succeed for p=17 valid exponent");
        assert!(
            !matches!(
                node,
                CertTreeNode::Leaf {
                    reason: CertLeafReason::Mod8ExpBound { p: 17, .. }
                }
            ),
            "valid exponent e={} for p=17 must not emit Mod8ExpBound, got {:?}",
            e,
            node
        );
    }
}

fn reconstruct_sharded_tree(
    node: &crate::proof_tree_io::CertTreeNode,
    shards: &mut std::collections::HashMap<String, crate::proof_tree_io::CertTreeNode>,
) -> crate::proof_tree_io::CertTreeNode {
    use crate::proof_tree_io::{CertBipartitionChild, CertMinPrimeChild, CertTreeNode};

    match node {
        CertTreeNode::Leaf { reason } => CertTreeNode::Leaf {
            reason: reason.clone(),
        },
        CertTreeNode::ShardRef { shard_id } => shards
            .remove(shard_id)
            .unwrap_or_else(|| panic!("missing or duplicate shard_id '{}'", shard_id)),
        CertTreeNode::SplitPrimePower {
            p,
            e,
            not_div,
            exact,
            higher,
            p_cert,
        } => CertTreeNode::SplitPrimePower {
            p: *p,
            e: *e,
            not_div: Box::new(reconstruct_sharded_tree(not_div, shards)),
            exact: Box::new(reconstruct_sharded_tree(exact, shards)),
            higher: Box::new(reconstruct_sharded_tree(higher, shards)),
            p_cert: p_cert.clone(),
        },
        CertTreeNode::SplitMinPrime {
            p_max,
            no_more,
            children,
            tail,
        } => CertTreeNode::SplitMinPrime {
            p_max: *p_max,
            no_more: Box::new(reconstruct_sharded_tree(no_more, shards)),
            children: children
                .iter()
                .map(|c| CertMinPrimeChild {
                    p: c.p,
                    tree: reconstruct_sharded_tree(&c.tree, shards),
                })
                .collect(),
            tail: Box::new(reconstruct_sharded_tree(tail, shards)),
        },
        CertTreeNode::BranchNextPrime {
            p_max,
            no_more,
            children,
            tail,
        } => CertTreeNode::BranchNextPrime {
            p_max: *p_max,
            no_more: Box::new(reconstruct_sharded_tree(no_more, shards)),
            children: children
                .iter()
                .map(|c| CertMinPrimeChild {
                    p: c.p,
                    tree: reconstruct_sharded_tree(&c.tree, shards),
                })
                .collect(),
            tail: Box::new(reconstruct_sharded_tree(tail, shards)),
        },
        CertTreeNode::SplitBipartition { z_max, children } => CertTreeNode::SplitBipartition {
            z_max: *z_max,
            children: children
                .iter()
                .map(|c| CertBipartitionChild {
                    z: c.z,
                    tree: reconstruct_sharded_tree(&c.tree, shards),
                })
                .collect(),
        },
    }
}

#[test]
fn test_sharded_bundle_reconstructs_monolithic_tree_identically() {
    use crate::proof_tree_io::{ProofTreeBundleManifest, ProofTreeCertificate, ProofTreeShardFile};

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    for (bound, shard_depth, expect_shards) in [
        (10_000u128, 2usize, false),
        (100_000u128, 1usize, true),
        (1_000_000u128, 2usize, true),
        (1_000_000_000_000u128, 2usize, true),
    ] {
        let dir = TempTestDir::new(&format!("sharded_equiv_{}_{}", bound, shard_depth));
        let summary = emit_sharded_proof_tree_bundle(
            Uint::from_u128(bound),
            dir.path(),
            shard_depth,
            None,
            false,
        )
        .expect("sharded bundle emission should succeed");

        if expect_shards {
            assert!(
                summary.shard_count > 0,
                "expected at least one shard for bound={} at shard_depth={}",
                bound,
                shard_depth
            );
        }

        let manifest: ProofTreeBundleManifest =
            serde_json::from_slice(&std::fs::read(&summary.manifest_path).unwrap()).unwrap();
        let root_cert: ProofTreeCertificate =
            serde_json::from_slice(&std::fs::read(dir.path().join(&manifest.root_file)).unwrap())
                .unwrap();

        let mut shard_map = std::collections::HashMap::with_capacity(manifest.shards.len());
        for spec in &manifest.shards {
            let shard: ProofTreeShardFile =
                serde_json::from_slice(&std::fs::read(dir.path().join(&spec.file)).unwrap())
                    .unwrap();
            assert_eq!(shard.shard_id, spec.shard_id);
            shard_map.insert(shard.shard_id, shard.tree);
        }

        let reconstructed = reconstruct_sharded_tree(&root_cert.tree, &mut shard_map);
        assert!(
            shard_map.is_empty(),
            "all emitted shards must be referenced in root skeleton; unused={:?}",
            shard_map.keys().collect::<Vec<_>>()
        );

        let monolithic = emit_bounded_proof_tree(bound);
        assert_eq!(
            reconstructed, monolithic.tree,
            "reconstructed sharded bundle tree must match monolithic tree for bound={} (shard_depth={})",
            bound, shard_depth
        );
    }
}

#[test]
fn test_try_close_as_leaf_emits_prefix_sigma_coprime() {
    use crate::proof_tree_io::{CertLeafReason, CertTreeNode};

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    // 67^4 has sigma(67^4) = 20456441 = 761 * 26881, and 761^2 has sigma(761^2) = 579883 (prime ≡ 3 mod 8).
    // Both pass Mod8ExpBound, SieveMod5, SieveMod3, and SieveMod8; 761 | sigma_prefix closes as PrefixSigmaCoprime { d: 761 }.
    let state = CertBranchState::root()
        .with_exact(67, 2)
        .expect("67^4 fits")
        .with_exact(761, 1)
        .expect("761^2 fits");
    let bound = Uint::from_u128(100_000_000_000_000_000_000u128);
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let node = build_proof_tree_node(&state, bound, &mut ctx)
        .expect("build_proof_tree_node should succeed");
    assert_eq!(
        node,
        CertTreeNode::Leaf {
            reason: CertLeafReason::PrefixSigmaCoprime { d: 761 },
        },
        "expected PrefixSigmaCoprime {{ d: 761 }} when 761 | sigma(67^4), got {:?}",
        node
    );
}

#[test]
fn test_try_close_as_leaf_emits_touchard_mod72_mod5_and_special_factor_parity() {
    use crate::proof_tree_io::{CertLeafReason, CertTreeNode};

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    // 1. TouchardMod72 on fixed suffix with 3 | N:
    //    3^4 = 81 (sigma = 121) and z = 167 satisfy 121 | (2 * 81 * 167^2 + 1) so
    //    SuffixCongruence does not fire, while sigma(81 * 167^2) % 72 = 25 != 19.
    let state_mod72 = CertBranchState::root().with_exact(3, 2).expect("3^4 fits");
    let mut ctx = ProofTreeBuildCtx::new(None, false);
    let fixed_reason = cert_bipartition_leaf_reason_with_state(&state_mod72, 167)
        .expect("fixed suffix mod72 leaf reason should succeed");
    assert_eq!(
        fixed_reason,
        CertLeafReason::TouchardMod72 { z_witness: None },
        "expected TouchardMod72 for 3^4 * 167^2 (sigma % 72 = 25 != 19), got {:?}",
        fixed_reason
    );

    // 2. Mod5Reachability on fixed suffix with 3 ∤ N, 5 ∤ N:
    //    7^2 = 49 (sigma = 57) and prime z = 2969 satisfy 57 | (2 * 49 * 2969^2 + 1) and
    //    sigma(49 * 2969^2) % 24 = 3 (passes TouchardMod72), while sigma % 5 = 2 (not in {1,3,4}).
    let state_mod5 = CertBranchState::root()
        .with_excluded(3)
        .with_excluded(5)
        .with_exact(7, 1)
        .expect("7^2 fits");
    let mod5_reason = cert_bipartition_leaf_reason_with_state(&state_mod5, 2969)
        .expect("fixed suffix mod5 leaf reason should succeed");
    assert!(
        matches!(
            mod5_reason,
            CertLeafReason::Mod5Reachability { z_witness: Some(_) }
        ),
        "expected Mod5Reachability with z_witness for 7^2 * 2969^2 (z > 1026), got {:?}",
        mod5_reason
    );

    // 3. SpecialFactorParity on open suffix where no prime p ≡ 1 (mod 4) fits below bound:
    //    3^2 (sigma = 13 ≡ 13 mod 72, 13 mod 24, 3 mod 5; 0 special factors) with omitted >= 5:
    //    bound = 9 * 24 = 216 => 5^2 = 25 does not fit (9 * 25 = 225 > 216), so no p ≡ 1 (mod 4) fits.
    //    On fixed suffix, SpecialFactorParity fires for even count; on open suffix, bound=216 forces
    //    TargetBound or SpecialFactorParity. Use 3^2 * 7^2? No, 3 | sigma(7^2)=57.
    //    Use 11^2 (val=121, sigma=133; 133 % 24 = 13, 133 % 5 = 3; 0 special factors), exclude 3 and 5,
    //    bound = 121 * 168 = 20328 (next prime ≡ 1 mod 4 is 13, 13^2 = 169 => 121 * 169 = 20449 > 20328,
    //    while 7^2 = 49 fits so TargetBound does NOT fire).
    let state_parity = CertBranchState::root()
        .with_excluded(3)
        .with_excluded(5)
        .with_exact(7, 1)
        .expect("7^2 fits");
    let parity_bound = Uint::from_u64(49 * 168);
    let node_parity = build_proof_tree_node(&state_parity, parity_bound, &mut ctx)
        .expect("build_proof_tree_node should succeed for parity open suffix");
    assert_eq!(
        node_parity,
        CertTreeNode::Leaf {
            reason: CertLeafReason::Mod16Conservation { z_witness: None },
        },
        "expected Mod16Conservation when sigmaPrefix % 16 != 3, sigmaPrefix % 4 == 1 and 13^2 exceeds bound, got {:?}",
        node_parity
    );

    // 4. Verify JSON serialization and Lean AST rendering for constructors.
    for (reason, expected_json_tag, expected_lean_ctor) in [
        (
            CertLeafReason::TouchardMod72 { z_witness: None },
            "\"touchard_mod72\"",
            ".touchardMod72",
        ),
        (
            CertLeafReason::Mod5Reachability { z_witness: None },
            "\"mod5_reachability\"",
            ".mod5Reachability",
        ),
        (
            CertLeafReason::SpecialFactorParity { z_witness: None },
            "\"special_factor_parity\"",
            ".specialFactorParity",
        ),
        (
            CertLeafReason::Mod16Conservation { z_witness: None },
            "\"mod16_conservation\"",
            ".mod16Conservation",
        ),
    ] {
        let json = serde_json::to_string(&reason).expect("serialize CertLeafReason");
        assert!(
            json.contains(expected_json_tag),
            "JSON {} must contain {}",
            json,
            expected_json_tag
        );
        let roundtrip: CertLeafReason =
            serde_json::from_str(&json).expect("deserialize CertLeafReason");
        assert_eq!(roundtrip, reason);

        let mut lean_rendered = String::new();
        crate::dfs_tree::lean_cert::write_leaf_reason(&mut lean_rendered, &reason);
        assert_eq!(
            lean_rendered, expected_lean_ctor,
            "Lean rendering {} must equal {}",
            lean_rendered, expected_lean_ctor
        );
    }
}

#[test]
fn test_adaptive_sharded_bundle_splits_hot_shards_and_reconstructs_monolithic() {
    use crate::dfs_tree::proof_tree::{
        emit_adaptive_sharded_proof_tree_bundle, AdaptiveShardConfig,
    };
    use crate::proof_tree_io::{ProofTreeBundleManifest, ProofTreeCertificate, ProofTreeShardFile};

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    let bound = 1_000_000_000_000u128; // 10^12 (118 total nodes)
    let dir = TempTestDir::new("adaptive_sharded_1e12");
    let cfg = AdaptiveShardConfig {
        initial_shard_depth: 1,
        max_shard_nodes: 25,
        max_shard_bytes: 64 * 1024,
        split_depth_step: 2,
    };
    let summary = emit_adaptive_sharded_proof_tree_bundle(
        Uint::from_u128(bound),
        dir.path(),
        cfg,
        None,
        false,
    )
    .expect("adaptive sharded bundle emission should succeed");

    assert!(
        summary.sub_skeleton_shards > 0,
        "tight adaptive budget must split hot shards into sub-skeletons, got {:?}",
        summary
    );
    assert!(
        summary.max_level >= 1,
        "multi-level adaptive bundle must have max_level >= 1, got {}",
        summary.max_level
    );
    assert!(
        !dir.path().join(".bundle_checkpoint.json").exists(),
        "completed adaptive bundle must clean up .bundle_checkpoint.json"
    );

    let manifest: ProofTreeBundleManifest =
        serde_json::from_slice(&std::fs::read(&summary.manifest_path).unwrap()).unwrap();
    let root_cert: ProofTreeCertificate =
        serde_json::from_slice(&std::fs::read(dir.path().join(&manifest.root_file)).unwrap())
            .unwrap();

    let level_by_id: std::collections::HashMap<String, u32> = manifest
        .shards
        .iter()
        .map(|s| (s.shard_id.clone(), s.level))
        .collect();

    let mut shard_map = std::collections::HashMap::with_capacity(manifest.shards.len());
    for spec in &manifest.shards {
        let raw = std::fs::read(dir.path().join(&spec.file)).unwrap();
        let shard: ProofTreeShardFile = serde_json::from_slice(&raw).unwrap();
        assert_eq!(shard.shard_id, spec.shard_id);
        if spec.level == 0 {
            assert!(
                (raw.len() as u64) <= cfg.max_shard_bytes,
                "leaf shard {} exceeded max_shard_bytes ({} > {})",
                spec.shard_id,
                raw.len(),
                cfg.max_shard_bytes
            );
        }
        shard_map.insert(shard.shard_id, shard.tree);
    }

    // Recursively expand multi-level ShardRef DAG and check strict level ordering.
    fn expand_multilevel(
        node: &crate::proof_tree_io::CertTreeNode,
        parent_level: Option<u32>,
        level_by_id: &std::collections::HashMap<String, u32>,
        shards: &mut std::collections::HashMap<String, crate::proof_tree_io::CertTreeNode>,
    ) -> crate::proof_tree_io::CertTreeNode {
        use crate::proof_tree_io::{CertBipartitionChild, CertMinPrimeChild, CertTreeNode};
        match node {
            CertTreeNode::Leaf { reason } => CertTreeNode::Leaf {
                reason: reason.clone(),
            },
            CertTreeNode::ShardRef { shard_id } => {
                let child_level = *level_by_id
                    .get(shard_id)
                    .unwrap_or_else(|| panic!("missing shard_id '{}' in manifest", shard_id));
                if let Some(pl) = parent_level {
                    assert!(
                        child_level < pl,
                        "child shard {} level {} must be strictly less than parent level {}",
                        shard_id,
                        child_level,
                        pl
                    );
                }
                let subtree = shards
                    .remove(shard_id)
                    .unwrap_or_else(|| panic!("missing or duplicate shard_id '{}'", shard_id));
                expand_multilevel(&subtree, Some(child_level), level_by_id, shards)
            }
            CertTreeNode::SplitPrimePower {
                p,
                e,
                not_div,
                exact,
                higher,
                p_cert,
            } => CertTreeNode::SplitPrimePower {
                p: *p,
                e: *e,
                not_div: Box::new(expand_multilevel(
                    not_div,
                    parent_level,
                    level_by_id,
                    shards,
                )),
                exact: Box::new(expand_multilevel(exact, parent_level, level_by_id, shards)),
                higher: Box::new(expand_multilevel(higher, parent_level, level_by_id, shards)),
                p_cert: p_cert.clone(),
            },
            CertTreeNode::SplitMinPrime {
                p_max,
                no_more,
                children,
                tail,
            } => CertTreeNode::SplitMinPrime {
                p_max: *p_max,
                no_more: Box::new(expand_multilevel(
                    no_more,
                    parent_level,
                    level_by_id,
                    shards,
                )),
                children: children
                    .iter()
                    .map(|c| CertMinPrimeChild {
                        p: c.p,
                        tree: expand_multilevel(&c.tree, parent_level, level_by_id, shards),
                    })
                    .collect(),
                tail: Box::new(expand_multilevel(tail, parent_level, level_by_id, shards)),
            },
            CertTreeNode::BranchNextPrime {
                p_max,
                no_more,
                children,
                tail,
            } => CertTreeNode::BranchNextPrime {
                p_max: *p_max,
                no_more: Box::new(expand_multilevel(
                    no_more,
                    parent_level,
                    level_by_id,
                    shards,
                )),
                children: children
                    .iter()
                    .map(|c| CertMinPrimeChild {
                        p: c.p,
                        tree: expand_multilevel(&c.tree, parent_level, level_by_id, shards),
                    })
                    .collect(),
                tail: Box::new(expand_multilevel(tail, parent_level, level_by_id, shards)),
            },
            CertTreeNode::SplitBipartition { z_max, children } => CertTreeNode::SplitBipartition {
                z_max: *z_max,
                children: children
                    .iter()
                    .map(|c| CertBipartitionChild {
                        z: c.z,
                        tree: expand_multilevel(&c.tree, parent_level, level_by_id, shards),
                    })
                    .collect(),
            },
        }
    }

    let reconstructed = expand_multilevel(&root_cert.tree, None, &level_by_id, &mut shard_map);
    assert!(
        shard_map.is_empty(),
        "every shard in adaptive manifest must be referenced"
    );

    let monolithic = emit_bounded_proof_tree(bound);
    assert_eq!(
        reconstructed, monolithic.tree,
        "reconstructed multi-level adaptive bundle must match monolithic tree identically"
    );
}

#[test]
fn test_witness_helpers_emit_pocklington_and_factorization_witnesses() {
    use crate::dfs_tree::proof_tree::{
        build_factorization_witness_if_needed, build_primality_cert_if_needed,
    };

    // Small primes <= 1026^2 need no witness.
    assert!(build_primality_cert_if_needed(17).unwrap().is_none());
    assert!(build_primality_cert_if_needed(1_048_573).unwrap().is_none());

    // Prime > 2^32 gets a Pocklington/BLS primality certificate.
    let big_prime = 4_294_967_311u64;
    let cert = build_primality_cert_if_needed(big_prime)
        .unwrap()
        .expect("prime > 1026^2 must emit a primality certificate");
    let cert_json = serde_json::to_string(&cert).unwrap();
    assert!(
        cert_json.contains("\"pocklington\"") || cert_json.contains("\"bls\""),
        "expected Pocklington or BLS cert for {}, got {}",
        big_prime,
        cert_json
    );

    // Small suffixes z <= 1026 need no factorization witness.
    assert!(build_factorization_witness_if_needed(1025)
        .unwrap()
        .is_none());

    // Composite z = 1155 = 3 * 5 * 7 * 11 (> 1026) emits factorization witness with 4 prime certs.
    let wit_1155 = build_factorization_witness_if_needed(1155)
        .unwrap()
        .expect("z = 1155 > 1026 must emit FactorizationWitness");
    assert_eq!(wit_1155.factors, vec![(3, 1), (5, 1), (7, 1), (11, 1)]);
    assert_eq!(wit_1155.prime_certs.len(), 4);

    // Large prime z = 4294967311 emits factorization witness WITH prime_certs entry.
    let wit_big = build_factorization_witness_if_needed(big_prime)
        .unwrap()
        .expect("z = 4294967311 must emit FactorizationWitness");
    assert_eq!(wit_big.factors, vec![(big_prime, 1)]);
    assert_eq!(wit_big.prime_certs.len(), 1);
    let wit_big_cert_json = serde_json::to_string(&wit_big.prime_certs[0]).unwrap();
    assert!(wit_big_cert_json.contains(&big_prime.to_string()));
}

#[test]
fn test_adaptive_sharded_bundle_local_checkpoint_resume() {
    use crate::dfs_tree::proof_tree::{
        emit_adaptive_sharded_proof_tree_bundle, AdaptiveShardConfig,
    };

    let _witness_lock = crate::tests::WITNESS_RECORDING_LOCK
        .read()
        .unwrap_or_else(|e| e.into_inner());

    let bound = Uint::from_u128(100_000_000_000u128);
    let cfg = AdaptiveShardConfig {
        initial_shard_depth: 1,
        max_shard_nodes: 250,
        max_shard_bytes: 64 * 1024,
        split_depth_step: 2,
    };

    // Baseline fresh run
    let dir_fresh = TempTestDir::new("adaptive_resume_fresh");
    let fresh = emit_adaptive_sharded_proof_tree_bundle(bound, dir_fresh.path(), cfg, None, false)
        .expect("fresh adaptive run should succeed");

    // Simulated interrupted run: stop immediately after first wave by passing a pre-set flag,
    // then resume with shutdown_flag = None.
    let dir_resume = TempTestDir::new("adaptive_resume_ckpt");
    let stop_flag = std::sync::atomic::AtomicBool::new(true);
    let interrupted = emit_adaptive_sharded_proof_tree_bundle(
        bound,
        dir_resume.path(),
        cfg,
        Some(&stop_flag),
        false,
    );
    assert!(
        matches!(interrupted, Err(ProofTreeError::Interrupted { .. })),
        "expected Interrupted with pre-set stop flag"
    );

    let resumed =
        emit_adaptive_sharded_proof_tree_bundle(bound, dir_resume.path(), cfg, None, false)
            .expect("resumed adaptive run should succeed");
    assert_eq!(resumed.manifest_sha256, fresh.manifest_sha256);
    assert_eq!(resumed.root_sha256, fresh.root_sha256);
    assert_eq!(resumed.shard_count, fresh.shard_count);
    assert_eq!(resumed.max_level, fresh.max_level);
    assert!(!dir_resume.path().join(".bundle_checkpoint.json").exists());
}
