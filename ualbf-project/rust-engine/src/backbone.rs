use crate::dfs_tree::LazyFactorError;
use crate::types::{PrimePower, Uint, UintExt};
use rayon::prelude::*;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

pub type LazyFactorCache = Arc<Vec<std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>>>>;

/// Generates consecutive odd prime squares `(q^2, q)` for odd primes `q > max_p_in_sieve`
/// until the cumulative product of those squares would overflow `Uint`.
fn generate_tail_prime_squares(max_p_in_sieve: u64) -> Vec<(Uint, u64)> {
    let mut tail = Vec::new();
    let mut product = Uint::one();
    let mut candidate = if max_p_in_sieve < 3 {
        Some(3u64)
    } else if max_p_in_sieve.is_multiple_of(2) {
        max_p_in_sieve.checked_add(1)
    } else {
        max_p_in_sieve.checked_add(2)
    };

    while let Some(q) = candidate {
        if primal::is_prime(q) {
            let q_u = Uint::from_u64(q);
            let q_sq = q_u * q_u;
            if let Some(next_p) = product.checked_mul(q_sq) {
                product = next_p;
                tail.push((q_sq, q));
            } else {
                break;
            }
        }
        candidate = q.checked_add(2);
    }

    tail
}

/// Computes ascending prefix products from a sorted set of `(min_val, prime)` pairs
/// until multiplication would overflow `Uint`.
fn prefix_products_until_overflow(sorted_vals: &BTreeSet<(Uint, u64)>) -> Vec<Uint> {
    let mut product = Uint::one();
    let mut products = Vec::new();

    for &(val, _p) in sorted_vals {
        if let Some(next_p) = product.checked_mul(val) {
            product = next_p;
            products.push(product);
        } else {
            break;
        }
    }

    products
}

pub struct SearchBackbone {
    pub compatibility_matrix: Vec<Vec<u64>>,
    pub min_n_product: Vec<Vec<Uint>>,
    pub min_prime_in_suffix: Vec<u64>,
    pub tail_min_n_product: Vec<Uint>,
    pub max_prime_in_sieve: u64,
    pub num_components: usize,
    pub component_prime_id: Vec<u32>,
    pub num_unique_primes: usize,
    pub tail_multiplier_fp: Uint,
    pub sigma_mod24: Vec<u8>,
    pub sigma_mod72: Vec<u8>,
    pub sigma_mod5: Vec<u8>,
    pub sigma_chi16: Vec<u8>,
    pub sigma_div_by_3_mask: Vec<u64>,
}

impl SearchBackbone {
    pub fn new(components: &[PrimePower], lazy_cache: &LazyFactorCache) -> Self {
        let n = components.len();
        println!("Backbone|DIAG|Building backbone for {} components", n);
        let num_u64 = n.div_ceil(64);

        let pre_resolved_factors: Vec<Option<Vec<u64>>> = (0..n)
            .into_par_iter()
            .map(|i| {
                let comp = &components[i];
                let lazy: &[Uint] =
                    match crate::dfs_tree::resolve_lazy_factors(comp, &lazy_cache[i]) {
                        Ok(factors) => factors,
                        Err(LazyFactorError::Mod8Obstruction) => return None,
                        Err(LazyFactorError::FactorizationIncomplete) => &[],
                    };
                let mut factors: Vec<u64> = comp
                    .sigma_factors
                    .iter()
                    .chain(lazy.iter())
                    .filter_map(UintExt::try_as_u64)
                    .collect();
                factors.sort_unstable();
                factors.dedup();
                Some(factors)
            })
            .collect();

        let mut valid_mask = vec![0u64; num_u64];
        let mut indices_by_prime: HashMap<u64, Vec<usize>> = HashMap::new();
        for (i, factors_opt) in pre_resolved_factors.iter().enumerate() {
            if factors_opt.is_some() {
                valid_mask[i / 64] |= 1u64 << (i % 64);
                indices_by_prime.entry(components[i].p).or_default().push(i);
            }
        }

        let mut conflict_sources_for_prime: HashMap<u64, Vec<usize>> = HashMap::new();
        for (i, factors_opt) in pre_resolved_factors.iter().enumerate() {
            let Some(factors) = factors_opt.as_ref() else {
                continue;
            };
            for &f in factors {
                if indices_by_prime.contains_key(&f) {
                    conflict_sources_for_prime.entry(f).or_default().push(i);
                }
            }
        }

        let compatibility_matrix: Vec<Vec<u64>> = (0..n)
            .into_par_iter()
            .map(|i| {
                let Some(sigma_i_u64) = pre_resolved_factors[i].as_ref() else {
                    return vec![0u64; num_u64];
                };
                let mut row = valid_mask.clone();
                let comp_i_p = components[i].p;

                // Clear same-prime conflicts (including self-compatibility bit i).
                if let Some(same_prime_indices) = indices_by_prime.get(&comp_i_p) {
                    for &j in same_prime_indices {
                        row[j / 64] &= !(1u64 << (j % 64));
                    }
                }

                // Clear forward-sigma conflicts: comp_j.p divides sigma(comp_i).
                for &f in sigma_i_u64 {
                    if let Some(target_indices) = indices_by_prime.get(&f) {
                        for &j in target_indices {
                            row[j / 64] &= !(1u64 << (j % 64));
                        }
                    }
                }

                // Clear reverse-sigma conflicts: comp_i.p divides sigma(comp_j).
                if let Some(conflict_sources) = conflict_sources_for_prime.get(&comp_i_p) {
                    for &j in conflict_sources {
                        row[j / 64] &= !(1u64 << (j % 64));
                    }
                }

                row
            })
            .collect();

        // Compute order-independent minimum per-prime prefix products for every suffix
        // components[i..n], extended with consecutive odd prime squares q^2 (q > max_p_in_sieve)
        // up to Uint overflow so max_allowed_factors remains sound and aligns with tail_padded.
        let max_p_in_sieve = components.iter().map(|c| c.p).max().unwrap_or(0);
        let tail_prime_squares = generate_tail_prime_squares(max_p_in_sieve);
        let tail_sorted_mins: BTreeSet<(Uint, u64)> = tail_prime_squares.into_iter().collect();
        let tail_min_n_product = prefix_products_until_overflow(&tail_sorted_mins);

        let mut min_n_product: Vec<Vec<Uint>> = vec![Vec::new(); n];
        let mut min_prime_in_suffix: Vec<u64> = vec![0u64; n];
        if n > 0 {
            let mut min_val_by_prime: HashMap<u64, Uint> = HashMap::new();
            let mut all_sorted_mins: BTreeSet<(Uint, u64)> = tail_sorted_mins;
            let mut running_min_prime: u64 = u64::MAX;
            #[cfg(debug_assertions)]
            let mut comp_sorted_mins: BTreeSet<(Uint, u64)> = BTreeSet::new();

            for i in (0..n).rev() {
                let comp = &components[i];
                running_min_prime = running_min_prime.min(comp.p);
                min_prime_in_suffix[i] = running_min_prime;
                let mut changed = false;

                match min_val_by_prime.get_mut(&comp.p) {
                    Some(existing_min) => {
                        if comp.val < *existing_min {
                            let old_val = *existing_min;
                            *existing_min = comp.val;
                            all_sorted_mins.remove(&(old_val, comp.p));
                            all_sorted_mins.insert((comp.val, comp.p));
                            #[cfg(debug_assertions)]
                            {
                                comp_sorted_mins.remove(&(old_val, comp.p));
                                comp_sorted_mins.insert((comp.val, comp.p));
                            }
                            changed = true;
                        }
                    }
                    None => {
                        min_val_by_prime.insert(comp.p, comp.val);
                        all_sorted_mins.insert((comp.val, comp.p));
                        #[cfg(debug_assertions)]
                        comp_sorted_mins.insert((comp.val, comp.p));
                        changed = true;
                    }
                }

                if changed || i + 1 == n {
                    min_n_product[i] = prefix_products_until_overflow(&all_sorted_mins);
                } else {
                    min_n_product[i] = min_n_product[i + 1].clone();
                }

                // Invariant check: each entry min_n_product[i][k-1] must not exceed the
                // minimum possible product of any k distinct prime powers from components[i..n].
                #[cfg(debug_assertions)]
                {
                    assert!(
                        !min_n_product[i].is_empty() && min_n_product[i][0] <= comp.val,
                        "Backbone invariant violated at index {}: min_n_product[0] exceeds comp.val",
                        i
                    );
                    let mut comp_prod = Uint::one();
                    for (k, &(val, _p)) in comp_sorted_mins.iter().enumerate() {
                        if let Some(next_comp_prod) = comp_prod.checked_mul(val) {
                            comp_prod = next_comp_prod;
                            assert!(
                                k < min_n_product[i].len() && min_n_product[i][k] <= comp_prod,
                                "Backbone invariant violated at index {} for k={}: min_n_product exceeds distinct-prime product from components[{}..n]",
                                i,
                                k + 1,
                                i
                            );
                        } else {
                            break;
                        }
                    }
                    if i + 1 < n {
                        assert!(
                            min_prime_in_suffix[i] <= min_prime_in_suffix[i + 1],
                            "Backbone min_prime_in_suffix monotonicity violated between indices {} and {}",
                            i,
                            i + 1
                        );
                        let shared_len = min_n_product[i].len().min(min_n_product[i + 1].len());
                        for k in 0..shared_len {
                            assert!(
                                min_n_product[i][k] <= min_n_product[i + 1][k],
                                "Backbone monotonicity invariant violated between indices {} and {} at k={}",
                                i,
                                i + 1,
                                k + 1
                            );
                        }
                    }
                }
            }
        }

        let mut prime_to_id: HashMap<u64, u32> = HashMap::new();
        let mut component_prime_id: Vec<u32> = Vec::with_capacity(n);
        for comp in components {
            let next_id =
                u32::try_from(prime_to_id.len()).expect("unique prime count exceeds u32::MAX");
            let id = *prime_to_id.entry(comp.p).or_insert(next_id);
            component_prime_id.push(id);
        }
        let num_unique_primes = prime_to_id.len();

        // Every omitted odd prime q > max_p_in_sieve satisfies q >= max_p_in_sieve + 2,
        // so sigma(q^(2e))/q^(2e) < q/(q-1) = 1 + 1/(q-1) <= 1 + 1/max(max_p_in_sieve, 2).
        let p_sieve = Uint::from_u64(max_p_in_sieve.max(2));
        let one_fp = Uint::one() << 64;
        let tail_frac = (one_fp + p_sieve - Uint::one()) / p_sieve;
        let tail_multiplier_fp = one_fp + tail_frac;

        let seventy_two = Uint::from_u64(72);
        let five = Uint::from_u64(5);
        let mut sigma_mod24 = Vec::with_capacity(n);
        let mut sigma_mod72 = Vec::with_capacity(n);
        let mut sigma_mod5 = Vec::with_capacity(n);
        let mut sigma_chi16 = Vec::with_capacity(n);
        let mut sigma_div_by_3_mask = vec![0u64; num_u64];
        for (i, comp) in components.iter().enumerate() {
            let m72 = (comp.sigma % seventy_two).as_u32() as u8;
            let m24 = m72 % 24;
            let m5 = (comp.sigma % five).as_u32() as u8;
            let chi16 = crate::pruning_dispatch::chi16_from_sigma(&comp.sigma);
            sigma_mod72.push(m72);
            sigma_mod24.push(m24);
            sigma_mod5.push(m5);
            sigma_chi16.push(chi16);
            if m24.is_multiple_of(3) {
                sigma_div_by_3_mask[i / 64] |= 1u64 << (i % 64);
            }
        }

        Self {
            compatibility_matrix,
            min_n_product,
            min_prime_in_suffix,
            tail_min_n_product,
            max_prime_in_sieve: max_p_in_sieve,
            num_components: n,
            component_prime_id,
            num_unique_primes,
            tail_multiplier_fp,
            sigma_mod24,
            sigma_mod72,
            sigma_mod5,
            sigma_chi16,
            sigma_div_by_3_mask,
        }
    }

    /// Returns a conservative lower bound on every odd prime factor that can appear
    /// in any suffix starting at `start_idx` (including omitted primes `q > max_prime_in_sieve`).
    #[inline]
    pub fn min_suffix_prime(&self, start_idx: usize) -> u64 {
        if start_idx < self.min_prime_in_suffix.len() {
            self.min_prime_in_suffix[start_idx]
        } else if self.max_prime_in_sieve < 3 {
            3
        } else if self.max_prime_in_sieve.is_multiple_of(2) {
            self.max_prime_in_sieve.saturating_add(1)
        } else {
            self.max_prime_in_sieve.saturating_add(2)
        }
    }

    pub fn max_allowed_factors(
        &self,
        start_idx: usize,
        current_n: Uint,
        target_bound: Uint,
    ) -> usize {
        let products = if start_idx < self.num_components {
            &self.min_n_product[start_idx]
        } else {
            &self.tail_min_n_product
        };
        let mut max_allowed = 0;
        for (i, &p) in products.iter().enumerate() {
            if let Some(next_n) = current_n.checked_mul(p) {
                if next_n <= target_bound {
                    max_allowed = i + 1;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        max_allowed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::OnceLock;

    #[test]
    fn test_backbone_new_empty_inputs() {
        let components: Vec<PrimePower> = vec![];
        let lazy_cache: LazyFactorCache = Arc::new(vec![]);

        let backbone = SearchBackbone::new(&components, &lazy_cache);

        assert_eq!(backbone.num_components, 0);
        assert!(backbone.compatibility_matrix.is_empty());
        assert!(backbone.min_n_product.is_empty());

        // Analytic universe bound over all odd prime squares:
        // 3^2 * 5^2 = 225 <= 1000 < 3^2 * 5^2 * 7^2 = 11025 => 2 factors.
        assert_eq!(
            backbone.max_allowed_factors(0, Uint::one(), Uint::from_u64(1000)),
            2
        );
        assert_eq!(
            backbone.max_allowed_factors(5, Uint::one(), Uint::from_u64(1000)),
            2
        );
    }

    #[test]
    fn test_backbone_multi_component_pre_resolved_and_compatibility() {
        // Create 3 components:
        // comp0: p = 3, val = 9, sigma_factors = [13]
        // comp1: p = 5, val = 25, sigma_factors = [31]
        // comp2: p = 13, val = 169, sigma_factors = [3, 61]
        let comp0 = PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let comp1 = PrimePower {
            p: 5,
            two_e: 2,
            val: Uint::from_u64(25),
            sigma: Uint::from_u64(31),
            sigma_factors: vec![Uint::from_u64(31)],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let comp2 = PrimePower {
            p: 13,
            two_e: 2,
            val: Uint::from_u64(169),
            sigma: Uint::from_u64(183),
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(61)],
            needs_rho: vec![],
            abundance_fp: 0,
        };

        let components = vec![comp0, comp1, comp2];

        // Set up lazy cache: comp0 lazy cache includes 7
        let lock0 = OnceLock::new();
        let _ = lock0.set(Ok(vec![Uint::from_u64(7)]));
        let lock1 = OnceLock::new();
        let _ = lock1.set(Ok(vec![]));
        let lock2 = OnceLock::new();
        let _ = lock2.set(Ok(vec![]));

        let lazy_cache = Arc::new(vec![lock0, lock1, lock2]);

        let backbone = SearchBackbone::new(&components, &lazy_cache);

        assert_eq!(backbone.num_components, 3);
        assert_eq!(backbone.compatibility_matrix.len(), 3);

        // Check compatibility matrix bits:
        // comp0 (p=3) & comp1 (p=5): compatible -> bit 1 in row 0 is 1
        assert_ne!(backbone.compatibility_matrix[0][0] & (1 << 1), 0);
        // comp0 (sigma_factors contains 13) & comp2 (p=13): INcompatible -> bit 2 in row 0 is 0
        assert_eq!(backbone.compatibility_matrix[0][0] & (1 << 2), 0);
        // comp2 (sigma_factors contains 3) & comp0 (p=3): INcompatible -> bit 0 in row 2 is 0
        assert_eq!(backbone.compatibility_matrix[2][0] & (1 << 0), 0);

        // Precomputed sigma_mod24 and sigma_div_by_3_mask:
        // comp0.sigma = 13 (mod 24 = 13, not div by 3)
        // comp1.sigma = 31 (mod 24 = 7, not div by 3)
        // comp2.sigma = 183 (mod 24 = 15, div by 3)
        assert_eq!(backbone.sigma_mod24, vec![13, 7, 15]);
        assert_eq!(backbone.sigma_div_by_3_mask, vec![1u64 << 2]);
    }

    #[test]
    fn test_backbone_max_allowed_factors() {
        let comp0 = PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let comp1 = PrimePower {
            p: 5,
            two_e: 2,
            val: Uint::from_u64(25),
            sigma: Uint::from_u64(31),
            sigma_factors: vec![Uint::from_u64(31)],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        let comp2 = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![Uint::from_u64(19)],
            needs_rho: vec![],
            abundance_fp: 0,
        };

        let components = vec![comp0, comp1, comp2];
        let lazy_cache = Arc::new(vec![OnceLock::new(), OnceLock::new(), OnceLock::new()]);

        let backbone = SearchBackbone::new(&components, &lazy_cache);

        // min_n_product[0]: [9, 225, 11025]
        // 1 * 9 = 9 <= 100 -> 1 factor
        // 1 * 225 = 225 > 100 -> stop -> 1 factor
        assert_eq!(
            backbone.max_allowed_factors(0, Uint::one(), Uint::from_u64(100)),
            1
        );

        // 1 * 225 <= 1000 -> 2 factors
        // 1 * 11025 > 1000 -> stop -> 2 factors
        assert_eq!(
            backbone.max_allowed_factors(0, Uint::one(), Uint::from_u64(1000)),
            2
        );

        // Target bound 20000 -> all 3 factors allowed
        assert_eq!(
            backbone.max_allowed_factors(0, Uint::one(), Uint::from_u64(20000)),
            3
        );

        // current_n = 50, target = 1000
        // 50 * 9 = 450 <= 1000
        // 50 * 225 = 11250 > 1000 -> 1 factor
        assert_eq!(
            backbone.max_allowed_factors(0, Uint::from_u64(50), Uint::from_u64(1000)),
            1
        );

        // start_idx past components.len() uses analytic tail prime squares q > max_p_in_sieve (= 7):
        // 11^2 = 121 <= 1000 < 11^2 * 13^2 = 20449 => 1 factor.
        assert_eq!(
            backbone.max_allowed_factors(3, Uint::one(), Uint::from_u64(1000)),
            1
        );

        // Overflow boundary condition: current_n large enough to cause overflow
        let huge_n = Uint::MAX;
        assert_eq!(
            backbone.max_allowed_factors(0, huge_n, Uint::from_u64(1000)),
            0
        );
    }

    fn make_test_prime_power(p: u64, two_e: u32) -> PrimePower {
        let p_u = Uint::from_u64(p);
        let mut val = Uint::one();
        let mut sigma = Uint::one();
        for _ in 0..two_e {
            val *= p_u;
            sigma += val;
        }
        let shifted = sigma << 64;
        let div_res: Uint = shifted / val;
        let mut ab = div_res.as_u128();
        if shifted % val != Uint::zero() {
            ab += 1;
        }
        PrimePower {
            p,
            two_e,
            val,
            sigma,
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: ab,
        }
    }

    #[test]
    fn test_backbone_multi_exponent_descending_order_10_43() {
        let odd_primes: Vec<u64> = vec![
            3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        ];
        let mut components: Vec<PrimePower> = Vec::new();
        for &p in &odd_primes {
            for e in 1..=4u32 {
                components.push(make_test_prime_power(p, 2 * e));
            }
        }

        // Phase 1 sorts by descending abundance_fp, placing p^8 before p^2 for each prime.
        components.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));
        assert_eq!(components[0].p, 3);
        assert_eq!(components[0].two_e, 8);

        let lazy_cache: LazyFactorCache = Arc::new(
            (0..components.len())
                .map(|_| {
                    let lock = OnceLock::new();
                    let _ = lock.set(Ok(vec![]));
                    lock
                })
                .collect(),
        );
        let backbone = SearchBackbone::new(&components, &lazy_cache);

        let target_bound = Uint::from_u32(10).pow(43);

        // From index 0, 3^2 * 5^2 * ... * 59^2 <= 10^43 < ... * 61^2 => 16 factors.
        assert_eq!(
            backbone.max_allowed_factors(0, Uint::one(), target_bound),
            16
        );

        // After prime 5 (all remaining components have p >= 7), with prefix N_L = 5^2 = 25:
        // 25 * 7^2 * 11^2 * ... * 59^2 <= 10^43 < 25 * ... * 61^2 => 14 factors.
        let idx_after_5 = components
            .iter()
            .rposition(|c| c.p == 5)
            .expect("prime 5 must exist")
            + 1;
        assert_eq!(
            backbone.max_allowed_factors(idx_after_5, Uint::from_u64(25), target_bound),
            14
        );

        // Verify order independence: reversing components produces identical min_n_product[0].
        let mut reversed_components = components.clone();
        reversed_components.reverse();
        let backbone_rev = SearchBackbone::new(&reversed_components, &lazy_cache);
        assert_eq!(backbone.min_n_product[0], backbone_rev.min_n_product[0]);
    }

    #[test]
    fn test_backbone_missing_p_squared_orders_q_squared_before_p_fourth() {
        // p = 3 has only 3^4 = 81 (3^2 is absent), while q = 7 has 7^2 = 49 < 81.
        // Put p = 3 first (higher abundance_fp) and q = 7 second.
        let comp_3_4 = make_test_prime_power(3, 4); // val = 81
        let comp_7_2 = make_test_prime_power(7, 2); // val = 49
        assert!(comp_3_4.abundance_fp > comp_7_2.abundance_fp);
        assert!(comp_3_4.val > comp_7_2.val);

        let components = vec![comp_3_4, comp_7_2];
        let lazy_cache = Arc::new(vec![OnceLock::new(), OnceLock::new()]);
        let backbone = SearchBackbone::new(&components, &lazy_cache);

        // min_n_product[0] must order q^2 = 49 before p^4 = 81, then tail 11^2 = 121.
        assert_eq!(backbone.min_n_product[0][0], Uint::from_u64(49));
        assert_eq!(backbone.min_n_product[0][1], Uint::from_u64(49 * 81));
        assert_eq!(backbone.min_n_product[0][2], Uint::from_u64(49 * 81 * 121));
    }

    #[test]
    fn test_backbone_extends_with_tail_prime_squares() {
        // Only 3 primes in sieve: 3, 5, 7 (max_p_in_sieve = 7).
        let components = vec![
            make_test_prime_power(3, 2),
            make_test_prime_power(5, 2),
            make_test_prime_power(7, 2),
        ];
        let lazy_cache = Arc::new(vec![OnceLock::new(), OnceLock::new(), OnceLock::new()]);
        let backbone = SearchBackbone::new(&components, &lazy_cache);

        // Must extend beyond 3 factors using 11^2 = 121, 13^2 = 169, ...
        assert!(backbone.min_n_product[0].len() > 3);
        assert_eq!(backbone.min_n_product[0][2], Uint::from_u64(9 * 25 * 49));
        assert_eq!(
            backbone.min_n_product[0][3],
            Uint::from_u64(9 * 25 * 49 * 121)
        );
        assert_eq!(
            backbone.min_n_product[0][4],
            Uint::from_u64(9 * 25 * 49 * 121 * 169)
        );

        // With target_bound = 10^43, tail prime squares allow all 16 factors (3^2..=59^2).
        let target_bound = Uint::from_u32(10).pow(43);
        assert_eq!(
            backbone.max_allowed_factors(0, Uint::one(), target_bound),
            16
        );
    }

    #[test]
    fn test_backbone_marks_mod8_obstructed_incompatible_and_keeps_incomplete_compatible() {
        let comp_valid = PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
            abundance_fp: 0,
        };
        // Remainder 5 is congruent to 5 mod 8 -> Mod8Obstruction
        let comp_obstructed = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![],
            needs_rho: vec![Uint::from_u64(5)],
            abundance_fp: 0,
        };
        // Unresolved >256-bit composite cofactor -> FactorizationIncomplete
        let half = (Uint::one() << 128) + Uint::from_u64(1);
        let unresolved_composite = half * half;
        let comp_incomplete = PrimePower {
            p: 11,
            two_e: 2,
            val: Uint::from_u64(121),
            sigma: Uint::from_u64(133),
            sigma_factors: vec![],
            needs_rho: vec![unresolved_composite],
            abundance_fp: 0,
        };

        let components = vec![comp_valid, comp_obstructed, comp_incomplete];
        let lazy_cache: LazyFactorCache =
            Arc::new(vec![OnceLock::new(), OnceLock::new(), OnceLock::new()]);

        let backbone = SearchBackbone::new(&components, &lazy_cache);

        // Obstructed component (index 1) has all-zero row and is cleared in all other rows
        assert_eq!(backbone.compatibility_matrix[1][0], 0);
        assert_eq!(backbone.compatibility_matrix[0][0] & (1 << 1), 0);
        assert_eq!(backbone.compatibility_matrix[2][0] & (1 << 1), 0);

        // Incomplete factorization component (index 2) remains compatible with valid component (index 0)
        // so DFS still visits it and records math_interruptions.
        assert_ne!(backbone.compatibility_matrix[0][0] & (1 << 2), 0);
        assert_ne!(backbone.compatibility_matrix[2][0] & (1 << 0), 0);
    }

    #[test]
    fn test_backbone_multi_hundred_components_matrix_and_min_products() {
        let mut components = Vec::with_capacity(300);
        let mut q = 3u64;
        while components.len() < 300 {
            if primal::is_prime(q) {
                components.push(make_test_prime_power(q, 2));
                if components.len() < 300 {
                    components.push(make_test_prime_power(q, 4));
                }
            }
            q += 2;
        }

        // Inject a cross-word sigma factor conflict: component 0 (p=3) has sigma factor equal to
        // component 200's prime, so (0, 200) and (200, 0) must be marked incompatible.
        let conflict_prime = components[200].p;
        components[0]
            .sigma_factors
            .push(Uint::from_u64(conflict_prime));

        let lazy_cache: LazyFactorCache = Arc::new(
            (0..components.len())
                .map(|_| {
                    let lock = OnceLock::new();
                    let _ = lock.set(Ok(vec![]));
                    lock
                })
                .collect(),
        );

        let backbone = SearchBackbone::new(&components, &lazy_cache);

        assert_eq!(backbone.num_components, 300);
        assert_eq!(backbone.compatibility_matrix.len(), 300);
        assert_eq!(backbone.min_n_product.len(), 300);

        let expected_words = 300usize.div_ceil(64);
        for (i, row) in backbone.compatibility_matrix.iter().enumerate() {
            assert_eq!(row.len(), expected_words);
            // Self-compatibility bit must always be 0.
            assert_eq!(row[i / 64] & (1u64 << (i % 64)), 0);
        }

        // Same prime (index 0: 3^2, index 1: 3^4) must be incompatible.
        assert_eq!(backbone.compatibility_matrix[0][0] & (1u64 << 1), 0);
        assert_eq!(backbone.compatibility_matrix[1][0] & (1u64 << 0), 0);

        // Distinct primes without sigma conflict (index 0: 3^2, index 2: 5^2; and index 2, index 260)
        // must be compatible across both same-word and cross-word positions.
        assert_ne!(backbone.compatibility_matrix[0][0] & (1u64 << 2), 0);
        assert_ne!(
            backbone.compatibility_matrix[2][260 / 64] & (1u64 << (260 % 64)),
            0
        );

        // Cross-word sigma conflict between index 0 and index 200 must be incompatible both ways.
        assert_eq!(
            backbone.compatibility_matrix[0][200 / 64] & (1u64 << (200 % 64)),
            0
        );
        assert_eq!(backbone.compatibility_matrix[200][0] & 1u64, 0);

        // Verify min_n_product prefix products at index 0: 3^2, 3^2*5^2, 3^2*5^2*7^2.
        assert_eq!(backbone.min_n_product[0][0], Uint::from_u64(9));
        assert_eq!(backbone.min_n_product[0][1], Uint::from_u64(9 * 25));
        assert_eq!(backbone.min_n_product[0][2], Uint::from_u64(9 * 25 * 49));
        // Index 298 is p_max^2 (< next tail prime square q^2), while index 299 is p_max^4 (> q^2).
        assert_eq!(backbone.min_n_product[298][0], components[298].val);
        assert_eq!(
            backbone.min_n_product[299][0],
            backbone.tail_min_n_product[0]
        );
        assert_eq!(backbone.component_prime_id.len(), 300);
        assert_eq!(backbone.num_unique_primes, 150);
        assert_eq!(
            backbone.component_prime_id[0],
            backbone.component_prime_id[1]
        );
        assert_ne!(
            backbone.component_prime_id[0],
            backbone.component_prime_id[2]
        );
    }

    #[test]
    fn test_backbone_dense_prime_ids_and_tail_multiplier() {
        // Empty input: num_unique_primes = 0, tail_multiplier_fp uses max(0, 2) = 2.
        let empty: Vec<PrimePower> = vec![];
        let empty_cache: LazyFactorCache = Arc::new(vec![]);
        let empty_backbone = SearchBackbone::new(&empty, &empty_cache);
        assert!(empty_backbone.component_prime_id.is_empty());
        assert_eq!(empty_backbone.num_unique_primes, 0);
        let one_fp = Uint::one() << 64;
        let expected_empty_tail =
            one_fp + ((one_fp + Uint::from_u64(2) - Uint::one()) / Uint::from_u64(2));
        assert_eq!(empty_backbone.tail_multiplier_fp, expected_empty_tail);

        // Interleaved multi-exponent components: dense IDs are assigned per unique prime.
        let make_pp = |p: u64, two_e: u32| {
            let val = Uint::from_u64(p).pow(two_e);
            PrimePower {
                p,
                two_e,
                val,
                sigma: val + Uint::one(),
                sigma_factors: vec![],
                needs_rho: vec![],
                abundance_fp: 1u128 << 64,
            }
        };
        let comps = vec![
            make_pp(11, 2),
            make_pp(3, 2),
            make_pp(11, 4),
            make_pp(7, 2),
            make_pp(3, 4),
        ];
        let cache: LazyFactorCache = Arc::new(
            (0..comps.len())
                .map(|_| {
                    let lock = OnceLock::new();
                    let _ = lock.set(Ok(vec![]));
                    lock
                })
                .collect(),
        );
        let backbone = SearchBackbone::new(&comps, &cache);
        assert_eq!(backbone.num_unique_primes, 3);
        assert_eq!(backbone.component_prime_id, vec![0, 1, 0, 2, 1]);
        assert_eq!(backbone.max_prime_in_sieve, 11);
        let p_sieve = Uint::from_u64(11);
        let expected_tail = one_fp + ((one_fp + p_sieve - Uint::one()) / p_sieve);
        assert_eq!(backbone.tail_multiplier_fp, expected_tail);
    }

    fn naive_compatibility_matrix(
        components: &[PrimePower],
        lazy_cache: &LazyFactorCache,
    ) -> Vec<Vec<u64>> {
        let n = components.len();
        let num_u64 = n.div_ceil(64);
        let pre_resolved: Vec<Option<Vec<u64>>> = (0..n)
            .map(|i| {
                let comp = &components[i];
                let lazy: &[Uint] =
                    match crate::dfs_tree::resolve_lazy_factors(comp, &lazy_cache[i]) {
                        Ok(factors) => factors,
                        Err(LazyFactorError::Mod8Obstruction) => return None,
                        Err(LazyFactorError::FactorizationIncomplete) => &[],
                    };
                let mut sigma = comp.sigma_factors.clone();
                sigma.extend_from_slice(lazy);
                Some(
                    sigma
                        .iter()
                        .filter_map(|x| {
                            if *x <= Uint::from_u64(u64::MAX) {
                                Some(x.as_u64())
                            } else {
                                None
                            }
                        })
                        .collect(),
                )
            })
            .collect();

        (0..n)
            .map(|i| {
                let mut row = vec![0u64; num_u64];
                let Some(sigma_i) = pre_resolved[i].as_ref() else {
                    return row;
                };
                let comp_i = &components[i];
                for j in 0..n {
                    let Some(sigma_j) = pre_resolved[j].as_ref() else {
                        continue;
                    };
                    let comp_j = &components[j];
                    let compatible = comp_i.p != comp_j.p
                        && !sigma_i.contains(&comp_j.p)
                        && !sigma_j.contains(&comp_i.p);
                    if compatible {
                        row[j / 64] |= 1u64 << (j % 64);
                    }
                }
                row
            })
            .collect()
    }

    #[test]
    fn test_backbone_matches_naive_reference_all_edge_cases() {
        // 165 components spans 3 u64 words (64 + 64 + 37), leaving 27 trailing padding bits.
        let mut primes = Vec::new();
        let mut q = 3u64;
        while primes.len() < 60 {
            if primal::is_prime(q) {
                primes.push(q);
            }
            q += 2;
        }

        let mut components: Vec<PrimePower> = Vec::with_capacity(165);
        let mut cache_vec: Vec<OnceLock<Result<Vec<Uint>, LazyFactorError>>> =
            Vec::with_capacity(165);

        let half = (Uint::one() << 128) + Uint::from_u64(1);
        let unresolved_composite = half * half;
        let over_u64_max_1 = Uint::from_u64(u64::MAX) + Uint::one();
        let over_u64_max_2 = (Uint::one() << 80) + Uint::from_u64(17);

        for (p_idx, &p) in primes.iter().enumerate() {
            let exponents: &[u32] = if p_idx < 45 { &[2, 4, 6] } else { &[2, 4] };
            for &two_e in exponents {
                if components.len() == 165 {
                    break;
                }
                let idx = components.len();
                let mut comp = make_test_prime_power(p, two_e);

                let f1 = primes[(p_idx * 5 + 3) % primes.len()];
                let f2 = primes[(p_idx * 11 + 7) % primes.len()];
                let f3 = primes[(p_idx * 17 + 13) % primes.len()];

                // Include duplicate factors within sigma_factors, across lazy factors,
                // external primes not in components, and > u64::MAX factors.
                comp.sigma_factors = vec![
                    Uint::from_u64(f1),
                    Uint::from_u64(f1),        // duplicate within sigma_factors
                    Uint::from_u64(1_000_003), // external prime not in sieve
                    over_u64_max_1,
                ];

                let lock = OnceLock::new();
                match idx % 23 {
                    // Pre-populated Mod8Obstruction
                    1 => {
                        let _ = lock.set(Err(LazyFactorError::Mod8Obstruction));
                    }
                    // Uncached Mod8Obstruction via needs_rho (5 mod 8)
                    2 => {
                        comp.needs_rho = vec![Uint::from_u64(5)];
                    }
                    // Pre-populated FactorizationIncomplete (keeps known sigma_factors active)
                    3 => {
                        let _ = lock.set(Err(LazyFactorError::FactorizationIncomplete));
                    }
                    // Uncached FactorizationIncomplete via >256-bit composite in needs_rho
                    4 => {
                        comp.needs_rho = vec![unresolved_composite];
                    }
                    // Valid component with duplicate & > u64::MAX lazy factors
                    _ => {
                        let _ = lock.set(Ok(vec![
                            Uint::from_u64(f1), // overlaps with sigma_factors
                            Uint::from_u64(f2),
                            Uint::from_u64(f2), // duplicate within lazy
                            Uint::from_u64(f3),
                            over_u64_max_2,
                        ]));
                    }
                }

                components.push(comp);
                cache_vec.push(lock);
            }
        }
        assert_eq!(components.len(), 165);

        let lazy_cache: LazyFactorCache = Arc::new(cache_vec);
        let backbone = SearchBackbone::new(&components, &lazy_cache);
        let expected = naive_compatibility_matrix(&components, &lazy_cache);

        assert_eq!(backbone.compatibility_matrix, expected);

        // Verify trailing padding bits (>= n) in the final u64 word are all zero.
        let n = components.len();
        let last_word_idx = n / 64;
        let trailing_mask = !((1u64 << (n % 64)) - 1);
        for (i, row) in backbone.compatibility_matrix.iter().enumerate() {
            assert_eq!(
                row[last_word_idx] & trailing_mask,
                0,
                "Trailing padding bits must be zero in row {}",
                i
            );
        }

        // Verify Mod8Obstruction components (idx % 23 == 1 or 2) are all-zero in their own
        // rows and zero in every other row.
        for idx in [1usize, 2, 24, 25] {
            assert!(backbone.compatibility_matrix[idx].iter().all(|&w| w == 0));
            for row in &backbone.compatibility_matrix {
                assert_eq!(row[idx / 64] & (1u64 << (idx % 64)), 0);
            }
        }

        // Verify FactorizationIncomplete components (idx % 23 == 3 or 4) remain marked valid
        // and compatible with at least one other component.
        for idx in [3usize, 4, 26, 27] {
            assert!(backbone.compatibility_matrix[idx].iter().any(|&w| w != 0));
        }
    }

    #[test]
    fn test_backbone_regression_no_quadratic_scan_or_release_invariants() {
        let src = include_str!("backbone.rs");
        let prod_src = src
            .split("#[cfg(test)]")
            .next()
            .expect("backbone.rs must contain #[cfg(test)]");

        // Guard against reintroducing O(N^2 * f) Vec::contains pairwise scans.
        assert!(
            !prod_src.contains(".contains(&comp_j.p)")
                && !prod_src.contains(".contains(&comp_i.p)"),
            "SearchBackbone::new must not regress to O(N^2 * f) Vec::contains pairwise scans"
        );
        assert!(
            prod_src.contains("valid_mask")
                && prod_src.contains("indices_by_prime")
                && prod_src.contains("conflict_sources_for_prime"),
            "SearchBackbone::new must build compatibility_matrix via bitmask and prime index maps"
        );

        // Guard against reintroducing unconditional release-mode comp_sorted_mins invariant work.
        let debug_cfg_count = prod_src.matches("#[cfg(debug_assertions)]").count();
        assert!(
            debug_cfg_count >= 4,
            "comp_sorted_mins and invariant assert loops in SearchBackbone::new must be gated with #[cfg(debug_assertions)] (found {} gates)",
            debug_cfg_count
        );
        assert!(
            prod_src.contains("#[cfg(debug_assertions)]\n            let mut comp_sorted_mins"),
            "comp_sorted_mins declaration must be gated behind #[cfg(debug_assertions)]"
        );
    }

    #[test]
    fn test_min_prime_in_suffix_and_min_suffix_prime() {
        // Unsorted primes: [13, 5, 19, 7, 11] -> suffix mins [5, 5, 7, 7, 11], max_prime = 19.
        let comps: Vec<PrimePower> = [13u64, 5, 19, 7, 11]
            .into_iter()
            .map(|p| {
                let val = Uint::from_u64(p * p);
                let sigma = Uint::from_u64(1 + p + p * p);
                PrimePower {
                    p,
                    two_e: 2,
                    val,
                    sigma,
                    abundance_fp: ((1 + p + p * p) as u128 * (1u128 << 64)) / (p * p) as u128,
                    sigma_factors: vec![],
                    needs_rho: vec![],
                }
            })
            .collect();
        let lazy_cache: LazyFactorCache = Arc::new(
            std::iter::repeat_with(std::sync::OnceLock::new)
                .take(comps.len())
                .collect(),
        );
        let backbone = SearchBackbone::new(&comps, &lazy_cache);
        assert_eq!(backbone.min_prime_in_suffix, vec![5, 5, 7, 7, 11]);
        assert_eq!(backbone.min_suffix_prime(0), 5);
        assert_eq!(backbone.min_suffix_prime(2), 7);
        assert_eq!(backbone.min_suffix_prime(4), 11);
        // Past the end of components: max_prime_in_sieve = 19 -> next odd integer is 21.
        assert_eq!(backbone.min_suffix_prime(5), 21);
        assert_eq!(backbone.min_suffix_prime(99), 21);
    }

    #[test]
    fn test_precomputed_sigma_mod_tables_parity() {
        let large_sigma = (Uint::one() << 128) + Uint::from_u64(987_654_321);
        let cases: Vec<(u64, Uint)> = vec![
            (3, Uint::from_u64(13)),
            (5, Uint::from_u64(31)),
            (7, Uint::from_u64(57)),
            (11, Uint::from_u64(133)),
            (13, Uint::from_u64(183)),
            (17, large_sigma),
        ];
        let comps: Vec<PrimePower> = cases
            .iter()
            .map(|&(p, sigma)| PrimePower {
                p,
                two_e: 2,
                val: Uint::from_u64(p * p),
                sigma,
                abundance_fp: 1u128 << 64,
                sigma_factors: vec![],
                needs_rho: vec![],
            })
            .collect();
        let lazy_cache: LazyFactorCache = Arc::new(
            std::iter::repeat_with(std::sync::OnceLock::new)
                .take(comps.len())
                .collect(),
        );
        let backbone = SearchBackbone::new(&comps, &lazy_cache);

        assert_eq!(backbone.sigma_mod72.len(), comps.len());
        assert_eq!(backbone.sigma_mod24.len(), comps.len());
        assert_eq!(backbone.sigma_mod5.len(), comps.len());

        for (i, comp) in comps.iter().enumerate() {
            let expected_mod72 = (comp.sigma % Uint::from_u64(72)).as_u32() as u8;
            let expected_mod24 = (comp.sigma % Uint::from_u64(24)).as_u32() as u8;
            let expected_mod5 = (comp.sigma % Uint::from_u64(5)).as_u32() as u8;
            assert_eq!(backbone.sigma_mod72[i], expected_mod72);
            assert_eq!(backbone.sigma_mod24[i], expected_mod24);
            assert_eq!(backbone.sigma_mod24[i], backbone.sigma_mod72[i] % 24);
            assert_eq!(backbone.sigma_mod5[i], expected_mod5);
            let div3_bit = (backbone.sigma_div_by_3_mask[i / 64] >> (i % 64)) & 1;
            assert_eq!(div3_bit, u64::from(expected_mod24.is_multiple_of(3)));
        }
    }
}
