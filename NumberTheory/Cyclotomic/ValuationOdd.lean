import NumberTheory.Cyclotomic.LTE

/-!
# Exact Valuation-1 Lemma for Odd Prime Divisors of `Φ_n(p)`
-/

namespace NumberTheory.Cyclotomic

open NumberTheory.Arithmetic
open Finset Nat Polynomial

/--
  Product-ratio identity for cyclotomic evaluations.

  For `q ∤ m` (with `q` prime), the cyclotomic product over new divisors gives:
    `∏_{d | m} Φ_{dq}(p) = 1 + p^m + p^{2m} + ⋯ + p^{(q-1)m}`.

  This follows from:
    `∏_{d | qm} Φ_d(p) = p^{qm} - 1` and `∏_{d | m} Φ_d(p) = p^m - 1`,
  dividing: `∏_{d | qm, d ∤ m} Φ_d(p) = (p^{qm} - 1)/(p^m - 1)`.
  Since `q ∤ m` and `gcd(q, m) = 1`, the divisors of `qm` not dividing `m`
  are exactly `{d·q : d | m}`. And the ratio is the geometric sum.
-/
lemma cyclotomic_prod_new_divisors_eq_geom_sum (p m q : ℕ)
    (hq : q.Prime) (hqm : ¬(q ∣ m)) (hm_pos : 0 < m) (hp : 1 < p) :
    (∏ d ∈ m.divisors, (eval (p : ℤ) (cyclotomic (d * q) ℤ))) =
    ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) := by
  have H1 : (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic d ℤ)) *
            (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q) ℤ)) =
            ∏ d ∈ m.divisors, eval ((p : ℤ) ^ q) (cyclotomic d ℤ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro d hd
    have hd_m : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hq_nd : ¬(q ∣ d) := mt (fun h => dvd_trans h hd_m) hqm
    exact cyclotomic_expand_eval p d q hq hq_nd

  have H2 : ∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic d ℤ) = (p : ℤ) ^ m - 1 := by
    have h_prod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ
    have h_eval := congr_arg (eval (p : ℤ)) h_prod
    rw [eval_prod] at h_eval
    rw [eval_sub, eval_pow, eval_X, eval_one] at h_eval
    exact h_eval

  have H3 : ∏ d ∈ m.divisors, eval ((p : ℤ) ^ q) (cyclotomic d ℤ) = ((p : ℤ) ^ q) ^ m - 1 := by
    have h_prod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ
    have h_eval := congr_arg (eval ((p : ℤ) ^ q)) h_prod
    rw [eval_prod] at h_eval
    rw [eval_sub, eval_pow, eval_X, eval_one] at h_eval
    exact h_eval

  rw [H2, H3] at H1
  have h_pow_comm : ((p : ℤ) ^ q) ^ m = ((p : ℤ) ^ m) ^ q := by rw [← pow_mul, mul_comm, ← pow_mul]
  rw [h_pow_comm] at H1

  have H4 : ((p : ℤ) ^ m - 1) * (∑ i ∈ Finset.range q, ((p : ℤ) ^ m) ^ i) = ((p : ℤ) ^ m) ^ q - 1 := by
    rw [mul_comm]
    exact geom_sum_mul ((p : ℤ) ^ m) q

  have H1_rev : ((p : ℤ) ^ m - 1) * (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q) ℤ)) = ((p : ℤ) ^ m) ^ q - 1 := by
    linarith

  have H5 : ((p : ℤ) ^ m - 1) * (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q) ℤ)) =
            ((p : ℤ) ^ m - 1) * (∑ i ∈ Finset.range q, ((p : ℤ) ^ m) ^ i) := by
    rw [H1_rev, H4]

  have hp_m_gt_1 : 1 < (p : ℤ) ^ m := by
    have h_nat : 1 < p ^ m := Nat.one_lt_pow hm_pos.ne' hp
    exact_mod_cast h_nat

  have h_cancel : (p : ℤ) ^ m - 1 ≠ 0 := by
    linarith [hp_m_gt_1]

  have H6 := mul_left_cancel₀ h_cancel H5

  have H7 : (∑ i ∈ Finset.range q, ((p : ℤ) ^ m) ^ i) = ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) := by
    apply sum_congr rfl
    intro i _
    rw [← pow_mul, mul_comm m i]

  rw [← H7]
  exact H6

/--
  Isolation: only Φ_{mq} contributes q-valuation in the factorization.

  Among all `Φ_{dq}(p)` for `d | m` (with `q ∤ m`), only `d = m` gives
  `q | Φ_{dq}(p)`. This is because:
  - `q | Φ_{dq}(p)` iff `q | Φ_d(p)` (since in `ZMod q`, `Φ_{dq} = Φ_d^{q-1}`).
  - `q | Φ_d(p)` iff `orderOf p = d` in `ZMod q` (by `isRoot_cyclotomic_iff`).
  - We know `orderOf p = m` (from the hypothesis `q | Φ_m(p)` and `q ∤ m`).
  - So `d = m` is the only possibility.
-/
lemma cyclotomic_only_top_dvd (p m q : ℕ) (d : ℕ)
    (hq_prime : q.Prime) (hqm : ¬(q ∣ m))
    (hq_dvd_phi_m : q ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs)
    (hd_dvd_m : d ∣ m) (hd_ne_m : d ≠ m)
    (hm_pos : 0 < m) :
    ¬(q ∣ (eval (p : ℤ) (cyclotomic (d * q) ℤ)).natAbs) := by
  intro hq_dvd_phi_dq

  -- Step 1: Prove q | Φ_d(p)
  have _hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_m hm_pos
  have hq_ndvd_d : ¬(q ∣ d) := mt (fun h => dvd_trans h hd_dvd_m) hqm

  -- Φ_d(p) * Φ_{dq}(p) = Φ_d(p^q)
  have h_expand := cyclotomic_expand_eval p d q hq_prime hq_ndvd_d
  -- q | Φ_d(p^q) - Φ_d(p)
  have h_fermat := eval_pow_prime_congr_zmod q hq_prime p (cyclotomic d ℤ)

  -- q | Φ_{dq}(p)
  have hq_dvd_dq_int : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (d * q) ℤ) := by
    exact_mod_cast Int.dvd_natAbs.mp (by exact_mod_cast hq_dvd_phi_dq)

  -- q | Φ_d(p) * Φ_{dq}(p)
  have h_q_dvd_prod : (q : ℤ) ∣ (eval (p : ℤ) (cyclotomic d ℤ)) * (eval (p : ℤ) (cyclotomic (d * q) ℤ)) :=
    dvd_mul_of_dvd_right hq_dvd_dq_int _

  -- q | Φ_d(p)
  have h_q_dvd_phi_d : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic d ℤ) := by
    -- Φ_d(p^q) = Φ_d(p) * Φ_{dq}(p)
    -- So q | Φ_d(p^q)
    have h_q_dvd_pow : (q : ℤ) ∣ eval ((p : ℤ) ^ q) (cyclotomic d ℤ) := by
      rw [← h_expand]
      exact h_q_dvd_prod
    -- q | Φ_d(p) = Φ_d(p^q) - (Φ_d(p^q) - Φ_d(p))
    have h_eq : eval (p : ℤ) (cyclotomic d ℤ) = eval ((p : ℤ) ^ q) (cyclotomic d ℤ) - (eval ((p : ℤ) ^ q) (cyclotomic d ℤ) - eval (p : ℤ) (cyclotomic d ℤ)) := by ring
    rw [h_eq]
    exact dvd_sub h_q_dvd_pow h_fermat

  -- Cast back to natAbs
  have hq_dvd_phi_d_nat : q ∣ (eval (p : ℤ) (cyclotomic d ℤ)).natAbs := by
    exact_mod_cast Int.dvd_natAbs.mpr h_q_dvd_phi_d

  -- Step 2: Use ZMod properties
  haveI : Fact q.Prime := ⟨hq_prime⟩

  -- (p : ZMod q) is a root of cyclotomic m (ZMod q)
  have h_root_m : Polynomial.IsRoot (cyclotomic m (ZMod q)) ((p : ℕ) : ZMod q) :=
    eval_cyclotomic_zmod_eq_zero p m q hq_prime hq_dvd_phi_m

  -- (p : ZMod q) is a root of cyclotomic d (ZMod q)
  have h_root_d : Polynomial.IsRoot (cyclotomic d (ZMod q)) ((p : ℕ) : ZMod q) :=
    eval_cyclotomic_zmod_eq_zero p d q hq_prime hq_dvd_phi_d_nat

  -- m : ZMod q is not zero
  have hne_m : (m : ZMod q) ≠ 0 := by
    intro h
    exact hqm (by
      exact (ZMod.natCast_eq_zero_iff _ _).mp h)
  haveI : NeZero (m : ZMod q) := ⟨hne_m⟩

  -- d : ZMod q is not zero
  have hne_d : (d : ZMod q) ≠ 0 := by
    intro h
    exact hq_ndvd_d (by
      exact (ZMod.natCast_eq_zero_iff _ _).mp h)
  haveI : NeZero (d : ZMod q) := ⟨hne_d⟩

  -- Primitive roots
  have hprim_m : IsPrimitiveRoot ((p : ℕ) : ZMod q) m :=
    isRoot_cyclotomic_iff.mp h_root_m
  have hprim_d : IsPrimitiveRoot ((p : ℕ) : ZMod q) d :=
    isRoot_cyclotomic_iff.mp h_root_d

  -- Orders
  have hord_m : orderOf ((p : ℕ) : ZMod q) = m := hprim_m.eq_orderOf.symm
  have hord_d : orderOf ((p : ℕ) : ZMod q) = d := hprim_d.eq_orderOf.symm

  -- Therefore m = d
  have h_eq_md : m = d := hord_m.symm.trans hord_d

  exact hd_ne_m h_eq_md.symm

/--
  **Helper valuation-1 base: q² ∤ Φ_{mq}(p) when q ∤ m, q | Φ_m(p), and q ≠ 2.**

  Core case `a = 1`: uses geometric sum valuation, product-ratio identity, and top divisor isolation.
-/
lemma cyclotomic_eval_sq_not_dvd_base (p m q : ℕ)
    (hp : p.Prime) (hq_prime : q.Prime) (hq_odd : q ≠ 2)
    (hqm : ¬(q ∣ m)) (hm_pos : 0 < m)
    (hq_dvd_phi_m : q ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs) :
    ¬(q ^ 2 ∣ (eval (p : ℤ) (cyclotomic (m * q) ℤ)).natAbs) := by
  -- Step 1: q | p^m - 1  (since q | Φ_m(p) | p^m - 1)
  have hq_dvd_pm1 : (q : ℤ) ∣ ((p : ℤ) ^ m - 1) := by
    have h_phi_dvd := cyclotomic_eval_dvd_pow_sub_one p m hp hm_pos
    have h_int_dvd : (q : ℤ) ∣ (eval (p : ℤ) (cyclotomic m ℤ)) := by
      exact Int.dvd_natAbs.mp (by exact_mod_cast hq_dvd_phi_m)
    have h_pm1 : ((p ^ m - 1 : ℕ) : ℤ) = (p : ℤ) ^ m - 1 := by
      have h_pos : 1 ≤ p ^ m := Nat.one_le_pow _ p hp.one_lt.le
      rw [Nat.cast_sub h_pos]; push_cast; ring
    rw [← h_pm1]
    exact_mod_cast dvd_trans (by exact_mod_cast hq_dvd_phi_m) h_phi_dvd
  -- Step 2: Apply geometric sum valuation to x = p^m: q | S = Σ (p^m)^i  but  q² ∤ S
  have _hq_dvd_S_int : (q : ℤ) ∣ (∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m)) := by
    have hq_dvd_xm1 : (q : ℤ) ∣ ((p : ℤ) ^ m - 1) := hq_dvd_pm1
    have ⟨h1, _⟩ := geom_sum_prime_valuation_one q ((p : ℤ) ^ m) hq_prime hq_odd hq_dvd_xm1
    have heq : ∑ i ∈ Finset.range q, ((p : ℤ) ^ m) ^ i =
               ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) := by
      apply Finset.sum_congr rfl; intro i _; rw [← pow_mul, mul_comm]
    rwa [heq] at h1
  have hq_sq_not_dvd_S : ¬((q : ℤ) ^ 2 ∣ (∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m))) := by
    have ⟨_, h2⟩ := geom_sum_prime_valuation_one q ((p : ℤ) ^ m) hq_prime hq_odd hq_dvd_pm1
    have heq : ∑ i ∈ Finset.range q, ((p : ℤ) ^ m) ^ i =
               ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) := by
      apply Finset.sum_congr rfl; intro i _; rw [← pow_mul, mul_comm]
    rwa [heq] at h2
  -- Step 3: Product identity: ∏_{d|m} Φ_{dq}(p) = Σ p^{im}
  have hp_gt : 1 < p := hp.one_lt
  have h_prod_eq : (∏ d ∈ m.divisors, (eval (p : ℤ) (cyclotomic (d * q) ℤ))) =
      ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) :=
    cyclotomic_prod_new_divisors_eq_geom_sum p m q hq_prime hqm hm_pos hp_gt
  -- Step 4: The product = S, and q | S, q² ∤ S
  -- Factor out the m = divisor contribution:
  --   ∏_{d|m} Φ_{dq}(p) = Φ_{mq}(p) * ∏_{d|m, d≠m} Φ_{dq}(p)
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩
  -- By top divisor isolation: for d | m, d ≠ m, q ∤ Φ_{dq}(p)
  have h_rest_not_dvd : ∀ d ∈ m.divisors.erase m,
      ¬(q ∣ (eval (p : ℤ) (cyclotomic (d * q) ℤ)).natAbs) := by
    intro d hd_mem
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd_mem)
    have hd_ne : d ≠ m := Finset.ne_of_mem_erase hd_mem
    exact cyclotomic_only_top_dvd p m q d hq_prime hqm hq_dvd_phi_m hd_dvd hd_ne hm_pos
  -- Now assume q² | Φ_{mq}(p) and derive contradiction
  intro h_sq_dvd
  -- q² | Φ_{mq}(p) means (q : ℤ)² | Φ_{mq}(p) as integers
  have h_sq_dvd_int : (q : ℤ) ^ 2 ∣ eval (p : ℤ) (cyclotomic (m * q) ℤ) := by
    exact Int.dvd_natAbs.mp (by exact_mod_cast h_sq_dvd)
  -- q | Φ_{dq}(p) for all d in erase-list? No; q ∤ those.
  -- The product ∏_{d|m} Φ_{dq} = Φ_{mq} * ∏_{d|m, d≠m} Φ_{dq}
  have h_split : (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q) ℤ)) =
      eval (p : ℤ) (cyclotomic (m * q) ℤ) *
      ∏ d ∈ m.divisors.erase m, eval (p : ℤ) (cyclotomic (d * q) ℤ) := by
    rw [← Finset.mul_prod_erase _ _ hm_mem]
  -- The co-product is not divisible by q
  have _h_coprod_not_dvd : ¬((q : ℤ) ∣
      ∏ d ∈ m.divisors.erase m, eval (p : ℤ) (cyclotomic (d * q) ℤ)) := by
    intro h_dvd
    -- q is prime, so q | some factor
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    obtain ⟨d, hd_mem, hd_dvd⟩ := hq_int_prime.dvd_finsetProd_iff _ |>.mp h_dvd
    exact h_rest_not_dvd d hd_mem
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd_dvd))
  -- q² | product = (q² | Φ_{mq}) * (coprod)
  -- So q² | S, contradicting q² ∤ S
  have h_sq_dvd_prod : (q : ℤ) ^ 2 ∣ (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q) ℤ)) := by
    rw [h_split]
    exact dvd_mul_of_dvd_left h_sq_dvd_int _
  rw [h_prod_eq] at h_sq_dvd_prod
  exact hq_sq_not_dvd_S h_sq_dvd_prod

lemma eval_cyclotomic_mul_prime_pow (p N q k : ℕ) (hq : q.Prime) (hN : q ∣ N) :
    eval ((p : ℤ) ^ (q ^ k)) (cyclotomic N ℤ) = eval (p : ℤ) (cyclotomic (N * q ^ k) ℤ) := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    have h_pow_succ : q ^ (k + 1) = q ^ k * q := by ring
    rw [h_pow_succ]
    have hp_p_q : (p : ℤ) ^ (q ^ k * q) = ((p : ℤ) ^ (q ^ k)) ^ q := pow_mul (p : ℤ) _ _
    rw [hp_p_q]
    have h_expand := Polynomial.cyclotomic_expand_eq_cyclotomic hq hN ℤ
    have h_eval := congr_arg (eval ((p : ℤ) ^ (q ^ k))) h_expand
    rw [Polynomial.expand_eval] at h_eval
    rw [h_eval]
    have hNq_dvd : q ∣ N * q := dvd_mul_of_dvd_left hN q
    have ih_app := ih (N * q) hNq_dvd
    rw [ih_app]
    have h_assoc : N * q * q ^ k = N * (q ^ k * q) := by ring
    rw [h_assoc]

lemma eval_pow_prime_pow_congr_zmod (q : ℕ) (hq : q.Prime) (p : ℕ) (k : ℕ) (P : Polynomial ℤ) :
    (q : ℤ) ∣ (eval ((p : ℤ) ^ (q ^ k)) P - eval (p : ℤ) P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_pow_succ : q ^ (k + 1) = q ^ k * q := by ring
    rw [h_pow_succ]
    have hp_p_q : (p : ℤ) ^ (q ^ k * q) = ((p : ℤ) ^ (q ^ k)) ^ q := pow_mul (p : ℤ) _ _
    rw [hp_p_q]
    have h_ferm := eval_pow_prime_congr_zmod q hq (p ^ (q ^ k)) P
    have he : ((p : ℤ) ^ (q ^ k)) = ↑(p ^ (q ^ k) : ℕ) := by push_cast; rfl
    have h1 := h_ferm
    rw [← he] at h1
    have heq : eval (((p : ℤ) ^ (q ^ k)) ^ q) P - eval (p : ℤ) P =
               (eval (((p : ℤ) ^ (q ^ k)) ^ q) P - eval ((p : ℤ) ^ (q ^ k)) P) +
               (eval ((p : ℤ) ^ (q ^ k)) P - eval (p : ℤ) P) := by ring
    rw [heq]
    exact dvd_add h1 ih

private lemma cyclotomic_eval_sq_not_dvd_step (p m q k : ℕ)
    (hp : p.Prime) (hq_prime : q.Prime) (hq_odd : q ≠ 2) (hqm : ¬(q ∣ m))
    (hm_pos : 0 < m)
    (hq_dvd_phi_m : q ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs) :
    ¬(q ^ 2 ∣ (eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ)).natAbs) := by
  let P_nat : ℕ := p ^ (q ^ k)
  have hq_pos : 0 < q := hq_prime.pos
  have hkq : q ^ k ≠ 0 := by positivity
  have P_gt_1 : 1 < P_nat := Nat.one_lt_pow hkq hp.one_lt
  have H := cyclotomic_prod_new_divisors_eq_geom_sum P_nat m q hq_prime hqm hm_pos P_gt_1

  have hP_cast : (P_nat : ℤ) = (p : ℤ) ^ (q ^ k) := by rfl

  have H_LHS : (∏ d ∈ m.divisors, (eval (P_nat : ℤ) (cyclotomic (d * q) ℤ))) =
                 ∏ d ∈ m.divisors, (eval (p : ℤ) (cyclotomic (d * q ^ (k + 1)) ℤ)) := by
    apply Finset.prod_congr rfl
    intro d hd
    have hd_dvd : q ∣ d * q := dvd_mul_left q d
    have H_eval := eval_cyclotomic_mul_prime_pow p (d * q) q k hq_prime hd_dvd
    have H_eq : d * q * q ^ k = d * q ^ (k + 1) := by
      have hq1 : q ^ (k + 1) = q * q ^ k := by ring
      rw [hq1]; ring
    rw [H_eq] at H_eval
    have h_subst : eval (P_nat : ℤ) (cyclotomic (d * q) ℤ) = eval ((p : ℤ) ^ (q ^ k)) (cyclotomic (d * q) ℤ) := by
      rw [hP_cast]
    rw [h_subst, H_eval]

  have hq_dvd_P_m1 : (q : ℤ) ∣ ((P_nat : ℤ) ^ m - 1) := by
    have h_phi_dvd := cyclotomic_eval_dvd_pow_sub_one p m hp hm_pos
    have hq_dvd_pm1 : (q : ℤ) ∣ ((p : ℤ) ^ m - 1) := by
      have h_pm1 : ((p ^ m - 1 : ℕ) : ℤ) = (p : ℤ) ^ m - 1 := by
        have h_pos : 1 ≤ p ^ m := Nat.one_le_pow _ p hp.one_lt.le
        rw [Nat.cast_sub h_pos]; push_cast; ring
      have hdvd_nat : q ∣ p ^ m - 1 := dvd_trans hq_dvd_phi_m h_phi_dvd
      have hdvd_z : (q : ℤ) ∣ ((p ^ m - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_nat
      rw [h_pm1] at hdvd_z
      exact hdvd_z
    have h_geom : ((p : ℤ) ^ m - 1) ∣ (((p : ℤ) ^ m) ^ (q ^ k) - 1) := by
      have hsub := sub_dvd_pow_sub_pow ((p : ℤ) ^ m) 1 (q ^ k)
      have hone : (1 : ℤ) ^ (q ^ k) = 1 := one_pow _
      rw [hone] at hsub
      exact hsub
    rw [hP_cast, ← pow_mul, mul_comm, pow_mul]
    exact dvd_trans hq_dvd_pm1 h_geom

  have h_S := geom_sum_prime_valuation_one q ((P_nat : ℤ) ^ m) hq_prime hq_odd hq_dvd_P_m1
  have hq_sq_not_dvd_S : ¬((q : ℤ) ^ 2 ∣ (∑ i ∈ Finset.range q, (P_nat : ℤ) ^ (i * m))) := by
    have heq : ∑ i ∈ Finset.range q, ((P_nat : ℤ) ^ m) ^ i = ∑ i ∈ Finset.range q, (P_nat : ℤ) ^ (i * m) := by
      apply Finset.sum_congr rfl; intro i _; rw [← pow_mul, mul_comm]
    rw [heq] at h_S
    exact h_S.2
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm_pos.ne'⟩
  have h_split : (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q ^ (k + 1)) ℤ)) =
      eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) *
      ∏ d ∈ m.divisors.erase m, eval (p : ℤ) (cyclotomic (d * q ^ (k + 1)) ℤ) := by
    rw [← Finset.mul_prod_erase _ _ hm_mem]

  have h_rest_not_dvd : ∀ d ∈ m.divisors.erase m,
      ¬((q : ℤ) ∣ eval (p : ℤ) (cyclotomic (d * q ^ (k + 1)) ℤ)) := by
    intro d hd_mem
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd_mem)
    have hd_ne : d ≠ m := Finset.ne_of_mem_erase hd_mem
    intro h_dvd
    have h_cong := eval_pow_prime_pow_congr_zmod q hq_prime p k (cyclotomic (d * q) ℤ)
    have H_eval2 := eval_cyclotomic_mul_prime_pow p (d * q) q k hq_prime (dvd_mul_left q d)
    have H_eq2 : d * q * q ^ k = d * q ^ (k + 1) := by
      have hq1 : q ^ (k + 1) = q * q ^ k := by ring
      rw [hq1]; ring
    rw [H_eq2] at H_eval2
    rw [← H_eval2] at h_dvd
    have h_dvd_p : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (d * q) ℤ) := by
      have heq : eval (p : ℤ) (cyclotomic (d * q) ℤ) = eval ((p : ℤ) ^ (q ^ k)) (cyclotomic (d * q) ℤ) - (eval ((p : ℤ) ^ (q ^ k)) (cyclotomic (d * q) ℤ) - eval (p : ℤ) (cyclotomic (d * q) ℤ)) := by ring
      rw [heq]
      exact dvd_sub h_dvd h_cong
    have h_dvd_nat : q ∣ (eval (p : ℤ) (cyclotomic (d * q) ℤ)).natAbs := by
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h_dvd_p)
    have h_contra := cyclotomic_only_top_dvd p m q d hq_prime hqm hq_dvd_phi_m hd_dvd hd_ne hm_pos
    exact h_contra h_dvd_nat

  intro h_sq_dvd
  have h_sq_dvd_int : (q : ℤ) ^ 2 ∣ eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) := by
    exact Int.dvd_natAbs.mp (by exact_mod_cast h_sq_dvd)
  have h_sq_dvd_prod : (q : ℤ) ^ 2 ∣ (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q ^ (k + 1)) ℤ)) := by
    rw [h_split]
    exact dvd_mul_of_dvd_left h_sq_dvd_int _
  rw [← H_LHS] at h_sq_dvd_prod
  rw [H] at h_sq_dvd_prod
  exact hq_sq_not_dvd_S h_sq_dvd_prod


/--
  **Helper 5-step: valuation-1 propagates under q-power expansion.**

  If `q || Φ_{m·q^k}(p)` (exact divisibility), then `q || Φ_{m·q^{k+1}}(p)`.

  Proof: `Φ_{m·q^{k+1}}(p) = Φ_{m·q^k}(p^q)` (expand, since `q | m·q^k`).
  `Φ_{m·q^k}(p^q) ≡ Φ_{m·q^k}(p) (mod q)` (Fermat congruence).
  So the q-part of `Φ_{m·q^{k+1}}` is the same as that of `Φ_{m·q^k}`: exactly 1.
-/
lemma cyclotomic_val_one_step (p m q : ℕ) (k : ℕ)
    (hp : p.Prime) (hq_prime : q.Prime) (hq_odd : q ≠ 2) (hqm : ¬(q ∣ m))
    (hm_pos : 0 < m) (hk : 1 ≤ k)
    (hq_dvd_phi_m : q ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs)
    (h_exact : q ∣ (eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)).natAbs ∧
               ¬(q ^ 2 ∣ (eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)).natAbs)) :
    q ∣ (eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ)).natAbs ∧
    ¬(q ^ 2 ∣ (eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ)).natAbs) := by
  obtain ⟨h_dvd, h_not_sq⟩ := h_exact
  -- Expand: Φ_{m·q^{k+1}}(p) = Φ_{m·q^k}(p^q)  [since q | m·q^k]
  have hq_dvd_mqk : q ∣ m * q ^ k :=
    dvd_mul_of_dvd_right (dvd_pow_self q (by omega : k ≠ 0)) m
  have h_expand := Polynomial.cyclotomic_expand_eq_cyclotomic hq_prime hq_dvd_mqk ℤ
  have h_eval := congr_arg (eval (p : ℤ)) h_expand
  rw [Polynomial.expand_eval] at h_eval
  have h_index : m * q ^ k * q = m * q ^ (k + 1) := by ring
  rw [h_index] at h_eval
  -- h_eval: Φ_{m·q^k}(p^q) = Φ_{m·q^{k+1}}(p)
  -- Fermat: Φ_{m·q^k}(p^q) ≡ Φ_{m·q^k}(p)  (mod q)
  have h_fermat : (q : ℤ) ∣ (eval ((p : ℤ) ^ q) (cyclotomic (m * q ^ k) ℤ) -
                              eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)) :=
    eval_pow_prime_congr_zmod q hq_prime p (cyclotomic (m * q ^ k) ℤ)
  -- So Φ_{m·q^{k+1}}(p) - Φ_{m·q^k}(p) ≡ 0  (mod q)
  have h_diff_dvd : (q : ℤ) ∣ (eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) -
                                eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)) := by
    rw [← h_eval]; exact h_fermat
  -- Part 1: q | Φ_{m·q^{k+1}}(p)
  have h_next_dvd_int : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) := by
    have h_cur_dvd_int : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ) :=
      Int.dvd_natAbs.mp (by exact_mod_cast h_dvd)
    have := dvd_add h_cur_dvd_int h_diff_dvd
    have heq : eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ) +
               (eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) -
                eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)) =
               eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) := by ring
    rwa [heq] at this
  constructor
  · exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h_next_dvd_int)
  · exact cyclotomic_eval_sq_not_dvd_step p m q k hp hq_prime hq_odd hqm hm_pos hq_dvd_phi_m

end NumberTheory.Cyclotomic
