import NumberTheory.Cyclotomic.ValuationOdd

/-!
# 2-adic Valuation & Unified Exact Valuation Lemma for `Φ_n(p)`
-/

namespace NumberTheory.Cyclotomic

open NumberTheory.Arithmetic
open Finset Nat Polynomial

/--
  Evaluation of cyclotomic polynomials at 2: Φ_n(2) divides 2^n - 1.
  For n ≥ 2, Φ_n(2) is always odd. Thus 2 ∤ Φ_n(2).
-/
private lemma cyclotomic_two_odd {n : ℕ} (hn : 2 ≤ n) :
    ¬(2 ∣ (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs) := by
  -- Step 1: eval 0 (cyclotomic n ℤ) = 1  [constant term is 1 for n ≥ 2]
  have h_eval0 : eval (0 : ℤ) (cyclotomic n ℤ) = 1 := by
    rw [← coeff_zero_eq_eval_zero]; exact cyclotomic_coeff_zero ℤ (by omega)
  -- Step 2: 2 | (Φ_n(2) - 1) via sub_dvd_eval_sub
  have h_sub : (2 : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) - 1 := by
    have h := sub_dvd_eval_sub 2 0 (cyclotomic n ℤ)
    simp only [sub_zero] at h
    rwa [h_eval0] at h
  -- Step 3: If 2 | Φ_n(2) then 2 | 1, contradiction
  intro h_dvd
  have h_dvd_int : (2 : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) :=
    Int.dvd_natAbs.mp (by exact_mod_cast h_dvd)
  have : (2 : ℤ) ∣ 1 := by
    have := dvd_sub h_dvd_int h_sub
    simp at this
  norm_num at this

/--
  Power-of-2 index with odd prime p: if q = 2 and n = 2^a with a ≥ 2, then 4 ∤ Φ_n(p).
  For p an odd prime and n = 2^k with k ≥ 2, Φ_{2^k}(p) = p^{2^{k-1}} + 1 ≡ 2 (mod 8).
  Therefore 4 ∤ Φ_{2^k}(p), meaning 2 ∥ Φ_{2^k}(p).
-/
private lemma cyclotomic_two_pow_not_dvd_sq {p k : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hk : 2 ≤ k) :
    ¬(4 ∣ (eval (p : ℤ) (cyclotomic (2 ^ k) ℤ)).natAbs) := by
  -- Step 1: Rewrite 2^k = 2^((k-1) + 1) and apply cyclotomic_prime_pow_eq_geom_sum
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1]
  have h_cyc := @Polynomial.cyclotomic_prime_pow_eq_geom_sum ℤ _ 2 (k - 1) Nat.prime_two
  -- Φ_{2^{k-1+1}}(p) = Σ i in range 2, (p^{2^{k-1}})^i = 1 + p^{2^{k-1}}
  have h_eval : eval (p : ℤ) (cyclotomic (2 ^ (k - 1 + 1)) ℤ) = 1 + (p : ℤ) ^ 2 ^ (k - 1) := by
    rw [h_cyc]
    simp [eval_pow, eval_X, Finset.sum_range_succ, eval_add, eval_one]
  -- Step 2: Show p is odd
  have _hp_odd_nat : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp_odd
    · exact h
  -- Step 3: p^2 ≡ 1 (mod 4)
  have hp_sq_mod4 : p ^ 2 % 4 = 1 := by
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp_mod4 with h | h <;> (rw [Nat.pow_mod, h])
  -- Step 4: p^{2^{k-1}} ≡ 1 (mod 4) for k ≥ 2
  have _hp_pow_mod4 : p ^ 2 ^ (k - 1) % 4 = 1 := by
    have hk2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hk2, pow_mul, Nat.pow_mod, hp_sq_mod4]
    simp [one_pow]
  -- Step 5: natAbs of eval equals p^{2^{k-1}} + 1
  have _h_nonneg : (0 : ℤ) ≤ 1 + (p : ℤ) ^ 2 ^ (k - 1) := by positivity
  have h_natabs : (eval (p : ℤ) (cyclotomic (2 ^ (k - 1 + 1)) ℤ)).natAbs = p ^ 2 ^ (k - 1) + 1 := by
    have h_eq : eval (p : ℤ) (cyclotomic (2 ^ (k - 1 + 1)) ℤ) = ((p ^ 2 ^ (k - 1) + 1 : ℕ) : ℤ) := by
      rw [h_eval]; push_cast; ring
    rw [h_eq, Int.natAbs_natCast]
  rw [h_natabs]
  -- Step 6: 4 ∤ (p^{2^{k-1}} + 1) since it's ≡ 2 mod 4
  intro h_dvd
  have _h_sum_mod4 : (p ^ 2 ^ (k - 1) + 1) % 4 = 2 := by omega
  have h_zero : (p ^ 2 ^ (k - 1) + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
  omega

/--
  Even index with odd prime p: if q = 2 and n is even (not a power of 2), then 4 ∤ Φ_n(p).
  For p an odd prime and n = 2^k * m with k ≥ 1 and m ≥ 3 odd, Φ_n(p) is always odd.
-/
private lemma cyclotomic_even_odd_mul_odd {p k m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hk : 1 ≤ k) (hm_odd : Odd m) (hm_ge_3 : 3 ≤ m) :
    ¬(2 ∣ (eval (p : ℤ) (cyclotomic (2 ^ k * m) ℤ)).natAbs) := by
  -- Step 1: 2^k * m is not a prime power (it has both 2 and an odd prime factor)
  have h_not_pp : ∀ {q : ℕ}, q.Prime → ∀ j : ℕ, q ^ j ≠ 2 ^ k * m := by
    intro q hq j h_eq
    -- 2 | 2^k * m since k ≥ 1
    have h2_dvd_n : 2 ∣ 2 ^ k * m := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k ≠ 0)) m
    -- 2 | q^j, so q = 2
    have _hj_pos : 0 < j := by
      by_contra hj0; push Not at hj0; interval_cases j
      simp at h_eq
      have : 0 < 2 ^ k * m := by positivity
      omega
    have hq2 : q = 2 := by
      have h2q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (h_eq ▸ h2_dvd_n)
      rcases hq.eq_one_or_self_of_dvd 2 h2q with h | h
      · omega
      · exact h.symm
    subst hq2
    -- Now 2^j = 2^k * m. Since m is odd, Coprime m 2.
    have hm_not_2dvd : ¬(2 ∣ m) := by
      obtain ⟨r, hr⟩ := hm_odd; omega
    have hm_coprime_2j : Nat.Coprime m (2 ^ j) :=
      (Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hm_not_2dvd)).pow_right j
    -- m | 2^j (since m | 2^k * m = 2^j)
    have hm_dvd_2j : m ∣ 2 ^ j := h_eq ▸ dvd_mul_left m (2 ^ k)
    -- Coprime m (2^j) and m | 2^j implies m | gcd m (2^j) = 1, so m = 1
    have hm1 : m = 1 := Nat.dvd_one.mp (hm_coprime_2j ▸ Nat.dvd_gcd dvd_rfl hm_dvd_2j)
    omega
  -- Step 2: Φ_{2^k * m}(1) = 1
  have h_eval1 : eval (1 : ℤ) (cyclotomic (2 ^ k * m) ℤ) = 1 :=
    Polynomial.eval_one_cyclotomic_not_prime_pow h_not_pp
  -- Step 3: (p - 1) | (Φ_n(p) - Φ_n(1)) and 2 | (p - 1) imply 2 | (Φ_n(p) - 1)
  have h_sub : (2 : ℤ) ∣ eval (p : ℤ) (cyclotomic (2 ^ k * m) ℤ) - 1 := by
    have h := sub_dvd_eval_sub (p : ℤ) 1 (cyclotomic (2 ^ k * m) ℤ)
    rw [h_eval1] at h
    have hp_odd_int : (2 : ℤ) ∣ ((p : ℤ) - 1) := by
      have _hp_mod : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp_odd
        · exact hodd
      obtain ⟨c, hc⟩ : 2 ∣ (p - 1) := by omega
      exact ⟨(c : ℤ), by omega⟩
    exact dvd_trans hp_odd_int h
  -- Step 4: If 2 | Φ_n(p) then 2 | 1, contradiction
  intro h_dvd
  have h_dvd_int : (2 : ℤ) ∣ eval (p : ℤ) (cyclotomic (2 ^ k * m) ℤ) :=
    Int.dvd_natAbs.mp (by exact_mod_cast h_dvd)
  have : (2 : ℤ) ∣ 1 := by
    have := dvd_sub h_dvd_int h_sub; simp at this
  norm_num at this

/--
  The q = 2 case: if 2 | Φ_n(p) and 2 | n for n ≥ 3, then 4 ∤ Φ_n(p).
-/
private lemma cyclotomic_eval_two_val_not_dvd_sq (p n : ℕ)
    (hp : p.Prime) (hn : 3 ≤ n)
    (h2_dvd_phi : 2 ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs)
    (h2_dvd_n : 2 ∣ n) :
    ¬(4 ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs) := by
  by_cases hp2 : p = 2
  · rw [hp2] at h2_dvd_phi
    exact absurd h2_dvd_phi (cyclotomic_two_odd (by omega))
  · have hn_pos : 0 < n := by omega
    obtain ⟨k, m, hm_not_dvd_2, hn_eq_pow⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hn_pos.ne' 2 (by decide)
    have hm_odd : Odd m := by
      have h_mod : m % 2 = 1 := by
        have _h_mod_ne : m % 2 ≠ 0 := by
          intro hc
          exact hm_not_dvd_2 (Nat.dvd_of_mod_eq_zero hc)
        omega
      exact Nat.odd_iff.mpr h_mod
    have hn_eq : n = 2 ^ k * m := by
      linarith [show 2 ^ k * m = m * 2 ^ k from mul_comm _ _]
    have hk_pos : 1 ≤ k := by
      by_contra h_lt
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hn_eq
      rw [hn_eq] at h2_dvd_n
      exact hm_not_dvd_2 h2_dvd_n
    by_cases hm1 : m = 1
    · have hk2 : 2 ≤ k := by
        by_contra h_lt
        have hk1 : k = 1 := by omega
        rw [hm1, hk1, pow_one, mul_one] at hn_eq
        omega
      rw [hm1, mul_one] at hn_eq
      rw [hn_eq]
      exact cyclotomic_two_pow_not_dvd_sq hp hp2 hk2
    · have hm_ge_3 : 3 ≤ m := by
        obtain ⟨x, hx⟩ := hm_odd
        have _hx_pos : 0 < x := by
          by_contra h_zero
          have : x = 0 := by omega
          omega
        omega
      rw [hn_eq] at h2_dvd_phi ⊢
      exact absurd h2_dvd_phi (cyclotomic_even_odd_mul_odd hp hp2 hk_pos hm_odd hm_ge_3)

/--
  Bounded contribution of non-primitive primes to Φ_n(p).

  If a prime `q` divides both `Φ_n(p)` and `n`, then `q` appears in
  `Φ_n(p)` with multiplicity exactly 1 (i.e., `q ∥ Φ_n(p)`).

  More precisely, `¬(q² | Φ_n(p))` when `q | n` and `q | Φ_n(p)`.

  *Proof:* Write `n = q^a · m` with `q ∤ m`, `a ≥ 1`.

  1. Show `q | Φ_m(p)` (via contrapositive of iterated non-divisibility).
  2. By product-ratio identity: `∏_{d | m} Φ_{dq}(p) = 1 + p^m + ⋯ + p^{(q-1)m}` (geometric sum).
  3. By LTE core: `v_q(Σ p^{im}) = 1` since `q | p^m - 1`.
  4. By top divisor isolation: only `Φ_{mq}(p)` among the product is divisible by `q`.
  5. Therefore `v_q(Φ_{mq}(p)) = 1`, i.e., `q ∥ Φ_{mq}(p)`.
  6. For `a ≥ 2`: `v_q` stays 1 under q-power iteration (helper 5-step).
  7. Since `n = m·q^a`, we conclude `v_q(Φ_n(p)) = 1`.
-/
lemma cyclotomic_eval_val_of_dvd_index (p n q : ℕ)
    (hp : p.Prime) (hn : 3 ≤ n)
    (hq_prime : q.Prime)
    (hq_dvd_phi : q ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs)
    (hq_dvd_n : q ∣ n) :
    ¬(q ^ 2 ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs) := by
  -- Step 0: We handle q = 2 separately since the primary proof using helper geom_sum_prime_valuation_one requires q to be odd.
  by_cases hq2 : q = 2
  · -- q = 2 case: solved efficiently by checking combinations of p (odd or 2) and n index parity.
    rw [hq2] at hq_dvd_phi hq_dvd_n ⊢
    exact cyclotomic_eval_two_val_not_dvd_sq p n hp hn hq_dvd_phi hq_dvd_n
  -- Now q is an odd prime.
  -- Step 1: Decompose n = m * q^a, where q ∤ m, a ≥ 1.
  have hn_pos : 0 < n := by omega
  obtain ⟨a, m, hqm, hn_eq_pow⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn_pos.ne' q hq_prime.ne_one
  -- hn_eq_pow : n = q^a * m,  hqm : q ∤ m
  have hn_eq : n = m * q ^ a := by linarith [show q ^ a * m = m * q ^ a from mul_comm _ _]
  have ha_pos : 1 ≤ a := by
    by_contra h_lt
    push Not at h_lt
    interval_cases a
    simp [hn_eq_pow] at hq_dvd_n
    exact hqm hq_dvd_n
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at hn_eq; omega
    · exact h
  -- Step 2: q | Φ_m(p)  [via contrapositive of cyclotomic_iterated_not_dvd]
  have hq_dvd_phi_m : q ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs := by
    by_contra h_not
    have hstep := cyclotomic_iterated_not_dvd p m q a hq_prime hqm h_not hm_pos ha_pos
    rw [← hn_eq] at hstep
    exact hstep hq_dvd_phi
  -- Step 3: Apply valuation-1 base steps to get q² ∤ Φ_{mq}(p)  [base case a=1]
  have h_base : q ∣ (eval (p : ℤ) (cyclotomic (m * q ^ 1) ℤ)).natAbs ∧
                ¬(q ^ 2 ∣ (eval (p : ℤ) (cyclotomic (m * q ^ 1) ℤ)).natAbs) := by
    rw [pow_one]
    constructor
    · -- q | Φ_{mq}(p): from q | Φ_m(p), q | Φ_{mq}(p) by Fermat gap argument
      by_contra h_not
      exact h_not (by
        -- Use cyclotomic_step_not_dvd contrapositive:
        -- q | Φ_{mq}(p): from product identity and LTE core, q divides the geometric sum ∏_{d|m} Φ_{dq}(p).
        -- By top divisor isolation (cyclotomic_only_top_dvd), q ∤ Φ_{dq}(p) for d ≠ m, so q | Φ_{mq}(p).
        -- q | p^m - 1  (since q | Φ_m(p) | p^m - 1)
        have hq_dvd_pm1_inner : (q : ℤ) ∣ ((p : ℤ) ^ m - 1) := by
          have h_phi_dvd := cyclotomic_eval_dvd_pow_sub_one p m hp hm_pos
          have h_pm1 : ((p ^ m - 1 : ℕ) : ℤ) = (p : ℤ) ^ m - 1 := by
            have h_pos : 1 ≤ p ^ m := Nat.one_le_pow _ p hp.one_lt.le
            rw [Nat.cast_sub h_pos]; push_cast; ring
          rw [← h_pm1]
          exact_mod_cast dvd_trans (by exact_mod_cast hq_dvd_phi_m) h_phi_dvd
        have hgeom_dvd : (q : ℤ) ∣ ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) := by
          have h1 := (geom_sum_prime_valuation_one q ((p : ℤ) ^ m) hq_prime hq2 hq_dvd_pm1_inner).1
          have heq : ∑ i ∈ Finset.range q, ((p : ℤ) ^ m) ^ i =
                     ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) := by
            apply Finset.sum_congr rfl; intro i _; rw [← pow_mul, mul_comm]
          rwa [heq] at h1
        have h_prod_eq : (∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q) ℤ)) =
            ∑ i ∈ Finset.range q, (p : ℤ) ^ (i * m) :=
          cyclotomic_prod_new_divisors_eq_geom_sum p m q hq_prime hqm hm_pos hp.one_lt
        -- q | product and q ∤ all d≠m factors, so q | Φ_{mq}(p)
        have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩
        have h_prod_dvd : (q : ℤ) ∣ ∏ d ∈ m.divisors, eval (p : ℤ) (cyclotomic (d * q) ℤ) := by
          rw [h_prod_eq]; exact hgeom_dvd
        have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
        obtain ⟨d, hd_mem, hd_dvd⟩ := hq_int_prime.dvd_finsetProd_iff _ |>.mp h_prod_dvd
        have hd_dvd_m : d ∣ m := Nat.dvd_of_mem_divisors hd_mem
        -- If d ≠ m, we get a contradiction with top divisor isolation
        by_cases hd_eq : d = m
        · rw [hd_eq] at hd_dvd
          exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd_dvd)
        · exact absurd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd_dvd))
            (cyclotomic_only_top_dvd p m q d hq_prime hqm hq_dvd_phi_m hd_dvd_m hd_eq hm_pos))
    · -- q² ∤ Φ_{mq}(p): by helper valuation-1 base
      exact cyclotomic_eval_sq_not_dvd_base p m q hp hq_prime hq2 hqm hm_pos hq_dvd_phi_m
  -- Step 4: Iterate the step lemma from k=1 to k=a to get q² ∤ Φ_{m·q^a}(p) = Φ_n(p)
  have h_iter : ∀ k : ℕ, 1 ≤ k → k ≤ a →
      q ∣ (eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)).natAbs ∧
      ¬(q ^ 2 ∣ (eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)).natAbs) := by
    intro k hk1 hka
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk'0 : k' = 0
      · rw [hk'0]
        exact h_base
      · have hk'1 : 1 ≤ k' := by omega
        have hk'a : k' ≤ a := by omega
        exact cyclotomic_val_one_step p m q k' hp hq_prime hq2 hqm hm_pos hk'1 hq_dvd_phi_m (ih hk'1 hk'a)
  have h_final := h_iter a (by omega) le_rfl
  -- The goal is ¬q^2 | Φ_n(p). We have h_final.2 : ¬q^2 | Φ_{m*q^a}(p).
  -- These are equal since n = m * q^a.
  rw [hn_eq]
  exact h_final.2


end NumberTheory.Cyclotomic
