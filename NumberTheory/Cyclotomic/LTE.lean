import NumberTheory.Cyclotomic.IteratedEval

/-!
# Lifting-the-Exponent Lemma (Odd Primes & Full 2-adic Cases)
-/

namespace NumberTheory.Cyclotomic

open NumberTheory.Arithmetic
open Finset Nat Polynomial

private lemma nat_geom_sum_sub_one {a n : ℕ} (ha : 1 ≤ a) :
    (a - 1) * (∑ i ∈ Finset.range n, a ^ i) = a ^ n - 1 := by
  have h := nat_geom_sum a n ha
  omega

private lemma geom_sum_modEq_length {q a n : ℕ} (ha : 1 ≤ a) (hdvd : q ∣ a - 1) :
    (∑ i ∈ Finset.range n, a ^ i) ≡ n [MOD q] := by
  have ha_mod : a ≡ 1 [MOD q] := by
    obtain ⟨t, ht⟩ := hdvd
    have ha_eq : a = 1 + q * t := by omega
    rw [ha_eq]
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  induction n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : a ^ k ≡ 1 [MOD q] := by
      simpa using ha_mod.pow k
    exact ih.add hpow

private lemma geom_sum_factorization_eq_zero_of_not_dvd {q a n : ℕ}
    (ha : 1 ≤ a) (hdvd : q ∣ a - 1) (hndvd : ¬ (q ∣ n)) :
    (∑ i ∈ Finset.range n, a ^ i).factorization q = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hq_sum
  have hmod := geom_sum_modEq_length ha hdvd (n := n)
  have hsum_mod : (∑ i ∈ Finset.range n, a ^ i) % q = 0 := Nat.mod_eq_zero_of_dvd hq_sum
  have hn_mod : n % q = 0 := by
    rw [Nat.ModEq] at hmod
    omega
  exact hndvd (Nat.dvd_of_mod_eq_zero hn_mod)

private lemma geom_sum_prime_factorization_eq_one {q x : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (hx : 1 ≤ x) (hdvd : q ∣ x - 1) :
    (∑ i ∈ Finset.range q, x ^ i).factorization q = 1 := by
  have hqx_int : (q : ℤ) ∣ ((x : ℤ) - 1) := by
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(t : ℤ), ?_⟩
    have hx_eq : x = 1 + q * t := by omega
    omega
  obtain ⟨h1_int, h2_int⟩ := geom_sum_prime_valuation_one q (x : ℤ) hq hq_odd hqx_int
  have hcast : ((∑ i ∈ Finset.range q, x ^ i : ℕ) : ℤ) =
      ∑ i ∈ Finset.range q, (x : ℤ) ^ i := by
    push_cast
    rfl
  have h1 : q ∣ ∑ i ∈ Finset.range q, x ^ i := by
    rw [← Int.natCast_dvd_natCast, hcast]
    exact h1_int
  have h2 : ¬ (q ^ 2 ∣ ∑ i ∈ Finset.range q, x ^ i) := by
    intro hsq
    apply h2_int
    rw [← hcast]
    exact_mod_cast hsq
  have hS_pos : 0 < ∑ i ∈ Finset.range q, x ^ i := by
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.mpr hq.pos
    have hle : x ^ 0 ≤ ∑ i ∈ Finset.range q, x ^ i :=
      Finset.single_le_sum (f := fun i => x ^ i) (fun _ _ => Nat.zero_le _) h0
    simpa using hle
  have hge1 : 1 ≤ (∑ i ∈ Finset.range q, x ^ i).factorization q := by
    exact (hq.pow_dvd_iff_le_factorization hS_pos.ne').mp (by simpa using h1)
  have hlt2 : ¬ (2 ≤ (∑ i ∈ Finset.range q, x ^ i).factorization q) := by
    intro hge2
    exact h2 ((hq.pow_dvd_iff_le_factorization hS_pos.ne').mpr hge2)
  omega

/--
  **Lifting the Exponent Lemma (odd prime `q`)**:
  For an odd prime `q`, integers `a > 1` and `n > 0` with `q ∣ (a - 1)`:
    `v_q(a^n - 1) = v_q(a - 1) + v_q(n)`.
-/
@[ualbf_core_theorem]
theorem lte_pow_sub_one {q a n : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (ha : 1 < a) (hn : 0 < n) (hdvd : q ∣ a - 1) :
    (a ^ n - 1).factorization q = (a - 1).factorization q + n.factorization q := by
  generalize hv : n.factorization q = v
  induction v generalizing n with
  | zero =>
    have hndvd : ¬ (q ∣ n) := by
      intro hqn
      have hge1 : 1 ≤ n.factorization q :=
        (hq.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using hqn)
      omega
    have hmul : a ^ n - 1 = (a - 1) * ∑ i ∈ Finset.range n, a ^ i :=
      (nat_geom_sum_sub_one (by omega)).symm
    have h1_ne : a - 1 ≠ 0 := by omega
    have h2_pos : 0 < ∑ i ∈ Finset.range n, a ^ i := by
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
      have hle : a ^ 0 ≤ ∑ i ∈ Finset.range n, a ^ i :=
        Finset.single_le_sum (f := fun i => a ^ i) (fun _ _ => Nat.zero_le _) h0
      simpa using hle
    rw [hmul, Nat.factorization_mul h1_ne h2_pos.ne', Finsupp.add_apply,
      geom_sum_factorization_eq_zero_of_not_dvd (by omega) hdvd hndvd]
  | succ v ih =>
    have hqn : q ∣ n := by
      have hge1 : 1 ≤ n.factorization q := by omega
      simpa using (hq.pow_dvd_iff_le_factorization hn.ne').mpr hge1
    obtain ⟨m, hm⟩ := hqn
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; omega
      · exact hpos
    have hm_val : m.factorization q = v := by
      have hfac : (q * m).factorization q = q.factorization q + m.factorization q := by
        rw [Nat.factorization_mul hq.ne_zero hm_pos.ne', Finsupp.add_apply]
      rw [← hm, hv, hq.factorization_self] at hfac
      omega
    have ham_gt1 : 1 < a ^ m := one_lt_pow₀ ha hm_pos.ne'
    have hqm : q ∣ a ^ m - 1 := by
      have hdiv : a - 1 ∣ a ^ m - 1 :=
        ⟨∑ i ∈ Finset.range m, a ^ i, (nat_geom_sum_sub_one (by omega)).symm⟩
      exact dvd_trans hdvd hdiv
    have hsplit : a ^ n - 1 = (a ^ m - 1) * ∑ i ∈ Finset.range q, (a ^ m) ^ i := by
      rw [hm, mul_comm, pow_mul]
      exact (nat_geom_sum_sub_one (by omega)).symm
    have h1_ne : a ^ m - 1 ≠ 0 := by omega
    have h2_pos : 0 < ∑ i ∈ Finset.range q, (a ^ m) ^ i := by
      have h0 : 0 ∈ Finset.range q := Finset.mem_range.mpr hq.pos
      have hle : (a ^ m) ^ 0 ≤ ∑ i ∈ Finset.range q, (a ^ m) ^ i :=
        Finset.single_le_sum (f := fun i => (a ^ m) ^ i) (fun _ _ => Nat.zero_le _) h0
      simpa using hle
    rw [hsplit, Nat.factorization_mul h1_ne h2_pos.ne', Finsupp.add_apply,
      geom_sum_prime_factorization_eq_one hq hq_odd (by omega) hqm,
      ih hm_pos hm_val]
    omega

/-- Helper for 2-adic LTE: when `4 ∣ (x - 1)`, `x + 1 ≡ 2 (mod 4)`, so `v_2(x + 1) = 1`. -/
private lemma two_factorization_add_one_eq_one_of_four_dvd {x : ℕ} (h4 : 4 ∣ x - 1) (hx : 1 ≤ x) :
    (x + 1).factorization 2 = 1 := by
  have h2 : 2 ∣ x + 1 := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ x + 1) := by omega
  have hge1 : 1 ≤ (x + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h2)
  have hlt2 : ¬ (2 ≤ (x + 1).factorization 2) := by
    intro hge2
    exact hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
  omega

/-- **2-adic Lifting the Exponent Lemma (`a ≡ 1 (mod 4)`)**:
    For `a > 1` with `4 ∣ (a - 1)` and `n > 0`:
      `v_2(a^n - 1) = v_2(a - 1) + v_2(n)`. -/
@[ualbf_core_theorem]
theorem lte_pow_sub_one_two_of_four_dvd {a n : ℕ}
    (ha : 1 < a) (hn : 0 < n) (h4 : 4 ∣ a - 1) :
    (a ^ n - 1).factorization 2 = (a - 1).factorization 2 + n.factorization 2 := by
  have h2_a : 2 ∣ a - 1 := dvd_trans (by decide : 2 ∣ 4) h4
  generalize hv : n.factorization 2 = v
  induction v generalizing n with
  | zero =>
    have hndvd : ¬ (2 ∣ n) := by
      intro h2n
      have hge1 : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using h2n)
      omega
    have hmul : a ^ n - 1 = (a - 1) * ∑ i ∈ Finset.range n, a ^ i :=
      (nat_geom_sum_sub_one (by omega)).symm
    have h1_ne : a - 1 ≠ 0 := by omega
    have h2_pos : 0 < ∑ i ∈ Finset.range n, a ^ i := by
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
      have hle : a ^ 0 ≤ ∑ i ∈ Finset.range n, a ^ i :=
        Finset.single_le_sum (f := fun i => a ^ i) (fun _ _ => Nat.zero_le _) h0
      simpa using hle
    rw [hmul, Nat.factorization_mul h1_ne h2_pos.ne', Finsupp.add_apply,
      geom_sum_factorization_eq_zero_of_not_dvd (by omega) h2_a hndvd]
  | succ v ih =>
    have h2n : 2 ∣ n := by
      have hge1 : 1 ≤ n.factorization 2 := by omega
      simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr hge1
    obtain ⟨m, hm⟩ := h2n
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; omega
      · exact hpos
    have hm_val : m.factorization 2 = v := by
      have hfac : (2 * m).factorization 2 = (2 : ℕ).factorization 2 + m.factorization 2 := by
        rw [Nat.factorization_mul (by decide) hm_pos.ne', Finsupp.add_apply]
      rw [← hm, hv, Nat.prime_two.factorization_self] at hfac
      omega
    have ham_gt1 : 1 < a ^ m := one_lt_pow₀ ha hm_pos.ne'
    have h4m : 4 ∣ a ^ m - 1 := by
      have hdiv : a - 1 ∣ a ^ m - 1 :=
        ⟨∑ i ∈ Finset.range m, a ^ i, (nat_geom_sum_sub_one (by omega)).symm⟩
      exact dvd_trans h4 hdiv
    have hsplit : a ^ n - 1 = (a ^ m - 1) * (a ^ m + 1) := by
      have hpow : a ^ n = (a ^ m) ^ 2 := by rw [hm, mul_comm, pow_mul]
      rw [hpow]
      zify [Nat.one_le_pow m a (by omega), Nat.one_le_pow 2 (a ^ m) (by omega)]
      ring
    have h1_ne : a ^ m - 1 ≠ 0 := by omega
    have h2_ne : a ^ m + 1 ≠ 0 := by omega
    rw [hsplit, Nat.factorization_mul h1_ne h2_ne, Finsupp.add_apply,
      two_factorization_add_one_eq_one_of_four_dvd h4m (by omega),
      ih hm_pos hm_val]
    omega

/-- **2-adic Lifting the Exponent Lemma (odd exponent)**:
    For any odd `a > 1` and odd `n`, `v_2(a^n - 1) = v_2(a - 1)`. -/
@[ualbf_core_theorem]
theorem lte_pow_sub_one_two_of_odd {a n : ℕ}
    (ha : 1 < a) (ha_odd : Odd a) (hn_odd : Odd n) :
    (a ^ n - 1).factorization 2 = (a - 1).factorization 2 := by
  have h2_a : 2 ∣ a - 1 := by obtain ⟨k, hk⟩ := ha_odd; omega
  have hndvd : ¬ (2 ∣ n) := by obtain ⟨k, hk⟩ := hn_odd; omega
  have hn : 0 < n := by obtain ⟨k, hk⟩ := hn_odd; omega
  have hmul : a ^ n - 1 = (a - 1) * ∑ i ∈ Finset.range n, a ^ i :=
    (nat_geom_sum_sub_one (by omega)).symm
  have h1_ne : a - 1 ≠ 0 := by omega
  have h2_pos : 0 < ∑ i ∈ Finset.range n, a ^ i := by
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    have hle : a ^ 0 ≤ ∑ i ∈ Finset.range n, a ^ i :=
      Finset.single_le_sum (f := fun i => a ^ i) (fun _ _ => Nat.zero_le _) h0
    simpa using hle
  rw [hmul, Nat.factorization_mul h1_ne h2_pos.ne', Finsupp.add_apply,
    geom_sum_factorization_eq_zero_of_not_dvd (by omega) h2_a hndvd, add_zero]

/-- **2-adic Lifting the Exponent Lemma (even exponent)**:
    For any odd `a > 1` and even `n > 0`,
      `v_2(a^n - 1) = v_2(a - 1) + v_2(a + 1) + v_2(n) - 1`. -/
@[ualbf_core_theorem]
theorem lte_pow_sub_one_two_of_even {a n : ℕ}
    (ha : 1 < a) (ha_odd : Odd a) (hn : 0 < n) (hn_even : Even n) :
    (a ^ n - 1).factorization 2 =
      (a - 1).factorization 2 + (a + 1).factorization 2 + n.factorization 2 - 1 := by
  obtain ⟨m, hm⟩ := hn_even
  have hm_eq : n = 2 * m := by omega
  have hm_pos : 0 < m := by omega
  have ha2_gt1 : 1 < a ^ 2 := one_lt_pow₀ ha (by decide)
  have h4_a2 : 4 ∣ a ^ 2 - 1 := by
    obtain ⟨k, hk⟩ := ha_odd
    refine ⟨k * (k + 1), ?_⟩
    zify [Nat.one_le_pow 2 a (by omega)]
    rw [hk]
    push_cast
    ring
  have hpow : a ^ n = (a ^ 2) ^ m := by rw [hm_eq, pow_mul]
  have hlte := lte_pow_sub_one_two_of_four_dvd ha2_gt1 hm_pos h4_a2
  have ha2_split : a ^ 2 - 1 = (a - 1) * (a + 1) := by
    zify [Nat.one_le_pow 2 a (by omega), (by omega : 1 ≤ a)]
    ring
  have ha2_val : (a ^ 2 - 1).factorization 2 =
      (a - 1).factorization 2 + (a + 1).factorization 2 := by
    rw [ha2_split, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
  have hn_val : n.factorization 2 = 1 + m.factorization 2 := by
    rw [hm_eq, Nat.factorization_mul (by decide) hm_pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self]
  rw [hpow, hlte, ha2_val]
  omega

/-- **Full 2-adic Lifting the Exponent Lemma (parity split)**:
    For any odd `a > 1` and `n > 0`:
    - if `n` is even, `v_2(a^n - 1) = v_2(a - 1) + v_2(a + 1) + v_2(n) - 1`;
    - if `n` is odd, `v_2(a^n - 1) = v_2(a - 1)`. -/
@[ualbf_core_theorem]
theorem lte_pow_sub_one_two {a n : ℕ}
    (ha : 1 < a) (ha_odd : Odd a) (hn : 0 < n) :
    (a ^ n - 1).factorization 2 =
      if Even n then
        (a - 1).factorization 2 + (a + 1).factorization 2 + n.factorization 2 - 1
      else
        (a - 1).factorization 2 := by
  by_cases heven : Even n
  · simp only [heven, ↓reduceIte]
    exact lte_pow_sub_one_two_of_even ha ha_odd hn heven
  · simp only [heven, ↓reduceIte]
    exact lte_pow_sub_one_two_of_odd ha ha_odd (Nat.not_even_iff_odd.mp heven)

end NumberTheory.Cyclotomic
