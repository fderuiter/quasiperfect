import NumberTheory.ABCConjecture.RootFloor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Primorial

/-!
# Local Prime-Power ABC Triples & Chebyshev Primorial Radical Bounds
-/

namespace NumberTheory.ABCConjecture

open Finset
open Nat

/-! ### Local Prime-Power ABC Triples for `σ(p^(2e))` -/

/-- Pure geometric-sum identity: `(p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1)` for any prime `p`. -/
@[ualbf_core_theorem]
theorem prime_sub_one_mul_sigma_prime_pow_add_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
  have h1 : 1 ≤ p := hp.one_le
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero =>
    simp only [Finset.sum_range_one, pow_zero, mul_one, zero_add, pow_one]
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have hmul : (p - 1 + 1) * p ^ (k + 1) = p * p ^ (k + 1) := by
        rw [Nat.sub_add_cancel h1]
      calc (p - 1) * p ^ (k + 1) + p ^ (k + 1)
          = (p - 1 + 1) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := hmul
        _ = p ^ (k + 1 + 1) := (pow_succ' p (k + 1)).symm
    omega

/-- Coprimality of `(p - 1) * sigma (p ^ (2 * e))` with `p ^ (2 * e + 1)` for any prime `p`. -/
@[ualbf_core_theorem]
theorem coprime_prime_sub_one_mul_sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.Coprime ((p - 1) * sigma (p ^ (2 * e))) (p ^ (2 * e + 1)) := by
  rw [← prime_sub_one_mul_sigma_prime_pow_add_one hp (2 * e)]
  rw [Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

/-- For `0 < ε < 1 / 4`, the cleared numerator and denominator of `1 + ε` satisfy
    `4 * num < 5 * den`. -/
lemma four_mul_num_lt_five_mul_den {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    4 * (1 + ε).num.natAbs < 5 * (1 + ε).den := by
  have hq_pos : 0 < 1 + ε := by linarith
  have hden_pos : (0 : ℚ) < ((1 + ε).den : ℚ) := by exact_mod_cast (1 + ε).pos
  have hnum_pos : (0 : ℤ) < (1 + ε).num := Rat.num_pos.mpr hq_pos
  have h_natAbs_int : ((1 + ε).num.natAbs : ℤ) = (1 + ε).num :=
    Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have h_natAbs_eq : ((1 + ε).num.natAbs : ℚ) = ((1 + ε).num : ℚ) := by
    rw [← Int.cast_natCast, h_natAbs_int]
  have h_eq : ((1 + ε).num.natAbs : ℚ) = (1 + ε) * ((1 + ε).den : ℚ) := by
    have hne : ((1 + ε).den : ℚ) ≠ 0 := ne_of_gt hden_pos
    calc ((1 + ε).num.natAbs : ℚ)
        = ((1 + ε).num : ℚ) := h_natAbs_eq
      _ = ((1 + ε).num : ℚ) / ((1 + ε).den : ℚ) * ((1 + ε).den : ℚ) :=
          (div_mul_cancel₀ _ hne).symm
      _ = (1 + ε) * ((1 + ε).den : ℚ) := by rw [Rat.num_div_den]
  have h_lt_q : (4 * (1 + ε).num.natAbs : ℚ) < (5 * (1 + ε).den : ℚ) := by
    rw [h_eq]
    nlinarith
  exact_mod_cast h_lt_q

/-- Pure Layer 1 conditional radical lower bound for `sigma (p ^ (2 * e))` from the local
    ABC triple `((p - 1) * sigma (p ^ (2 * e)), 1, p ^ (2 * e + 1))` for any odd prime `p`
    and `e ≥ 2`, under `ABCConjectureStatement ε K` with `0 < ε < 1 / 4` and `0 < K`. -/
@[ualbf_conjectural_theorem]
theorem abc_prime_pow_sigma_radical_lower_bound
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K)
    {p e : ℕ} (hp : p.Prime) (_hp_odd : Odd p) (he : 2 ≤ e) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (p : ℚ) ^ ((2 * e + 1) * den - num) ≤
      K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h45 : 4 * num < 5 * den := four_mul_num_lt_five_mul_den hε_pos hε_lt
  have hnum_le : num ≤ (2 * e + 1) * den := by nlinarith
  have hp_ge_2 : 2 ≤ p := hp.two_le
  have hsig_pos : 0 < sigma (p ^ (2 * e)) := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow hp]
    have hmem : 0 ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (by omega)
    have hle : p ^ 0 ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i :=
      Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) hmem
    simp only [pow_zero] at hle
    omega
  have ha_pos : 0 < (p - 1) * sigma (p ^ (2 * e)) :=
    Nat.mul_pos (by omega) hsig_pos
  have hb_pos : 0 < (1 : ℕ) := Nat.zero_lt_one
  have h_cop : Nat.Coprime ((p - 1) * sigma (p ^ (2 * e))) 1 := Nat.coprime_one_right _
  have h_sum : (p - 1) * sigma (p ^ (2 * e)) + 1 = p ^ (2 * e + 1) :=
    prime_sub_one_mul_sigma_prime_pow_add_one hp (2 * e)
  have h_inst := h_abc ((p - 1) * sigma (p ^ (2 * e))) 1 (p ^ (2 * e + 1))
    ha_pos hb_pos h_cop h_sum
  dsimp only at h_inst
  have h_rad_le :
      radical ((p - 1) * sigma (p ^ (2 * e)) * 1 * p ^ (2 * e + 1)) ≤
        p * (p - 1) * radical (sigma (p ^ (2 * e))) := by
    rw [Nat.mul_one]
    rw [radical_mul_of_coprime (coprime_prime_sub_one_mul_sigma_prime_pow hp e)]
    rw [radical_prime_pow hp (by omega)]
    have h1 : radical ((p - 1) * sigma (p ^ (2 * e))) ≤
        radical (p - 1) * radical (sigma (p ^ (2 * e))) :=
      radical_mul_le (p - 1) (sigma (p ^ (2 * e)))
    have h2 : radical (p - 1) ≤ p - 1 := radical_le_self (p - 1)
    have h3 : radical ((p - 1) * sigma (p ^ (2 * e))) ≤
        (p - 1) * radical (sigma (p ^ (2 * e))) :=
      le_trans h1 (Nat.mul_le_mul_right _ h2)
    calc radical ((p - 1) * sigma (p ^ (2 * e))) * p
        ≤ (p - 1) * radical (sigma (p ^ (2 * e))) * p := Nat.mul_le_mul_right p h3
      _ = p * (p - 1) * radical (sigma (p ^ (2 * e))) := by ring
  have h_rad_q :
      (radical ((p - 1) * sigma (p ^ (2 * e)) * 1 * p ^ (2 * e + 1)) : ℚ) ^ num ≤
        ((p : ℚ) * ((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ)) ^ num := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast h_rad_le
  have h_step :
      (p : ℚ) ^ ((2 * e + 1) * den) ≤
        (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) *
          (p : ℚ) ^ num := by
    have h_lhs_eq : ((p ^ (2 * e + 1) : ℕ) : ℚ) ^ den = (p : ℚ) ^ ((2 * e + 1) * den) := by
      push_cast
      rw [← pow_mul]
    rw [h_lhs_eq] at h_inst
    calc (p : ℚ) ^ ((2 * e + 1) * den)
        ≤ K ^ den * (radical ((p - 1) * sigma (p ^ (2 * e)) * 1 * p ^ (2 * e + 1)) : ℚ) ^ num :=
          h_inst
      _ ≤ K ^ den * ((p : ℚ) * ((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ)) ^ num :=
          mul_le_mul_of_nonneg_left h_rad_q (by positivity)
      _ = (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) *
            (p : ℚ) ^ num := by
          rw [mul_pow, mul_pow]
          ring
  have h_split :
      (p : ℚ) ^ ((2 * e + 1) * den) =
        (p : ℚ) ^ ((2 * e + 1) * den - num) * (p : ℚ) ^ num := by
    rw [← pow_add, Nat.sub_add_cancel hnum_le]
  rw [h_split] at h_step
  have hp_pos : (0 : ℚ) < (p : ℚ) ^ num := by
    have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
    exact pow_pos this num
  exact le_of_mul_le_mul_right h_step hp_pos

/-- Pure Layer 1 effective local search box for squarefull `sigma (p ^ (2 * e))`:
    for any odd prime `p`, `e ≥ 2`, and `IsSquarefull (sigma (p ^ (2 * e)))` under
    `ABCConjectureStatement ε K` with `0 < ε < 1 / 4` and `0 < K`, extracts the sharp
    root bound `p ≤ natRootFloor (10 * den - 8 * num) (K ^ (2 * den))` and the exact
    exponential bound `(3 : ℚ) ^ E_loc ≤ K ^ (2 * den)` where
    `E_loc = 2 * (2 * e + 1) * den - (2 * e + 4) * num`. -/
@[ualbf_conjectural_theorem]
theorem abc_prime_pow_sigma_squarefull_effective_box
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K)
    {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p) (he : 2 ≤ e)
    (hsqf : IsSquarefull (sigma (p ^ (2 * e)))) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let E_loc := 2 * (2 * e + 1) * den - (2 * e + 4) * num
    p ≤ natRootFloor (10 * den - 8 * num) (K ^ (2 * den)) ∧
      (3 : ℚ) ^ E_loc ≤ K ^ (2 * den) := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h45 : 4 * num < 5 * den := four_mul_num_lt_five_mul_den hε_pos hε_lt
  have h_rad := abc_prime_pow_sigma_radical_lower_bound h_abc hε_pos hε_lt hK_pos hp hp_odd he
  dsimp only at h_rad
  have h_rad_sq : (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2 ≤ (sigma (p ^ (2 * e)) : ℚ) := by
    exact_mod_cast radical_sq_le_of_isSquarefull hsqf
  have h_sq :
      ((p : ℚ) ^ ((2 * e + 1) * den - num)) ^ 2 ≤
        (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_rad 2
  have h_prod_le : ((p - 1 : ℕ) : ℚ) * (sigma (p ^ (2 * e)) : ℚ) ≤ (p : ℚ) ^ (2 * e + 1) := by
    have hnat : (p - 1) * sigma (p ^ (2 * e)) ≤ p ^ (2 * e + 1) := by
      have hid := prime_sub_one_mul_sigma_prime_pow_add_one hp (2 * e)
      omega
    exact_mod_cast hnat
  have h_sub_le : ((p - 1 : ℕ) : ℚ) ≤ (p : ℚ) := by
    exact_mod_cast Nat.sub_le p 1
  have h_rhs_le :
      (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) ^ 2 ≤
        K ^ (2 * den) * (p : ℚ) ^ ((2 * e + 2) * num) := by
    have h_rew :
        (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) ^ 2 =
          K ^ (2 * den) * ((p - 1 : ℕ) : ℚ) ^ num *
            (((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2) ^ num := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h1 : num * 2 = num + num := by ring
      have h2 : den * 2 = 2 * den := by ring
      rw [h2, h1, pow_add, pow_mul]
      ring
    rw [h_rew]
    have h_inner :
        ((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2 ≤ (p : ℚ) ^ (2 * e + 1) :=
      le_trans (mul_le_mul_of_nonneg_left h_rad_sq (by positivity)) h_prod_le
    have h_inner_pow :
        (((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2) ^ num ≤
          ((p : ℚ) ^ (2 * e + 1)) ^ num :=
      pow_le_pow_left₀ (by positivity) h_inner num
    have h_sub_pow : ((p - 1 : ℕ) : ℚ) ^ num ≤ (p : ℚ) ^ num :=
      pow_le_pow_left₀ (by positivity) h_sub_le num
    calc K ^ (2 * den) * ((p - 1 : ℕ) : ℚ) ^ num *
            (((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2) ^ num
        ≤ K ^ (2 * den) * (p : ℚ) ^ num * ((p : ℚ) ^ (2 * e + 1)) ^ num := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left h_sub_pow (by positivity)
          · exact h_inner_pow
          · positivity
          · positivity
      _ = K ^ (2 * den) * (p : ℚ) ^ ((2 * e + 2) * num) := by
          rw [mul_assoc, ← pow_mul, ← pow_add]
          congr 2
          ring
  set E_loc := 2 * (2 * e + 1) * den - (2 * e + 4) * num
  have h_lt_exp : (2 * e + 4) * num < 2 * (2 * e + 1) * den := by nlinarith
  have h_p_pow : (p : ℚ) ^ E_loc ≤ K ^ (2 * den) := by
    have h_num_le : num ≤ (2 * e + 1) * den := by nlinarith
    have h_lhs_exp :
        ((p : ℚ) ^ ((2 * e + 1) * den - num)) ^ 2 =
          (p : ℚ) ^ E_loc * (p : ℚ) ^ ((2 * e + 2) * num) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have h1 : (2 * e + 1) * den * 2 = 2 * (2 * e + 1) * den := by ring
      have h2 : (2 * e + 4) * num = (2 * e + 2) * num + num * 2 := by ring
      rw [Nat.sub_mul, h1]
      omega
    have h_comb := le_trans h_sq h_rhs_le
    rw [h_lhs_exp] at h_comb
    have hp_pos : (0 : ℚ) < (p : ℚ) ^ ((2 * e + 2) * num) := by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      exact pow_pos this _
    exact le_of_mul_le_mul_right h_comb hp_pos
  have hp_ge_3_nat : 3 ≤ p := by
    have hp2 := hp.two_le
    have hmod := Nat.odd_iff.mp hp_odd
    omega
  have hp_ge_3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge_3_nat
  have hp_ge_1 : (1 : ℚ) ≤ (p : ℚ) := by linarith
  have hE0_pos : 0 < 10 * den - 8 * num := by omega
  have hE0_le : 10 * den - 8 * num ≤ E_loc := by
    have h_step : 10 * den + (2 * e + 4) * num ≤ 2 * (2 * e + 1) * den + 8 * num := by nlinarith
    omega
  constructor
  · have hp_pow_base : (p : ℚ) ^ (10 * den - 8 * num) ≤ K ^ (2 * den) :=
      le_trans (pow_le_pow_right₀ hp_ge_1 hE0_le) h_p_pow
    exact le_natRootFloor_of_pow_le hE0_pos hp_pow_base
  · exact le_trans (pow_le_pow_left₀ (by positivity) hp_ge_3 E_loc) h_p_pow

/-- Pure Layer 1 conditional finiteness of pairs `(p, e)` with odd prime `p`, `e ≥ 2`,
    and squarefull `sigma (p ^ (2 * e))` under `ABCConjectureStatement ε K` with `0 < ε < 1 / 4`. -/
@[ualbf_conjectural_theorem]
theorem abc_prime_pow_sigma_squarefull_finiteness
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    Set.Finite {pe : ℕ × ℕ |
      pe.1.Prime ∧ Odd pe.1 ∧ 2 ≤ pe.2 ∧ IsSquarefull (sigma (pe.1 ^ (2 * pe.2)))} := by
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h45 : 4 * num < 5 * den := four_mul_num_lt_five_mul_den hε_pos hε_lt
  set P_max : ℕ := natRootFloor (10 * den - 8 * num) (K ^ (2 * den))
  set E_max : ℕ := Nat.ceil (K ^ (2 * den))
  have hfin : (Set.Iic P_max ×ˢ Set.Iic E_max).Finite :=
    (Set.finite_Iic P_max).prod (Set.finite_Iic E_max)
  apply hfin.subset
  intro ⟨p, e⟩ ⟨hp, hp_odd, he, hsqf⟩
  dsimp only at hp hp_odd he hsqf
  obtain ⟨hp_le, h3_le⟩ :=
    abc_prime_pow_sigma_squarefull_effective_box h_abc hε_pos hε_lt hK_pos hp hp_odd he hsqf
  refine ⟨hp_le, ?_⟩
  set E_loc := 2 * (2 * e + 1) * den - (2 * e + 4) * num
  have he_le_Eloc : e ≤ E_loc := by
    have hden_pos : 1 ≤ den := (1 + ε).pos
    have h_lin : e + (2 * e + 4) * num ≤ 2 * (2 * e + 1) * den := by nlinarith
    omega
  have he_le_pow3 : (e : ℚ) ≤ (3 : ℚ) ^ e := by
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self (n := e)
    have h23 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by decide) e
    exact_mod_cast le_trans (le_of_lt h2) h23
  have hpow3_le : (3 : ℚ) ^ e ≤ K ^ (2 * den) :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) he_le_Eloc) h3_le
  exact_mod_cast le_trans (le_trans he_le_pow3 hpow3_le) (Nat.le_ceil (K ^ (2 * den)))

/-! ### Filtered & Chebyshev Primorial Upper Bounds on `radical n` -/

/-- Pure Layer 1 filtered-primorial bound: if every prime factor of `n` is at most `B`
    and satisfies a decidable predicate `P`, then `radical n` is bounded by the product
    of all primes `p ≤ B` satisfying `P p`. -/
@[ualbf_core_theorem]
theorem radical_le_filtered_primorial {n B : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hB : ∀ p ∈ n.primeFactors, p ≤ B)
    (hP : ∀ p ∈ n.primeFactors, P p) :
    radical n ≤ ((Finset.range (B + 1)).filter (fun p => p.Prime ∧ P p)).prod id := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · unfold radical
    rw [if_neg hn]
    have hsub : n.primeFactors ⊆ (Finset.range (B + 1)).filter (fun p => p.Prime ∧ P p) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hB p hp), Nat.prime_of_mem_primeFactors hp, hP p hp⟩
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro p hp _
    exact (Finset.mem_filter.mp hp).2.1.one_le

/-- Pure Layer 1 Chebyshev primorial bound: if every prime factor of `n` is at most `B`,
    then `radical n ≤ 4 ^ B`. -/
@[ualbf_core_theorem]
theorem radical_le_four_pow_of_primeFactors_le {n B : ℕ}
    (hB : ∀ p ∈ n.primeFactors, p ≤ B) :
    radical n ≤ 4 ^ B := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · unfold radical
    rw [if_neg hn]
    have hsub : n.primeFactors ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hB p hp), Nat.prime_of_mem_primeFactors hp⟩
    have hprod_le : n.primeFactors.prod id ≤ primorial B := by
      unfold primorial
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_le
    exact le_trans hprod_le (primorial_le_four_pow B)

/-- Pure Layer 1 Chebyshev primorial bound in terms of the largest prime factor
    `n.primeFactors.sup id`: `radical n ≤ 4 ^ (n.primeFactors.sup id)`. -/
@[ualbf_core_theorem]
theorem radical_le_four_pow_sup_primeFactors (n : ℕ) :
    radical n ≤ 4 ^ (n.primeFactors.sup id) :=
  radical_le_four_pow_of_primeFactors_le (fun _ hp => Finset.le_sup (f := id) hp)


end NumberTheory.ABCConjecture
