import Quasiperfect.Kernel.FarkasLP.Core

namespace UALBF.Certificate.FarkasLP
open UALBF
open NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties
open Finset

/-! ### Part 4: QPN Logarithmic Abundancy & Discharging Bridge -/

/-- Exact cubic upper bound on `log(1 + t)` for `t ≥ 0`:
    `log(1 + t) ≤ t - t^2 / 2 + t^3 / 3`.
    Proof: `f(t) = t - t^2/2 + t^3/3 - log(1 + t)` has `f(0) = 0` and
    `f'(t) = t^3 / (1 + t) ≥ 0` on `[0, ∞)`. -/
@[ualbf_core_theorem]
theorem log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  set f : ℝ → ℝ := fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u)
  have hf_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (u ^ 3 / (1 + u)) u := by
    intro u hu
    have hu_pos : 0 < 1 + u := by
      have : 0 ≤ u := hu
      linarith
    have hpoly : HasDerivAt (fun v : ℝ => v - v ^ 2 / 2 + v ^ 3 / 3) (1 - u + u ^ 2) u := by
      have h1 : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        have hp := (hasDerivAt_pow 2 u).div_const 2
        convert hp using 1
        ring
      have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
        have hp := (hasDerivAt_pow 3 u).div_const 3
        convert hp using 1
        ring
      exact (h1.sub h2).add h3
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      have hadd : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id u).const_add 1
      have hl := hadd.log (ne_of_gt hu_pos)
      simpa using hl
    have hsub := hpoly.sub hlog
    convert hsub using 1
    field_simp [ne_of_gt hu_pos]
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u hu
      exact (hf_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact (hf_deriv u (Set.mem_Ici.mpr (le_of_lt hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu_ge : 0 ≤ u := le_of_lt (Set.mem_Ioi.mp hu)
      rw [(hf_deriv u (Set.mem_Ici.mpr hu_ge)).deriv]
      exact div_nonneg (pow_nonneg hu_ge 3) (by linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have ht_mem : t ∈ Set.Ici (0 : ℝ) := ht
  have hle : f 0 ≤ f t := hf_mono h0_mem ht_mem ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  simp only [f] at hle
  linarith

/-- For every `p ≥ 2`, `log(p / (p - 1)) ≤ (QNum.logEulerUpper p).toReal`. -/
@[ualbf_core_theorem]
theorem log_euler_factor_le_upper {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ (QNum.logEulerUpper p).toReal := by
  have hm_pos : 0 < p - 1 := by omega
  have hm_r_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  set t : ℝ := 1 / ((p : ℝ) - 1)
  have ht_pos : 0 ≤ t := by
    apply div_nonneg (by norm_num)
    linarith [hm_eq ▸ hm_r_pos]
  have hratio : (p : ℝ) / ((p : ℝ) - 1) = 1 + t := by
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith [hm_eq ▸ hm_r_pos]
    unfold t
    field_simp [hne]
    ring
  rw [hratio]
  have hcubic := log_one_add_le_cubic ht_pos
  refine le_trans hcubic ?_
  unfold QNum.logEulerUpper
  dsimp only
  set m := p - 1
  have hden_pos : 0 < 6 * (m * (m * m)) :=
    Nat.mul_pos (by decide) (Nat.mul_pos hm_pos (Nat.mul_pos hm_pos hm_pos))
  rw [QNum.norm_toReal hden_pos]
  have hsub_ok : 3 * m ≤ 6 * (m * m) := by nlinarith
  have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_r_pos
  have hcast_num :
      ((Int.ofNat ((6 * (m * m) - 3 * m) + 2) : Int) : ℝ) =
        6 * ((m : ℝ) ^ 2) - 3 * (m : ℝ) + 2 := by
    change (((6 * (m * m) - 3 * m + 2 : ℕ) : ℝ)) = 6 * ((m : ℝ) ^ 2) - 3 * (m : ℝ) + 2
    rw [Nat.cast_add, Nat.cast_sub hsub_ok]
    push_cast
    ring
  have hcast_den :
      ((6 * (m * (m * m)) : Nat) : ℝ) = 6 * (m : ℝ) ^ 3 := by
    push_cast
    ring
  rw [hcast_num, hcast_den]
  have ht_eq : t = 1 / (m : ℝ) := by
    unfold t
    rw [← hm_eq]
  rw [ht_eq]
  apply le_of_eq
  field_simp [hm_ne]
  ring

/-- Antitonicity of `log(p / (p - 1))`: if `2 ≤ q ≤ p`, then
    `log(p / (p - 1)) ≤ log(q / (q - 1))`. -/
lemma log_euler_factor_antitone {q p : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hq_r : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hp_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hqp_r : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Any quasiperfect number `N` satisfies `N > 1`. -/
private lemma qpn_gt_one {N : ℕ} (h_qpn : IsQuasiperfect N) : 1 < N := by
  by_contra hle
  have hN1 : N = 1 := by have := h_qpn.1; omega
  subst hN1
  have hsig := h_qpn.2
  have h1 : sigma 1 = 1 := by decide
  omega

/-- **Logarithmic QPN Abundancy Inequality**:
    For every quasiperfect number `N`,
    `Real.log 2 < ∑ p ∈ N.primeFactors, Real.log (p / (p - 1))`. -/
@[ualbf_core_theorem]
theorem qpn_log_abundancy_gt_log_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    Real.log 2 < ∑ p ∈ N.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hN_gt1 : 1 < N := qpn_gt_one h_qpn
  have h_ab : (2 : ℚ) < abundancy_index N := by
    unfold abundancy_index
    rw [h_qpn.2]
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
    rw [lt_div_iff₀ hN_pos]
    push_cast
    linarith
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_corr_ge1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.one_le_prod
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) = 1 ^ (N.factorization p + 1) := (one_pow _).symm
        _ < (p : ℚ) ^ (N.factorization p + 1) :=
          pow_lt_pow_left₀ hp_gt1 (by norm_num) (by omega)
    rw [one_le_div (by linarith)]
    linarith
  have h_tot_gt2 : (2 : ℚ) < (N : ℚ) / (N.totient : ℚ) := by
    rw [h_decomp]
    nlinarith
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_id := Nat.totient_mul_prod_primeFactors N
    have hT_pos : (0 : ℚ) < (N.totient : ℚ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
    have hP_pos : (0 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      apply Finset.prod_pos
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
      linarith
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      rw [Nat.cast_sub hp_ge1, Nat.cast_one]
    have h_cast_id : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
        (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      have hq : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
          (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
      rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at hq
      exact hq
    rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt hT_pos) (ne_of_gt hP_pos)]
    linarith
  rw [h_tot_eq] at h_tot_gt2
  have h_prod_r : (2 : ℝ) < ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hcast : ((2 : ℚ) : ℝ) < ((∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr h_tot_gt2
    simpa [Rat.cast_prod] using hcast
  have h_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h_prod_r
  have h_ne0 : ∀ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≠ 0 := by
    intro p hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  rw [Real.log_prod h_ne0] at h_log
  exact h_log

/-- Rational lower bound `693 / 1000 < Real.log 2` backed by Mathlib's `Real.log_two_gt_d9`. -/
lemma qnum_log_two_lower : ((⟨693, 1000⟩ : QNum).toReal) < Real.log 2 := by
  unfold QNum.toReal
  calc ((693 : ℤ) : ℝ) / (1000 : ℕ)
      < (69314 : ℝ) / 100000 := by norm_num
    _ < (0.6931471803 : ℝ) := by norm_num
    _ < Real.log 2 := Real.log_two_gt_d9

/-! ### Part 5: QPN Prime-Indicator Discharging System & Cyclotomic Constraints -/

/-- Prime-indicator vector `x : Nat → ℝ` for a finite prime basis `basis : List Nat`
    plus a tail-count variable at index `basis.length` counting prime factors `p ∉ basis`. -/
noncomputable def qpnIndicator (N : ℕ) (basis : List ℕ) (j : ℕ) : ℝ :=
  match basis[j]? with
  | some p => if p ∈ N.primeFactors then 1 else 0
  | none =>
    if j = basis.length then
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ)
    else 0

lemma qpnIndicator_nonneg (N : ℕ) (basis : List ℕ) (j : ℕ) :
    0 ≤ qpnIndicator N basis j := by
  unfold qpnIndicator
  cases basis[j]? with
  | some p =>
    dsimp only
    split_ifs <;> norm_num
  | none =>
    dsimp only
    split_ifs
    · exact Nat.cast_nonneg _
    · norm_num

lemma qpnIndicator_le_one (N : ℕ) (basis : List ℕ) {j p : ℕ} (h : basis[j]? = some p) :
    qpnIndicator N basis j ≤ 1 := by
  unfold qpnIndicator
  rw [h]
  dsimp only
  split_ifs <;> norm_num

/-- **Cyclotomic Exclusion Linear Constraint**:
    If `p^(2e) ‖ N` and prime `q ∣ σ(p^(2e))`, then `q ∤ N`, so `x_p + x_q ≤ 1`
    whenever `p` is constrained to exponent `2e` (or `x_q = 0` when `p^(2e) ‖ N`). -/
@[ualbf_core_theorem]
theorem qpn_cyclotomic_exclusion_linear {N p e q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (hq_prime : q.Prime)
    (h_exact : ExactValuation p (2 * e) N)
    (hq_dvd : q ∣ sigma (p ^ (2 * e)))
    (basis : List ℕ) {j : ℕ} (hj : basis[j]? = some q) :
    qpnIndicator N basis j ≤ 0 := by
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd
  have h_not_mem : q ∉ N.primeFactors := by
    intro hmem
    exact h_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
  unfold qpnIndicator
  rw [hj]
  dsimp only
  rw [if_neg h_not_mem]

/-- Helper: sum of `f p` over `p ∈ basis` with `p ∈ N.primeFactors` when `basis.Nodup`. -/
private lemma sum_basis_indicator (N : ℕ) (basis : List ℕ) (hnodup : basis.Nodup)
    (w : ℕ → ℝ) :
    ∑ j ∈ Finset.range basis.length,
        w (basis.getD j 0) * qpnIndicator N basis j =
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis), w p := by
  induction basis with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hp_not_ps, hps_nodup⟩ := hnodup
    rw [List.length_cons, Finset.sum_range_succ']
    have h0 : w ((p :: ps).getD 0 0) * qpnIndicator N (p :: ps) 0 =
        if p ∈ N.primeFactors then w p else 0 := by
      unfold qpnIndicator
      simp only [List.getD_cons_zero, List.getElem?_cons_zero]
      split_ifs <;> ring
    have htail : ∑ j ∈ Finset.range ps.length,
        w ((p :: ps).getD (j + 1) 0) * qpnIndicator N (p :: ps) (j + 1) =
        ∑ j ∈ Finset.range ps.length,
        w (ps.getD j 0) * qpnIndicator N ps j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < ps.length := Finset.mem_range.mp hj
      unfold qpnIndicator
      simp [hj_lt]
    rw [h0, htail, ih hps_nodup]
    by_cases hp_mem : p ∈ N.primeFactors
    · rw [if_pos hp_mem]
      have hset : N.primeFactors.filter (fun q => q ∈ p :: ps) =
          insert p (N.primeFactors.filter (fun q => q ∈ ps)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨hq, rfl | hqps⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hqps⟩
        · rintro (rfl | ⟨hq, hqps⟩)
          · exact ⟨hp_mem, Or.inl rfl⟩
          · exact ⟨hq, Or.inr hqps⟩
      have hp_not_filt : p ∉ N.primeFactors.filter (fun q => q ∈ ps) := by
        simp [hp_not_ps]
      rw [hset, Finset.sum_insert hp_not_filt, add_comm]
    · rw [if_neg hp_mem, add_zero]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter, List.mem_cons]
      constructor
      · intro ⟨hq, hqps⟩; exact ⟨hq, Or.inr hqps⟩
      · rintro ⟨hq, rfl | hqps⟩
        · exact absurd hq hp_mem
        · exact ⟨hq, hqps⟩

/-- **QPN Cardinality Linear Inequality**:
    If `N.primeFactors.card ≤ k` and `basis.Nodup`, then the sum of `qpnIndicator N basis j`
    over `j ∈ [0, basis.length]` (basis primes plus tail count) is `≤ k`. -/
lemma qpn_cardinality_linear_bound (N : ℕ) (basis : List ℕ) (hnodup : basis.Nodup)
    (k : ℕ) (hk : N.primeFactors.card ≤ k) :
    ∑ j ∈ Finset.range (basis.length + 1), qpnIndicator N basis j ≤ (k : ℝ) := by
  rw [Finset.sum_range_succ]
  have h1 := sum_basis_indicator N basis hnodup (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have htail : qpnIndicator N basis basis.length =
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) := by
    unfold qpnIndicator
    have hnone : basis[basis.length]? = none := List.getElem?_eq_none (le_refl _)
    rw [hnone]
    dsimp only
    rw [if_pos rfl]
  rw [htail]
  have hpart : (N.primeFactors.filter (fun p => p ∈ basis)).card +
      (N.primeFactors.filter (fun p => p ∉ basis)).card = N.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ∈ basis)
  have hle : ((N.primeFactors.filter (fun p => p ∈ basis)).card : ℝ) +
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (hpart.symm ▸ hk)
  exact hle

/-- **QPN Logarithmic Abundancy Linear Inequality**:
    For any QPN `N`, nodup prime basis `basis` (all `≥ 2`), and tail prime lower bound
    `tailPrime ≥ 2` such that every `p ∈ N.primeFactors` outside `basis` satisfies `tailPrime ≤ p`:
    `693 / 1000 ≤ ∑_{j < m} logEulerUpper(basis[j]) * x_j + logEulerUpper(tailPrime) * x_tail`. -/
@[ualbf_core_theorem]
theorem qpn_log_abundancy_linear_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (basis : List ℕ) (hnodup : basis.Nodup) (hge2 : ∀ p ∈ basis, 2 ≤ p)
    (tailPrime : ℕ) (htail_ge2 : 2 ≤ tailPrime)
    (htail : ∀ p ∈ N.primeFactors, p ∉ basis → tailPrime ≤ p) :
    ((⟨693, 1000⟩ : QNum).toReal) ≤
      (∑ j ∈ Finset.range basis.length,
        (QNum.logEulerUpper (basis.getD j 0)).toReal * qpnIndicator N basis j) +
      (QNum.logEulerUpper tailPrime).toReal * qpnIndicator N basis basis.length := by
  have hlog2 := qpn_log_abundancy_gt_log_two h_qpn
  have hlow := qnum_log_two_lower
  have hsplit : ∑ p ∈ N.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) =
      (∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1))) +
      (∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1))) :=
    (Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p => p ∈ basis) _).symm
  have h_in_le :
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        (QNum.logEulerUpper p).toReal := by
    apply Finset.sum_le_sum
    intro p hp
    exact log_euler_factor_le_upper (hge2 p (Finset.mem_filter.mp hp).2)
  have h_out_le :
      ∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (QNum.logEulerUpper tailPrime).toReal * qpnIndicator N basis basis.length := by
    have htail_val : qpnIndicator N basis basis.length =
        ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) := by
      unfold qpnIndicator
      rw [List.getElem?_eq_none (le_refl _), if_pos rfl]
    rw [htail_val, mul_comm]
    calc ∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
          Real.log ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ _p ∈ N.primeFactors.filter (fun p => p ∉ basis),
          (QNum.logEulerUpper tailPrime).toReal := by
          apply Finset.sum_le_sum
          intro p hp
          have hpf := (Finset.mem_filter.mp hp).1
          have hnot := (Finset.mem_filter.mp hp).2
          exact le_trans (log_euler_factor_antitone htail_ge2 (htail p hpf hnot))
            (log_euler_factor_le_upper htail_ge2)
      _ = ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) *
            (QNum.logEulerUpper tailPrime).toReal := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h_basis_eq := sum_basis_indicator N basis hnodup (fun p => (QNum.logEulerUpper p).toReal)
  rw [h_basis_eq]
  linarith


end UALBF.Certificate.FarkasLP
