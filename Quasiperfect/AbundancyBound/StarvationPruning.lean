import Quasiperfect.AbundancyBound.Fixed64Ceiling

/-!
# Starvation Pruning and Omitted-Tail Bounds
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-- A quasiperfect number must have an abundancy index strictly greater than 2.
    Consequently, any candidate whose abundancy cannot exceed 2.0 (or is ≤ 2.0)
    cannot satisfy the quasiperfect condition. -/
theorem qpn_abundancy_gt_two {N : ℕ} (h : IsQuasiperfect N) :
    abundancy_index N > 2 := by
  have h_abund := qpn_abundancy_target h
  rw [h_abund]
  have _h_pos : (0 : ℚ) < 1 / (N : ℚ) := by
    apply one_div_pos.mpr
    exact Nat.cast_pos.mpr h.1
  linarith

/-- The formal 2.0 soundness bound: if a candidate's abundancy index is ≤ 2.0,
    it cannot be a quasiperfect number. This justifies starvation and
    overflow pruning rules. -/
theorem abundancy_le_two_not_qpn {N : ℕ} (h : abundancy_index N ≤ 2) :
    ¬ IsQuasiperfect N := by
  intro h_qpn
  have _h_gt := qpn_abundancy_gt_two h_qpn
  linarith

/-- General multiplicative starvation contradiction for any rational suffix upper bound `B`. -/
theorem abundancy_starvation_of_bound (b : UALBF.Bipartition) (B : ℚ)
    (h_bound : abundancy_index b.N_L * B ≤ 2)
    (h_target : abundancy_index b.N > 2)
    (h_suffix_bound : abundancy_index b.N_R ≤ B) : False := by
  have _h_idx_mul : abundancy_index b.N = abundancy_index b.N_L * abundancy_index b.N_R := by
    have h_mul_idx := abundancy_index_mul b.h_coprime
    rw [←b.h_mul] at h_mul_idx
    exact h_mul_idx
  have _h_pos_L : abundancy_index b.N_L ≥ 0 := by
    unfold abundancy_index
    positivity
  nlinarith

/--
Conditional pruning lemma. If `static_suffix_bound k` bounds the abundancy of the
suffix `N_R` (`h_suffix_bound`) and the prefix abundancy times that bound is at most 2,
then `N` cannot reach abundancy above 2.

Note: this lemma takes `h_suffix_bound` as an explicit hypothesis; see
`abundancy_starvation_unconditional` for the unconditional version discharging it via
`static_suffix_bound_sound`.
-/
@[ualbf_core_theorem]
theorem abundancy_starvation (b : UALBF.Bipartition) (k : ℕ)
  (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
  (h_target : abundancy_index b.N > 2)
  (h_suffix_bound : abundancy_index b.N_R ≤ static_suffix_bound k) : False :=
  abundancy_starvation_of_bound b (static_suffix_bound k) h_bound h_target h_suffix_bound

/-- Unconditional static starvation pruning theorem.
    Discharges `h_suffix_bound` via `static_suffix_bound_sound` for every odd suffix `b.N_R`
    with at most `k` distinct odd prime factors. -/
@[ualbf_core_theorem]
theorem abundancy_starvation_unconditional (b : UALBF.Bipartition) (k : ℕ)
    (h_odd : Odd b.N_R)
    (h_card : b.N_R.primeFactors.card ≤ k)
    (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
    (h_target : abundancy_index b.N > 2) : False :=
  abundancy_starvation b k h_bound h_target
    (static_suffix_bound_sound b.N_R k b.h_pos.2 h_odd h_card)

/-- Unconditional fixed-point static starvation theorem directly justifying the 64.64
    fixed-point bound returned by `UALBF.Fixed64.getStaticSuffixBound`. -/
theorem abundancy_starvation_fixed64_unconditional (b : UALBF.Bipartition) (k : UInt32)
    (hk : k.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size)
    (h_odd : Odd b.N_R)
    (h_card : b.N_R.primeFactors.card ≤ k.toNat)
    (h_bound : abundancy_index b.N_L *
      ((UALBF.Fixed64.getStaticSuffixBound k : ℚ) / (2 ^ 64 : ℚ)) ≤ 2)
    (h_target : abundancy_index b.N > 2) : False := by
  have h_fp := getStaticSuffixBound_sound k hk
  have h_pos_L : (0 : ℚ) ≤ abundancy_index b.N_L := by
    unfold abundancy_index
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_rat : abundancy_index b.N_L * static_suffix_bound k.toNat ≤ 2 := by
    calc abundancy_index b.N_L * static_suffix_bound k.toNat
        ≤ abundancy_index b.N_L *
          ((UALBF.Fixed64.getStaticSuffixBound k : ℚ) / (2 ^ 64 : ℚ)) :=
          mul_le_mul_of_nonneg_left h_fp h_pos_L
      _ ≤ 2 := h_bound
  exact abundancy_starvation_unconditional b k.toNat h_odd h_card h_rat h_target

/-- Unconditional offset-indexed fixed-point static starvation theorem directly justifying
    the Q64.64 fixed-point bound returned by `UALBF.Fixed64.getStaticSuffixBoundFrom`
    for odd suffixes whose prime factors are all at least `oddPrime offset`. -/
@[ualbf_core_theorem]
theorem abundancy_starvation_offset_fixed64_unconditional (b : UALBF.Bipartition)
    (offset k : UInt32)
    (hoff : offset.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.size)
    (hk : k.toNat < (UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET[offset.toNat]'hoff).size)
    (h_odd : Odd b.N_R)
    (h_ge : ∀ q ∈ b.N_R.primeFactors, oddPrime offset.toNat ≤ q)
    (h_card : b.N_R.primeFactors.card ≤ k.toNat)
    (h_bound : abundancy_index b.N_L *
      ((UALBF.Fixed64.getStaticSuffixBoundFrom offset k : ℚ) / (2 ^ 64 : ℚ)) ≤ 2)
    (h_target : abundancy_index b.N > 2) : False := by
  have h_fp := getStaticSuffixBoundFrom_sound offset k hoff hk
  have h_pos_L : (0 : ℚ) ≤ abundancy_index b.N_L := by
    unfold abundancy_index
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_rat : abundancy_index b.N_L * static_suffix_bound_from offset.toNat k.toNat ≤ 2 := by
    calc abundancy_index b.N_L * static_suffix_bound_from offset.toNat k.toNat
        ≤ abundancy_index b.N_L *
          ((UALBF.Fixed64.getStaticSuffixBoundFrom offset k : ℚ) / (2 ^ 64 : ℚ)) :=
          mul_le_mul_of_nonneg_left h_fp h_pos_L
      _ ≤ 2 := h_bound
  exact abundancy_starvation_of_bound b (static_suffix_bound_from offset.toNat k.toNat)
    h_rat h_target (static_suffix_bound_from_sound b.N_R offset.toNat k.toNat b.h_pos.2 h_odd h_ge h_card)

/-! ### Omitted-Tail Starvation Pruning -/

/-- Exact rational upper bound for the abundancy index of any odd suffix `N_R`
    whose prime factors all exceed `max_p` and satisfy `N_R.primeFactors.card ≤ k`:
    `(1 + 1 / max(max_p, 2))^k`. -/
def omitted_tail_suffix_bound (max_p k : ℕ) : ℚ :=
  (1 + 1 / (max max_p 2 : ℚ)) ^ k

/-- Soundness of the omitted-tail suffix abundancy bound:
    for every positive odd integer `N_R` whose prime factors all satisfy `q > max_p`
    and `N_R.primeFactors.card ≤ k`, `abundancy_index N_R ≤ omitted_tail_suffix_bound max_p k`. -/
theorem omitted_tail_suffix_bound_sound (N_R max_p k : ℕ)
    (h_pos : N_R > 0)
    (h_odd : Odd N_R)
    (h_gt : ∀ q ∈ N_R.primeFactors, max_p < q)
    (h_card : N_R.primeFactors.card ≤ k) :
    abundancy_index N_R ≤ omitted_tail_suffix_bound max_p k := by
  set p_sieve : ℕ := max max_p 2
  have hp_ge2 : 2 ≤ p_sieve := Nat.le_max_right max_p 2
  have hp_pos_q : (0 : ℚ) < (p_sieve : ℚ) := by exact_mod_cast (show 0 < p_sieve by omega)
  have h_base_ge1 : (1 : ℚ) ≤ 1 + 1 / (p_sieve : ℚ) := by
    have : (0 : ℚ) < 1 / (p_sieve : ℚ) := one_div_pos.mpr hp_pos_q
    linarith
  have h_prod_le : ∏ q ∈ N_R.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) ≤
      ∏ _q ∈ N_R.primeFactors, (1 + 1 / (p_sieve : ℚ)) := by
    apply Finset.prod_le_prod
    · intro q hq
      exact le_of_lt (euler_factor_pos (Nat.mem_primeFactors.mp hq).1)
    · intro q hq
      have hq_prime := (Nat.mem_primeFactors.mp hq).1
      have hq_dvd := (Nat.mem_primeFactors.mp hq).2.1
      have hq_ne2 : q ≠ 2 := by
        intro h2
        subst h2
        rcases h_odd with ⟨m, hm⟩
        rcases hq_dvd with ⟨r, hr⟩
        omega
      have hq_ge3 : 3 ≤ q := by
        have := hq_prime.two_le
        omega
      have hq_gt_max : max_p < q := h_gt q hq
      have hp_le_pred : p_sieve ≤ q - 1 := by
        have : max_p ≤ q - 1 := by omega
        have : 2 ≤ q - 1 := by omega
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hq_sub_pos : (0 : ℚ) < (q : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge3
        linarith
      have hp_le_pred_q : (p_sieve : ℚ) ≤ (q : ℚ) - 1 := by
        have h_cast : (p_sieve : ℚ) ≤ ((q - 1 : ℕ) : ℚ) := by exact_mod_cast hp_le_pred
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h_cast
        exact h_cast
      have h_eq : (q : ℚ) / ((q : ℚ) - 1) = 1 + 1 / ((q : ℚ) - 1) := by
        field_simp
        ring
      rw [h_eq]
      have h_inv : 1 / ((q : ℚ) - 1) ≤ 1 / (p_sieve : ℚ) :=
        one_div_le_one_div_of_le hp_pos_q hp_le_pred_q
      linarith
  have h_const : ∏ _q ∈ N_R.primeFactors, (1 + 1 / (p_sieve : ℚ)) =
      (1 + 1 / (p_sieve : ℚ)) ^ N_R.primeFactors.card :=
    Finset.prod_const _
  have h_pow : (1 + 1 / (p_sieve : ℚ)) ^ N_R.primeFactors.card ≤
      (1 + 1 / (p_sieve : ℚ)) ^ k :=
    pow_le_pow_right₀ h_base_ge1 h_card
  unfold omitted_tail_suffix_bound
  have h_cast_max : (max max_p 2 : ℚ) = (p_sieve : ℚ) := by
    simp only [p_sieve, Nat.cast_max, Nat.cast_ofNat]
  rw [h_cast_max]
  calc abundancy_index N_R
      ≤ ∏ q ∈ N_R.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) := abundancy_index_le_euler_prod h_pos
    _ ≤ ∏ _q ∈ N_R.primeFactors, (1 + 1 / (p_sieve : ℚ)) := h_prod_le
    _ = (1 + 1 / (p_sieve : ℚ)) ^ N_R.primeFactors.card := h_const
    _ ≤ (1 + 1 / (p_sieve : ℚ)) ^ k := h_pow

/-- Q64.64 fixed-point ceiling soundness for `UALBF.Fixed64.omittedTailMultiplierFP`. -/
theorem omittedTailMultiplierFP_sound (max_p : ℕ) :
    1 + 1 / (max max_p 2 : ℚ) ≤
      (UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) / (2 ^ 64 : ℚ) := by
  set p_sieve : ℕ := max max_p 2
  have hp_pos_q : (0 : ℚ) < (p_sieve : ℚ) := by
    have : 2 ≤ p_sieve := Nat.le_max_right max_p 2
    exact_mod_cast (show 0 < p_sieve by omega)
  have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
  have h_cons := UALBF.Fixed64.omittedTailMultiplierFP_conservative max_p
  have h_cons_q : (2 ^ 64 : ℚ) * ((p_sieve : ℚ) + 1) ≤
      (p_sieve : ℚ) * (UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) := by
    have h_cast : ((2 ^ 64 * (p_sieve + 1) : ℕ) : ℚ) ≤
        ((p_sieve * UALBF.Fixed64.omittedTailMultiplierFP max_p : ℕ) : ℚ) := by
      exact_mod_cast h_cons
    push_cast at h_cast
    exact h_cast
  have h_cast_max : (max max_p 2 : ℚ) = (p_sieve : ℚ) := by
    simp only [p_sieve, Nat.cast_max, Nat.cast_ofNat]
  rw [h_cast_max]
  have h_lhs_eq : 1 + 1 / (p_sieve : ℚ) = ((p_sieve : ℚ) + 1) / (p_sieve : ℚ) := by
    field_simp
  rw [h_lhs_eq, div_le_div_iff₀ hp_pos_q h_264]
  linarith

/-- Q64.64 fixed-point ceiling soundness for the `k`-step omitted-tail ceiling loop
    `UALBF.Fixed64.omittedTailBoundFP`. -/
theorem omittedTailBoundFP_sound (max_p k : ℕ) :
    omitted_tail_suffix_bound max_p k ≤
      (UALBF.Fixed64.omittedTailBoundFP max_p k : ℚ) / (2 ^ 64 : ℚ) := by
  have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
  induction k with
  | zero =>
    unfold omitted_tail_suffix_bound UALBF.Fixed64.omittedTailBoundFP
    norm_num
  | succ m ih =>
    unfold omitted_tail_suffix_bound at ih ⊢
    rw [pow_succ]
    unfold UALBF.Fixed64.omittedTailBoundFP
    have h_mult := omittedTailMultiplierFP_sound max_p
    have h_base_nonneg : (0 : ℚ) ≤ 1 + 1 / (max max_p 2 : ℚ) := by
      have : (0 : ℚ) < (max max_p 2 : ℚ) := by
        have h2 : (2 : ℚ) ≤ max (max_p : ℚ) 2 := le_max_right _ _
        linarith
      positivity
    have h_prev_nonneg : (0 : ℚ) ≤ (UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ) := by
      positivity
    have h_cons := UALBF.Fixed64.mulFP64Ceil_conservative
      (UALBF.Fixed64.omittedTailBoundFP max_p m) (UALBF.Fixed64.omittedTailMultiplierFP max_p)
    have h_cons_q : (UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) *
        (UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) ≤
        (2 ^ 64 : ℚ) * (UALBF.Fixed64.mulFP64Ceil
          (UALBF.Fixed64.omittedTailBoundFP max_p m)
          (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℚ) := by
      have h_cast : ((UALBF.Fixed64.omittedTailBoundFP max_p m *
          UALBF.Fixed64.omittedTailMultiplierFP max_p : ℕ) : ℚ) ≤
          ((2 ^ 64 * UALBF.Fixed64.mulFP64Ceil
            (UALBF.Fixed64.omittedTailBoundFP max_p m)
            (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℕ) : ℚ) := by
        exact_mod_cast h_cons
      push_cast at h_cast
      exact h_cast
    have h_step : ((UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ)) *
        ((UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) / (2 ^ 64 : ℚ)) ≤
        (UALBF.Fixed64.mulFP64Ceil
          (UALBF.Fixed64.omittedTailBoundFP max_p m)
          (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℚ) / (2 ^ 64 : ℚ) := by
      rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos h_264 h_264) h_264]
      have h_mul := mul_le_mul_of_nonneg_right h_cons_q (le_of_lt h_264)
      linarith
    calc (1 + 1 / (max max_p 2 : ℚ)) ^ m * (1 + 1 / (max max_p 2 : ℚ))
        ≤ ((UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ)) *
            (1 + 1 / (max max_p 2 : ℚ)) :=
          mul_le_mul_of_nonneg_right ih h_base_nonneg
      _ ≤ ((UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ)) *
            ((UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) / (2 ^ 64 : ℚ)) :=
          mul_le_mul_of_nonneg_left h_mult h_prev_nonneg
      _ ≤ (UALBF.Fixed64.mulFP64Ceil
            (UALBF.Fixed64.omittedTailBoundFP max_p m)
            (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℚ) / (2 ^ 64 : ℚ) := h_step

/-- For any positive integer `N`, `abundancy_index N ≥ 1`. -/
lemma abundancy_index_ge_one {N : ℕ} (hN : N > 0) :
    (1 : ℚ) ≤ abundancy_index N := by
  unfold abundancy_index
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ hN_pos, one_mul]
  have h_mem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_refl N, Nat.ne_of_gt hN⟩
  have h_le : N ≤ sigma N := by
    unfold sigma
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h_mem
  exact_mod_cast h_le

/-- Unconditional omitted-tail starvation pruning theorem directly justifying the
    saturated Q64.64 fixed-point bound `UALBF.Fixed64.omittedTailBoundFPSat`
    (including the `2^128 - 1` saturation path). -/
@[ualbf_core_theorem]
theorem abundancy_starvation_omitted_tail_unconditional (b : UALBF.Bipartition)
    (max_p k : ℕ)
    (h_odd : Odd b.N_R)
    (h_gt : ∀ q ∈ b.N_R.primeFactors, max_p < q)
    (h_card : b.N_R.primeFactors.card ≤ k)
    (h_bound : abundancy_index b.N_L *
      ((UALBF.Fixed64.omittedTailBoundFPSat max_p k : ℚ) / (2 ^ 64 : ℚ)) ≤ 2)
    (h_target : abundancy_index b.N > 2) : False := by
  by_cases h_sat : UALBF.Fixed64.omittedTailBoundFP max_p k ≤ 2 ^ 128 - 1
  · have h_eq : UALBF.Fixed64.omittedTailBoundFPSat max_p k =
        UALBF.Fixed64.omittedTailBoundFP max_p k :=
      Nat.min_eq_left h_sat
    rw [h_eq] at h_bound
    have h_fp := omittedTailBoundFP_sound max_p k
    have h_pos_L : (0 : ℚ) ≤ abundancy_index b.N_L := by
      unfold abundancy_index
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h_rat : abundancy_index b.N_L * omitted_tail_suffix_bound max_p k ≤ 2 := by
      calc abundancy_index b.N_L * omitted_tail_suffix_bound max_p k
          ≤ abundancy_index b.N_L *
            ((UALBF.Fixed64.omittedTailBoundFP max_p k : ℚ) / (2 ^ 64 : ℚ)) :=
            mul_le_mul_of_nonneg_left h_fp h_pos_L
        _ ≤ 2 := h_bound
    exact abundancy_starvation_of_bound b (omitted_tail_suffix_bound max_p k) h_rat h_target
      (omitted_tail_suffix_bound_sound b.N_R max_p k b.h_pos.2 h_odd h_gt h_card)
  · have h_ge : 2 ^ 128 - 1 ≤ UALBF.Fixed64.omittedTailBoundFP max_p k := by omega
    have h_eq : UALBF.Fixed64.omittedTailBoundFPSat max_p k = 2 ^ 128 - 1 :=
      Nat.min_eq_right h_ge
    rw [h_eq] at h_bound
    have h_L_ge1 : (1 : ℚ) ≤ abundancy_index b.N_L := abundancy_index_ge_one b.h_pos.1
    have h_sat_gt2 : (2 : ℚ) < (((2 ^ 128 - 1 : ℕ) : ℚ) / (2 ^ 64 : ℚ)) := by norm_num
    nlinarith

@[ualbf_core_theorem]
theorem lean_abundancy_starvation_theorem (b : UALBF.Bipartition) (k : ℕ)
    (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
    (h_target : abundancy_index b.N > 2)
    (h_suffix_bound : abundancy_index b.N_R ≤ static_suffix_bound k) : False :=
  abundancy_starvation b k h_bound h_target h_suffix_bound

@[ualbf_core_theorem]
theorem verify_starvation_pruning (b : UALBF.Bipartition) (k : ℕ)
    (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
    (h_target : abundancy_index b.N > 2)
    (h_suffix_bound : abundancy_index b.N_R ≤ static_suffix_bound k) : False :=
  abundancy_starvation b k h_bound h_target h_suffix_bound

@[ualbf_core_theorem]
theorem is_starved_bound (sl nl best_num best_den : ℕ) (hnl : 0 < nl) (hbd : 0 < best_den)
    (h_starved : sl * best_num < 2 * nl * best_den) :
    (sl : ℚ) / (nl : ℚ) * ((best_num : ℚ) / (best_den : ℚ)) < 2 := by
  have h1 : (sl : ℚ) * (best_num : ℚ) < 2 * (nl : ℚ) * (best_den : ℚ) := by exact_mod_cast h_starved
  have h2 : (sl : ℚ) / (nl : ℚ) * ((best_num : ℚ) / (best_den : ℚ)) = ((sl : ℚ) * (best_num : ℚ)) / ((nl : ℚ) * (best_den : ℚ)) := by ring
  rw [h2]
  rw [div_lt_iff₀ (by positivity)]
  linarith

/--
Soundness of abundancy overflow kill:
If a prefix `b.N_L` satisfies `sigma b.N_L * target_den > b.N_L * target_num + target_den`
for the quasiperfect target ratio `target_num = 2 * target_den` (`target_den > 0`),
then no bipartition `b.N = b.N_L * b.N_R` can be a quasiperfect number.
-/
@[ualbf_core_theorem]
theorem abundancy_overflow_kill_sound (b : UALBF.Bipartition) (target_num target_den : ℕ)
    (h_den_pos : 0 < target_den)
    (h_target : target_num = 2 * target_den)
    (h_overflow : sigma b.N_L * target_den > b.N_L * target_num + target_den) :
    ¬ IsQuasiperfect b.N := by
  intro h_qpn
  have _h_den_ge1 : 1 ≤ target_den := h_den_pos
  have h_sigma_NL_gt : 2 * b.N_L + 1 < sigma b.N_L := by
    rw [h_target] at h_overflow
    have h_eq : b.N_L * (2 * target_den) + target_den = (2 * b.N_L + 1) * target_den := by ring
    rw [h_eq] at h_overflow
    by_contra h_le
    have h_le' : sigma b.N_L ≤ 2 * b.N_L + 1 := Nat.le_of_not_lt h_le
    have h_mul_le : sigma b.N_L * target_den ≤ (2 * b.N_L + 1) * target_den :=
      Nat.mul_le_mul_right target_den h_le'
    omega
  have h_sigma_NR : b.N_R ≤ sigma b.N_R := by
    unfold sigma
    have h_mem : b.N_R ∈ b.N_R.divisors := Nat.mem_divisors_self b.N_R (Nat.ne_of_gt b.h_pos.2)
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h_mem
  have h_sigma_mul : sigma b.N = sigma b.N_L * sigma b.N_R := by
    unfold sigma
    rw [b.h_mul]
    exact Nat.Coprime.sum_divisors_mul b.h_coprime
  have h_NR_ge1 : 1 ≤ b.N_R := b.h_pos.2
  have h_ge : (2 * b.N_L + 2) * b.N_R ≤ sigma b.N_L * sigma b.N_R :=
    Nat.mul_le_mul (Nat.succ_le_of_lt h_sigma_NL_gt) h_sigma_NR
  have h_expand : (2 * b.N_L + 2) * b.N_R = 2 * (b.N_L * b.N_R) + 2 * b.N_R := by ring
  rw [h_expand] at h_ge
  have h_qpn_eq : sigma b.N = 2 * b.N + 1 := h_qpn.2
  rw [h_sigma_mul, b.h_mul] at h_qpn_eq
  omega

/--
Companion lemma for exact QPN prefixes:
If a prefix `b.N_L` already satisfies `sigma b.N_L > 2 * b.N_L` (for example, an exact
quasiperfect prefix with `sigma b.N_L = 2 * b.N_L + 1`), then no proper extension
`b.N = b.N_L * b.N_R` with `b.N_R > 1` can be a quasiperfect number.
-/
theorem abundancy_overflow_proper_extension_not_qpn (b : UALBF.Bipartition)
    (h_NR_gt1 : b.N_R > 1)
    (h_sigma_NL : sigma b.N_L > 2 * b.N_L) :
    ¬ IsQuasiperfect b.N := by
  intro h_qpn
  have h_sub : ({1, b.N_R} : Finset ℕ) ⊆ b.N_R.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨Nat.one_dvd _, Nat.ne_of_gt b.h_pos.2⟩
    · exact Nat.mem_divisors_self b.N_R (Nat.ne_of_gt b.h_pos.2)
  have h_not_mem : (1 : ℕ) ∉ ({b.N_R} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have h_pair_sum : ∑ d ∈ ({1, b.N_R} : Finset ℕ), d = 1 + b.N_R := by
    rw [Finset.sum_insert h_not_mem, Finset.sum_singleton]
  have h_sigma_NR : 1 + b.N_R ≤ sigma b.N_R := by
    unfold sigma
    rw [← h_pair_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => Nat.zero_le _)
  have h_sigma_mul : sigma b.N = sigma b.N_L * sigma b.N_R := by
    unfold sigma
    rw [b.h_mul]
    exact Nat.Coprime.sum_divisors_mul b.h_coprime
  have h_NL_ge1 : 1 ≤ b.N_L := b.h_pos.1
  have h_ge : (2 * b.N_L + 1) * (1 + b.N_R) ≤ sigma b.N_L * sigma b.N_R :=
    Nat.mul_le_mul (Nat.succ_le_of_lt h_sigma_NL) h_sigma_NR
  have h_expand :
      (2 * b.N_L + 1) * (1 + b.N_R) = 2 * (b.N_L * b.N_R) + 2 * b.N_L + b.N_R + 1 := by ring
  rw [h_expand] at h_ge
  have h_qpn_eq : sigma b.N = 2 * b.N + 1 := h_qpn.2
  rw [h_sigma_mul, b.h_mul] at h_qpn_eq
  omega


end UALBF.QPN.AbundancyBound
