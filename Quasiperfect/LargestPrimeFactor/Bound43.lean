import Quasiperfect.LargestPrimeFactor.AbundancyHelpers

/-!
# Unconditional `P^+(2N + 1) ≥ 43`
-/

namespace UALBF.QPN.LargestPrimeFactor

open UALBF
open NumberTheory.Arithmetic
open NumberTheory.DiophantinePower
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BHVBridge
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.LjunggrenBridge
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation

@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    43 ≤ largestPrimeFactor (2 * N + 1) := by
  classical
  by_contra h_lt
  push Not at h_lt
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  set T := (N.primeFactors.erase 3).erase 7
  -- Every p ∈ T has v_p(N) ∈ {2, 4} and p ∉ {3, 7}.
  have hT_mem : ∀ p ∈ T, p ∈ N.primeFactors ∧ p ≠ 3 ∧ p ≠ 7 := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨h2.2, h2.1, h1.1⟩
  have hT_val : ∀ p ∈ T, N.factorization p = 2 ∨ N.factorization p = 4 := by
    intro p hp
    have hp_mem := (hT_mem p hp).1
    rcases val_cases_of_lpf_lt_43 h_qpn h_lt hp_mem with h2 | h4 | h8
    · exact Or.inl h2
    · exact Or.inr h4
    · exact False.elim (val_ne_8_of_lpf_lt_43 h_qpn h_lt hp_mem h8)
  -- Define the 5 tail subsets of T.
  let m2 : ℕ → ℕ := fun p => p ^ 2 + p + 1
  let m4 : ℕ → ℕ := fun p => p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  let T_2_0 := T.filter (fun p => N.factorization p = 2 ∧ (m2 p).factorization 3 = 0)
  let T_2_1 := T.filter (fun p => N.factorization p = 2 ∧ (m2 p).factorization 3 = 1)
  let T_4_1 := T.filter (fun p => N.factorization p = 4 ∧ (m4 p).factorization 41 = 1)
  let T_4_3 := T.filter (fun p => N.factorization p = 4 ∧ (m4 p).factorization 41 = 3)
  let T_4_5 := T.filter (fun p => N.factorization p = 4 ∧ 5 ≤ (m4 p).factorization 41)
  -- Cover T by the 5 subsets.
  have hT_cover : T ⊆ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))) := by
    intro p hp
    obtain ⟨hp_mem, hp_ne3, hp_ne7⟩ := hT_mem p hp
    rcases hT_val p hp with hv2 | hv4
    · have hcl := v2_classification h_qpn h_lt hp_mem hv2
      have ha_le1 : (m2 p).factorization 3 ≤ 1 := hcl.1
      have ha_cases : (m2 p).factorization 3 = 0 ∨ (m2 p).factorization 3 = 1 := by omega
      rcases ha_cases with ha0 | ha1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hv2, ha0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, hv2, ha1⟩))
    · have hcl := v4_classification h_qpn h_lt hp_mem hv4
      rcases (hcl.2.2.2 hp_ne3).2 with ⟨hb1, _⟩ | ⟨hb3, _⟩ | hb5
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hv4, hb1⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp, hv4, hb3⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, hv4, hb5⟩))))
  -- Nonnegativity of 1 / (p - 1) on T.
  have hinv_nn : ∀ p ∈ T, (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors (hT_mem p hp).1
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    apply div_nonneg zero_le_one
    linarith
  -- Bound 1: T_2_0 (∑ ≤ 4 / 243).
  have hsum_2_0 : ∑ p ∈ T_2_0, (1 : ℚ) / ((p : ℚ) - 1) ≤ 4 / 243 := by
    let f : ℕ → ℕ := fun p => (m2 p).factorization 19 - 3
    have hf_inj : Set.InjOn f T_2_0 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v2_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v2_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hbq : 3 ≤ (m2 q).factorization 19 := hq_cl.2.2.2.2 (hT_mem q hq_f.1).2.2
      have hb_eq : (m2 p).factorization 19 = (m2 q).factorization 19 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m2 p = m2 q := by
        dsimp only [m2]
        rw [hp_cl.2.2.1, hq_cl.2.2.1]
        dsimp only [m2] at hp_f hq_f hb_eq
        rw [hp_f.2.2, hq_f.2.2, hb_eq]
      exact sq_add_self_add_one_inj hm_eq
    have hterm : ∀ p ∈ T_2_0,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (81 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v2_classification h_qpn h_lt hp_mem hp_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hm_eq : p ^ 2 + p + 1 = 19 ^ (f p + 3) := by
        have h := hp_cl.2.2.1
        rw [hp_f.2.2, pow_zero, one_mul] at h
        have hadd : f p + 3 = (m2 p).factorization 19 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_sq : (82 * 4 ^ (f p)) ^ 2 ≤ 19 ^ (f p + 3) := by
        calc (82 * 4 ^ (f p)) ^ 2 = 6724 * 16 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 2, pow_mul]; norm_num
          _ ≤ 6859 * 19 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 19 ^ (f p + 3) := by rw [pow_add]; ring
      have hp_ge : 82 * 4 ^ (f p) ≤ p :=
        le_of_sq_le_sq_add_self_add_one hp_prime.one_lt.le hm_eq hM_sq
      have hpow_ge1 : 1 ≤ 4 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 81 * 4 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_2_0, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_2_0, (1 / (81 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (81 : ℚ)) * ∑ p ∈ T_2_0, ((1 / (4 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (81 : ℚ)) * (4 / 3) :=
        mul_le_mul_of_nonneg_left (sum_inv_four_pow_le_of_injOn T_2_0 f hf_inj) (by norm_num)
      _ = 4 / 243 := by norm_num
  -- Bound 2: T_2_1 (∑ ≤ 2 / 213).
  have hsum_2_1 : ∑ p ∈ T_2_1, (1 : ℚ) / ((p : ℚ) - 1) ≤ 2 / 213 := by
    let f : ℕ → ℕ := fun p => (m2 p).factorization 19 - 3
    have hf_inj : Set.InjOn f T_2_1 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v2_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v2_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hbq : 3 ≤ (m2 q).factorization 19 := hq_cl.2.2.2.2 (hT_mem q hq_f.1).2.2
      have hb_eq : (m2 p).factorization 19 = (m2 q).factorization 19 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m2 p = m2 q := by
        dsimp only [m2]
        rw [hp_cl.2.2.1, hq_cl.2.2.1]
        dsimp only [m2] at hp_f hq_f hb_eq
        rw [hp_f.2.2, hq_f.2.2, hb_eq]
      exact sq_add_self_add_one_inj hm_eq
    have hterm : ∀ p ∈ T_2_1,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (142 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v2_classification h_qpn h_lt hp_mem hp_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hm_eq : p ^ 2 + p + 1 = 3 * 19 ^ (f p + 3) := by
        have h := hp_cl.2.2.1
        rw [hp_f.2.2, pow_one] at h
        have hadd : f p + 3 = (m2 p).factorization 19 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_sq : (143 * 4 ^ (f p)) ^ 2 ≤ 3 * 19 ^ (f p + 3) := by
        calc (143 * 4 ^ (f p)) ^ 2 = 20449 * 16 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 2, pow_mul]; norm_num
          _ ≤ 20577 * 19 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 3 * 19 ^ (f p + 3) := by rw [pow_add]; ring
      have hp_ge : 143 * 4 ^ (f p) ≤ p :=
        le_of_sq_le_sq_add_self_add_one hp_prime.one_lt.le hm_eq hM_sq
      have hpow_ge1 : 1 ≤ 4 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 142 * 4 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_2_1, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_2_1, (1 / (142 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (142 : ℚ)) * ∑ p ∈ T_2_1, ((1 / (4 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (142 : ℚ)) * (4 / 3) :=
        mul_le_mul_of_nonneg_left (sum_inv_four_pow_le_of_injOn T_2_1 f hf_inj) (by norm_num)
      _ = 2 / 213 := by norm_num
  -- Bound 3: T_4_1 (∑ ≤ 3 / 182).
  have hsum_4_1 : ∑ p ∈ T_4_1, (1 : ℚ) / ((p : ℚ) - 1) ≤ 3 / 182 := by
    let f : ℕ → ℕ := fun p => (m4 p).factorization 11 / 2 - 3
    have hu_ge3 : ∀ p ∈ T_4_1, 3 ≤ (m4 p).factorization 11 / 2 := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hb1_f : (m4 p).factorization 41 = 1 := hp_f.2.2
      rcases (hp_cl.2.2.2 (hT_mem p hp_f.1).2.1).2 with ⟨_, hu3⟩ | ⟨hb3, _⟩ | hb5
      · exact hu3
      · dsimp only [m4] at hb1_f; omega
      · dsimp only [m4] at hb1_f; omega
    have hf_inj : Set.InjOn f T_4_1 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v4_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hup := hu_ge3 p hp
      have huq := hu_ge3 q hq
      have hu_eq : (m4 p).factorization 11 / 2 = (m4 q).factorization 11 / 2 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m4 p = m4 q := by
        dsimp only [m4]
        rw [hp_cl.2.1, hq_cl.2.1]
        dsimp only [m4] at hp_f hq_f hu_eq
        rw [hp_f.2.2, hq_f.2.2, hu_eq]
      exact pow_four_sum_inj hm_eq
    have hterm : ∀ p ∈ T_4_1,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (91 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v4_classification h_qpn h_lt hp_mem hp_f.2.1
      have hup := hu_ge3 p hp
      have hm_eq : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 11 ^ (2 * (f p + 3)) * 41 := by
        have h := hp_cl.2.1
        rw [hp_f.2.2, pow_one] at h
        have hadd : f p + 3 = (m4 p).factorization 11 / 2 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_4 : (92 * 3 ^ (f p)) ^ 4 ≤ 11 ^ (2 * (f p + 3)) * 41 := by
        calc (92 * 3 ^ (f p)) ^ 4 = 71639296 * 81 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 4, pow_mul]; norm_num
          _ ≤ 72634001 * 121 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 11 ^ (2 * (f p + 3)) * 41 := by
            rw [show 2 * (f p + 3) = 2 * f p + 6 by omega, pow_add, pow_mul]
            ring
      have hp_ge : 92 * 3 ^ (f p) ≤ p :=
        le_of_pow_four_le_pow_four_sum hp_prime.one_lt.le hm_eq hM_4
      have hpow_ge1 : 1 ≤ 3 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 91 * 3 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_4_1, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_4_1, (1 / (91 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (91 : ℚ)) * ∑ p ∈ T_4_1, ((1 / (3 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (91 : ℚ)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_three_pow_le_of_injOn T_4_1 f hf_inj) (by norm_num)
      _ = 3 / 182 := by norm_num
  -- Bound 4: T_4_3 (∑ ≤ 3 / 104).
  have hsum_4_3 : ∑ p ∈ T_4_3, (1 : ℚ) / ((p : ℚ) - 1) ≤ 3 / 104 := by
    let f : ℕ → ℕ := fun p => (m4 p).factorization 11 / 2 - 1
    have hu_ge1 : ∀ p ∈ T_4_3, 1 ≤ (m4 p).factorization 11 / 2 := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hb3_f : (m4 p).factorization 41 = 3 := hp_f.2.2
      rcases (hp_cl.2.2.2 (hT_mem p hp_f.1).2.1).2 with ⟨hb1, _⟩ | ⟨_, hu1⟩ | hb5
      · dsimp only [m4] at hb3_f; omega
      · exact hu1
      · dsimp only [m4] at hb3_f; omega
    have hf_inj : Set.InjOn f T_4_3 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v4_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hup := hu_ge1 p hp
      have huq := hu_ge1 q hq
      have hu_eq : (m4 p).factorization 11 / 2 = (m4 q).factorization 11 / 2 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m4 p = m4 q := by
        dsimp only [m4]
        rw [hp_cl.2.1, hq_cl.2.1]
        dsimp only [m4] at hp_f hq_f hu_eq
        rw [hp_f.2.2, hq_f.2.2, hu_eq]
      exact pow_four_sum_inj hm_eq
    have hterm : ∀ p ∈ T_4_3,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (52 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v4_classification h_qpn h_lt hp_mem hp_f.2.1
      have hup := hu_ge1 p hp
      have hm_eq : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 11 ^ (2 * (f p + 1)) * 41 ^ 3 := by
        have h := hp_cl.2.1
        rw [hp_f.2.2] at h
        have hadd : f p + 1 = (m4 p).factorization 11 / 2 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_4 : (53 * 3 ^ (f p)) ^ 4 ≤ 11 ^ (2 * (f p + 1)) * 41 ^ 3 := by
        calc (53 * 3 ^ (f p)) ^ 4 = 7890481 * 81 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 4, pow_mul]; norm_num
          _ ≤ 8339441 * 121 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 11 ^ (2 * (f p + 1)) * 41 ^ 3 := by
            rw [show 2 * (f p + 1) = 2 * f p + 2 by omega, pow_add, pow_mul]
            ring
      have hp_ge : 53 * 3 ^ (f p) ≤ p :=
        le_of_pow_four_le_pow_four_sum hp_prime.one_lt.le hm_eq hM_4
      have hpow_ge1 : 1 ≤ 3 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 52 * 3 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_4_3, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_4_3, (1 / (52 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (52 : ℚ)) * ∑ p ∈ T_4_3, ((1 / (3 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (52 : ℚ)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_three_pow_le_of_injOn T_4_3 f hf_inj) (by norm_num)
      _ = 3 / 104 := by norm_num
  -- Bound 5: T_4_5 (∑ ≤ 3 / 170).
  have hsum_4_5 : ∑ p ∈ T_4_5, (1 : ℚ) / ((p : ℚ) - 1) ≤ 3 / 170 := by
    let f : ℕ → ℕ × ℕ := fun p => ((m4 p).factorization 41 / 2 - 2, (m4 p).factorization 11 / 2)
    have hb_form : ∀ p ∈ T_4_5, (m4 p).factorization 41 = 2 * ((f p).1 + 2) + 1 := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      obtain ⟨k, hk⟩ := (hp_cl.2.2.2 (hT_mem p hp_f.1).2.1).1
      have h5 : 5 ≤ (m4 p).factorization 41 := hp_f.2.2
      dsimp only [f, m4] at h5 ⊢
      omega
    have hf_inj : Set.InjOn f T_4_5 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v4_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have h1 : (f p).1 = (f q).1 := congr_arg Prod.fst hfg
      have h2 : (f p).2 = (f q).2 := congr_arg Prod.snd hfg
      have hb_eq : (m4 p).factorization 41 = (m4 q).factorization 41 := by
        rw [hb_form p hp, hb_form q hq, h1]
      have hu_eq : (m4 p).factorization 11 / 2 = (m4 q).factorization 11 / 2 := h2
      have hm_eq : m4 p = m4 q := by
        dsimp only [m4]
        rw [hp_cl.2.1, hq_cl.2.1]
        dsimp only [m4] at hb_eq hu_eq
        rw [hb_eq, hu_eq]
      exact pow_four_sum_inj hm_eq
    have hterm : ∀ p ∈ T_4_5,
        (1 : ℚ) / ((p : ℚ) - 1) ≤
          (1 / (102 : ℚ)) * (((1 / (6 : ℚ)) ^ (f p).1) * ((1 / (3 : ℚ)) ^ (f p).2)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v4_classification h_qpn h_lt hp_mem hp_f.2.1
      have hm_eq :
          p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 11 ^ (2 * (f p).2) * 41 ^ (2 * ((f p).1 + 2) + 1) := by
        have h := hp_cl.2.1
        rw [hb_form p hp] at h
        exact h
      have hM_4 :
          (103 * 6 ^ (f p).1 * 3 ^ (f p).2) ^ 4 ≤
            11 ^ (2 * (f p).2) * 41 ^ (2 * ((f p).1 + 2) + 1) := by
        calc (103 * 6 ^ (f p).1 * 3 ^ (f p).2) ^ 4
            = 112550881 * 1296 ^ (f p).1 * 81 ^ (f p).2 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (f p).1 4,
                mul_comm (f p).2 4, pow_mul, pow_mul]
              norm_num
          _ ≤ 115856201 * 1681 ^ (f p).1 * 121 ^ (f p).2 := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul (by decide)
              exact Nat.pow_le_pow_left (by decide) _
            · exact Nat.pow_le_pow_left (by decide) _
          _ = 11 ^ (2 * (f p).2) * 41 ^ (2 * ((f p).1 + 2) + 1) := by
            rw [show 2 * ((f p).1 + 2) + 1 = 2 * (f p).1 + 5 by omega, pow_add, pow_mul, pow_mul]
            ring
      have hp_ge : 103 * 6 ^ (f p).1 * 3 ^ (f p).2 ≤ p :=
        le_of_pow_four_le_pow_four_sum hp_prime.one_lt.le hm_eq hM_4
      have hpow_ge1 : 1 ≤ 6 ^ (f p).1 * 3 ^ (f p).2 :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
      have hle : 102 * 6 ^ (f p).1 * 3 ^ (f p).2 + 1 ≤ p := by nlinarith
      exact inv_pred_le_geom2 (by decide) (by decide) (by decide) hle
    have hgeom2 := sum_pow_mul_pow_le_of_injOn T_4_5 f hf_inj
      (r₁ := (1 : ℚ) / 6) (by norm_num) (by norm_num)
      (r₂ := (1 : ℚ) / 3) (by norm_num) (by norm_num)
    calc ∑ p ∈ T_4_5, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_4_5,
            (1 / (102 : ℚ)) * (((1 / (6 : ℚ)) ^ (f p).1) * ((1 / (3 : ℚ)) ^ (f p).2)) :=
          Finset.sum_le_sum hterm
      _ = (1 / (102 : ℚ)) *
            ∑ p ∈ T_4_5, (((1 / (6 : ℚ)) ^ (f p).1) * ((1 / (3 : ℚ)) ^ (f p).2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (102 : ℚ)) * ((1 / (1 - (1 : ℚ) / 6)) * (1 / (1 - (1 : ℚ) / 3))) :=
        mul_le_mul_of_nonneg_left hgeom2 (by norm_num)
      _ = 3 / 170 := by norm_num
  -- Combine all 5 tail sums: ∑_{p ∈ T} 1/(p - 1) ≤ 9 / 100.
  have hsum_T_le : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 9 / 100 := by
    have hmem_T_of_union : ∀ p ∈ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))), p ∈ T := by
      intro p hp
      simp only [Finset.mem_union] at hp
      rcases hp with h | h | h | h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hle_union : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤
        ∑ p ∈ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))), (1 : ℚ) / ((p : ℚ) - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_cover (fun p hp _ => hinv_nn p (hmem_T_of_union p hp))
    have hle_split :
        ∑ p ∈ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))), (1 : ℚ) / ((p : ℚ) - 1) ≤
          (∑ p ∈ T_2_0, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_2_1, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_4_1, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_4_3, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_4_5, (1 : ℚ) / ((p : ℚ) - 1)) := by
      have h1 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_2_0) (s₂ := T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5)))
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      have h2 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_2_1) (s₂ := T_4_1 ∪ (T_4_3 ∪ T_4_5))
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      have h3 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_4_1) (s₂ := T_4_3 ∪ T_4_5)
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      have h4 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_4_3) (s₂ := T_4_5)
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      linarith
    linarith [hle_union, hle_split, hsum_2_0, hsum_2_1, hsum_4_1, hsum_4_3, hsum_4_5]
  -- Bound the tail product via prod_one_plus_le_inv: ∏_{p ∈ T} σ(p^v)/p^v ≤ 100 / 91.
  have hprod_T_le :
      ∏ p ∈ T, (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) ≤ 100 / 91 := by
    have hstep1 :
        ∏ p ∈ T, (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) ≤
          ∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_le_prod
      · intro p _; positivity
      · intro p hp
        exact sigma_pp_div_le_one_add_inv_pred (Nat.prime_of_mem_primeFactors (hT_mem p hp).1)
    have hsum_lt1 : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) < 1 := by linarith
    have hweier := prod_one_plus_le_inv T (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn hsum_lt1
    have hinv_le : 1 / (1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 100 / 91 := by
      have hden_pos : (0 : ℚ) < 1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) := by linarith
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 91)]
      linarith
    exact le_trans hstep1 (le_trans hweier hinv_le)
  -- Bound the full abundancy product by pulling out 3 (≤ 121/81) and 7 (≤ 57/49).
  let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
  have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
  have hprod_erase3_le : ∏ p ∈ N.primeFactors.erase 3, fAb p ≤ (57 / 49) * (100 / 91) := by
    by_cases h7 : 7 ∈ N.primeFactors.erase 3
    · rw [← Finset.mul_prod_erase _ fAb h7]
      have h7_mem : 7 ∈ N.primeFactors := (Finset.mem_erase.mp h7).2
      have hv7 : N.factorization 7 = 2 := by
        rcases val_cases_of_lpf_lt_43 h_qpn h_lt h7_mem with h2 | h4 | h8
        · exact h2
        · exact False.elim ((v4_classification h_qpn h_lt h7_mem h4).2.2.1 rfl)
        · exact False.elim (val_ne_8_of_lpf_lt_43 h_qpn h_lt h7_mem h8)
      have hf7 : fAb 7 = 57 / 49 := by
        dsimp only [fAb]
        rw [hv7, sigma_prime_sq_eq (by decide : Nat.Prime 7)]
        norm_num
      rw [hf7]
      exact mul_le_mul_of_nonneg_left hprod_T_le (by norm_num)
    · have hTeq : T = N.primeFactors.erase 3 := Finset.erase_eq_of_notMem h7
      rw [← hTeq]
      have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
        _ ≤ (57 / 49) * (100 / 91) :=
          mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
  have habund_le : abundancy_index N ≤ (121 / 81) * ((57 / 49) * (100 / 91)) := by
    rw [abundancy_index_eq_prod_primeFactors hN_ne0]
    by_cases h3 : 3 ∈ N.primeFactors
    · rw [← Finset.mul_prod_erase _ fAb h3]
      have hv3 : N.factorization 3 = 4 := by
        rcases val_cases_of_lpf_lt_43 h_qpn h_lt h3 with h2 | h4 | h8
        · exact False.elim ((v2_classification h_qpn h_lt h3 h2).2.2.2.1 rfl)
        · exact h4
        · exact False.elim (val_ne_8_of_lpf_lt_43 h_qpn h_lt h3 h8)
      have hf3 : fAb 3 = 121 / 81 := by
        dsimp only [fAb]
        rw [hv3, sigma_prime_pow_four_eq Nat.prime_three]
        norm_num
      rw [hf3]
      exact mul_le_mul_of_nonneg_left hprod_erase3_le (by norm_num)
    · have hEeq : N.primeFactors.erase 3 = N.primeFactors := Finset.erase_eq_of_notMem h3
      rw [← hEeq]
      have hE_nn : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors.erase 3, fAb p :=
        Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc ∏ p ∈ N.primeFactors.erase 3, fAb p
          = 1 * ∏ p ∈ N.primeFactors.erase 3, fAb p := (one_mul _).symm
        _ ≤ (121 / 81) * ((57 / 49) * (100 / 91)) :=
          mul_le_mul (by norm_num) hprod_erase3_le hE_nn (by norm_num)
  -- Contradiction with abundancy_index N = 2 + 1 / N > 2.
  have htarget := qpn_abundancy_target h_qpn
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have habund_gt2 : (2 : ℚ) < abundancy_index N := by
    rw [htarget]
    have hinv : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos
    linarith
  have hupper_lt2 : (121 / 81 : ℚ) * ((57 / 49) * (100 / 91)) < 2 := by norm_num
  linarith

/-- Unconditional existential prime witness for `P^+(2N + 1) ≥ 43`:
    every quasiperfect number `N` has a prime `q ∣ 2 * N + 1` with `43 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_sigma_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ 43 ≤ q := by
  have hge := largestPrimeFactor_sigma_ge_43 h_qpn
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 43) hge)
  exact ⟨q, Nat.prime_of_mem_primeFactors hq_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    hq_eq.symm ▸ hge⟩

end UALBF.QPN.LargestPrimeFactor
