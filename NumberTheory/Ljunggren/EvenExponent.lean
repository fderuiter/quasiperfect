import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Basic
import NumberTheory.Arithmetic
import NumberTheory.Ljunggren.OddExponent
import NumberTheory.Ljunggren.FermatDescent
import NumberTheory.Ljunggren.Pell2

/-!
# Ljunggren's Theorem for Even Exponents & Full General Integer-Base Classification

Pure, upstreamable formalization of:
- `ljunggren_exp_four_iff`: for all `x > 1`, `(x^4 - 1)/(x - 1) = y^2 ↔ x = 7 ∧ y = 20`.
- `ljunggren_even_exp_iff`: for all `x > 1` and `k ≥ 2`,
  `(x^(2k) - 1)/(x - 1) = y^2 ↔ x = 7 ∧ k = 2 ∧ y = 20`.
- `ljunggren_general_iff`: for all `x > 1` and `n ≥ 3`,
  `(x^n - 1)/(x - 1) = y^2 ↔ (x = 3 ∧ n = 5 ∧ y = 11) ∨ (x = 7 ∧ n = 4 ∧ y = 20)`.

ZERO `IsQuasiperfect` hypotheses, ZERO custom axioms, ZERO `sorry`.
-/

namespace NumberTheory.Ljunggren

open NumberTheory.Arithmetic

/-- Helper for `n = 4` when `x = pellH (4j + 3)` and `x + 1 = 2 b^2`: forces `j = 0`. -/
private lemma exp_four_case_three_mod_four {x b j : ℕ}
    (hmx : x = pellH (4 * j + 3)) (hx1_eq : x + 1 = 2 * b ^ 2) : j = 0 := by
  have hfac := pellH_four_mul_add_three_add_one j
  rw [← hmx, hx1_eq] at hfac
  have hprod_sq : 2 * pellP (2 * j + 1) * pellP (2 * j + 2) = b ^ 2 := by
    have : 2 * (2 * pellP (2 * j + 1) * pellP (2 * j + 2)) = 2 * b ^ 2 := by linarith
    omega
  have hP2_eq : pellP (2 * j + 2) = 2 * pellP (j + 1) * pellH (j + 1) := by
    have hadd := (pellHP_add (j + 1) (j + 1)).2
    rw [show (j + 1) + (j + 1) = 2 * j + 2 by omega] at hadd; linarith
  have hcop_P : Nat.Coprime (pellP (2 * j + 1)) (pellP (2 * j + 2)) :=
    (pellHP_succ_coprime (2 * j + 1)).2
  have hP1_odd : Odd (pellP (2 * j + 1)) := by
    rcases Nat.even_or_odd (pellP (2 * j + 1)) with he | ho
    · exfalso; have := (pellP_parity (2 * j + 1)).mp he; obtain ⟨t, ht⟩ := this; omega
    · exact ho
  have hcop_P1_2P2 : Nat.Coprime (pellP (2 * j + 1)) (2 * pellP (2 * j + 2)) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by obtain ⟨t, ht⟩ := hP1_odd; omega)).symm.mul_right hcop_P
  have hsq_2P2 : IsSquare (2 * pellP (2 * j + 2)) :=
    isSquare_of_mul_coprime_right hcop_P1_2P2 ⟨b, by rw [← sq]; linarith⟩
  rw [hP2_eq, show 2 * (2 * pellP (j + 1) * pellH (j + 1)) = 4 * (pellP (j + 1) * pellH (j + 1)) by ring] at hsq_2P2
  obtain ⟨v2, hv2⟩ := hsq_2P2
  obtain ⟨v, hv⟩ := even_of_two_dvd_mul_self (a := v2) ⟨2 * pellP (j + 1) * pellH (j + 1), by linarith⟩
  have hPH_sq : IsSquare (pellP (j + 1) * pellH (j + 1)) := ⟨v, by rw [hv] at hv2; linarith⟩
  have hP_sq : IsSquare (pellP (j + 1)) :=
    isSquare_left_of_mul_coprime (pellHP_coprime (j + 1)).symm hPH_sq
  have hH_sq : IsSquare (pellH (j + 1)) :=
    isSquare_of_mul_coprime_right (pellHP_coprime (j + 1)).symm hPH_sq
  by_contra hj_ne0
  rcases Nat.even_or_odd (j + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [show j + 1 = 2 * t by omega] at hH_sq
    exact pellH_even_not_isSquare (by omega) hH_sq
  · obtain ⟨w, hw⟩ := hH_sq
    obtain ⟨z, hz⟩ := hP_sq
    have hw_eq : pellH (j + 1) = w ^ 2 := by rw [hw, sq]
    have hz_eq : pellP (j + 1) = z ^ 2 := by rw [hz, sq]
    have hEq := pellHP_eq (j + 1)
    have hodd : (-1 : ℤ) ^ (j + 1) = -1 := by rw [ht, pow_succ, pow_mul]; norm_num
    rw [hodd, hw_eq, hz_eq] at hEq
    have hw4 : w ^ 4 + 1 = 2 * (z ^ 2) ^ 2 := by
      have hZ : (w : ℤ) ^ 4 + 1 = 2 * ((z : ℤ) ^ 2) ^ 2 := by push_cast at hEq; linear_combination hEq
      exact_mod_cast hZ
    have hw_pos : 1 ≤ w := by have := (pellHP_pos (j + 1)).1; nlinarith
    have hz_pos : 1 ≤ z ^ 2 := by have := (pellHP_pos (j + 1)).2 (by omega); nlinarith
    have hw1 : w = 1 := pow_four_add_one_eq_two_sq_imp_one hw_pos hz_pos hw4
    rw [hw1] at hw_eq
    have hH_ge : 7 ≤ pellH (j + 1) := by
      have hH3 : pellH 3 = 7 := by decide
      have hmono : Monotone pellH := monotone_nat_of_le_succ fun n => by rw [pellH_succ]; omega
      calc 7 = pellH 3 := hH3.symm
        _ ≤ pellH (j + 1) := hmono (by omega)
    omega

/-- Exact classification for `n = 4`: for `x > 1`, `(x^4 - 1) / (x - 1) = y^2 ↔ x = 7 ∧ y = 20`. -/
@[ualbf_core_theorem]
theorem ljunggren_exp_four_iff {x y : ℕ} (hx : 1 < x) :
    geomSum x 4 = y ^ 2 ↔ x = 7 ∧ y = 20 := by
  constructor
  · intro heq
    have hfactor : geomSum x 4 = (x + 1) * (x ^ 2 + 1) := by
      unfold geomSum; simp [Finset.sum_range_succ]; ring
    rw [hfactor] at heq
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have hcop : Nat.Coprime (x + 1) (x ^ 2 + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        have hq1 : q ∣ x + 1 := dvd_trans hqd (Nat.gcd_dvd_left _ _)
        have hq2 : q ∣ x ^ 2 + 1 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
        have hq_two : q ∣ 2 := by
          have hZ : (q : ℤ) ∣ 2 := by
            have h1Z : (q : ℤ) ∣ (x : ℤ) + 1 := by exact_mod_cast hq1
            have h2Z : (q : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by exact_mod_cast hq2
            have : (2 : ℤ) = ((x : ℤ) ^ 2 + 1) - ((x : ℤ) - 1) * ((x : ℤ) + 1) := by ring
            rw [this]; exact dvd_sub h2Z (dvd_mul_of_dvd_right h1Z _)
          exact_mod_cast hZ
        have hq2_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
        subst hq2_eq; omega
      obtain ⟨z, hz⟩ := isSquare_of_mul_coprime_right hcop ⟨y, by rw [← sq, heq]⟩
      have hlo : x < z := by nlinarith
      have hhi : z < x + 1 := by nlinarith
      omega
    · have h2_x1 : 2 ∣ x + 1 := ⟨k + 1, by omega⟩
      have h2_x2 : 2 ∣ x ^ 2 + 1 := ⟨2 * k ^ 2 + 2 * k + 1, by rw [hk]; ring⟩
      obtain ⟨U, hU⟩ := h2_x1
      obtain ⟨V, hV⟩ := h2_x2
      have hcop_UV : Nat.Coprime U V := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        have hqU : q ∣ U := dvd_trans hqd (Nat.gcd_dvd_left _ _)
        have hqV : q ∣ V := dvd_trans hqd (Nat.gcd_dvd_right _ _)
        have hq1 : q ∣ x + 1 := by rw [hU]; exact dvd_mul_of_dvd_right hqU 2
        have hq2 : q ∣ x ^ 2 + 1 := by rw [hV]; exact dvd_mul_of_dvd_right hqV 2
        have hq_two : q ∣ 2 := by
          have hZ : (q : ℤ) ∣ 2 := by
            have h1Z : (q : ℤ) ∣ (x : ℤ) + 1 := by exact_mod_cast hq1
            have h2Z : (q : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by exact_mod_cast hq2
            have : (2 : ℤ) = ((x : ℤ) ^ 2 + 1) - ((x : ℤ) - 1) * ((x : ℤ) + 1) := by ring
            rw [this]; exact dvd_sub h2Z (dvd_mul_of_dvd_right h1Z _)
          exact_mod_cast hZ
        have hq2_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
        subst hq2_eq
        have hV_odd : V = 2 * k ^ 2 + 2 * k + 1 := by nlinarith
        obtain ⟨c, hc⟩ := hqV; omega
      obtain ⟨y', hy'⟩ := even_of_two_dvd_mul_self (a := y) ⟨2 * U * V, by rw [← sq, ← heq, hU, hV]; ring⟩
      have hUV_sq : U * V = y' ^ 2 := by
        have : 4 * (U * V) = 4 * y' ^ 2 := by rw [hy'] at heq; rw [hU, hV] at heq; linarith
        omega
      obtain ⟨b, hb⟩ := isSquare_left_of_mul_coprime hcop_UV ⟨y', by rw [← sq, hUV_sq]⟩
      obtain ⟨a, ha⟩ := isSquare_of_mul_coprime_right hcop_UV ⟨y', by rw [← sq, hUV_sq]⟩
      have hx1_eq : x + 1 = 2 * b ^ 2 := by rw [hU, hb, sq]
      have hx2_eq : x ^ 2 + 1 = 2 * a ^ 2 := by rw [hV, ha, sq]
      have ha_pos : 0 < a := by nlinarith
      have hpell : (x : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2 = -1 := by
        have hZ : (x : ℤ) ^ 2 + 1 = 2 * (a : ℤ) ^ 2 := by exact_mod_cast hx2_eq
        linarith
      obtain ⟨m, hmx, _⟩ := neg_pell2_descent a x ha_pos (by omega) hpell
      rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
      · exfalso
        rw [show 2 * m + 1 = 4 * j + 1 by omega] at hmx
        have hfac := pellH_four_mul_add_one_add_one j
        rw [← hmx, hx1_eq] at hfac
        have hprod_sq : pellH (2 * j) * pellH (2 * j + 1) = b ^ 2 := by
          have : 2 * (pellH (2 * j) * pellH (2 * j + 1)) = 2 * b ^ 2 := by linarith
          omega
        have hH_sq : IsSquare (pellH (2 * j)) :=
          isSquare_left_of_mul_coprime (pellHP_succ_coprime (2 * j)).1 ⟨b, by rw [← sq, hprod_sq]⟩
        by_cases hj0 : j = 0
        · subst hj0; simp [pellH_succ, pellH_zero, pellP_zero] at hmx; omega
        · exact pellH_even_not_isSquare (by omega) hH_sq
      · rw [show 2 * m + 1 = 4 * j + 3 by omega] at hmx
        have hj0 : j = 0 := exp_four_case_three_mod_four hmx hx1_eq
        subst hj0
        have hH3 : pellH 3 = 7 := by decide
        rw [hH3] at hmx
        subst hmx
        exact ⟨rfl, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- **Full Even-Exponent Ljunggren Theorem**:
    For all integers `x > 1` and `k ≥ 2`, `(x^(2k) - 1) / (x - 1) = y^2 ↔ x = 7 ∧ k = 2 ∧ y = 20`. -/
@[ualbf_core_theorem]
theorem ljunggren_even_exp_iff {x k y : ℕ} (hx : 1 < x) (hk : 2 ≤ k) :
    geomSum x (2 * k) = y ^ 2 ↔ x = 7 ∧ k = 2 ∧ y = 20 := by
  constructor
  · intro heq
    have hprod : geomSum x (2 * k) = geomSum x k * (x ^ k + 1) := by
      have hpos : 0 < x - 1 := by omega
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc (x - 1) * geomSum x (2 * k) = x ^ (2 * k) - 1 := geomSum_mul_sub_one (by omega) (2 * k)
        _ = (x ^ k - 1) * (x ^ k + 1) := by
            have h1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
            have h2 : (x ^ k - 1) * (x ^ k + 1) + 1 = x ^ (2 * k) := by
              zify [h1]; rw [show 2 * k = k + k by omega, pow_add]; ring
            omega
        _ = ((x - 1) * geomSum x k) * (x ^ k + 1) := by rw [geomSum_mul_sub_one (by omega) k]
        _ = (x - 1) * (geomSum x k * (x ^ k + 1)) := by ring
    by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨hx7, hy20⟩ := (ljunggren_exp_four_iff hx).mp heq
      exact ⟨hx7, rfl, hy20⟩
    · exfalso
      have hk3 : 3 ≤ k := by omega
      rcases Nat.even_or_odd x with hx_even | hx_odd
      · have hcop : Nat.Coprime (geomSum x k) (x ^ k + 1) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
          have hq1 : q ∣ x ^ k - 1 := by
            rw [← geomSum_mul_sub_one (by omega) k]
            exact dvd_mul_of_dvd_right (dvd_trans hqd (Nat.gcd_dvd_left _ _)) _
          have hq2 : q ∣ x ^ k + 1 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
          have hq_two : q ∣ 2 := by
            have h1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
            have : (x ^ k + 1) - (x ^ k - 1) = 2 := by omega
            rw [← this]; exact Nat.dvd_sub hq2 hq1
          have hq2_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
          subst hq2_eq
          have hxk_even : Even (x ^ k) := Even.pow_of_ne_zero hx_even (by omega)
          obtain ⟨t, ht⟩ := hxk_even; obtain ⟨c, hc⟩ := hq2; omega
        rw [hprod] at heq
        have hsq_left : IsSquare (geomSum x k) := isSquare_left_of_mul_coprime hcop ⟨y, by rw [← sq, heq]⟩
        have hsq_right : IsSquare (x ^ k + 1) := isSquare_of_mul_coprime_right hcop ⟨y, by rw [← sq, heq]⟩
        rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · obtain ⟨z, hz⟩ := hsq_right
          have hxj_eq : x ^ k = (x ^ j) ^ 2 := by
            rw [hj, show j + j = j * 2 by omega, pow_mul]
          have hxj_pos : 1 ≤ x ^ j := Nat.one_le_pow j x (by omega)
          have hlo : x ^ j < z := by nlinarith
          have hhi : z < x ^ j + 1 := by nlinarith
          omega
        · rw [hj] at hsq_left
          have ⟨hx3, _⟩ := (ljunggren_odd_exp_isSquare_iff (by omega) (by omega)).mp hsq_left
          subst hx3; obtain ⟨t, ht⟩ := hx_even; omega
      · rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · have hj2 : 2 ≤ j := by omega
          have hxk_mod4 : x ^ k % 4 = 1 := by
            obtain ⟨t, ht⟩ := hx_odd
            rw [hj, show j + j = 2 * j by omega, pow_mul]
            have h1 : (x ^ 2) % 4 = 1 := by
              rw [ht]
              have h4 : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
              rw [h4]; omega
            rw [Nat.pow_mod, h1, one_pow]; norm_num
          have h2_right : 2 ∣ x ^ k + 1 := by omega
          have h2_left : 2 ∣ geomSum x k := by
            have hodd_sum : Odd (geomSum x k) ↔ Even (k - 1) := by
              have : k = (k - 1) + 1 := by omega
              rw [this]; exact odd_sum_pow_of_odd hx_odd
            rcases Nat.even_or_odd (geomSum x k) with he | ho
            · exact even_iff_two_dvd.mp he
            · exfalso; obtain ⟨t, ht⟩ := hodd_sum.mp ho; omega
          obtain ⟨U, hU⟩ := h2_left
          obtain ⟨V, hV⟩ := h2_right
          have hV_odd : Odd V := ⟨x ^ k / 4, by omega⟩
          have hcop_UV : Nat.Coprime U V := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
            have hqU : q ∣ U := dvd_trans hqd (Nat.gcd_dvd_left _ _)
            have hqV : q ∣ V := dvd_trans hqd (Nat.gcd_dvd_right _ _)
            have hq1 : q ∣ x ^ k - 1 := by
              rw [← geomSum_mul_sub_one (by omega) k, hU]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqU 2) _
            have hq2 : q ∣ x ^ k + 1 := by rw [hV]; exact dvd_mul_of_dvd_right hqV 2
            have hq_two : q ∣ 2 := by
              have h1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
              have : (x ^ k + 1) - (x ^ k - 1) = 2 := by omega
              rw [← this]; exact Nat.dvd_sub hq2 hq1
            have hq2_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
            subst hq2_eq; obtain ⟨t, ht⟩ := hV_odd; obtain ⟨c, hc⟩ := hqV; omega
          rw [hprod, hU, hV] at heq
          obtain ⟨y', hy'⟩ := even_of_two_dvd_mul_self (a := y) ⟨2 * U * V, by rw [← sq, ← heq]; ring⟩
          have hUV_sq : U * V = y' ^ 2 := by rw [hy'] at heq; linarith
          obtain ⟨a, ha⟩ := isSquare_of_mul_coprime_right hcop_UV ⟨y', by rw [← sq, hUV_sq]⟩
          obtain ⟨b, hb⟩ := isSquare_left_of_mul_coprime hcop_UV ⟨y', by rw [← sq, hUV_sq]⟩
          rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · have h4 : (x ^ t) ^ 4 + 1 = 2 * a ^ 2 := by
              have h1 : (x ^ t) ^ 4 = x ^ k := by rw [← pow_mul]; congr 1; omega
              rw [h1, hV, ha, sq]
            have hxt1 : 1 ≤ x ^ t := Nat.one_le_pow t x (by omega)
            have hxt4 : 1 ≤ (x ^ t) ^ 4 := Nat.one_le_pow 4 (x ^ t) hxt1
            have ha1 : 1 ≤ a := by nlinarith
            have hxt_eq1 : x ^ t = 1 := pow_four_add_one_eq_two_sq_imp_one hxt1 ha1 h4
            have hxt_ge2 : 2 ≤ x ^ t := le_trans (by omega : 2 ≤ x) (le_self_pow₀ (by omega) (by omega))
            omega
          · have hprod_j : geomSum x k = geomSum x j * (x ^ j + 1) := by
              have hpos : 0 < x - 1 := by omega
              apply Nat.eq_of_mul_eq_mul_left hpos
              calc (x - 1) * geomSum x k = x ^ k - 1 := geomSum_mul_sub_one (by omega) k
                _ = (x ^ j - 1) * (x ^ j + 1) := by
                    have h1 : 1 ≤ x ^ j := Nat.one_le_pow j x (by omega)
                    have h2 : (x ^ j - 1) * (x ^ j + 1) + 1 = x ^ k := by
                      zify [h1]; rw [hj, pow_add]; ring
                    omega
                _ = ((x - 1) * geomSum x j) * (x ^ j + 1) := by rw [geomSum_mul_sub_one (by omega) j]
                _ = (x - 1) * (geomSum x j * (x ^ j + 1)) := by ring
            have hGj_odd : Odd (geomSum x j) := by
              rw [ht]; exact (odd_sum_pow_of_odd hx_odd).mpr ⟨t, by omega⟩
            have hxj1_even : 2 ∣ x ^ j + 1 := by
              have h1 : Odd (x ^ j) := hx_odd.pow
              obtain ⟨c, hc⟩ := h1; exact ⟨c + 1, by omega⟩
            obtain ⟨W, hW⟩ := hxj1_even
            have hGW_eq : geomSum x j * W = b ^ 2 := by
              have : 2 * (geomSum x j * W) = 2 * b ^ 2 := by
                calc 2 * (geomSum x j * W) = geomSum x j * (2 * W) := by ring
                  _ = geomSum x k := by rw [← hW, ← hprod_j]
                  _ = 2 * U := hU
                  _ = 2 * b ^ 2 := by rw [hb, sq]
              omega
            have hcop_GW : Nat.Coprime (geomSum x j) W := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne
              obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
              have hq1 : q ∣ x ^ j - 1 := by
                rw [← geomSum_mul_sub_one (by omega) j]
                exact dvd_mul_of_dvd_right (dvd_trans hqd (Nat.gcd_dvd_left _ _)) _
              have hq2 : q ∣ x ^ j + 1 := by
                rw [hW]; exact dvd_mul_of_dvd_right (dvd_trans hqd (Nat.gcd_dvd_right _ _)) 2
              have hq_two : q ∣ 2 := by
                have h1 : 1 ≤ x ^ j := Nat.one_le_pow j x (by omega)
                have : (x ^ j + 1) - (x ^ j - 1) = 2 := by omega
                rw [← this]; exact Nat.dvd_sub hq2 hq1
              have hq2_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
              subst hq2_eq
              obtain ⟨c, hc⟩ := hGj_odd; obtain ⟨d, hd⟩ := dvd_trans hqd (Nat.gcd_dvd_left _ _); omega
            have hGj_sq : IsSquare (geomSum x j) :=
              isSquare_left_of_mul_coprime hcop_GW ⟨b, by rw [← sq, hGW_eq]⟩
            rw [ht] at hGj_sq
            have ⟨hx3, ht2⟩ := (ljunggren_odd_exp_isSquare_iff (by omega) (by omega)).mp hGj_sq
            subst hx3; subst ht2
            have hW_sq : IsSquare W := isSquare_of_mul_coprime_right hcop_GW ⟨b, by rw [← sq, hGW_eq]⟩
            have hW122 : W = 122 := by rw [ht] at hW; omega
            rw [hW122] at hW_sq
            obtain ⟨z, hz⟩ := hW_sq
            have hlo : z ≤ 11 := by nlinarith
            have hhi : 12 ≤ z := by nlinarith
            omega
        · have hGk_odd : Odd (geomSum x k) := by
            rw [hj]; exact (odd_sum_pow_of_odd hx_odd).mpr ⟨j, by omega⟩
          have hcop : Nat.Coprime (geomSum x k) (x ^ k + 1) := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
            have hq1 : q ∣ x ^ k - 1 := by
              rw [← geomSum_mul_sub_one (by omega) k]
              exact dvd_mul_of_dvd_right (dvd_trans hqd (Nat.gcd_dvd_left _ _)) _
            have hq2 : q ∣ x ^ k + 1 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
            have hq_two : q ∣ 2 := by
              have h1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
              have : (x ^ k + 1) - (x ^ k - 1) = 2 := by omega
              rw [← this]; exact Nat.dvd_sub hq2 hq1
            have hq2_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
            subst hq2_eq
            obtain ⟨c, hc⟩ := hGk_odd; obtain ⟨d, hd⟩ := dvd_trans hqd (Nat.gcd_dvd_left _ _); omega
          rw [hprod] at heq
          have hsq_left : IsSquare (geomSum x k) := isSquare_left_of_mul_coprime hcop ⟨y, by rw [← sq, heq]⟩
          have hsq_right : IsSquare (x ^ k + 1) := isSquare_of_mul_coprime_right hcop ⟨y, by rw [← sq, heq]⟩
          rw [hj] at hsq_left
          have ⟨hx3, hj2⟩ := (ljunggren_odd_exp_isSquare_iff (by omega) (by omega)).mp hsq_left
          subst hx3; subst hj2
          rw [hj] at hsq_right
          obtain ⟨z, hz⟩ := hsq_right
          norm_num at hz
          have hlo : z ≤ 15 := by nlinarith
          have hhi : 16 ≤ z := by nlinarith
          omega
  · rintro ⟨rfl, rfl, rfl⟩; decide

/-- **Full General Ljunggren Theorem (1943)**:
    For every integer `x > 1` and every exponent `n ≥ 3`,
    `(x^n - 1) / (x - 1) = y^2 ↔ (x = 3 ∧ n = 5 ∧ y = 11) ∨ (x = 7 ∧ n = 4 ∧ y = 20)`. -/
@[ualbf_core_theorem]
theorem ljunggren_general_iff {x n y : ℕ} (hx : 1 < x) (hn : 3 ≤ n) :
    (x ^ n - 1) / (x - 1) = y ^ 2 ↔ (x = 3 ∧ n = 5 ∧ y = 11) ∨ (x = 7 ∧ n = 4 ∧ y = 20) := by
  rw [← geomSum_eq_div (by omega : 2 ≤ x) n]
  constructor
  · intro heq
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨a, ha⟩
    · rw [show n = 2 * k by omega] at heq
      obtain ⟨rfl, rfl, rfl⟩ := (ljunggren_even_exp_iff hx (by omega)).mp heq
      exact Or.inr ⟨rfl, by omega, rfl⟩
    · rw [ha] at heq
      have ha1 : 1 ≤ a := by omega
      have hx2 : 2 ≤ x := by omega
      obtain ⟨rfl, rfl⟩ := (ljunggren_odd_exp_isSquare_iff hx2 ha1).mp ⟨y, by rw [heq, sq]⟩
      have h121 : geomSum 3 (2 * 2 + 1) = 121 := by decide
      rw [h121] at heq
      exact Or.inl ⟨rfl, by omega, by nlinarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end NumberTheory.Ljunggren
