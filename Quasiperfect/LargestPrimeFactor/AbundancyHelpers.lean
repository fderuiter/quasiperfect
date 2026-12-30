import Quasiperfect.LargestPrimeFactor.ValuationClassification

/-!
# `v_p(N) = 4` Classification and Geometric Tail Helpers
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

lemma v4_classification {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors)
    (hv4 : N.factorization p = 4) :
    let m := p ^ 4 + p ^ 3 + p ^ 2 + p + 1
    let u := m.factorization 11 / 2
    let b := m.factorization 41
    Even (m.factorization 11) ∧ m = 11 ^ (2 * u) * 41 ^ b ∧ p ≠ 7 ∧
      (p ≠ 3 → Odd b ∧ ((b = 1 ∧ 3 ≤ u) ∨ (b = 3 ∧ 1 ≤ u) ∨ 5 ≤ b)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp
  have hsig_dvd : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 ∣ sigma N := by
    have hexact : ExactValuation p (2 * 2) N := by
      have hv4' : N.factorization p = 2 * 2 := by omega
      rw [← hv4']
      exact qpn_exact_val h_qpn hp
    have h := exact_val_sigma_dvd hp_prime hexact
    rwa [show 2 * 2 = 4 by rfl, sigma_prime_pow_four_eq hp_prime] at h
  set m := p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  have hm_ne0 : m ≠ 0 := by positivity
  have hsub : m.primeFactors ⊆ {11, 41} := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m := Nat.dvd_of_mem_primeFactors hq
    have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime (dvd_trans hq_dvd_m hsig_dvd)
    have hnot := not_dvd_pow_four_sum_3_17_19 p
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hnot.1 hq_dvd_m)
    · simp
    · exact False.elim (hnot.2.1 hq_dvd_m)
    · exact False.elim (hnot.2.2 hq_dvd_m)
    · simp
  have hm_eq := eq_mul_pow_of_primeFactors_subset_two hm_ne0 (by decide : (11 : ℕ) ≠ 41) hsub
  have hm_mod8_cases : m % 8 = 1 ∨ m % 8 = 5 := by
    have hred := pow_four_sum_mod p 8
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hp8 with h | h | h | h <;> rw [h] at hred <;> simp [m] at hred ⊢ <;> omega
  have hm_mod8_13 : m % 8 = 1 ∨ m % 8 = 3 := by
    rw [hm_eq, eleven_pow_mul_fortyone_pow_mod_8]
    split_ifs <;> simp
  have hm_mod8 : m % 8 = 1 := by omega
  have hc_even : Even (m.factorization 11) := by
    rw [hm_eq, eleven_pow_mul_fortyone_pow_mod_8] at hm_mod8
    by_contra hnot
    simp [hnot] at hm_mod8
  have hc_eq : m.factorization 11 = 2 * (m.factorization 11 / 2) := by
    rcases hc_even with ⟨k, hk⟩
    omega
  have hm_eq' : m = 11 ^ (2 * (m.factorization 11 / 2)) * 41 ^ (m.factorization 41) := by
    conv_lhs => rw [hm_eq]
    rw [← hc_eq]
  have hp_ne7 : p ≠ 7 := by
    rintro rfl
    have h2801 : 2801 ∣ sigma N := by simpa [m] using hsig_dvd
    have h2801_eq : 2801 = 11 ^ (2 * (m.factorization 11 / 2)) * 41 ^ (m.factorization 41) := by
      simpa [m] using hm_eq'
    have hnot11 : ¬ (11 ∣ 2801) := by decide
    have hnot41 : ¬ (41 ∣ 2801) := by decide
    have hu0 : m.factorization 11 / 2 = 0 := by
      by_contra hne
      have h11 : 11 ∣ 2801 := by
        rw [h2801_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 11 (by omega)) _
      exact hnot11 h11
    have hb0 : m.factorization 41 = 0 := by
      by_contra hne
      have h41 : 41 ∣ 2801 := by
        rw [h2801_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self 41 hne) _
      exact hnot41 h41
    rw [hu0, hb0] at h2801_eq
    norm_num at h2801_eq
  refine ⟨hc_even, hm_eq', hp_ne7, ?_⟩
  intro hp_ne3
  have hb_odd : Odd (m.factorization 41) := by
    rcases Nat.even_or_odd (m.factorization 41) with ⟨k, hk⟩ | hodd
    · exfalso
      have hsq : IsSquare (sigma (p ^ N.factorization p)) := by
        rw [hv4, sigma_prime_pow_four_eq hp_prime]
        refine ⟨11 ^ (m.factorization 11 / 2) * 41 ^ k, ?_⟩
        calc m = 11 ^ (2 * (m.factorization 11 / 2)) * 41 ^ (k + k) := by rw [← hk]; exact hm_eq'
          _ = (11 ^ (m.factorization 11 / 2) * 41 ^ k) *
              (11 ^ (m.factorization 11 / 2) * 41 ^ k) := by ring
      exact hp_ne3 ((qpn_sigma_prime_pow_isSquare_iff h_qpn hp).mp hsq).1
    · exact hodd
  refine ⟨hb_odd, ?_⟩
  set u := m.factorization 11 / 2
  set b := m.factorization 41
  by_cases hb5 : 5 ≤ b
  · exact Or.inr (Or.inr hb5)
  · have hb_cases : b = 1 ∨ b = 3 := by
      rcases hb_odd with ⟨k, hk⟩
      omega
    rcases hb_cases with hb1 | hb3
    · left
      refine ⟨hb1, ?_⟩
      by_contra hlt3
      have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases hu_cases with hu0 | hu1 | hu2
      · rw [hu0, hb1] at hm_eq'
        have h41 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 41 := by simpa [m] using hm_eq'
        exact pow_four_sum_ne_between (a := 2) (by decide) (by decide) h41
      · rw [hu1, hb1] at hm_eq'
        have h4961 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 4961 := by simpa [m] using hm_eq'
        exact pow_four_sum_ne_between (a := 8) (by decide) (by decide) h4961
      · rw [hu2, hb1] at hm_eq'
        have h600281 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 600281 := by simpa [m] using hm_eq'
        exact pow_four_sum_ne_between (a := 27) (by decide) (by decide) h600281
    · right; left
      refine ⟨hb3, ?_⟩
      by_contra hlt1
      have hu0 : u = 0 := by omega
      rw [hu0, hb3] at hm_eq'
      have h68921 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 68921 := by simpa [m] using hm_eq'
      exact pow_four_sum_ne_between (a := 15) (by decide) (by decide) h68921

/-- Multiplicative factorization of `abundancy_index N` over `N.primeFactors`. -/
lemma abundancy_index_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    abundancy_index N =
      ∏ p ∈ N.primeFactors,
        (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) := by
  classical
  have hsigma : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
    have hsub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
        sigma (∏ p ∈ T, p ^ N.factorization p) = ∏ p ∈ T, sigma (p ^ N.factorization p) := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp [sigma]
      | @insert p s hps ih =>
        intro hs_sub
        have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
        have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hcop : Nat.Coprime (p ^ N.factorization p) (∏ q ∈ s, q ^ N.factorization q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          apply Nat.Coprime.pow
          have hq_prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun heq => hps (heq ▸ hq))
        rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs_mem]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop
    have hfull : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
      Nat.prod_factorization_pow_eq_self hN
    conv_lhs => rw [← hfull]
    exact hsub N.primeFactors (Finset.Subset.refl _)
  unfold abundancy_index
  have hN_prod : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
    Nat.prod_factorization_pow_eq_self hN
  rw [Finset.prod_div_distrib, ← Nat.cast_prod]
  have hden : (∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℚ)) = (N : ℚ) := by
    rw [← Nat.cast_prod, hN_prod]
  have hden' : (∏ p ∈ N.primeFactors, (p : ℚ) ^ N.factorization p) = (N : ℚ) := by
    simpa only [Nat.cast_pow] using hden
  rw [hden', hsigma]

/-- For every prime `p` and `v : ℕ`, `σ(p ^ v) / p ^ v ≤ 1 + 1 / (p - 1)`. -/
lemma sigma_pp_div_le_one_add_inv_pred {p v : ℕ} (hp : p.Prime) :
    (sigma (p ^ v) : ℚ) / (p ^ v : ℚ) ≤ 1 + 1 / ((p : ℚ) - 1) := by
  have hp2_nat : 2 ≤ p := hp.two_le
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2_nat
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpv_pos : (0 : ℚ) < (p : ℚ) ^ v := pow_pos hp_pos v
  have hgeom : (sigma (p ^ v) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (v + 1) - 1 := by
    have hnat := nat_geom_sum p (v + 1) (by omega : 1 ≤ p)
    have hsig : sigma (p ^ v) = ∑ i ∈ Finset.range (v + 1), p ^ i := by
      unfold sigma
      exact Nat.sum_divisors_prime_pow hp
    rw [← hsig] at hnat
    have hcast : (((p - 1) * sigma (p ^ v) + 1 : ℕ) : ℚ) = ((p ^ (v + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p)] at hcast
    linarith
  have h1 : (1 : ℚ) + 1 / ((p : ℚ) - 1) = (p : ℚ) / ((p : ℚ) - 1) := by
    field_simp
    ring
  rw [h1, div_le_div_iff₀ hpv_pos hp_sub]
  rw [hgeom, pow_succ]
  linarith

/-- Helper: if `c * r ^ k ≤ p - 1` with `c > 0`, `r > 0`, then
    `1 / (p - 1) ≤ (1 / c) * (1 / r) ^ k` over `ℚ`. -/
lemma inv_pred_le_geom {p c r k : ℕ} (hc : 0 < c) (hr : 0 < r)
    (hle : c * r ^ k + 1 ≤ p) :
    (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (c : ℚ)) * ((1 / (r : ℚ)) ^ k) := by
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hcr_pos : (0 : ℚ) < (c : ℚ) * (r : ℚ) ^ k := mul_pos hc_pos (pow_pos hr_pos k)
  have hle_q : (c : ℚ) * (r : ℚ) ^ k ≤ (p : ℚ) - 1 := by
    have h1 : ((c * r ^ k + 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hle
    push_cast at h1
    linarith
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := lt_of_lt_of_le hcr_pos hle_q
  calc (1 : ℚ) / ((p : ℚ) - 1)
      ≤ 1 / ((c : ℚ) * (r : ℚ) ^ k) := div_le_div_of_nonneg_left zero_le_one hcr_pos hle_q
    _ = (1 / (c : ℚ)) * ((1 / (r : ℚ)) ^ k) := by
      rw [one_div_pow, one_div_mul_one_div]

/-- Helper: two-variable version `c * r₁ ^ k₁ * r₂ ^ k₂ + 1 ≤ p` gives
    `1 / (p - 1) ≤ (1 / c) * ((1 / r₁) ^ k₁ * (1 / r₂) ^ k₂)`. -/
lemma inv_pred_le_geom2 {p c r₁ r₂ k₁ k₂ : ℕ} (hc : 0 < c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hle : c * r₁ ^ k₁ * r₂ ^ k₂ + 1 ≤ p) :
    (1 : ℚ) / ((p : ℚ) - 1) ≤
      (1 / (c : ℚ)) * (((1 / (r₁ : ℚ)) ^ k₁) * ((1 / (r₂ : ℚ)) ^ k₂)) := by
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hr₁_pos : (0 : ℚ) < (r₁ : ℚ) := by exact_mod_cast hr₁
  have hr₂_pos : (0 : ℚ) < (r₂ : ℚ) := by exact_mod_cast hr₂
  have hprod_pos : (0 : ℚ) < (c : ℚ) * (r₁ : ℚ) ^ k₁ * (r₂ : ℚ) ^ k₂ :=
    mul_pos (mul_pos hc_pos (pow_pos hr₁_pos k₁)) (pow_pos hr₂_pos k₂)
  have hle_q : (c : ℚ) * (r₁ : ℚ) ^ k₁ * (r₂ : ℚ) ^ k₂ ≤ (p : ℚ) - 1 := by
    have h1 : ((c * r₁ ^ k₁ * r₂ ^ k₂ + 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hle
    push_cast at h1
    linarith
  calc (1 : ℚ) / ((p : ℚ) - 1)
      ≤ 1 / ((c : ℚ) * (r₁ : ℚ) ^ k₁ * (r₂ : ℚ) ^ k₂) :=
        div_le_div_of_nonneg_left zero_le_one hprod_pos hle_q
    _ = (1 / (c : ℚ)) * (((1 / (r₁ : ℚ)) ^ k₁) * ((1 / (r₂ : ℚ)) ^ k₂)) := by
      rw [one_div_pow, one_div_pow, one_div_mul_one_div, one_div_mul_one_div, mul_assoc]

/-- Strict monotonicity of `x ↦ x ^ 2 + x + 1` on `ℕ`. -/
lemma sq_add_self_add_one_inj {p q : ℕ} (h : p ^ 2 + p + 1 = q ^ 2 + q + 1) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · nlinarith
  · exact heq
  · nlinarith

/-- Strict monotonicity of `x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1` on `ℕ`. -/
lemma pow_four_sum_inj {p q : ℕ}
    (h : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have h2 : p ^ 2 < q ^ 2 := by nlinarith
    have h3 : p ^ 3 < q ^ 3 := by nlinarith
    have h4 : p ^ 4 < q ^ 4 := by nlinarith
    omega
  · exact heq
  · have h2 : q ^ 2 < p ^ 2 := by nlinarith
    have h3 : q ^ 3 < p ^ 3 := by nlinarith
    have h4 : q ^ 4 < p ^ 4 := by nlinarith
    omega

/-- Nonnegative union sum bound: `∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x`. -/
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℚ}
    (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

end UALBF.QPN.LargestPrimeFactor
