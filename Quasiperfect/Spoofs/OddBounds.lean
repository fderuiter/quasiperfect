import Quasiperfect.Spoofs

/-!
# Signed 3-Factor and Certified 4-Factor Odd-Base Spoof Bounds

Pure-kernel extensions of `Quasiperfect.Spoofs` (minimal-dependency, zero heavy
Mathlib imports, zero `sorry`, zero `native_decide`):
1. `spoof_no_three_factor_odd`: unconditional non-existence of 3-factor odd-base
   quasiperfect spoofs for ALL signed odd bases `b₁, b₂, b₃ : ℤ` (`|b_i| ≥ 3`),
   closing all negative-base sign patterns and the bounded `(3, 3, -m)` window.
2. `spoof_no_four_factor_pos_odd_outer`: unconditional outer-region exclusions
   for 4-factor positive odd-base quasiperfect spoofs (`7 ≤ b₁`, `b₁ = 5 ∧ 7 ≤ b₂`,
   `b₁ = 5 ∧ b₂ = 5 ∧ 9 ≤ b₃`, `b₁ = 5 ∧ b₂ = 5 ∧ b₃ = 7 ∧ 13 ≤ b₄`, and
   `b₁ = 5 ∧ b₂ = 5 ∧ b₃ = 5 ∧ 42 + 1 ≤ b₄`).
3. `checkFourFactorOddBox`, `checkFourFactorOddBox_sound`, and
   `spoof_no_four_factor_pos_odd_box_certified`: pure-kernel reflective `Bool`
   checker, soundness theorem, and `by decide` certificate refuting all 4-factor
   positive odd-base spoofs in the bounded inner box `3 ≤ b₁ ≤ b₂ ≤ b₃ ≤ b₄ ≤ 15`
   with even exponents `2 ≤ e_i ≤ 6`.
-/

namespace UALBF.QPN.Spoofs

/-! ## Negative-Base Monotonicity Helpers -/

private lemma factor_neg_pow_ge_sq {b : ℤ} (hb : b ≤ -3) {e : ℕ} (he_even : Even e) (he2 : 2 ≤ e) :
    b ^ 2 ≤ b ^ e := by
  obtain ⟨k, hk⟩ := he_even
  have hsq : 1 ≤ b ^ 2 := by nlinarith
  have hpow : b ^ e = (b ^ 2) ^ k := by rw [hk, ← two_mul, pow_mul]
  rw [hpow]
  simpa using pow_le_pow_right₀ hsq (by omega : 1 ≤ k)

private lemma factor_neg_lower_bound {b : ℤ} (hb : b ≤ -3) {e : ℕ} (he_even : Even e) (he2 : 2 ≤ e) :
    (-b) * b ^ e ≤ (-b + 1) * spoofFactorSigma b e := by
  have hg := geom_identity b e
  rw [pow_succ'] at hg
  have _hpos := (factor_neg_bounds hb he_even he2).2.2
  nlinarith

private lemma factor_neg_lower_bound_of_ge {b b0 : ℤ} (hb0 : 3 ≤ b0) (hb : b ≤ -b0)
    {e : ℕ} (he_even : Even e) (he2 : 2 ≤ e) :
    b0 * b ^ e ≤ (b0 + 1) * spoofFactorSigma b e := by
  have h1 := factor_neg_lower_bound (b := b) (by omega) he_even he2
  have hpos := (factor_neg_bounds (b := b) (by omega) he_even he2).1
  have hvpos := (factor_neg_bounds (b := b) (by omega) he_even he2).2.2
  have hcross : b0 * (-b + 1) ≤ (b0 + 1) * (-b) := by nlinarith
  nlinarith

private lemma factor_neg_upper_bound_sq {b : ℤ} (hb : b ≤ -3) {e : ℕ} (he_even : Even e) (he2 : 2 ≤ e) :
    b ^ 2 * spoofFactorSigma b e ≤ (b ^ 2 + b + 1) * b ^ e := by
  have hg := geom_identity b e
  rw [pow_succ'] at hg
  have hpow := factor_neg_pow_ge_sq hb he_even he2
  have h1 : (1 - b) * (b ^ 2 * spoofFactorSigma b e) = b ^ 2 * (-b * b ^ e + 1) := by
    have : (1 - b) * spoofFactorSigma b e = -b * b ^ e + 1 := by linarith
    calc (1 - b) * (b ^ 2 * spoofFactorSigma b e)
        = b ^ 2 * ((1 - b) * spoofFactorSigma b e) := by ring
      _ = b ^ 2 * (-b * b ^ e + 1) := by rw [this]
  have h2 : (1 - b) * ((b ^ 2 + b + 1) * b ^ e) = (-b ^ 3 + 1) * b ^ e := by ring
  nlinarith

private lemma factor_neg_upper_bound_of_le {b b0 : ℤ} (hb0 : 3 ≤ b0) (hb_neg : b ≤ -3) (hb : -b0 ≤ b)
    {e : ℕ} (he_even : Even e) (he2 : 2 ≤ e) :
    b0 ^ 2 * spoofFactorSigma b e ≤ (b0 ^ 2 - b0 + 1) * b ^ e := by
  have hsq := factor_neg_upper_bound_sq hb_neg he_even he2
  have hvpos := (factor_neg_bounds hb_neg he_even he2).2.2
  have hmono : b0 ^ 2 * (b ^ 2 + b + 1) ≤ (b0 ^ 2 - b0 + 1) * b ^ 2 := by
    have hdiff : (b0 ^ 2 - b0 + 1) * b ^ 2 - b0 ^ 2 * (b ^ 2 + b + 1) =
        (b0 + b) * (b0 * (-b) - b0 + b) := by ring
    have hfac1 : 0 ≤ b0 + b := by omega
    have hfac2 : 0 ≤ b0 * (-b) - b0 + b := by nlinarith
    nlinarith
  have hmul : b0 ^ 2 * (b ^ 2 * spoofFactorSigma b e) ≤ b0 ^ 2 * ((b ^ 2 + b + 1) * b ^ e) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  nlinarith

/-! ## Signed 3-Factor Odd-Base Spoof Non-Existence -/

private lemma three_factor_3_3_neg_ordered_contra {b₃ : ℤ} {e₁ e₂ e₃ : ℕ}
    (hb₃_neg : b₃ ≤ -3) (hodd₃ : Odd b₃)
    (hev₁ : Even e₁) (hev₂ : Even e₂) (hev₃ : Even e₃)
    (he₁ : 2 ≤ e₁) (he₂ : 2 ≤ e₂) (he₃ : 2 ≤ e₃) (he₁₂ : e₁ ≤ e₂)
    (hsig : spoofFactorSigma 3 e₁ * spoofFactorSigma 3 e₂ * spoofFactorSigma b₃ e₃ =
      2 * ((3 : ℤ) ^ e₁ * 3 ^ e₂ * b₃ ^ e₃) + 1) : False := by
  have ⟨hs₃_pos, _, hv₃_pos⟩ := factor_neg_bounds hb₃_neg hev₃ he₃
  have hs₁_pos := factor_sigma_pos_of_pos (b := 3) (by norm_num) e₁
  have hs₂_pos := factor_sigma_pos_of_pos (b := 3) (by norm_num) e₂
  have hv₁_pos : (0 : ℤ) < 3 ^ e₁ := by positivity
  have hv₂_pos : (0 : ℤ) < 3 ^ e₂ := by positivity
  -- Case 1: -7 ≤ b₃ (i.e. m ≤ 7): (3/2)^2 * (43/49) = 387/196 < 2
  by_cases hm7 : -7 ≤ b₃
  · exact three_factor_upper_contra hs₁_pos hs₂_pos hs₃_pos hv₁_pos hv₂_pos hv₃_pos
      (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt (factor_upper_bound (b0 := 3) (by norm_num) le_rfl e₁))
      (le_of_lt (factor_upper_bound (b0 := 3) (by norm_num) le_rfl e₂))
      (factor_neg_upper_bound_of_le (b0 := 7) (by norm_num) hb₃_neg hm7 hev₃ he₃)
      (by norm_num) hsig
  -- Case 2: b₃ ≤ -25 (i.e. m ≥ 25): (13/9)^2 * (25/26) = 325/162 > 2
  by_cases hm25 : b₃ ≤ -25
  · have hv1_9 : (9 : ℤ) ≤ 3 ^ e₁ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₁)
    have hv2_9 : (9 : ℤ) ≤ 3 ^ e₂ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₂)
    have hv3_625 : (625 : ℤ) ≤ b₃ ^ e₃ :=
      le_trans (by nlinarith : (625 : ℤ) ≤ b₃ ^ 2) (factor_neg_pow_ge_sq hb₃_neg hev₃ he₃)
    have hN : (9 * 9 * 625 : ℤ) ≤ 3 ^ e₁ * 3 ^ e₂ * b₃ ^ e₃ :=
      mul_le_mul (mul_le_mul hv1_9 hv2_9 (by norm_num) (by positivity)) hv3_625 (by norm_num) (by positivity)
    exact three_factor_lower_contra hv₁_pos hv₂_pos hv₃_pos
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (factor_lower_bound (b := 3) (by norm_num) he₁)
      (factor_lower_bound (b := 3) (by norm_num) he₂)
      (factor_neg_lower_bound_of_ge (b0 := 25) (by norm_num) hm25 hev₃ he₃)
      hN (by decide) hsig
  -- Remaining window: -23 ≤ b₃ ≤ -9
  have hm9 : b₃ ≤ -9 := by have := (odd_iff_emod_two b₃).mp hodd₃; omega
  have hm23 : -23 ≤ b₃ := by have := (odd_iff_emod_two b₃).mp hodd₃; omega
  rcases even_cases_two hev₁ he₁ with rfl | he₁4
  · -- e₁ = 2
    by_cases hm11 : -11 ≤ b₃
    · -- m ∈ {9, 11}: (13/9) * (3/2) * (111/121) = 481/242 < 2
      exact three_factor_upper_contra hs₁_pos hs₂_pos hs₃_pos hv₁_pos hv₂_pos hv₃_pos
        (by norm_num) (by norm_num) (by norm_num)
        (by ring_nf; exact le_rfl : (3 : ℤ) ^ 2 * spoofFactorSigma 3 2 ≤ spoofFactorSigma 3 2 * 3 ^ 2)
        (le_of_lt (factor_upper_bound (b0 := 3) (by norm_num) le_rfl e₂))
        (factor_neg_upper_bound_of_le (b0 := 11) (by norm_num) hb₃_neg hm11 hev₃ he₃)
        (by decide) hsig
    · -- m ∈ {13, 15, 17, 19, 21, 23}
      have hm13 : b₃ ≤ -13 := by have := (odd_iff_emod_two b₃).mp hodd₃; omega
      rcases even_cases_two hev₂ he₂ with rfl | he₂4
      · -- e₁ = 2, e₂ = 2: (13/9)^2 * (507/529) < 2
        exact three_factor_upper_contra hs₁_pos hs₂_pos hs₃_pos hv₁_pos hv₂_pos hv₃_pos
          (by norm_num) (by norm_num) (by norm_num)
          (by ring_nf; exact le_rfl : (3 : ℤ) ^ 2 * spoofFactorSigma 3 2 ≤ spoofFactorSigma 3 2 * 3 ^ 2)
          (by ring_nf; exact le_rfl : (3 : ℤ) ^ 2 * spoofFactorSigma 3 2 ≤ spoofFactorSigma 3 2 * 3 ^ 2)
          (factor_neg_upper_bound_of_le (b0 := 23) (by norm_num) hb₃_neg hm23 hev₃ he₃)
          (by decide) hsig
      · -- e₁ = 2, e₂ ≥ 4: (13/9) * (121/81) * (13/14) > 2
        have hv2_81 : (81 : ℤ) ≤ 3 ^ e₂ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₂4)
        have hv3_169 : (169 : ℤ) ≤ b₃ ^ e₃ :=
          le_trans (by nlinarith : (169 : ℤ) ≤ b₃ ^ 2) (factor_neg_pow_ge_sq hb₃_neg hev₃ he₃)
        have hN : (9 * 81 * 169 : ℤ) ≤ 3 ^ 2 * 3 ^ e₂ * b₃ ^ e₃ :=
          mul_le_mul (mul_le_mul (by norm_num) hv2_81 (by norm_num) (by positivity))
            hv3_169 (by norm_num) (by positivity)
        exact three_factor_lower_contra hv₁_pos hv₂_pos hv₃_pos
          (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          (by ring_nf; exact le_rfl : spoofFactorSigma 3 2 * (3 : ℤ) ^ 2 ≤ 3 ^ 2 * spoofFactorSigma 3 2)
          (factor_lower_bound (b := 3) (by norm_num) he₂4)
          (factor_neg_lower_bound_of_ge (b0 := 13) (by norm_num) hm13 hev₃ he₃)
          hN (by decide) hsig
  · -- e₁ ≥ 4 (hence e₂ ≥ 4): (121/81)^2 * (9/10) = 14641/7290 > 2
    have he₂4 : 4 ≤ e₂ := le_trans he₁4 he₁₂
    have hv1_81 : (81 : ℤ) ≤ 3 ^ e₁ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₁4)
    have hv2_81 : (81 : ℤ) ≤ 3 ^ e₂ := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he₂4)
    have hv3_81 : (81 : ℤ) ≤ b₃ ^ e₃ :=
      le_trans (by nlinarith : (81 : ℤ) ≤ b₃ ^ 2) (factor_neg_pow_ge_sq hb₃_neg hev₃ he₃)
    have hN : (81 * 81 * 81 : ℤ) ≤ 3 ^ e₁ * 3 ^ e₂ * b₃ ^ e₃ :=
      mul_le_mul (mul_le_mul hv1_81 hv2_81 (by norm_num) (by positivity)) hv3_81 (by norm_num) (by positivity)
    exact three_factor_lower_contra hv₁_pos hv₂_pos hv₃_pos
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (factor_lower_bound (b := 3) (by norm_num) he₁4)
      (factor_lower_bound (b := 3) (by norm_num) he₂4)
      (factor_neg_lower_bound_of_ge (b0 := 9) (by norm_num) hm9 hev₃ he₃)
      hN (by decide) hsig

private lemma three_factor_one_neg_contra {b₁ b₂ b₃ : ℤ} {e₁ e₂ e₃ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂) (hb₃_neg : b₃ ≤ -3)
    (hodd₁ : Odd b₁) (hodd₂ : Odd b₂) (hodd₃ : Odd b₃)
    (hev₁ : Even e₁) (hev₂ : Even e₂) (hev₃ : Even e₃)
    (he₁ : 2 ≤ e₁) (he₂ : 2 ≤ e₂) (he₃ : 2 ≤ e₃)
    (hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ * spoofFactorSigma b₃ e₃ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃) + 1) : False := by
  have ⟨hs₃_pos, hs₃_lt, hv₃_pos⟩ := factor_neg_bounds hb₃_neg hev₃ he₃
  have hs₁_pos := factor_sigma_pos_of_pos (by omega : 2 ≤ b₁) e₁
  have hs₂_pos := factor_sigma_pos_of_pos (by omega : 2 ≤ b₂) e₂
  have hv₁_pos := pos_pow_pos (by omega : 1 ≤ b₁) e₁
  have hv₂_pos := pos_pow_pos (by omega : 1 ≤ b₂) e₂
  by_cases h5 : 5 ≤ b₁
  · exact three_factor_upper_contra hs₁_pos hs₂_pos hs₃_pos hv₁_pos hv₂_pos hv₃_pos
      (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt (factor_upper_bound (b0 := 5) (by norm_num) h5 e₁))
      (le_of_lt (factor_upper_bound (b0 := 3) (by norm_num) hb₂ e₂))
      (by linarith : 1 * spoofFactorSigma b₃ e₃ ≤ 1 * b₃ ^ e₃)
      (by norm_num) hsig
  by_cases h5' : 5 ≤ b₂
  · exact three_factor_upper_contra hs₁_pos hs₂_pos hs₃_pos hv₁_pos hv₂_pos hv₃_pos
      (by norm_num) (by norm_num) (by norm_num)
      (le_of_lt (factor_upper_bound (b0 := 3) (by norm_num) hb₁ e₁))
      (le_of_lt (factor_upper_bound (b0 := 5) (by norm_num) h5' e₂))
      (by linarith : 1 * spoofFactorSigma b₃ e₃ ≤ 1 * b₃ ^ e₃)
      (by norm_num) hsig
  have hb1_eq : b₁ = 3 := by have := (odd_iff_emod_two b₁).mp hodd₁; omega
  have hb2_eq : b₂ = 3 := by have := (odd_iff_emod_two b₂).mp hodd₂; omega
  subst hb1_eq; subst hb2_eq
  by_cases hord : e₁ ≤ e₂
  · exact three_factor_3_3_neg_ordered_contra hb₃_neg hodd₃ hev₁ hev₂ hev₃ he₁ he₂ he₃ hord hsig
  · exact three_factor_3_3_neg_ordered_contra hb₃_neg hodd₃ hev₂ hev₁ hev₃ he₂ he₁ he₃ (by omega)
      (by linarith)

private lemma three_factor_at_least_two_neg_contra {b₁ b₂ b₃ : ℤ} {e₁ e₂ e₃ : ℕ}
    (hb₁_neg : b₁ ≤ -3) (hb₂_neg : b₂ ≤ -3) (hb₃ : b₃ ≤ -3 ∨ 3 ≤ b₃)
    (hev₁ : Even e₁) (hev₂ : Even e₂) (hev₃ : Even e₃)
    (he₁ : 2 ≤ e₁) (he₂ : 2 ≤ e₂) (he₃ : 2 ≤ e₃)
    (hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ * spoofFactorSigma b₃ e₃ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃) + 1) : False := by
  have ⟨hs₁_pos, hs₁_lt, hv₁_pos⟩ := factor_neg_bounds hb₁_neg hev₁ he₁
  have ⟨hs₂_pos, hs₂_lt, hv₂_pos⟩ := factor_neg_bounds hb₂_neg hev₂ he₂
  have h3 : 2 * spoofFactorSigma b₃ e₃ ≤ 3 * b₃ ^ e₃ ∧ 0 < spoofFactorSigma b₃ e₃ ∧ 0 < b₃ ^ e₃ := by
    rcases hb₃ with hneg | hpos
    · have ⟨a, b, c⟩ := factor_neg_bounds hneg hev₃ he₃; exact ⟨by linarith, a, c⟩
    · exact ⟨by linarith [factor_upper_bound (b0 := 3) (by norm_num) hpos e₃],
             factor_sigma_pos_of_pos (by omega) e₃, pos_pow_pos (by omega) e₃⟩
  exact three_factor_upper_contra (d₁ := 1) (n₁ := 1) (d₂ := 1) (n₂ := 1)
    hs₁_pos hs₂_pos h3.2.1 hv₁_pos hv₂_pos h3.2.2
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) h3.1 (by norm_num) hsig

private lemma spoof_perm3 {a b c : ℤ × ℕ} (h : IsQuasiperfectSpoof [a, b, c]) :
    IsQuasiperfectSpoof [a, c, b] ∧ IsQuasiperfectSpoof [b, a, c] := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p hp; apply h.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto
  · have := h.2.1; simp only [spoofVal, mul_one] at this ⊢; linarith
  · have := h.2.2; simp only [spoofSigma, spoofVal, mul_one] at this ⊢; linarith
  · intro p hp; apply h.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto
  · have := h.2.1; simp only [spoofVal, mul_one] at this ⊢; linarith
  · have := h.2.2; simp only [spoofSigma, spoofVal, mul_one] at this ⊢; linarith

private lemma three_factor_pos_unordered_contra {b₁ b₂ b₃ : ℤ} {e₁ e₂ e₃ : ℕ}
    (hodd₁ : Odd b₁) (hodd₂ : Odd b₂) (hodd₃ : Odd b₃)
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂) (hb₃ : 3 ≤ b₃)
    (h_spoof : IsQuasiperfectSpoof [(b₁, e₁), (b₂, e₂), (b₃, e₃)]) : False := by
  by_cases h12 : b₁ ≤ b₂
  · by_cases h23 : b₂ ≤ b₃
    · exact spoof_no_three_factor_pos_odd b₁ b₂ b₃ e₁ e₂ e₃ hodd₁ hodd₂ hodd₃ hb₁ h12 h23 h_spoof
    · by_cases h13 : b₁ ≤ b₃
      · exact spoof_no_three_factor_pos_odd b₁ b₃ b₂ e₁ e₃ e₂ hodd₁ hodd₃ hodd₂ hb₁ h13 (by omega)
          (spoof_perm3 h_spoof).1
      · exact spoof_no_three_factor_pos_odd b₃ b₁ b₂ e₃ e₁ e₂ hodd₃ hodd₁ hodd₂ hb₃ (by omega) h12
          (spoof_perm3 (spoof_perm3 h_spoof).1).2
  · have h_swap := (spoof_perm3 h_spoof).2
    by_cases h13 : b₁ ≤ b₃
    · exact spoof_no_three_factor_pos_odd b₂ b₁ b₃ e₂ e₁ e₃ hodd₂ hodd₁ hodd₃ hb₂ (by omega) h13 h_swap
    · by_cases h23 : b₂ ≤ b₃
      · exact spoof_no_three_factor_pos_odd b₂ b₃ b₁ e₂ e₃ e₁ hodd₂ hodd₃ hodd₁ hb₂ h23 (by omega)
          (spoof_perm3 h_swap).1
      · exact spoof_no_three_factor_pos_odd b₃ b₂ b₁ e₃ e₂ e₁ hodd₃ hodd₂ hodd₁ hb₃ (by omega) (by omega)
          (spoof_perm3 (spoof_perm3 h_swap).1).2

/-- Unconditional non-existence of 3-factor odd-base quasiperfect spoofs for all
    signed odd bases `b₁, b₂, b₃ : ℤ` (`|b_i| ≥ 3`, arbitrary order and signs),
    generalizing `spoof_no_three_factor_pos_odd` across all sign patterns and the
    bounded `(3, 3, -m)` window. -/
@[ualbf_core_theorem]
theorem spoof_no_three_factor_odd (b₁ b₂ b₃ : ℤ) (e₁ e₂ e₃ : ℕ)
    (hodd₁ : Odd b₁) (hodd₂ : Odd b₂) (hodd₃ : Odd b₃)
    (h_spoof : IsQuasiperfectSpoof [(b₁, e₁), (b₂, e₂), (b₃, e₃)]) : False := by
  have hall_odd : ∀ p ∈ ([(b₁, e₁), (b₂, e₂), (b₃, e₃)] : GeneralizedFactorization), Odd p.1 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hall_even := spoof_odd_all_even_exp h_spoof hall_odd
  have hev₁ := hall_even (b₁, e₁) (by simp); have hev₂ := hall_even (b₂, e₂) (by simp)
  have hev₃ := hall_even (b₃, e₃) (by simp)
  have h1 := h_spoof.1 (b₁, e₁) (by simp); have h2 := h_spoof.1 (b₂, e₂) (by simp)
  have h3 := h_spoof.1 (b₃, e₃) (by simp)
  have he₁ := even_ge_two hev₁ h1.2; have he₂ := even_ge_two hev₂ h2.2
  have he₃ := even_ge_two hev₃ h3.2
  have hb₁ := odd_abs_ge_three hodd₁ h1.1; have hb₂ := odd_abs_ge_three hodd₂ h2.1
  have hb₃ := odd_abs_ge_three hodd₃ h3.1
  have hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ * spoofFactorSigma b₃ e₃ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃) + 1 := by
    have h := h_spoof.2.2; simp only [spoofSigma, spoofVal, mul_one] at h; linarith
  rcases hb₁ with hb₁_neg | hb₁_pos
  · rcases hb₂ with hb₂_neg | hb₂_pos
    · exact three_factor_at_least_two_neg_contra hb₁_neg hb₂_neg hb₃ hev₁ hev₂ hev₃ he₁ he₂ he₃ hsig
    · rcases hb₃ with hb₃_neg | hb₃_pos
      · exact three_factor_at_least_two_neg_contra hb₁_neg hb₃_neg (Or.inr hb₂_pos)
          hev₁ hev₃ hev₂ he₁ he₃ he₂ (by linarith)
      · exact three_factor_one_neg_contra hb₂_pos hb₃_pos hb₁_neg hodd₂ hodd₃ hodd₁
          hev₂ hev₃ hev₁ he₂ he₃ he₁ (by linarith)
  · rcases hb₂ with hb₂_neg | hb₂_pos
    · rcases hb₃ with hb₃_neg | hb₃_pos
      · exact three_factor_at_least_two_neg_contra hb₂_neg hb₃_neg (Or.inr hb₁_pos)
          hev₂ hev₃ hev₁ he₂ he₃ he₁ (by linarith)
      · exact three_factor_one_neg_contra hb₁_pos hb₃_pos hb₂_neg hodd₁ hodd₃ hodd₂
          hev₁ hev₃ hev₂ he₁ he₃ he₂ (by linarith)
    · rcases hb₃ with hb₃_neg | hb₃_pos
      · exact three_factor_one_neg_contra hb₁_pos hb₂_pos hb₃_neg hodd₁ hodd₂ hodd₃
          hev₁ hev₂ hev₃ he₁ he₂ he₃ hsig
      · exact three_factor_pos_unordered_contra hodd₁ hodd₂ hodd₃ hb₁_pos hb₂_pos hb₃_pos h_spoof

/-! ## Unconditional 4-Factor Positive Odd-Base Outer-Region Exclusions -/

private lemma four_factor_outer_upper (c₁ c₂ c₃ c₄ : ℤ) {b₁ b₂ b₃ b₄ : ℤ} {e₁ e₂ e₃ e₄ : ℕ}
    (hc₁ : 2 ≤ c₁) (hc₂ : 2 ≤ c₂) (hc₃ : 2 ≤ c₃) (hc₄ : 2 ≤ c₄)
    (h₁ : c₁ ≤ b₁) (h₂ : c₂ ≤ b₂) (h₃ : c₃ ≤ b₃) (h₄ : c₄ ≤ b₄)
    (hnum : c₁ * c₂ * c₃ * c₄ ≤ 2 * ((c₁ - 1) * (c₂ - 1) * (c₃ - 1) * (c₄ - 1)))
    (hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ *
        spoofFactorSigma b₃ e₃ * spoofFactorSigma b₄ e₄ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ * b₄ ^ e₄) + 1) : False := by
  have hs₁ := factor_sigma_pos_of_pos (by omega : 2 ≤ b₁) e₁
  have hs₂ := factor_sigma_pos_of_pos (by omega : 2 ≤ b₂) e₂
  have hs₃ := factor_sigma_pos_of_pos (by omega : 2 ≤ b₃) e₃
  have hs₄ := factor_sigma_pos_of_pos (by omega : 2 ≤ b₄) e₄
  have hv₁ := pos_pow_pos (by omega : 1 ≤ b₁) e₁
  have hv₂ := pos_pow_pos (by omega : 1 ≤ b₂) e₂
  have hv₃ := pos_pow_pos (by omega : 1 ≤ b₃) e₃
  have hv₄ := pos_pow_pos (by omega : 1 ≤ b₄) e₄
  have hu₁ := le_of_lt (factor_upper_bound hc₁ h₁ e₁)
  have hu₂ := le_of_lt (factor_upper_bound hc₂ h₂ e₂)
  have hu₃ := le_of_lt (factor_upper_bound hc₃ h₃ e₃)
  have hu₄ := le_of_lt (factor_upper_bound hc₄ h₄ e₄)
  have hd₁ : 0 < c₁ - 1 := by omega
  have hd₂ : 0 < c₂ - 1 := by omega
  have hd₃ : 0 < c₃ - 1 := by omega
  have hd₄ : 0 < c₄ - 1 := by omega
  have h12 := mul_le_mul hu₁ hu₂ (by positivity) (by linarith [mul_pos hd₁ hs₁])
  have h34 := mul_le_mul hu₃ hu₄ (by positivity) (by linarith [mul_pos hd₃ hs₃])
  have h1234 := mul_le_mul h12 h34 (by positivity)
    (by nlinarith [mul_pos hd₁ hs₁, mul_pos hd₂ hs₂])
  have hrew1 : ((c₁ - 1) * spoofFactorSigma b₁ e₁ * ((c₂ - 1) * spoofFactorSigma b₂ e₂)) *
      ((c₃ - 1) * spoofFactorSigma b₃ e₃ * ((c₄ - 1) * spoofFactorSigma b₄ e₄)) =
      ((c₁ - 1) * (c₂ - 1) * (c₃ - 1) * (c₄ - 1)) *
      (spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ *
        spoofFactorSigma b₃ e₃ * spoofFactorSigma b₄ e₄) := by ring
  have hrew2 : (c₁ * b₁ ^ e₁ * (c₂ * b₂ ^ e₂)) * (c₃ * b₃ ^ e₃ * (c₄ * b₄ ^ e₄)) =
      (c₁ * c₂ * c₃ * c₄) * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ * b₄ ^ e₄) := by ring
  rw [hrew1, hrew2, hsig] at h1234
  have hposN : 0 < b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ * b₄ ^ e₄ := by positivity
  have hposD : 0 < (c₁ - 1) * (c₂ - 1) * (c₃ - 1) * (c₄ - 1) := by positivity
  nlinarith

/-- Unconditional outer-region exclusion for 4-factor positive odd-base quasiperfect
    spoofs (`3 ≤ b₁ ≤ b₂ ≤ b₃ ≤ b₄`): excludes `7 ≤ b₁`, `b₁ = 5 ∧ 7 ≤ b₂`,
    `b₁ = 5 ∧ b₂ = 5 ∧ 9 ≤ b₃`, `b₁ = 5 ∧ b₂ = 5 ∧ b₃ = 7 ∧ 13 ≤ b₄`, and
    `b₁ = 5 ∧ b₂ = 5 ∧ b₃ = 5 ∧ 42 + 1 ≤ b₄`. -/
@[ualbf_core_theorem]
theorem spoof_no_four_factor_pos_odd_outer (b₁ b₂ b₃ b₄ : ℤ) (e₁ e₂ e₃ e₄ : ℕ)
    (hb₁ : 3 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂₃ : b₂ ≤ b₃) (hb₃₄ : b₃ ≤ b₄)
    (h_outer : 7 ≤ b₁ ∨ (b₁ = 5 ∧ 7 ≤ b₂) ∨ (b₁ = 5 ∧ b₂ = 5 ∧ 9 ≤ b₃) ∨
      (b₁ = 5 ∧ b₂ = 5 ∧ b₃ = 7 ∧ 13 ≤ b₄) ∨
      (b₁ = 5 ∧ b₂ = 5 ∧ b₃ = 5 ∧ (42 + 1) ≤ b₄))
    (h_spoof : IsQuasiperfectSpoof [(b₁, e₁), (b₂, e₂), (b₃, e₃), (b₄, e₄)]) : False := by
  have hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ *
      spoofFactorSigma b₃ e₃ * spoofFactorSigma b₄ e₄ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ * b₄ ^ e₄) + 1 := by
    have h := h_spoof.2.2; simp only [spoofSigma, spoofVal, mul_one] at h; linarith
  rcases h_outer with h7 | ⟨rfl, h7⟩ | ⟨rfl, rfl, h9⟩ | ⟨rfl, rfl, rfl, h13⟩ | ⟨rfl, rfl, rfl, h43⟩
  · exact four_factor_outer_upper 7 7 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h7 (by omega) (by omega) (by omega) (by norm_num) hsig
  · exact four_factor_outer_upper 5 7 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h7 (by omega) (by omega) (by norm_num) hsig
  · exact four_factor_outer_upper 5 5 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h9 (by omega) (by norm_num) hsig
  · exact four_factor_outer_upper 5 5 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h13 (by norm_num) hsig
  · exact four_factor_outer_upper 5 5 5 (42 + 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl le_rfl le_rfl h43 (by norm_num) hsig

/-! ## Pure-Kernel Reflective Checker for Bounded 4-Factor Odd Inner Boxes -/

/-- Decidable check that a single 4-factor configuration is not a quasiperfect spoof. -/
def checkFourFactorTuple (b₁ b₂ b₃ b₄ : ℤ) (e₁ e₂ e₃ e₄ : ℕ) : Bool :=
  spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ *
    spoofFactorSigma b₃ e₃ * spoofFactorSigma b₄ e₄ !=
  2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ * b₄ ^ e₄) + 1

/-- Pure-kernel `Bool` checker over all ordered 4-tuples of odd bases
    `b₁ ≤ b₂ ≤ b₃ ≤ b₄` drawn from `bases` and exponents drawn from `exps`. -/
def checkFourFactorOddBox (bases : List ℤ) (exps : List ℕ) : Bool :=
  bases.all fun b₁ =>
    bases.all fun b₂ =>
      if b₁ ≤ b₂ then
        bases.all fun b₃ =>
          if b₂ ≤ b₃ then
            bases.all fun b₄ =>
              if b₃ ≤ b₄ then
                exps.all fun e₁ =>
                  exps.all fun e₂ =>
                    exps.all fun e₃ =>
                      exps.all fun e₄ =>
                        checkFourFactorTuple b₁ b₂ b₃ b₄ e₁ e₂ e₃ e₄
              else true
          else true
      else true

/-- Soundness of `checkFourFactorOddBox`: if the reflective checker returns `true`,
    then no ordered 4-tuple from `bases` with exponents in `exps` is a quasiperfect spoof. -/
@[ualbf_core_theorem]
theorem checkFourFactorOddBox_sound {bases : List ℤ} {exps : List ℕ}
    (h_ok : checkFourFactorOddBox bases exps = true)
    {b₁ b₂ b₃ b₄ : ℤ} {e₁ e₂ e₃ e₄ : ℕ}
    (hb₁ : b₁ ∈ bases) (hb₂ : b₂ ∈ bases) (hb₃ : b₃ ∈ bases) (hb₄ : b₄ ∈ bases)
    (hb₁₂ : b₁ ≤ b₂) (hb₂₃ : b₂ ≤ b₃) (hb₃₄ : b₃ ≤ b₄)
    (he₁ : e₁ ∈ exps) (he₂ : e₂ ∈ exps) (he₃ : e₃ ∈ exps) (he₄ : e₄ ∈ exps) :
    ¬ IsQuasiperfectSpoof [(b₁, e₁), (b₂, e₂), (b₃, e₃), (b₄, e₄)] := by
  intro h_spoof
  unfold checkFourFactorOddBox at h_ok
  have h1 := List.all_eq_true.mp h_ok b₁ hb₁
  have h2 := List.all_eq_true.mp h1 b₂ hb₂
  rw [if_pos hb₁₂] at h2
  have h3 := List.all_eq_true.mp h2 b₃ hb₃
  rw [if_pos hb₂₃] at h3
  have h4 := List.all_eq_true.mp h3 b₄ hb₄
  rw [if_pos hb₃₄] at h4
  have he1 := List.all_eq_true.mp h4 e₁ he₁
  have he2 := List.all_eq_true.mp he1 e₂ he₂
  have he3 := List.all_eq_true.mp he2 e₃ he₃
  have he4 := List.all_eq_true.mp he3 e₄ he₄
  unfold checkFourFactorTuple at he4
  have hne : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ *
      spoofFactorSigma b₃ e₃ * spoofFactorSigma b₄ e₄ ≠
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ * b₄ ^ e₄) + 1 := by
    simpa [bne_iff_ne] using he4
  have hsig : spoofFactorSigma b₁ e₁ * spoofFactorSigma b₂ e₂ *
      spoofFactorSigma b₃ e₃ * spoofFactorSigma b₄ e₄ =
      2 * (b₁ ^ e₁ * b₂ ^ e₂ * b₃ ^ e₃ * b₄ ^ e₄) + 1 := by
    have h := h_spoof.2.2; simp only [spoofSigma, spoofVal, mul_one] at h; linarith
  exact hne hsig

/-- Certified bounded inner-box exclusion for 4-factor positive odd-base spoofs:
    no ordered odd quadruple `b₁ ≤ b₂ ≤ b₃ ≤ b₄` in `{3, 5, 7, 9, 11, 13, 15}`
    with even exponents in `{2, 4, 6}` forms a quasiperfect spoof.
    Verified purely by kernel `decide` via `checkFourFactorOddBox_sound`. -/
@[ualbf_core_theorem]
theorem spoof_no_four_factor_pos_odd_box_certified
    {b₁ b₂ b₃ b₄ : ℤ} {e₁ e₂ e₃ e₄ : ℕ}
    (hb₁ : b₁ ∈ ([3, 5, 7, 9, 11, 13, 15] : List ℤ))
    (hb₂ : b₂ ∈ ([3, 5, 7, 9, 11, 13, 15] : List ℤ))
    (hb₃ : b₃ ∈ ([3, 5, 7, 9, 11, 13, 15] : List ℤ))
    (hb₄ : b₄ ∈ ([3, 5, 7, 9, 11, 13, 15] : List ℤ))
    (hb₁₂ : b₁ ≤ b₂) (hb₂₃ : b₂ ≤ b₃) (hb₃₄ : b₃ ≤ b₄)
    (he₁ : e₁ ∈ ([2, 4, 6] : List ℕ)) (he₂ : e₂ ∈ ([2, 4, 6] : List ℕ))
    (he₃ : e₃ ∈ ([2, 4, 6] : List ℕ)) (he₄ : e₄ ∈ ([2, 4, 6] : List ℕ)) :
    ¬ IsQuasiperfectSpoof [(b₁, e₁), (b₂, e₂), (b₃, e₃), (b₄, e₄)] :=
  checkFourFactorOddBox_sound (by decide) hb₁ hb₂ hb₃ hb₄ hb₁₂ hb₂₃ hb₃₄ he₁ he₂ he₃ he₄

end UALBF.QPN.Spoofs
