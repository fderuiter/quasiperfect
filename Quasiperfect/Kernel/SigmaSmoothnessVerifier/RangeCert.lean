import NumberTheory.Attributes
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck
/-!
# Full `B = 281` Per-Bucket Small-Prime Certificate Verifier

Combines the parameterized odd-tree range soundness theorem (`checkOddTree_sound`)
across the three `B = 281` bucket tiers:
- `[3, 65539)` for all 12 buckets `r ∈ R281`
- `[65539, 262147)` for the 7 buckets `r ∈ R281_mid`
- `[262147, 1048579)` for the 3 dense buckets `r ∈ R281_high`

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open UALBF.QPN.SigmaSmoothness281

private lemma R281_mid_sub : ∀ r ∈ R281_mid, r ∈ R281 := by decide
private lemma R281_high_sub : ∀ r ∈ R281_high, r ∈ R281 := by decide

private lemma mem_R281_mid_of_pcut {r : ℕ} (hr : r ∈ R281) (hge : 65539 < P_cut_281 r) :
    r ∈ R281_mid := by
  have hdec : ∀ x ∈ R281, 65539 < P_cut_281 x → x ∈ R281_mid := by decide
  exact hdec r hr hge

private lemma mem_R281_high_of_pcut {r : ℕ} (hr : r ∈ R281) (hge : 262147 < P_cut_281 r) :
    r ∈ R281_high := by
  have hdec : ∀ x ∈ R281, 262147 < P_cut_281 x → x ∈ R281_high := by decide
  exact hdec r hr hge

private lemma pcut_le_1048579 {r : ℕ} (hr : r ∈ R281) : P_cut_281 r ≤ 1048579 := by
  have hdec : ∀ x ∈ R281, P_cut_281 x ≤ 1048579 := by decide
  exact hdec r hr

/-- Exhaustive pure-kernel small-prime classification below per-bucket cutoffs `P_cut_281 r`,
    parameterized by the verified odd-tree certificates covering `[3, 65539)` (12 buckets),
    `[65539, 262147)` (7 buckets), and `[262147, 1048579)` (3 buckets). -/
theorem sigma_smoothness_281_small_primes_of_cert
    (h_t1_small :
      (checkOddCandidate R281 3 &&
       checkOddCandidate R281 5 &&
       checkOddCandidate R281 7 &&
       checkOddCandidate R281 11 &&
       checkOddCandidate R281 13) = true)
    (h_t1_hi0 : checkOddTree R281 17 11 = true)
    (h_t1_rest1 : checkOddTree R281 4099 11 = true)
    (h_t1_rest2 : checkOddTree R281 8195 12 = true)
    (h_t1_rest3 : checkOddTree R281 16387 13 = true)
    (h_t1_rest4 : checkOddTree R281 32771 14 = true)
    (h_t2a : checkOddTree R281_mid 65539 15 = true)
    (h_t2b : checkOddTree R281_mid 131075 16 = true)
    (h_t3a : checkOddTree R281_high 262147 17 = true)
    (h_t3b : checkOddTree R281_high 524291 18 = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_281 r)
    (hr : r ∈ R281)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases hp.odd_of_ne_two hne2 with ⟨m, hm⟩
    omega
  have hp_le_max : p < 1048579 := lt_of_lt_of_le hp_lt (pcut_le_1048579 hr)
  by_cases h1 : p < 65539
  · have hcand : checkOddCandidate R281 p = true := by
      by_cases hlt17 : p < 17
      · simp only [Bool.and_eq_true] at h_t1_small
        rcases h_t1_small with ⟨⟨⟨⟨h3, h5⟩, h7⟩, h11⟩, h13⟩
        interval_cases p
        · exact h3
        · exact absurd hp (by decide)
        · exact h5
        · exact absurd hp (by decide)
        · exact h7
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact h11
        · exact absurd hp (by decide)
        · exact h13
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      · by_cases h4099 : p < 4099
        · set k := (p - 17) / 2
          have hk_lt : k < 2 ^ 11 := by omega
          have hp_eq : 17 + 2 * k = p := by omega
          rw [← hp_eq]; exact checkOddTree_sound h_t1_hi0 hk_lt
        · by_cases h8195 : p < 8195
          · set k := (p - 4099) / 2
            have hk_lt : k < 2 ^ 11 := by omega
            have hp_eq : 4099 + 2 * k = p := by omega
            rw [← hp_eq]; exact checkOddTree_sound h_t1_rest1 hk_lt
          · by_cases h16387 : p < 16387
            · set k := (p - 8195) / 2
              have hk_lt : k < 2 ^ 12 := by omega
              have hp_eq : 8195 + 2 * k = p := by omega
              rw [← hp_eq]; exact checkOddTree_sound h_t1_rest2 hk_lt
            · by_cases h32771 : p < 32771
              · set k := (p - 16387) / 2
                have hk_lt : k < 2 ^ 13 := by omega
                have hp_eq : 16387 + 2 * k = p := by omega
                rw [← hp_eq]; exact checkOddTree_sound h_t1_rest3 hk_lt
              · set k := (p - 32771) / 2
                have hk_lt : k < 2 ^ 14 := by omega
                have hp_eq : 32771 + 2 * k = p := by omega
                rw [← hp_eq]; exact checkOddTree_sound h_t1_rest4 hk_lt
    exact checkOddCandidate_sound hp (fun _ h => h) hcand r hr h_smooth
  · by_cases h2a : p < 131075
    · have hr_mid : r ∈ R281_mid := mem_R281_mid_of_pcut hr (by omega)
      set k := (p - 65539) / 2
      have hk_lt : k < 2 ^ 15 := by omega
      have hp_eq : 65539 + 2 * k = p := by omega
      have hcand : checkOddCandidate R281_mid p = true := by
        rw [← hp_eq]
        exact checkOddTree_sound h_t2a hk_lt
      exact checkOddCandidate_sound hp R281_mid_sub hcand r hr_mid h_smooth
    · by_cases h2b : p < 262147
      · have hr_mid : r ∈ R281_mid := mem_R281_mid_of_pcut hr (by omega)
        set k := (p - 131075) / 2
        have hk_lt : k < 2 ^ 16 := by omega
        have hp_eq : 131075 + 2 * k = p := by omega
        have hcand : checkOddCandidate R281_mid p = true := by
          rw [← hp_eq]
          exact checkOddTree_sound h_t2b hk_lt
        exact checkOddCandidate_sound hp R281_mid_sub hcand r hr_mid h_smooth
      · have hr_high : r ∈ R281_high := mem_R281_high_of_pcut hr (by omega)
        by_cases h3a : p < 524291
        · set k := (p - 262147) / 2
          have hk_lt : k < 2 ^ 17 := by omega
          have hp_eq : 262147 + 2 * k = p := by omega
          have hcand : checkOddCandidate R281_high p = true := by
            rw [← hp_eq]
            exact checkOddTree_sound h_t3a hk_lt
          exact checkOddCandidate_sound hp R281_high_sub hcand r hr_high h_smooth
        · set k := (p - 524291) / 2
          have hk_lt : k < 2 ^ 18 := by omega
          have hp_eq : 524291 + 2 * k = p := by omega
          have hcand : checkOddCandidate R281_high p = true := by
            rw [← hp_eq]
            exact checkOddTree_sound h_t3b hk_lt
          exact checkOddCandidate_sound hp R281_high_sub hcand r hr_high h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier
