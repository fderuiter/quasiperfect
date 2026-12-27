import NumberTheory.Attributes
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck331
/-!
# Full `B = 331` Per-Bucket Small-Prime Certificate Verifier

Combines the parameterized wheel-30 span soundness theorem (`checkWheelSpan331_sound`)
across all five `B = 331` bucket tiers:
- `[3, 210)` for all 45 odd primes `< 210` and all 13 buckets `r ∈ R331`
- `[210, 65539)` (`b ∈ [7, 3079)`) for all 13 buckets `r ∈ R331`
- `[65539, 262147)` (`b ∈ [2184, 10376)`) for the 9 buckets `r ∈ R331_t2`
- `[262147, 1048579)` (`b ∈ [8738, 35362)`) for the 4 buckets `r ∈ R331_t3`
- `[1048579, 4194307)` (`b ∈ [34952, 141448)`) for the 2 buckets `r ∈ R331_t4`
- `[4194307, 8388611)` (`b ∈ [139810, 283170)`) for the single bucket `r ∈ R331_t5`

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open UALBF.QPN.SigmaSmoothness281

private lemma R331_t2_sub : ∀ r ∈ R331_t2, r ∈ R331 := by decide
private lemma R331_t3_sub : ∀ r ∈ R331_t3, r ∈ R331 := by decide
private lemma R331_t4_sub : ∀ r ∈ R331_t4, r ∈ R331 := by decide
private lemma R331_t5_sub : ∀ r ∈ R331_t5, r ∈ R331 := by decide

private lemma mem_R331_t2_of_pcut {r : ℕ} (hr : r ∈ R331) (hge : 65539 < P_cut_331 r) :
    r ∈ R331_t2 := by
  have hdec : ∀ x ∈ R331, 65539 < P_cut_331 x → x ∈ R331_t2 := by decide
  exact hdec r hr hge

private lemma mem_R331_t3_of_pcut {r : ℕ} (hr : r ∈ R331) (hge : 262147 < P_cut_331 r) :
    r ∈ R331_t3 := by
  have hdec : ∀ x ∈ R331, 262147 < P_cut_331 x → x ∈ R331_t3 := by decide
  exact hdec r hr hge

private lemma mem_R331_t4_of_pcut {r : ℕ} (hr : r ∈ R331) (hge : 1048579 < P_cut_331 r) :
    r ∈ R331_t4 := by
  have hdec : ∀ x ∈ R331, 1048579 < P_cut_331 x → x ∈ R331_t4 := by decide
  exact hdec r hr hge

private lemma mem_R331_t5_of_pcut {r : ℕ} (hr : r ∈ R331) (hge : 4194307 < P_cut_331 r) :
    r ∈ R331_t5 := by
  have hdec : ∀ x ∈ R331, 4194307 < P_cut_331 x → x ∈ R331_t5 := by decide
  exact hdec r hr hge

private lemma pcut_331_le_max {r : ℕ} (hr : r ∈ R331) : P_cut_331 r ≤ 8388611 := by
  have hdec : ∀ x ∈ R331, P_cut_331 x ≤ 8388611 := by decide
  exact hdec r hr

set_option maxRecDepth 2000 in
private lemma prime_lt_210_mem_smallOddPrimes210 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hlt : p < 210) : p ∈ smallOddPrimes210 := by
  have hdec : ∀ n < 210, 3 ≤ n → Nat.Prime n → n ∈ smallOddPrimes210 := by decide
  exact hdec p hlt hp3 hp

private lemma span_sound_helper {rs : List ℕ} {lo d n p r : ℕ}
    (hrs_sub : ∀ x ∈ rs, x ∈ R331) (hlo : 7 ≤ lo)
    (hspan : checkWheelSpan331 rs lo d n = true)
    (hp : p.Prime) (hp_ge : 30 * lo ≤ p) (hp_lt : p < 30 * (lo + n * 2 ^ d))
    (hr : r ∈ rs)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  set k := p / 30 - lo
  have hk_lt : k < n * 2 ^ d := by omega
  have hb : p / 30 = lo + k := by omega
  have hblk := checkWheelSpan331_sound hspan hk_lt
  have hcand := checkBlock30_331_sound hp (by omega) hb hblk
  exact checkWheelCand331_sound hp (by omega) hrs_sub hcand r hr h_smooth

/-- Exhaustive pure-kernel small-prime classification below per-bucket cutoffs `P_cut_331 r`,
    parameterized by the verified wheel-30 span certificates across all five `B = 331` tiers. -/
theorem sigma_smoothness_331_small_primes_of_cert
    (h_t1_small : checkPrimeList331 R331 smallOddPrimes210 = true)
    (h_t1_wheel : checkWheelSpan331 R331 7 7 18 = true)
    (h_t2_wheel : checkWheelSpan331 R331_t2 2184 8 26 = true)
    (h_t3_wheel : checkWheelSpan331 R331_t3 8738 10 26 = true)
    (h_t4_wheel : checkWheelSpan331 R331_t4 34952 11 52 = true)
    (h_t5_wheel : checkWheelSpan331 R331_t5 139810 12 35 = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_331 r)
    (hr : r ∈ R331)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  have hp_le_max : p < 8388611 := lt_of_lt_of_le hp_lt (pcut_331_le_max hr)
  by_cases h0 : p < 210
  · have hmem := prime_lt_210_mem_smallOddPrimes210 hp hp_ge h0
    have hrs_ok := checkPrimeList331_sound h_t1_small p hmem
    exact checkPrimeRs331_sound hp (fun _ h => h) hrs_ok r hr h_smooth
  · by_cases h1 : p < 65539
    · exact span_sound_helper (fun _ h => h) (by decide) h_t1_wheel hp (by omega) (by omega) hr h_smooth
    · by_cases h2 : p < 262147
      · exact span_sound_helper R331_t2_sub (by decide) h_t2_wheel hp (by omega) (by omega)
          (mem_R331_t2_of_pcut hr (by omega)) h_smooth
      · by_cases h3 : p < 1048579
        · exact span_sound_helper R331_t3_sub (by decide) h_t3_wheel hp (by omega) (by omega)
            (mem_R331_t3_of_pcut hr (by omega)) h_smooth
        · by_cases h4 : p < 4194307
          · exact span_sound_helper R331_t4_sub (by decide) h_t4_wheel hp (by omega) (by omega)
              (mem_R331_t4_of_pcut hr (by omega)) h_smooth
          · exact span_sound_helper R331_t5_sub (by decide) h_t5_wheel hp (by omega) (by omega)
              (mem_R331_t5_of_pcut hr (by omega)) h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier
