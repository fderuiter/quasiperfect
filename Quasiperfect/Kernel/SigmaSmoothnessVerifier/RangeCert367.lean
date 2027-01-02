import NumberTheory.Attributes
import Quasiperfect.Kernel.SigmaSmoothnessVerifier.StripAndCheck367
/-!
# Full `B = 367` Per-Bucket Small-Prime Certificate Verifier

Combines the mod-8 residue-skipping wheel-30 span soundness theorem (`checkWheelSpanMod8_sound`)
across all six `B = 367` bucket tiers:
- `[3, 210)` for all 45 odd primes `< 210` and all 14 buckets `r ∈ R367`
- `[210, 130770)` (`b ∈ [7, 4359)`, `mode = 0`) for the 12 active buckets `R367_t1`
- `[130770, 261330)` (`b ∈ [4359, 8711)`, `mode = 0`) for the 9 buckets `R367_t2`
- `[261330, 537810)` (`b ∈ [8711, 17927)`, `mode = 0`) for the 6 buckets `R367_t3`
- `[537810, 6436050)` (`b ∈ [17927, 214535)`, `mode = 3`) for `r = 7` (`p ≡ 5, 7 mod 8`)
- `[537810, 10859730)` (`b ∈ [17927, 361991)`, `mode = 1`) for `r ∈ {3, 11}` (`p ≡ 1, 7 mod 8`)
- `[537810, 12580050)` (`b ∈ [17927, 419335)`, `mode = 2`) for `r = 5` (`p ≡ 3, 7 mod 8`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open UALBF.QPN.SigmaSmoothness281

private lemma R367_t1_sub : ∀ r ∈ R367_t1, r ∈ R367 := by decide
private lemma R367_t2_sub : ∀ r ∈ R367_t2, r ∈ R367 := by decide
private lemma R367_t3_sub : ∀ r ∈ R367_t3, r ∈ R367 := by decide
private lemma R367_r7_sub : ∀ r ∈ R367_r7, r ∈ R367 := by decide
private lemma R367_r3_11_sub : ∀ r ∈ R367_r3_11, r ∈ R367 := by decide
private lemma R367_r5_sub : ∀ r ∈ R367_r5, r ∈ R367 := by decide

private lemma mem_R367_t1_of_pcut {r : ℕ} (hr : r ∈ R367) (hge : 210 < P_cut_367 r) :
    r ∈ R367_t1 := by
  have hdec : ∀ x ∈ R367, 210 < P_cut_367 x → x ∈ R367_t1 := by decide
  exact hdec r hr hge

private lemma mem_R367_t2_of_pcut {r : ℕ} (hr : r ∈ R367) (hge : 130770 < P_cut_367 r) :
    r ∈ R367_t2 := by
  have hdec : ∀ x ∈ R367, 130770 < P_cut_367 x → x ∈ R367_t2 := by decide
  exact hdec r hr hge

private lemma mem_R367_t3_of_pcut {r : ℕ} (hr : r ∈ R367) (hge : 261330 < P_cut_367 r) :
    r ∈ R367_t3 := by
  have hdec : ∀ x ∈ R367, 261330 < P_cut_367 x → x ∈ R367_t3 := by decide
  exact hdec r hr hge

private lemma high_r_cases_367 {r : ℕ} (hr : r ∈ R367) (hge : 537810 < P_cut_367 r) :
    r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by
  have hdec : ∀ x ∈ R367, 537810 < P_cut_367 x → x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11 := by decide
  exact hdec r hr hge

set_option maxRecDepth 2000 in
private lemma prime_lt_210_mem_smallOddPrimes210_367 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hlt : p < 210) : p ∈ smallOddPrimes210 := by
  have hdec : ∀ n < 210, 3 ≤ n → Nat.Prime n → n ∈ smallOddPrimes210 := by decide
  exact hdec p hlt hp3 hp

private lemma span_mode0_helper {rs : List ℕ} {lo d n p r : ℕ}
    (hrs_sub : ∀ x ∈ rs, x ∈ R367) (hlo : 7 ≤ lo)
    (hspan : checkWheelSpan367 rs 0 lo d n = true)
    (hp : p.Prime) (hp_ge : 30 * lo ≤ p) (hp_lt : p < 30 * (lo + n * 2 ^ d))
    (hr : r ∈ rs)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  set k := p / 30 - lo
  have hk_lt : k < n * 2 ^ d := by omega
  have hb : p / 30 = lo + k := by omega
  have hblk := checkWheelSpanMod8_sound hspan hk_lt
  have hcand := checkBlock30Mod8_mode0_sound hp (by omega) hb hblk
  exact checkWheelCand367_sound hp (by omega) hrs_sub hcand r hr h_smooth

/-- Exhaustive pure-kernel small-prime classification below per-bucket cutoffs `P_cut_367 r`,
    parameterized by the verified mod-8 wheel-30 span certificates across all `B = 367` tiers. -/
theorem sigma_smoothness_367_small_primes_of_cert
    (h_small : checkPrimeList367 R367 smallOddPrimes210 = true)
    (h_t1 : checkWheelSpan367 R367_t1 0 7 8 17 = true)
    (h_t2 : checkWheelSpan367 R367_t2 0 4359 8 17 = true)
    (h_t3 : checkWheelSpan367 R367_t3 0 8711 9 18 = true)
    (h_r7 : checkWheelSpan367 R367_r7 3 17927 12 48 = true)
    (h_r3_11 : checkWheelSpan367 R367_r3_11 1 17927 12 84 = true)
    (h_r5 : checkWheelSpan367 R367_r5 2 17927 13 49 = true)
    {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_367 r)
    (hr : r ∈ R367)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5) := by
  have hp_odd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
  by_cases h0 : p < 210
  · have hmem := prime_lt_210_mem_smallOddPrimes210_367 hp hp_ge h0
    have hrs_ok := checkPrimeList367_sound h_small p hmem
    exact checkPrimeRs367_sound hp hp_ge (fun _ h => h) hrs_ok r hr h_smooth
  · by_cases h1 : p < 130770
    · exact span_mode0_helper R367_t1_sub (by decide) h_t1 hp (by omega) (by omega)
        (mem_R367_t1_of_pcut hr (by omega)) h_smooth
    · by_cases h2 : p < 261330
      · exact span_mode0_helper R367_t2_sub (by decide) h_t2 hp (by omega) (by omega)
          (mem_R367_t2_of_pcut hr (by omega)) h_smooth
      · by_cases h3 : p < 537810
        · exact span_mode0_helper R367_t3_sub (by decide) h_t3 hp (by omega) (by omega)
            (mem_R367_t3_of_pcut hr (by omega)) h_smooth
        · rcases high_r_cases_367 hr (by omega) with rfl | rfl | rfl | rfl
          · have hp_lt' : p < 10859730 := by simpa [P_cut_367] using hp_lt
            set k := p / 30 - 17927
            have hblk := checkWheelSpanMod8_sound h_r3_11 (by omega : k < 84 * 2 ^ 12)
            have hp8 := prime_mod_8_of_sigma_r3_smooth hp hp_odd h_smooth
            have hcand := checkBlock30Mod8_mode1_sound hp (by omega) (by omega : p / 30 = 17927 + k) hp8 hblk
            exact checkWheelCand367_sound hp (by omega) R367_r3_11_sub hcand 3 (by decide) h_smooth
          · have hp_lt' : p < 12580050 := by simpa [P_cut_367] using hp_lt
            set k := p / 30 - 17927
            have hblk := checkWheelSpanMod8_sound h_r5 (by omega : k < 49 * 2 ^ 13)
            have hp8 := prime_mod_8_of_sigma_r5_smooth hp hp_odd h_smooth
            have hcand := checkBlock30Mod8_mode2_sound hp (by omega) (by omega : p / 30 = 17927 + k) hp8 hblk
            exact checkWheelCand367_sound hp (by omega) R367_r5_sub hcand 5 (by decide) h_smooth
          · have hp_lt' : p < 6436050 := by simpa [P_cut_367] using hp_lt
            set k := p / 30 - 17927
            have hblk := checkWheelSpanMod8_sound h_r7 (by omega : k < 48 * 2 ^ 12)
            have hp8 := prime_mod_8_of_sigma_r7_smooth hp hp_odd h_smooth
            have hcand := checkBlock30Mod8_mode3_sound hp (by omega) (by omega : p / 30 = 17927 + k) hp8 hblk
            exact checkWheelCand367_sound hp (by omega) R367_r7_sub hcand 7 (by decide) h_smooth
          · have hp_lt' : p < 10859730 := by simpa [P_cut_367] using hp_lt
            set k := p / 30 - 17927
            have hblk := checkWheelSpanMod8_sound h_r3_11 (by omega : k < 84 * 2 ^ 12)
            have hp8 := prime_mod_8_of_sigma_r11_smooth hp hp_odd h_smooth
            have hcand := checkBlock30Mod8_mode1_sound hp (by omega) (by omega : p / 30 = 17927 + k) hp8 hblk
            exact checkWheelCand367_sound hp (by omega) R367_r3_11_sub hcand 11 (by decide) h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier
