import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import NumberTheory.Attributes
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.SigmaSmoothnessVerifier
import Quasiperfect.Kernel.SigmaSmoothnessBHVCore
import Quasiperfect.SmoothnessBHVLjunggren
import Quasiperfect.SmoothnessBHVLjunggren331
import Quasiperfect.SmoothnessBHVLjunggren367

/-!
# Soundness Verifier for BHV-Filtered Pure-Kernel `P^+(σ(N)) ≥ 281` Smoothness

Bridges the zero-Mathlib kernel core `Quasiperfect.Kernel.SigmaSmoothnessBHVCore`
to the Layer 2 BHV/Ljunggren theorems in `Quasiperfect.SmoothnessBHVLjunggren`:

- Pure-kernel `rfl` tests confirming that at `B = 281` exactly 11 `v ≡ 2 (mod 4)`
  exponents (`v ≤ 42`) and 45 total even exponents (`v ≤ 136`) survive BHV filtering.
- `bhvExpAllowed_of_qpn_smooth`: soundness of `bhvExpAllowed` for every prime
  factor `p` of a quasiperfect number `N` with `(B - 1)`-smooth `σ(N)`.
- `sigma_smoothness_281_bhv_small_primes_of_cert` and
  `qpn_sigma_not_280_smooth_of_bhv_cert`: pure-kernel entry points compatible
  with `QuasiperfectCerts/SigmaSmoothness281Cert.lean`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothnessBHVVerifier

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.BasicProperties
open UALBF.QPN.SigmaSmoothness281
open UALBF.QPN.SigmaSmoothness281Verifier
open UALBF.QPN.SigmaSmoothnessBHV
open UALBF.QPN.SmoothnessBHVLjunggren

/-! ### Soundness of BHV Filtering & Certificate Entry Points -/

/-- Soundness of `bhvExpAllowed`: for any quasiperfect number `N`, prime factor
    `p ∈ N.primeFactors`, and `(B - 1)`-smooth `σ(N)`, `bhvExpAllowed B (v_p(N)) = true`. -/
@[ualbf_core_theorem]
theorem bhvExpAllowed_of_qpn_smooth {N p B : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < B) :
    bhvExpAllowed B (N.factorization p) = true := by
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hmod2 : N.factorization p % 2 = 0 := by omega
  obtain ⟨h2v, h6v⟩ := prime_exponent_bhv_reduction h_qpn hp h_smooth
  unfold bhvExpAllowed
  simp only [Bool.and_eq_true, Bool.cond_eq_ite, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_beq_eq_beq, nat_mod_eq, nat_add_eq, nat_mul_eq, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨hge2, hmod2⟩, h2v⟩, ?_⟩
  split_ifs with h4
  · exact decide_eq_true (h6v h4)
  · rfl

/-- `RefutationTree` leaf bridge for `SigmaSmoothnessBHVLeaf.bhvExpAllowed`. -/
theorem checkSigmaSmoothnessBHVLeaf_bhvExpAllowed_of_qpn_smooth {N p B : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < B) :
    checkSigmaSmoothnessBHVLeaf (.bhvExpAllowed B (N.factorization p)) = true :=
  bhvExpAllowed_of_qpn_smooth h_qpn hp h_smooth

/-- Pure-kernel `rfl` entry point compatible with `QuasiperfectCerts/SigmaSmoothness281Cert.lean`:
    combines the 10 sharded small-prime range certificates with `bhv281FilterSummary = true`
    to produce the exhaustive small-prime classification below `P_cut_281 r`. -/
@[ualbf_core_theorem]
theorem sigma_smoothness_281_bhv_small_primes_of_cert
    (_h_bhv : bhv281FilterSummary = true)
    (h_t1_small : (checkOddCandidate R281 3 && checkOddCandidate R281 5 &&
      checkOddCandidate R281 7 && checkOddCandidate R281 11 &&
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
    {p r : ℕ} (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_281 r)
    (hr : r ∈ R281)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  sigma_smoothness_281_small_primes_of_cert
    h_t1_small h_t1_hi0 h_t1_rest1 h_t1_rest2 h_t1_rest3 h_t1_rest4
    h_t2a h_t2b h_t3a h_t3b
    hp hp_ge hp_lt hr h_smooth

/-- End-to-end BHV + Ljunggren 280-smoothness exclusion from the pure-kernel
    sharded certificate (tightening the `3 ∣ N` abundancy upper bound to `191 / 100`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_280_smooth_of_bhv_cert
    (h_bhv : bhv281FilterSummary = true)
    (h_t1_small : (checkOddCandidate R281 3 && checkOddCandidate R281 5 &&
      checkOddCandidate R281 7 && checkOddCandidate R281 11 &&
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
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 281) :=
  qpn_sigma_not_280_smooth_bhv_ljunggren
    (sigma_smoothness_281_bhv_small_primes_of_cert
      h_bhv h_t1_small h_t1_hi0 h_t1_rest1 h_t1_rest2 h_t1_rest3 h_t1_rest4
      h_t2a h_t2b h_t3a h_t3b)
    h_qpn

/-! ### `B = 331` BHV Certificate Entry Points -/

/-- Pure-kernel `rfl` entry point compatible with `QuasiperfectCerts/SigmaSmoothness331Cert.lean`:
    combines the 5 wheel-30 sharded range certificates with `bhv331FilterSummary = true`
    to produce the exhaustive small-prime classification below `P_cut_331 r`. -/
@[ualbf_core_theorem]
theorem sigma_smoothness_331_bhv_small_primes_of_cert
    (_h_bhv : bhv331FilterSummary = true)
    (h_t1_small : checkPrimeList331 R331 smallOddPrimes210 = true)
    (h_t1_wheel : checkWheelSpan331 R331 7 7 18 = true)
    (h_t2_wheel : checkWheelSpan331 R331_t2 2184 8 26 = true)
    (h_t3_wheel : checkWheelSpan331 R331_t3 8738 10 26 = true)
    (h_t4_wheel : checkWheelSpan331 R331_t4 34952 11 52 = true)
    (h_t5_wheel : checkWheelSpan331 R331_t5 139810 12 35 = true)
    {p r : ℕ} (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_331 r)
    (hr : r ∈ R331)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  sigma_smoothness_331_small_primes_of_cert
    h_t1_small h_t1_wheel h_t2_wheel h_t3_wheel h_t4_wheel h_t5_wheel
    hp hp_ge hp_lt hr h_smooth

/-- End-to-end BHV + Ljunggren 330-smoothness exclusion from the pure-kernel
    sharded certificate (`3 ∣ N` abundancy `≤ 1999 / 1000`, `3 ∤ N` abundancy `≤ 164 / 100`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_330_smooth_of_bhv_cert
    (h_bhv : bhv331FilterSummary = true)
    (h_t1_small : checkPrimeList331 R331 smallOddPrimes210 = true)
    (h_t1_wheel : checkWheelSpan331 R331 7 7 18 = true)
    (h_t2_wheel : checkWheelSpan331 R331_t2 2184 8 26 = true)
    (h_t3_wheel : checkWheelSpan331 R331_t3 8738 10 26 = true)
    (h_t4_wheel : checkWheelSpan331 R331_t4 34952 11 52 = true)
    (h_t5_wheel : checkWheelSpan331 R331_t5 139810 12 35 = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 331) :=
  qpn_sigma_not_330_smooth_bhv_ljunggren
    (sigma_smoothness_331_bhv_small_primes_of_cert
      h_bhv h_t1_small h_t1_wheel h_t2_wheel h_t3_wheel h_t4_wheel h_t5_wheel)
    h_qpn

/-! ### `B = 367` BHV Certificate Entry Points -/

/-- Pure-kernel `rfl` entry point compatible with `QuasiperfectCerts/SigmaSmoothness367Cert.lean`:
    combines the mod-8 wheel-30 sharded range certificates with `bhv367FilterSummary = true`
    to produce the exhaustive small-prime classification below `P_cut_367 r`. -/
@[ualbf_core_theorem]
theorem sigma_smoothness_367_bhv_small_primes_of_cert
    (_h_bhv : bhv367FilterSummary = true)
    (h_small : checkPrimeList367 R367 smallOddPrimes210 = true)
    (h_t1 : checkWheelSpan367 R367_t1 0 7 8 17 = true)
    (h_t2 : checkWheelSpan367 R367_t2 0 4359 8 17 = true)
    (h_t3 : checkWheelSpan367 R367_t3 0 8711 9 18 = true)
    (h_r7 : checkWheelSpan367 R367_r7 3 17927 12 48 = true)
    (h_r3_11 : checkWheelSpan367 R367_r3_11 1 17927 12 84 = true)
    (h_r5 : checkWheelSpan367 R367_r5 2 17927 13 49 = true)
    {p r : ℕ} (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_367 r)
    (hr : r ∈ R367)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  sigma_smoothness_367_small_primes_of_cert
    h_small h_t1 h_t2 h_t3 h_r7 h_r3_11 h_r5
    hp hp_ge hp_lt hr h_smooth

/-- End-to-end BHV + Ljunggren + Padé + χ_8 366-smoothness exclusion from the pure-kernel
    sharded certificate (`3 ∣ N` abundancy `≤ 1999 / 1000`, `3 ∤ N` abundancy `≤ 170 / 100`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_366_smooth_of_bhv_cert
    (h_bhv : bhv367FilterSummary = true)
    (h_small : checkPrimeList367 R367 smallOddPrimes210 = true)
    (h_t1 : checkWheelSpan367 R367_t1 0 7 8 17 = true)
    (h_t2 : checkWheelSpan367 R367_t2 0 4359 8 17 = true)
    (h_t3 : checkWheelSpan367 R367_t3 0 8711 9 18 = true)
    (h_r7 : checkWheelSpan367 R367_r7 3 17927 12 48 = true)
    (h_r3_11 : checkWheelSpan367 R367_r3_11 1 17927 12 84 = true)
    (h_r5 : checkWheelSpan367 R367_r5 2 17927 13 49 = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 367) :=
  qpn_sigma_not_366_smooth_bhv_ljunggren
    (sigma_smoothness_367_bhv_small_primes_of_cert
      h_bhv h_small h_t1 h_t2 h_t3 h_r7 h_r3_11 h_r5)
    h_qpn

end UALBF.QPN.SigmaSmoothnessBHVVerifier
