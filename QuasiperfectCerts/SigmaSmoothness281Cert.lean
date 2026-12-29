import Quasiperfect.Kernel.SigmaSmoothnessVerifier
import Quasiperfect.Kernel.SigmaSmoothnessBHVVerifier
import Quasiperfect.SmoothnessBHVLjunggren
import Quasiperfect.SmoothnessBound
import QuasiperfectCerts.SigmaSmoothness281CertAssembly
import QuasiperfectCerts.SigmaSmoothnessBHVCert
/-!
# Certified `P^+(σ(N)) ≥ 281` Smoothness Exclusion Theorems

Instantiates the parameterized soundness theorems in
`Quasiperfect/Kernel/SigmaSmoothnessVerifier.lean`,
`Quasiperfect/Kernel/SigmaSmoothnessBHVVerifier.lean`, and
`Quasiperfect/SmoothnessBHVLjunggren.lean` with the 88-shard pure-kernel `rfl`
certificates assembled in `QuasiperfectCerts/SigmaSmoothness281CertAssembly.lean`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open UALBF.QPN.SigmaSmoothness281
open UALBF.QPN.SigmaSmoothnessBHVVerifier

/-- Exhaustive pure-kernel small-prime classification below per-bucket cutoffs `P_cut_281 r`
    (`1048579` for `{3, 5, 29}`, `262147` for `{7, 11, 89, 113}`, `65539` for `{13, 17, 23, 41, 53}`):
    for every odd prime `3 ≤ p < P_cut_281 r` and every `r ∈ R281`, if
    `σ(p^(r - 1))` is `DForR281 r`-smooth, then `(p, r) = (7, 3)` or `(p, r) = (3, 5)`. -/
@[ualbf_core_theorem]
theorem sigma_smoothness_281_small_primes {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_281 r)
    (hr : r ∈ R281)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  sigma_smoothness_281_bhv_small_primes_of_cert
    bhv281_filter_summary_rfl
    t1_small_ok t1_hi0_ok t1_rest1_ok t1_rest2_ok t1_rest3_ok t1_rest4_ok
    t2a_ok t2b_ok t3a_ok t3b_ok
    hp hp_ge hp_lt hr h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier

namespace UALBF.QPN.SmoothnessBound

open UALBF

/-- Unconditional 280-smoothness exclusion: for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 280-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_280_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 281) :=
  UALBF.QPN.SmoothnessBHVLjunggren.qpn_sigma_not_280_smooth_bhv_ljunggren
    UALBF.QPN.SigmaSmoothness281Verifier.sigma_smoothness_281_small_primes h_qpn

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 281`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_281 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 281 ≤ q := by
  by_contra h_no
  push Not at h_no
  exact qpn_sigma_not_280_smooth h_qpn h_no

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 281`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_281 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 281 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_281 h_qpn

/-- Unconditional 138-smoothness exclusion (backward-compatible corollary of
    `qpn_sigma_not_280_smooth`): for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 138-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_138_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 139) := by
  intro h_smooth
  exact qpn_sigma_not_280_smooth h_qpn (fun q hq => lt_trans (h_smooth q hq) (by decide))

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 139`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 139 ≤ q := by
  obtain ⟨q, hq_mem, hq_ge⟩ := qpn_sigma_largest_prime_factor_ge_281 h_qpn
  exact ⟨q, hq_mem, le_trans (by decide : 139 ≤ 281) hq_ge⟩

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 139`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 139 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_139 h_qpn

/-- Unconditional 42-smoothness exclusion (backward-compatible corollary of
    `qpn_sigma_not_280_smooth`): for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 42-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_42_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 43) := by
  intro h_smooth
  exact qpn_sigma_not_280_smooth h_qpn (fun q hq => lt_trans (h_smooth q hq) (by decide))

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 43`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 43 ≤ q := by
  obtain ⟨q, hq_mem, hq_ge⟩ := qpn_sigma_largest_prime_factor_ge_281 h_qpn
  exact ⟨q, hq_mem, le_trans (by decide : 43 ≤ 281) hq_ge⟩

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 43`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 43 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_43 h_qpn

end UALBF.QPN.SmoothnessBound
