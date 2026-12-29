import Quasiperfect.Kernel.SigmaSmoothnessVerifier
import Quasiperfect.Kernel.SigmaSmoothnessBHVVerifier
import Quasiperfect.SmoothnessBHVLjunggren331
import Quasiperfect.SmoothnessBound
import QuasiperfectCerts.SigmaSmoothness331CertAssembly
import QuasiperfectCerts.SigmaSmoothnessBHVCert
/-!
# Certified `P^+(σ(N)) ≥ 331` Smoothness Exclusion Theorems

Instantiates the parameterized soundness theorems in
`Quasiperfect/Kernel/SigmaSmoothnessVerifier.lean`,
`Quasiperfect/Kernel/SigmaSmoothnessBHVVerifier.lean`, and
`Quasiperfect/SmoothnessBHVLjunggren331.lean` with the 157-shard pure-kernel `rfl`
certificates assembled in `QuasiperfectCerts/SigmaSmoothness331CertAssembly.lean`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open UALBF.QPN.SigmaSmoothness281
open UALBF.QPN.SigmaSmoothnessBHVVerifier

/-- Exhaustive pure-kernel small-prime classification below per-bucket cutoffs `P_cut_331 r`
    (`4,194,307` for `r = 3`; `8,388,611` for `r = 5`; `1,048,579` for `{7, 29}`;
    `262,147` for `{11, 13, 17, 89, 113}`; `65,539` for `{23, 41, 47, 53}`):
    for every odd prime `3 ≤ p < P_cut_331 r` and every `r ∈ R331`, if
    `σ(p^(r - 1))` is `DForR331 r`-smooth, then `(p, r)` is one of
    `(7, 3)`, `(17, 3)`, or `(3, 5)`. -/
@[ualbf_core_theorem]
theorem sigma_smoothness_331_small_primes {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_331 r)
    (hr : r ∈ R331)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  sigma_smoothness_331_bhv_small_primes_of_cert
    bhv331_filter_summary_rfl
    t1_331_small_ok t1_331_wheel_ok t2_331_wheel_ok t3_331_wheel_ok t4_331_wheel_ok t5_331_wheel_ok
    hp hp_ge hp_lt hr h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier

namespace UALBF.QPN.SmoothnessBound

open UALBF

/-- Unconditional 330-smoothness exclusion: for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 330-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_330_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 331) :=
  UALBF.QPN.SmoothnessBHVLjunggren.qpn_sigma_not_330_smooth_bhv_ljunggren
    UALBF.QPN.SigmaSmoothness281Verifier.sigma_smoothness_331_small_primes h_qpn

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 331`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_331 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 331 ≤ q := by
  by_contra h_no
  push Not at h_no
  exact qpn_sigma_not_330_smooth h_qpn h_no

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 331`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_331 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 331 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_331 h_qpn

end UALBF.QPN.SmoothnessBound
