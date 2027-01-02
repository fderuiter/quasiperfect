import Quasiperfect.Kernel.SigmaSmoothnessVerifier
import Quasiperfect.Kernel.SigmaSmoothnessBHVVerifier
import Quasiperfect.SmoothnessBHVLjunggren367
import Quasiperfect.SmoothnessBound
import QuasiperfectCerts.SigmaSmoothness367CertAssembly
import QuasiperfectCerts.SigmaSmoothnessBHVCert
/-!
# Certified `P^+(σ(N)) ≥ 367` Smoothness Exclusion Theorems

Instantiates the parameterized soundness theorems in
`Quasiperfect/Kernel/SigmaSmoothnessVerifier.lean`,
`Quasiperfect/Kernel/SigmaSmoothnessBHVVerifier.lean`, and
`Quasiperfect/SmoothnessBHVLjunggren367.lean` with the 233-shard pure-kernel `rfl`
certificates assembled in `QuasiperfectCerts/SigmaSmoothness367CertAssembly.lean`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281Verifier

open UALBF
open UALBF.QPN.SigmaSmoothness281
open UALBF.QPN.SigmaSmoothnessBHVVerifier

/-- Exhaustive pure-kernel small-prime classification below per-bucket cutoffs `P_cut_367 r`
    (`10,859,730` for `{3, 11}`; `12,580,050` for `r = 5`; `6,436,050` for `r = 7`;
    `537,810` for `{13, 29}`; `261,330` for `{17, 19, 31}`; `130,770` for `{23, 41, 47}`;
    `210` for `{53, 173}`): for every odd prime `3 ≤ p < P_cut_367 r` and every `r ∈ R367`,
    if `σ(p^(r - 1))` is `DForR367 r`-smooth, then `(p, r)` is one of
    `(7, 3)`, `(17, 3)`, `(31, 3)`, or `(3, 5)`. -/
@[ualbf_core_theorem]
theorem sigma_smoothness_367_small_primes {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < P_cut_367 r)
    (hr : r ∈ R367)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) :
    (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  sigma_smoothness_367_bhv_small_primes_of_cert
    bhv367_filter_summary_rfl
    t1_367_small_ok t1_367_wheel_ok t2_367_wheel_ok t3_367_wheel_ok
    r7_367_wheel_ok r3_11_367_wheel_ok r5_367_wheel_ok
    hp hp_ge hp_lt hr h_smooth

end UALBF.QPN.SigmaSmoothness281Verifier

namespace UALBF.QPN.SmoothnessBound

open UALBF

/-- Unconditional 366-smoothness exclusion: for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 366-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_366_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 367) :=
  UALBF.QPN.SmoothnessBHVLjunggren.qpn_sigma_not_366_smooth_bhv_ljunggren
    UALBF.QPN.SigmaSmoothness281Verifier.sigma_smoothness_367_small_primes h_qpn

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 367`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_367 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 367 ≤ q := by
  by_contra h_no
  push Not at h_no
  exact qpn_sigma_not_366_smooth h_qpn h_no

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 367`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_367 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 367 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_367 h_qpn

end UALBF.QPN.SmoothnessBound
