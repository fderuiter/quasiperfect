import Quasiperfect.Kernel.SigmaSmoothness139Verifier
import Quasiperfect.SmoothnessBound
import QuasiperfectCerts.SigmaSmoothness139CertAssembly
/-!
# Certified `P^+(σ(N)) ≥ 139` Smoothness Exclusion Theorems

Instantiates the parameterized soundness theorems in
`Quasiperfect/Kernel/SigmaSmoothness139Verifier.lean` and
`Quasiperfect/SmoothnessBound.lean` with the sharded pure-kernel `rfl`
certificate `UALBF.QPN.SigmaSmoothness139.allOddRange_ok`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness139Verifier

open UALBF
open UALBF.QPN.SigmaSmoothness139

/-- Exhaustive pure-kernel small-prime classification below `P_cut = 16^4 + 3 = 65539`:
    for every odd prime `3 ≤ p < 65539` and every `r ∈ R(Q_{<139})`, if
    `σ(p^(r - 1))` is `D_r`-smooth, then `(p, r) = (7, 3)` or `(p, r) = (3, 5)`. -/
@[ualbf_core_theorem]
theorem sigma_smoothness_139_small_primes {p r : ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hp_lt : p < 65539)
    (hr : r ∈ R139)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) :
    (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5) :=
  sigma_smoothness_139_small_primes_of_cert allOddRange_ok hp hp_ge hp_lt hr h_smooth

end UALBF.QPN.SigmaSmoothness139Verifier

namespace UALBF.QPN.SmoothnessBound

open UALBF

/-- Unconditional 138-smoothness exclusion: for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 138-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_138_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 139) :=
  qpn_sigma_not_138_smooth_of_small_primes
    UALBF.QPN.SigmaSmoothness139Verifier.sigma_smoothness_139_small_primes h_qpn

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 139`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 139 ≤ q := by
  by_contra h_no
  push Not at h_no
  exact qpn_sigma_not_138_smooth h_qpn h_no

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 139`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 139 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_139 h_qpn

/-- Unconditional 42-smoothness exclusion (backward-compatible corollary of
    `qpn_sigma_not_138_smooth`): for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 42-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_42_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 43) := by
  intro h_smooth
  exact qpn_sigma_not_138_smooth h_qpn (fun q hq => lt_trans (h_smooth q hq) (by decide))

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 43`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 43 ≤ q := by
  by_contra h_no
  push Not at h_no
  exact qpn_sigma_not_42_smooth h_qpn h_no

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 43`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 43 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_43 h_qpn

end UALBF.QPN.SmoothnessBound
