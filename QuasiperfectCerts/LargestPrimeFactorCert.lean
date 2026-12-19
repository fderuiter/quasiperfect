import Quasiperfect.LargestPrimeFactor
import Quasiperfect.Kernel.SecondLargestVerifier
import Quasiperfect.Kernel.SmoothnessStraddleVerifier
import QuasiperfectCerts.SecondLargest53CertAssembly
import QuasiperfectCerts.SigmaSmoothness139Cert
import QuasiperfectCerts.Smoothness97CertAssembly
/-!
# Certified Largest and Second-Largest Prime Factor Lower Bounds

Instantiates the sharded pure-kernel `rfl` smoothness-straddle, second-largest
prime factor, and `σ(N)` smoothness certificates into the unconditional
`P^+(N) ≥ 97`, `P_2^+(N) ≥ 53`, `P^+(N) * P_2^+(N) ≥ 5,141`, and
`P^+(2N + 1) ≥ 139` theorems.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.LargestPrimeFactor

open UALBF
open UALBF.QPN.SmoothnessStraddle

/-- Unconditional lower bound `97 ≤ P^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) over 51 prefix-sharded
    smoothness-straddle certificates with zero custom axioms, zero `sorry`,
    and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    97 ≤ largestPrimeFactor N := by
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    verifySmoothnessBoundSharded_sound 97
      Smoothness97Cert.smoothness97Primes 13 6
      Smoothness97Cert.smoothness97Specs
      Smoothness97Cert.smoothness97ShardCerts
      Smoothness97Cert.smoothness97Pool_ok
      Smoothness97Cert.smoothness97Skel_ok
      Smoothness97Cert.smoothness97Shards_ok
      N h_qpn
  exact le_trans hp_ge (largestPrimeFactor_ge_of_mem hp_mem)

/-- Unconditional existential prime witness for `P^+(N) ≥ 97`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `97 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 97 ≤ p := by
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    verifySmoothnessBoundSharded_sound 97
      Smoothness97Cert.smoothness97Primes 13 6
      Smoothness97Cert.smoothness97Specs
      Smoothness97Cert.smoothness97ShardCerts
      Smoothness97Cert.smoothness97Pool_ok
      Smoothness97Cert.smoothness97Skel_ok
      Smoothness97Cert.smoothness97Shards_ok
      N h_qpn
  exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem, hp_ge⟩

/-- Unconditional lower bound `89 ≤ P^+(N)` for every quasiperfect number `N`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_89 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    89 ≤ largestPrimeFactor N :=
  le_trans (by decide : 89 ≤ 97) (largestPrimeFactor_ge_97 h_qpn)

/-- Unconditional existential prime witness for `P^+(N) ≥ 89`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `89 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_89 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 89 ≤ p := by
  obtain ⟨p, hp_prime, hp_dvd, hp_ge⟩ := exists_prime_dvd_ge_97 h_qpn
  exact ⟨p, hp_prime, hp_dvd, le_trans (by decide : 89 ≤ 97) hp_ge⟩

/-- Unconditional lower bound `59 ≤ P^+(N)` for every quasiperfect number `N`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_59 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    59 ≤ largestPrimeFactor N :=
  le_trans (by decide : 59 ≤ 97) (largestPrimeFactor_ge_97 h_qpn)

/-- Unconditional existential prime witness for `P^+(N) ≥ 59`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `59 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_59 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 59 ≤ p := by
  obtain ⟨p, hp_prime, hp_dvd, hp_ge⟩ := exists_prime_dvd_ge_97 h_qpn
  exact ⟨p, hp_prime, hp_dvd, le_trans (by decide : 59 ≤ 97) hp_ge⟩

/-- Unconditional lower bound `53 ≤ P^+(N)` for every quasiperfect number `N`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_53 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    53 ≤ largestPrimeFactor N :=
  le_trans (by decide : 53 ≤ 59) (largestPrimeFactor_ge_59 h_qpn)

/-- Unconditional existential prime witness for `P^+(N) ≥ 53`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `53 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_53 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 53 ≤ p := by
  obtain ⟨p, hp_prime, hp_dvd, hp_ge⟩ := exists_prime_dvd_ge_59 h_qpn
  exact ⟨p, hp_prime, hp_dvd, le_trans (by decide : 53 ≤ 59) hp_ge⟩

/-- Unconditional lower bound `29 ≤ P^+(N)` for every quasiperfect number `N`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_29 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    29 ≤ largestPrimeFactor N :=
  le_trans (by decide : 29 ≤ 59) (largestPrimeFactor_ge_59 h_qpn)

/-- Unconditional existential prime witness for `P^+(N) ≥ 29`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `29 ≤ p`. -/
theorem exists_prime_dvd_ge_29 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 29 ≤ p := by
  obtain ⟨p, hp_prime, hp_dvd, hp_ge⟩ := exists_prime_dvd_ge_59 h_qpn
  exact ⟨p, hp_prime, hp_dvd, le_trans (by decide : 29 ≤ 59) hp_ge⟩

/-- Unconditional lower bound `P^+(2N + 1) ≥ 139` for every quasiperfect number `N`,
    via prime-`minFac` reduction, the `3 ∣ N` coprimality split, exact rational Rankin
    tail bounds, and the sharded pure-kernel `rfl` verifier. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    139 ≤ largestPrimeFactor (2 * N + 1) := by
  obtain ⟨q, hq_mem, hq_ge⟩ :=
    UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_139 h_qpn
  exact le_trans hq_ge (largestPrimeFactor_ge_of_mem hq_mem)

/-- Unconditional existential prime witness for `P^+(2N + 1) ≥ 139`:
    every quasiperfect number `N` has a prime `q ∣ 2 * N + 1` with `139 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_sigma_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ 139 ≤ q := by
  obtain ⟨q, hq_mem, hq_ge⟩ :=
    UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_139 h_qpn
  exact ⟨q, Nat.prime_of_mem_primeFactors hq_mem, Nat.dvd_of_mem_primeFactors hq_mem, hq_ge⟩

/-- Unconditional lower bound `53 ≤ P_2^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) over 13 prefix-sharded
    certificates with exact `(192/97, 2)` abundancy trapping and finite `P`-interval
    closure (zero custom axioms, zero `sorry`, zero `native_decide`). -/
@[ualbf_core_theorem]
theorem secondLargestPrimeFactor_ge_53 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    53 ≤ secondLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  obtain ⟨P, hP_mem, hP_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  have hP_ge : 97 ≤ P := hP_eq.symm ▸ h97
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    UALBF.QPN.SecondLargest.verifySecondLargestBoundSharded_sound 53
      UALBF.QPN.SecondLargest.SecondLargest53Cert.secondLargest53Primes 14 4
      UALBF.QPN.SecondLargest.SecondLargest53Cert.secondLargest53Specs
      UALBF.QPN.SecondLargest.SecondLargest53Cert.secondLargest53ShardCerts
      UALBF.QPN.SecondLargest.SecondLargest53Cert.secondLargest53Pool_ok
      UALBF.QPN.SecondLargest.SecondLargest53Cert.secondLargest53Skel_ok
      UALBF.QPN.SecondLargest.SecondLargest53Cert.secondLargest53Shards_ok
      N P h_qpn hP_mem hP_ge
  rw [hP_eq] at hp_mem
  exact le_trans hp_ge (secondLargestPrimeFactor_ge_of_mem hp_mem)

/-- Unconditional existential witness of two distinct prime factors `p < q` dividing `N`
    with `53 ≤ p` and `97 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_two_primes_dvd_ge_53_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ N ∧ q ∣ N ∧ 53 ≤ p ∧ 97 ≤ q := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h53 : 53 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_53 h_qpn
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  obtain ⟨p, hp_erase, hp_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 53) h53)
  have hp_mem : p ∈ N.primeFactors := Finset.mem_of_mem_erase hp_erase
  have hlt : p < q := by
    rw [hp_eq, hq_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 53) h53)
  exact ⟨p, q, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    hlt, Nat.dvd_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    hp_eq.symm ▸ h53, hq_eq.symm ▸ h97⟩

/-- Unconditional product lower bound `5141 ≤ P^+(N) * P_2^+(N)` for every quasiperfect
    number `N` (`97 * 53 = 5141`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_mul_secondLargestPrimeFactor_ge_5141 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    5141 ≤ largestPrimeFactor N * secondLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h53 : 53 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_53 h_qpn
  exact le_trans (by decide : 5141 ≤ 97 * 53) (Nat.mul_le_mul h97 h53)

end UALBF.QPN.LargestPrimeFactor
