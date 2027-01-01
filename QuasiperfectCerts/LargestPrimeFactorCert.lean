import Quasiperfect.LargestPrimeFactor
import Quasiperfect.Kernel.SecondLargestVerifier
import Quasiperfect.Kernel.SmoothnessStraddleVerifier
import Quasiperfect.Kernel.ThreePrimeVerifier
import QuasiperfectCerts.Div3Omega8Cert
import QuasiperfectCerts.FourthLargest23Cert
import QuasiperfectCerts.FourthLargest29Cert
import QuasiperfectCerts.SecondLargest53CertAssembly
import QuasiperfectCerts.SecondLargest67CertAssembly
import QuasiperfectCerts.SecondLargest71CertAssembly
import QuasiperfectCerts.SigmaSmoothness281Cert
import QuasiperfectCerts.Smoothness101CertAssembly
import QuasiperfectCerts.Smoothness103CertAssembly
import QuasiperfectCerts.Smoothness107CertAssembly
import QuasiperfectCerts.Smoothness97CertAssembly
import QuasiperfectCerts.ThirdLargest29Cert
import QuasiperfectCerts.ThirdLargest31Cert
import QuasiperfectCerts.ThirdLargest41Cert
import QuasiperfectCerts.PrasadSunithaCert
import QuasiperfectCerts.ValuationOrderCert
/-!
# Certified Largest, Second-Largest, and Third-Largest Prime Factor Lower Bounds

Instantiates the sharded and unsharded pure-kernel `rfl` smoothness-straddle,
second-largest prime factor, third-largest prime factor, and `σ(N)` smoothness
certificates into the unconditional `P^+(N) ≥ 97`, `P_2^+(N) ≥ 67`,
`P^+(N) * P_2^+(N) ≥ 6,499`, `P_3^+(N) ≥ 29`,
`P^+(N) * P_2^+(N) * P_3^+(N) ≥ 149,089`, `P^+(2N + 1) ≥ 139`, and
`P^+(2N + 1) ≥ 281` theorems.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.LargestPrimeFactor

open UALBF
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ValuationOrderCert

/-- Unconditional lower bound `97 ≤ P^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) over 51 prefix-sharded
    smoothness-straddle certificates with zero custom axioms, zero `sorry`,
    and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    97 ≤ largestPrimeFactor N := by
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    verifySmoothnessBoundSharded_sound omegaBoundsHyp improvedPrimeFloorTable_valid 97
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
    verifySmoothnessBoundSharded_sound omegaBoundsHyp improvedPrimeFloorTable_valid 97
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

/-- Unconditional lower bound `P^+(2N + 1) ≥ 281` for every quasiperfect number `N`,
    via prime-`minFac` reduction, the `3 ∣ N` coprimality split, per-bucket rational
    Rankin tail bounds, per-fiber Weierstrass products, and the 88-shard pure-kernel
    `rfl` verifier. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_281 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    281 ≤ largestPrimeFactor (2 * N + 1) := by
  obtain ⟨q, hq_mem, hq_ge⟩ :=
    UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_281 h_qpn
  exact le_trans hq_ge (largestPrimeFactor_ge_of_mem hq_mem)

/-- Unconditional existential prime witness for `P^+(2N + 1) ≥ 281`:
    every quasiperfect number `N` has a prime `q ∣ 2 * N + 1` with `281 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_sigma_ge_281 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ 281 ≤ q := by
  obtain ⟨q, hq_mem, hq_ge⟩ :=
    UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_281 h_qpn
  exact ⟨q, Nat.prime_of_mem_primeFactors hq_mem, Nat.dvd_of_mem_primeFactors hq_mem, hq_ge⟩

/-- Unconditional lower bound `P^+(2N + 1) ≥ 139` for every quasiperfect number `N`
    (corollary of `largestPrimeFactor_sigma_ge_281`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    139 ≤ largestPrimeFactor (2 * N + 1) :=
  le_trans (by decide : 139 ≤ 281) (largestPrimeFactor_sigma_ge_281 h_qpn)

/-- Unconditional existential prime witness for `P^+(2N + 1) ≥ 139`:
    every quasiperfect number `N` has a prime `q ∣ 2 * N + 1` with `139 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_sigma_ge_139 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ 139 ≤ q := by
  obtain ⟨q, hq_prime, hq_dvd, hq_ge⟩ := exists_prime_dvd_sigma_ge_281 h_qpn
  exact ⟨q, hq_prime, hq_dvd, le_trans (by decide : 139 ≤ 281) hq_ge⟩

/-- Unconditional lower bound `67 ≤ P_2^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) over 44 prefix-sharded
    certificates with exact `(192/97, 2)` abundancy trapping, `ω(N) ≥ 8` pruning
    on `3 ∣ N ∧ ¬(5 ∣ N)`, all five proven Euler ceilings, and finite `P`-interval
    closure (zero custom axioms, zero `sorry`, zero `native_decide`). -/
@[ualbf_core_theorem]
theorem secondLargestPrimeFactor_ge_67 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    67 ≤ secondLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  obtain ⟨P, hP_mem, hP_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  have hP_ge : 97 ≤ P := hP_eq.symm ▸ h97
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    UALBF.QPN.SecondLargest.verifySecondLargestBoundSharded_sound
      omegaBoundsHyp improvedPrimeFloorTable_valid 67 97 192 97
      UALBF.QPN.SecondLargest.SecondLargest67Cert.secondLargest67Primes 18 6
      UALBF.QPN.SecondLargest.SecondLargest67Cert.secondLargest67Specs
      UALBF.QPN.SecondLargest.SecondLargest67Cert.secondLargest67ShardCerts
      (by decide) (by decide) (by decide)
      UALBF.QPN.SecondLargest.SecondLargest67Cert.secondLargest67Pool_ok
      UALBF.QPN.SecondLargest.SecondLargest67Cert.secondLargest67Skel_ok
      UALBF.QPN.SecondLargest.SecondLargest67Cert.secondLargest67Shards_ok
      (fun _ hq h3 h5 =>
        UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
      N P h_qpn hP_mem hP_ge
  rw [hP_eq] at hp_mem
  exact le_trans hp_ge (secondLargestPrimeFactor_ge_of_mem hp_mem)

/-- Unconditional existential witness of two distinct prime factors `p < q` dividing `N`
    with `67 ≤ p` and `97 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_two_primes_dvd_ge_67_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ N ∧ q ∣ N ∧ 67 ≤ p ∧ 97 ≤ q := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  obtain ⟨p, hp_erase, hp_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  have hp_mem : p ∈ N.primeFactors := Finset.mem_of_mem_erase hp_erase
  have hlt : p < q := by
    rw [hp_eq, hq_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  exact ⟨p, q, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    hlt, Nat.dvd_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    hp_eq.symm ▸ h67, hq_eq.symm ▸ h97⟩

/-- Unconditional product lower bound `6499 ≤ P^+(N) * P_2^+(N)` for every quasiperfect
    number `N` (`97 * 67 = 6499`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_mul_secondLargestPrimeFactor_ge_6499 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    6499 ≤ largestPrimeFactor N * secondLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  exact le_trans (by decide : 6499 ≤ 97 * 67) (Nat.mul_le_mul h97 h67)

/-- Unconditional lower bound `61 ≤ P_2^+(N)` for every quasiperfect number `N`
    (corollary of `secondLargestPrimeFactor_ge_67`). -/
@[ualbf_core_theorem]
theorem secondLargestPrimeFactor_ge_61 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    61 ≤ secondLargestPrimeFactor N :=
  le_trans (by decide : 61 ≤ 67) (secondLargestPrimeFactor_ge_67 h_qpn)

/-- Unconditional product lower bound `5917 ≤ P^+(N) * P_2^+(N)` for every quasiperfect
    number `N` (`97 * 61 = 5917`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_mul_secondLargestPrimeFactor_ge_5917 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    5917 ≤ largestPrimeFactor N * secondLargestPrimeFactor N :=
  le_trans (by decide : 5917 ≤ 6499) (largestPrimeFactor_mul_secondLargestPrimeFactor_ge_6499 h_qpn)

/-- Unconditional lower bound `53 ≤ P_2^+(N)` for every quasiperfect number `N`
    (corollary of `secondLargestPrimeFactor_ge_67`). -/
@[ualbf_core_theorem]
theorem secondLargestPrimeFactor_ge_53 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    53 ≤ secondLargestPrimeFactor N :=
  le_trans (by decide : 53 ≤ 67) (secondLargestPrimeFactor_ge_67 h_qpn)

/-- Unconditional existential witness of two distinct prime factors `p < q` dividing `N`
    with `53 ≤ p` and `97 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_two_primes_dvd_ge_53_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ N ∧ q ∣ N ∧ 53 ≤ p ∧ 97 ≤ q := by
  obtain ⟨p, q, hp, hq, hlt, hpd, hqd, hp67, hq97⟩ := exists_two_primes_dvd_ge_67_97 h_qpn
  exact ⟨p, q, hp, hq, hlt, hpd, hqd, le_trans (by decide : 53 ≤ 67) hp67, hq97⟩

/-- Unconditional product lower bound `5141 ≤ P^+(N) * P_2^+(N)` for every quasiperfect
    number `N` (`97 * 53 = 5141`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_mul_secondLargestPrimeFactor_ge_5141 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    5141 ≤ largestPrimeFactor N * secondLargestPrimeFactor N :=
  le_trans (by decide : 5141 ≤ 6499) (largestPrimeFactor_mul_secondLargestPrimeFactor_ge_6499 h_qpn)

/-- Unconditional lower bound `29 ≤ P_3^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) via the 55-node, 0-leaf multi-prime
    cofactor certificate with exact `(12672/6499, 2)` abundancy trapping (`P_1 ≥ 97`, `P_2 ≥ 67`)
    and the unconditional `3 ∣ N, 5 ∤ N → ω(N) ≥ 8` branch. -/
@[ualbf_core_theorem]
theorem thirdLargestPrimeFactor_ge_29 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    29 ≤ thirdLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  obtain ⟨P1, hP1_mem, hP1_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  obtain ⟨P2, hP2_erase, hP2_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  have hP2_mem : P2 ∈ N.primeFactors := Finset.mem_of_mem_erase hP2_erase
  have hP1_ne_P2 : P1 ≠ P2 := by
    have hne := (Finset.mem_erase.mp hP2_erase).1; rw [← hP1_eq] at hne; exact hne.symm
  let stripped : Finset ℕ := {P1, P2}
  have hsub : stripped ⊆ N.primeFactors := by
    intro q hq; simp only [stripped, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hge67 : ∀ q ∈ stripped, 67 ≤ q := by
    intro q hq; simp only [stripped, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> omega
  obtain ⟨hstarve, hovf⟩ := UALBF.QPN.SecondLargest.abundancy_trap_cofactor_two_primes
    h_qpn hP1_mem hP2_mem hP1_ne_P2 (by decide) (by decide) (hP1_eq.symm ▸ h97) (hP2_eq.symm ▸ h67)
    (by decide : 0 < 6499) (by decide : 12672 * (97 * 67) ≤ 2 * ((97 - 1) * (67 - 1)) * 6499)
  obtain ⟨p, hp_mem, hp_ge⟩ := UALBF.QPN.SecondLargest.verifyMultiPrimeBound_sound
    omegaBoundsHyp improvedPrimeFloorTable_valid 29 2 67 12672 6499
    true UALBF.QPN.SecondLargest.ThirdLargest29Cert.thirdLargest29Primes 0
    UALBF.QPN.SecondLargest.ThirdLargest29Cert.thirdLargest29Pool_ok
    UALBF.QPN.SecondLargest.ThirdLargest29Cert.thirdLargest29DFS_ok
    (fun _ N' hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N stripped h_qpn hsub (Finset.card_pair hP1_ne_P2) hge67 hstarve hovf
  have hp_erase : p ∈ (N.primeFactors.erase (largestPrimeFactor N)).erase (secondLargestPrimeFactor N) := by
    simp only [stripped, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp_mem
    exact Finset.mem_erase.mpr ⟨hP2_eq ▸ hp_mem.2.2, Finset.mem_erase.mpr ⟨hP1_eq ▸ hp_mem.2.1, hp_mem.1⟩⟩
  exact le_trans hp_ge (thirdLargestPrimeFactor_ge_of_mem hp_erase)

/-- Unconditional existential witness of three distinct prime factors `p < q < r`
    dividing `N` with `29 ≤ p`, `67 ≤ q`, and `97 ≤ r`. -/
@[ualbf_core_theorem]
theorem exists_three_primes_dvd_ge_29_67_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ 29 ≤ p ∧ 67 ≤ q ∧ 97 ≤ r := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  have h29 : 29 ≤ thirdLargestPrimeFactor N := thirdLargestPrimeFactor_ge_29 h_qpn
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  obtain ⟨q, hq_erase, hq_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  obtain ⟨p, hp_erase2, hp_eq⟩ :=
    exists_mem_primeFactors_eq_thirdLargestPrimeFactor (le_trans (by decide : 1 ≤ 29) h29)
  have hq_mem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq_erase
  have hp_mem : p ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_erase2)
  have hpq : p < q := by
    rw [hp_eq, hq_eq]
    exact thirdLargestPrimeFactor_lt_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 29) h29)
  have hqr : q < r := by
    rw [hq_eq, hr_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  exact ⟨p, q, r, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    Nat.prime_of_mem_primeFactors hr_mem, hpq, hqr, Nat.dvd_of_mem_primeFactors hp_mem,
    Nat.dvd_of_mem_primeFactors hq_mem, Nat.dvd_of_mem_primeFactors hr_mem,
    hp_eq.symm ▸ h29, hq_eq.symm ▸ h67, hr_eq.symm ▸ h97⟩

/-- Unconditional triple-product lower bound `188471 ≤ P^+(N) * P_2^+(N) * P_3^+(N)`
    for every quasiperfect number `N` (`97 * 67 * 29 = 188471`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_mul_second_mul_third_ge_188471 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    188471 ≤ largestPrimeFactor N * secondLargestPrimeFactor N * thirdLargestPrimeFactor N := by
  have h6499 : 6499 ≤ largestPrimeFactor N * secondLargestPrimeFactor N :=
    largestPrimeFactor_mul_secondLargestPrimeFactor_ge_6499 h_qpn
  have h29 : 29 ≤ thirdLargestPrimeFactor N := thirdLargestPrimeFactor_ge_29 h_qpn
  exact le_trans (by decide : 188471 ≤ 6499 * 29) (Nat.mul_le_mul h6499 h29)

/-- Unconditional existential witness of three distinct prime factors `p < q < r`
    dividing `N` with `29 ≤ p`, `53 ≤ q`, and `97 ≤ r`. -/
@[ualbf_core_theorem]
theorem exists_three_primes_dvd_ge_29_53_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ 29 ≤ p ∧ 53 ≤ q ∧ 97 ≤ r := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hpd, hqd, hrd, hp29, hq67, hr97⟩ :=
    exists_three_primes_dvd_ge_29_67_97 h_qpn
  exact ⟨p, q, r, hp, hq, hr, hpq, hqr, hpd, hqd, hrd, hp29,
    le_trans (by decide : 53 ≤ 67) hq67, hr97⟩

/-- Unconditional triple-product lower bound `149089 ≤ P^+(N) * P_2^+(N) * P_3^+(N)`
    for every quasiperfect number `N` (`97 * 53 * 29 = 149089`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_mul_second_mul_third_ge_149089 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    149089 ≤ largestPrimeFactor N * secondLargestPrimeFactor N * thirdLargestPrimeFactor N :=
  le_trans (by decide : 149089 ≤ 188471)
    (largestPrimeFactor_mul_second_mul_third_ge_188471 h_qpn)

/-- Unconditional lower bound `101 ≤ P^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) via the incremental fixed-max-prime
    verifier refuting `P^+(N) = 97` given `P^+(N) ≥ 97` and `P_2^+(N) ≥ 67` over 78
    prefix-sharded certificates (2,302 leaves, zero custom axioms, zero `sorry`,
    zero `native_decide`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_101 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    101 ≤ largestPrimeFactor N :=
  verifyFixedMaxPrimeSharded_sound omegaBoundsHyp improvedPrimeFloorTable_valid 97 101 67
    Smoothness101Cert.smoothness101Primes 11 7
    Smoothness101Cert.smoothness101Specs
    Smoothness101Cert.smoothness101ShardCerts
    (by decide : 1 ≤ 67)
    Smoothness101Cert.smoothness101Pool_ok
    Smoothness101Cert.smoothness101Gap_ok
    Smoothness101Cert.smoothness101Skel_ok
    Smoothness101Cert.smoothness101Shards_ok
    (fun _ hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N h_qpn (largestPrimeFactor_ge_97 h_qpn) (secondLargestPrimeFactor_ge_67 h_qpn)

/-- Unconditional existential prime witness for `P^+(N) ≥ 101`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `101 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_101 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 101 ≤ p := by
  have h101 : 101 ≤ largestPrimeFactor N := largestPrimeFactor_ge_101 h_qpn
  obtain ⟨p, hp_mem, hp_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 101) h101)
  exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem, hp_eq.symm ▸ h101⟩

/-- Unconditional lower bound `103 ≤ P^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) via the incremental fixed-max-prime
    verifier with the three-way `p = 17` split (`17^2 || N`, `17^8 | N`, `17 ∤ N`)
    refuting `P^+(N) = 101` given `P^+(N) ≥ 101` and `P_2^+(N) ≥ 67` over 118
    prefix-sharded certificates (2,162 leaves, zero custom axioms, zero `sorry`,
    zero `native_decide`). -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_103 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    103 ≤ largestPrimeFactor N :=
  verifyFixedMaxPrimeSharded_sound omegaBoundsHyp improvedPrimeFloorTable_valid 101 103 67
    Smoothness103Cert.smoothness103Primes 13 7
    Smoothness103Cert.smoothness103Specs
    Smoothness103Cert.smoothness103ShardCerts
    (by decide : 1 ≤ 67)
    Smoothness103Cert.smoothness103Pool_ok
    Smoothness103Cert.smoothness103Gap_ok
    Smoothness103Cert.smoothness103Skel_ok
    Smoothness103Cert.smoothness103Shards_ok
    (fun _ hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N h_qpn (largestPrimeFactor_ge_101 h_qpn) (secondLargestPrimeFactor_ge_67 h_qpn)

/-- Unconditional existential prime witness for `P^+(N) ≥ 103`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `103 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_103 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 103 ≤ p := by
  have h103 : 103 ≤ largestPrimeFactor N := largestPrimeFactor_ge_103 h_qpn
  obtain ⟨p, hp_mem, hp_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 103) h103)
  exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem, hp_eq.symm ▸ h103⟩

/-- Unconditional existential witness of two distinct prime factors `p < q` dividing `N`
    with `67 ≤ p` and `101 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_two_primes_dvd_ge_67_101 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ N ∧ q ∣ N ∧ 67 ≤ p ∧ 101 ≤ q := by
  have h101 : 101 ≤ largestPrimeFactor N := largestPrimeFactor_ge_101 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 101) h101)
  obtain ⟨p, hp_erase, hp_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  have hp_mem : p ∈ N.primeFactors := Finset.mem_of_mem_erase hp_erase
  have hlt : p < q := by
    rw [hp_eq, hq_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  exact ⟨p, q, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    hlt, Nat.dvd_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    hp_eq.symm ▸ h67, hq_eq.symm ▸ h101⟩

/-- Unconditional lower bound `23 ≤ P_4^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) via the 55-node, 0-leaf multi-prime
    cofactor certificate with exact `(354816/188471, 2)` abundancy trapping
    (`P_1 ≥ 97`, `P_2 ≥ 67`, `P_3 ≥ 29`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem fourthLargestPrimeFactor_ge_23 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    23 ≤ fourthLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  have h29 : 29 ≤ thirdLargestPrimeFactor N := thirdLargestPrimeFactor_ge_29 h_qpn
  obtain ⟨P1, hP1_mem, hP1_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  obtain ⟨P2, hP2_erase, hP2_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  obtain ⟨P3, hP3_erase2, hP3_eq⟩ :=
    exists_mem_primeFactors_eq_thirdLargestPrimeFactor (le_trans (by decide : 1 ≤ 29) h29)
  have hP2_mem : P2 ∈ N.primeFactors := Finset.mem_of_mem_erase hP2_erase
  have hP3_mem : P3 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP3_erase2)
  have h12 : P1 ≠ P2 := by
    have h := (Finset.mem_erase.mp hP2_erase).1; rw [← hP1_eq] at h; exact h.symm
  have h23 : P2 ≠ P3 := by
    have h := (Finset.mem_erase.mp hP3_erase2).1; rw [← hP2_eq] at h; exact h.symm
  have h13 : P1 ≠ P3 := by
    have h := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hP3_erase2)).1
    rw [← hP1_eq] at h; exact h.symm
  let stripped : Finset ℕ := {P1, P2, P3}
  have hsub : stripped ⊆ N.primeFactors := by
    intro q hq; simp only [stripped, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcard : stripped.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hge29 : ∀ q ∈ stripped, 29 ≤ q := by
    intro q hq; simp only [stripped, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> omega
  obtain ⟨hstarve, hovf⟩ := UALBF.QPN.SecondLargest.abundancy_trap_cofactor_three_primes
    h_qpn hP1_mem hP2_mem hP3_mem h12 h13 h23 (by decide) (by decide) (by decide)
    (hP1_eq.symm ▸ h97) (hP2_eq.symm ▸ h67) (hP3_eq.symm ▸ h29)
    (by decide : 0 < 188471)
    (by decide : 354816 * (97 * (67 * 29)) ≤ 2 * ((97 - 1) * ((67 - 1) * (29 - 1))) * 188471)
  obtain ⟨p, hp_mem, hp_ge⟩ := UALBF.QPN.SecondLargest.verifyMultiPrimeBound_sound
    omegaBoundsHyp improvedPrimeFloorTable_valid 23 3 29 354816
    188471 true UALBF.QPN.SecondLargest.FourthLargest23Cert.fourthLargest23Primes 0
    UALBF.QPN.SecondLargest.FourthLargest23Cert.fourthLargest23Pool_ok
    UALBF.QPN.SecondLargest.FourthLargest23Cert.fourthLargest23DFS_ok
    (fun _ N' hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N stripped h_qpn hsub hcard hge29 hstarve hovf
  have hp_erase : p ∈ ((N.primeFactors.erase (largestPrimeFactor N)).erase
      (secondLargestPrimeFactor N)).erase (thirdLargestPrimeFactor N) := by
    simp only [stripped, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp_mem
    exact Finset.mem_erase.mpr ⟨hP3_eq ▸ hp_mem.2.2.2,
      Finset.mem_erase.mpr ⟨hP2_eq ▸ hp_mem.2.2.1,
        Finset.mem_erase.mpr ⟨hP1_eq ▸ hp_mem.2.1, hp_mem.1⟩⟩⟩
  exact le_trans hp_ge (fourthLargestPrimeFactor_ge_of_mem hp_erase)

/-- Existential witness of four distinct prime factors `23 ≤ p < q < r < s` with `29 ≤ q, 67 ≤ r, 97 ≤ s`. -/
@[ualbf_core_theorem]
theorem exists_four_primes_dvd_ge_23_29_67_97 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p < q ∧ q < r ∧ r < s ∧
      p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ s ∣ N ∧ 23 ≤ p ∧ 29 ≤ q ∧ 67 ≤ r ∧ 97 ≤ s := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  have h29 : 29 ≤ thirdLargestPrimeFactor N := thirdLargestPrimeFactor_ge_29 h_qpn
  have h23 : 23 ≤ fourthLargestPrimeFactor N := fourthLargestPrimeFactor_ge_23 h_qpn
  obtain ⟨s, hs_mem, hs_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide) h97)
  obtain ⟨r, hr_erase, hr_eq⟩ := exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide) h67)
  obtain ⟨q, hq_erase2, hq_eq⟩ := exists_mem_primeFactors_eq_thirdLargestPrimeFactor (le_trans (by decide) h29)
  obtain ⟨p, hp_erase3, hp_eq⟩ := exists_mem_primeFactors_eq_fourthLargestPrimeFactor (le_trans (by decide) h23)
  have hr_mem : r ∈ N.primeFactors := Finset.mem_of_mem_erase hr_erase
  have hq_mem : q ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_erase2)
  have hp_mem : p ∈ N.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_erase3))
  exact ⟨p, q, r, s, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    Nat.prime_of_mem_primeFactors hr_mem, Nat.prime_of_mem_primeFactors hs_mem,
    hp_eq.symm ▸ hq_eq.symm ▸ fourthLargestPrimeFactor_lt_thirdLargestPrimeFactor (le_trans (by decide) h23),
    hq_eq.symm ▸ hr_eq.symm ▸ thirdLargestPrimeFactor_lt_secondLargestPrimeFactor (le_trans (by decide) h29),
    hr_eq.symm ▸ hs_eq.symm ▸ secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide) h67),
    Nat.dvd_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    Nat.dvd_of_mem_primeFactors hr_mem, Nat.dvd_of_mem_primeFactors hs_mem,
    hp_eq.symm ▸ h23, hq_eq.symm ▸ h29, hr_eq.symm ▸ h67, hs_eq.symm ▸ h97⟩

/-- Unconditional four-prime product bound `4334833 ≤ P^+(N) * P_2^+(N) * P_3^+(N) * P_4^+(N)`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_mul_second_mul_third_mul_fourth_ge_4334833 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    4334833 ≤ largestPrimeFactor N * secondLargestPrimeFactor N * thirdLargestPrimeFactor N *
      fourthLargestPrimeFactor N :=
  le_trans (by decide : 4334833 ≤ 188471 * 23)
    (Nat.mul_le_mul (largestPrimeFactor_mul_second_mul_third_ge_188471 h_qpn)
      (fourthLargestPrimeFactor_ge_23 h_qpn))

/-- Unconditional lower bound `31 ≤ P_3^+(N)` via the 2-leaf `.p2Interval` pair-trapping certificate (`rfl`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem thirdLargestPrimeFactor_ge_31 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    31 ≤ thirdLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h67 : 67 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_67 h_qpn
  obtain ⟨P1, hP1_mem, hP1_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide) h97)
  obtain ⟨P2, hP2_erase, hP2_eq⟩ := exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide) h67)
  have hP2_mem : P2 ∈ N.primeFactors := Finset.mem_of_mem_erase hP2_erase
  have hP2_lt_P1 : P2 < P1 := by
    rw [hP2_eq, hP1_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 67) h67)
  obtain ⟨hstarve, hovf⟩ := UALBF.QPN.SecondLargest.abundancy_trap_cofactor_two_primes
    h_qpn hP1_mem hP2_mem (by omega) (by decide) (by decide) (hP1_eq.symm ▸ h97) (hP2_eq.symm ▸ h67)
    (by decide : 0 < 6499) (by decide : 12672 * (97 * 67) ≤ 2 * ((97 - 1) * (67 - 1)) * 6499)
  obtain ⟨p, hp_mem, hp_ge⟩ := UALBF.QPN.SecondLargest.verifyTwoPrimeBound_sound
    omegaBoundsHyp improvedPrimeFloorTable_valid 31 67 12672 6499
    true UALBF.QPN.SecondLargest.ThirdLargest31Cert.thirdLargest31Primes 7
    UALBF.QPN.SecondLargest.ThirdLargest31Cert.thirdLargest31Certs
    UALBF.QPN.SecondLargest.ThirdLargest31Cert.thirdLargest31Pool_ok
    UALBF.QPN.SecondLargest.ThirdLargest31Cert.thirdLargest31DFS_ok
    (fun _ N' hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N P1 P2 h_qpn hP1_mem hP2_mem hP2_lt_P1 (hP2_eq.symm ▸ h67) hstarve hovf
  have hp_erase : p ∈ (N.primeFactors.erase (largestPrimeFactor N)).erase (secondLargestPrimeFactor N) := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp_mem
    exact Finset.mem_erase.mpr ⟨hP2_eq ▸ hp_mem.2.2, Finset.mem_erase.mpr ⟨hP1_eq ▸ hp_mem.2.1, hp_mem.1⟩⟩
  exact le_trans hp_ge (thirdLargestPrimeFactor_ge_of_mem hp_erase)

/-- Unconditional lower bound `71 ≤ P_2^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) over 67 prefix-sharded
    certificates with exact `(204/103, 2)` abundancy trapping (`P_1 ≥ 103`),
    `ω(N) ≥ 8` pruning on `3 ∣ N ∧ ¬(5 ∣ N)`, all five proven Euler ceilings,
    and finite `P`-interval closure (zero custom axioms, zero `sorry`,
    zero `native_decide`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem secondLargestPrimeFactor_ge_71 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    71 ≤ secondLargestPrimeFactor N := by
  have h103 : 103 ≤ largestPrimeFactor N := largestPrimeFactor_ge_103 h_qpn
  obtain ⟨P, hP_mem, hP_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 103) h103)
  have hP_ge : 103 ≤ P := hP_eq.symm ▸ h103
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    UALBF.QPN.SecondLargest.verifySecondLargestBoundSharded_sound
      omegaBoundsHyp improvedPrimeFloorTable_valid 71 103 204 103
      UALBF.QPN.SecondLargest.SecondLargest71Cert.secondLargest71Primes 13 7
      UALBF.QPN.SecondLargest.SecondLargest71Cert.secondLargest71Specs
      UALBF.QPN.SecondLargest.SecondLargest71Cert.secondLargest71ShardCerts
      (by decide) (by decide) (by decide)
      UALBF.QPN.SecondLargest.SecondLargest71Cert.secondLargest71Pool_ok
      UALBF.QPN.SecondLargest.SecondLargest71Cert.secondLargest71Skel_ok
      UALBF.QPN.SecondLargest.SecondLargest71Cert.secondLargest71Shards_ok
      (fun _ hq h3 h5 =>
        UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
      N P h_qpn hP_mem hP_ge
  rw [hP_eq] at hp_mem
  exact le_trans hp_ge (secondLargestPrimeFactor_ge_of_mem hp_mem)

/-- Unconditional existential witness of two distinct prime factors `p < q` dividing `N`
    with `71 ≤ p` and `103 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_two_primes_dvd_ge_71_103 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ N ∧ q ∣ N ∧ 71 ≤ p ∧ 103 ≤ q := by
  have h103 : 103 ≤ largestPrimeFactor N := largestPrimeFactor_ge_103 h_qpn
  have h71 : 71 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_71 h_qpn
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 103) h103)
  obtain ⟨p, hp_erase, hp_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 71) h71)
  have hp_mem : p ∈ N.primeFactors := Finset.mem_of_mem_erase hp_erase
  have hlt : p < q := by
    rw [hp_eq, hq_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 71) h71)
  exact ⟨p, q, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    hlt, Nat.dvd_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    hp_eq.symm ▸ h71, hq_eq.symm ▸ h103⟩

/-- Unconditional product lower bound `7313 ≤ P^+(N) * P_2^+(N)` for every quasiperfect
    number `N` (`103 * 71 = 7313`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_mul_secondLargestPrimeFactor_ge_7313 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    7313 ≤ largestPrimeFactor N * secondLargestPrimeFactor N :=
  le_trans (by decide : 7313 ≤ 103 * 71)
    (Nat.mul_le_mul (largestPrimeFactor_ge_103 h_qpn) (secondLargestPrimeFactor_ge_71 h_qpn))

/-- Unconditional lower bound `41 ≤ P_3^+(N)` via the 28-leaf `.p2Interval` pair-trapping
    certificate (`rfl`) with exact `(14280/7313, 2)` abundancy trapping (`P_1 ≥ 103`, `P_2 ≥ 71`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem thirdLargestPrimeFactor_ge_41 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    41 ≤ thirdLargestPrimeFactor N := by
  have h103 : 103 ≤ largestPrimeFactor N := largestPrimeFactor_ge_103 h_qpn
  have h71 : 71 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_71 h_qpn
  obtain ⟨P1, hP1_mem, hP1_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide) h103)
  obtain ⟨P2, hP2_erase, hP2_eq⟩ := exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide) h71)
  have hP2_mem : P2 ∈ N.primeFactors := Finset.mem_of_mem_erase hP2_erase
  have hP2_lt_P1 : P2 < P1 := by
    rw [hP2_eq, hP1_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 71) h71)
  obtain ⟨hstarve, hovf⟩ := UALBF.QPN.SecondLargest.abundancy_trap_cofactor_two_primes
    h_qpn hP1_mem hP2_mem (by omega) (by decide) (by decide) (hP1_eq.symm ▸ h103) (hP2_eq.symm ▸ h71)
    (by decide : 0 < 7313) (by decide : 14280 * (103 * 71) ≤ 2 * ((103 - 1) * (71 - 1)) * 7313)
  obtain ⟨p, hp_mem, hp_ge⟩ := UALBF.QPN.SecondLargest.verifyTwoPrimeSweepBound_sound
    omegaBoundsHyp improvedPrimeFloorTable_valid 41 71 14280 7313
    true UALBF.QPN.SecondLargest.ThirdLargest41Cert.thirdLargest41Primes 14
    UALBF.QPN.SecondLargest.ThirdLargest41Cert.thirdLargest41Certs
    UALBF.QPN.SecondLargest.ThirdLargest41Cert.thirdLargest41Pool_ok
    UALBF.QPN.SecondLargest.ThirdLargest41Cert.thirdLargest41DFS_ok
    (fun _ N' hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N P1 P2 h_qpn hP1_mem hP2_mem hP2_lt_P1 (hP2_eq.symm ▸ h71) hstarve hovf
  have hp_erase : p ∈ (N.primeFactors.erase (largestPrimeFactor N)).erase (secondLargestPrimeFactor N) := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp_mem
    exact Finset.mem_erase.mpr ⟨hP2_eq ▸ hp_mem.2.2, Finset.mem_erase.mpr ⟨hP1_eq ▸ hp_mem.2.1, hp_mem.1⟩⟩
  exact le_trans hp_ge (thirdLargestPrimeFactor_ge_of_mem hp_erase)

/-- Unconditional existential witness of three distinct prime factors `p < q < r` dividing `N`
    with `41 ≤ p`, `71 ≤ q`, and `103 ≤ r`. -/
@[ualbf_core_theorem]
theorem exists_three_primes_dvd_ge_41_71_103 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ 41 ≤ p ∧ 71 ≤ q ∧ 103 ≤ r := by
  have h103 : 103 ≤ largestPrimeFactor N := largestPrimeFactor_ge_103 h_qpn
  have h71 : 71 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_71 h_qpn
  have h41 : 41 ≤ thirdLargestPrimeFactor N := thirdLargestPrimeFactor_ge_41 h_qpn
  obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide) h103)
  obtain ⟨q, hq_erase, hq_eq⟩ := exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide) h71)
  obtain ⟨p, hp_erase2, hp_eq⟩ := exists_mem_primeFactors_eq_thirdLargestPrimeFactor (le_trans (by decide) h41)
  have hq_mem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq_erase
  have hp_mem : p ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_erase2)
  exact ⟨p, q, r, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    Nat.prime_of_mem_primeFactors hr_mem,
    hp_eq.symm ▸ hq_eq.symm ▸ thirdLargestPrimeFactor_lt_secondLargestPrimeFactor (le_trans (by decide) h41),
    hq_eq.symm ▸ hr_eq.symm ▸ secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide) h71),
    Nat.dvd_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    Nat.dvd_of_mem_primeFactors hr_mem, hp_eq.symm ▸ h41, hq_eq.symm ▸ h71, hr_eq.symm ▸ h103⟩

/-- Unconditional three-prime product bound `299833 ≤ P^+(N) * P_2^+(N) * P_3^+(N)`
    (`103 * 71 * 41 = 299833`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_mul_second_mul_third_ge_299833 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    299833 ≤ largestPrimeFactor N * secondLargestPrimeFactor N * thirdLargestPrimeFactor N :=
  le_trans (by decide : 299833 ≤ 7313 * 41)
    (Nat.mul_le_mul (largestPrimeFactor_mul_secondLargestPrimeFactor_ge_7313 h_qpn)
      (thirdLargestPrimeFactor_ge_41 h_qpn))

/-- Unconditional lower bound `29 ≤ P_4^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction via the 4-leaf `.p3Interval`
    triple-trapping certificate (`verifyThreePrimeBound_sound`) with exact
    `(571200/299833, 2)` abundancy trapping (`P_1 ≥ 103`, `P_2 ≥ 71`, `P_3 ≥ 41`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem fourthLargestPrimeFactor_ge_29 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    29 ≤ fourthLargestPrimeFactor N := by
  have h103 : 103 ≤ largestPrimeFactor N := largestPrimeFactor_ge_103 h_qpn
  have h71 : 71 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_71 h_qpn
  have h41 : 41 ≤ thirdLargestPrimeFactor N := thirdLargestPrimeFactor_ge_41 h_qpn
  obtain ⟨P1, hP1_mem, hP1_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide) h103)
  obtain ⟨P2, hP2_erase, hP2_eq⟩ := exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide) h71)
  obtain ⟨P3, hP3_erase2, hP3_eq⟩ := exists_mem_primeFactors_eq_thirdLargestPrimeFactor (le_trans (by decide) h41)
  have hP2_mem : P2 ∈ N.primeFactors := Finset.mem_of_mem_erase hP2_erase
  have hP3_mem : P3 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP3_erase2)
  have hP2_lt_P1 : P2 < P1 := by
    rw [hP2_eq, hP1_eq]
    exact secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide : 1 ≤ 71) h71)
  have hP3_lt_P2 : P3 < P2 := by
    rw [hP3_eq, hP2_eq]
    exact thirdLargestPrimeFactor_lt_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 41) h41)
  obtain ⟨hstarve, hovf⟩ := UALBF.QPN.SecondLargest.abundancy_trap_cofactor_three_primes
    h_qpn hP1_mem hP2_mem hP3_mem (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    (hP1_eq.symm ▸ h103) (hP2_eq.symm ▸ h71) (hP3_eq.symm ▸ h41)
    (by decide : 0 < 299833)
    (by decide : 571200 * (103 * (71 * 41)) ≤ 2 * ((103 - 1) * ((71 - 1) * (41 - 1))) * 299833)
  obtain ⟨p, hp_mem, hp_ge⟩ := UALBF.QPN.SecondLargest.verifyThreePrimeBound_sound
    omegaBoundsHyp improvedPrimeFloorTable_valid 29 41 571200 299833
    true UALBF.QPN.SecondLargest.FourthLargest29Cert.fourthLargest29Primes 16
    UALBF.QPN.SecondLargest.FourthLargest29Cert.fourthLargest29Certs
    UALBF.QPN.SecondLargest.FourthLargest29Cert.fourthLargest29Pool_ok
    UALBF.QPN.SecondLargest.FourthLargest29Cert.fourthLargest29DFS_ok
    (fun _ N' hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N P1 P2 P3 h_qpn hP1_mem hP2_mem hP3_mem hP2_lt_P1 hP3_lt_P2 (hP3_eq.symm ▸ h41) hstarve hovf
  have hp_erase : p ∈ ((N.primeFactors.erase (largestPrimeFactor N)).erase
      (secondLargestPrimeFactor N)).erase (thirdLargestPrimeFactor N) := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp_mem
    exact Finset.mem_erase.mpr ⟨hP3_eq ▸ hp_mem.2.2.2,
      Finset.mem_erase.mpr ⟨hP2_eq ▸ hp_mem.2.2.1,
        Finset.mem_erase.mpr ⟨hP1_eq ▸ hp_mem.2.1, hp_mem.1⟩⟩⟩
  exact le_trans hp_ge (fourthLargestPrimeFactor_ge_of_mem hp_erase)

/-- Existential witness of four distinct prime factors `29 ≤ p < q < r < s` with
    `41 ≤ q`, `71 ≤ r`, and `103 ≤ s`. -/
@[ualbf_core_theorem]
theorem exists_four_primes_dvd_ge_29_41_71_103 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p < q ∧ q < r ∧ r < s ∧
      p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ s ∣ N ∧ 29 ≤ p ∧ 41 ≤ q ∧ 71 ≤ r ∧ 103 ≤ s := by
  have h103 : 103 ≤ largestPrimeFactor N := largestPrimeFactor_ge_103 h_qpn
  have h71 : 71 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_71 h_qpn
  have h41 : 41 ≤ thirdLargestPrimeFactor N := thirdLargestPrimeFactor_ge_41 h_qpn
  have h29 : 29 ≤ fourthLargestPrimeFactor N := fourthLargestPrimeFactor_ge_29 h_qpn
  obtain ⟨s, hs_mem, hs_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide) h103)
  obtain ⟨r, hr_erase, hr_eq⟩ := exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide) h71)
  obtain ⟨q, hq_erase2, hq_eq⟩ := exists_mem_primeFactors_eq_thirdLargestPrimeFactor (le_trans (by decide) h41)
  obtain ⟨p, hp_erase3, hp_eq⟩ := exists_mem_primeFactors_eq_fourthLargestPrimeFactor (le_trans (by decide) h29)
  have hr_mem : r ∈ N.primeFactors := Finset.mem_of_mem_erase hr_erase
  have hq_mem : q ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_erase2)
  have hp_mem : p ∈ N.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_erase3))
  exact ⟨p, q, r, s, Nat.prime_of_mem_primeFactors hp_mem, Nat.prime_of_mem_primeFactors hq_mem,
    Nat.prime_of_mem_primeFactors hr_mem, Nat.prime_of_mem_primeFactors hs_mem,
    hp_eq.symm ▸ hq_eq.symm ▸ fourthLargestPrimeFactor_lt_thirdLargestPrimeFactor (le_trans (by decide) h29),
    hq_eq.symm ▸ hr_eq.symm ▸ thirdLargestPrimeFactor_lt_secondLargestPrimeFactor (le_trans (by decide) h41),
    hr_eq.symm ▸ hs_eq.symm ▸ secondLargestPrimeFactor_lt_largestPrimeFactor (le_trans (by decide) h71),
    Nat.dvd_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    Nat.dvd_of_mem_primeFactors hr_mem, Nat.dvd_of_mem_primeFactors hs_mem,
    hp_eq.symm ▸ h29, hq_eq.symm ▸ h41, hr_eq.symm ▸ h71, hs_eq.symm ▸ h103⟩

/-- Unconditional four-prime product bound `8695157 ≤ P^+(N) * P_2^+(N) * P_3^+(N) * P_4^+(N)`
    (`103 * 71 * 41 * 29 = 8695157`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_mul_second_mul_third_mul_fourth_ge_8695157 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    8695157 ≤ largestPrimeFactor N * secondLargestPrimeFactor N * thirdLargestPrimeFactor N *
      fourthLargestPrimeFactor N :=
  le_trans (by decide : 8695157 ≤ 299833 * 29)
    (Nat.mul_le_mul (largestPrimeFactor_mul_second_mul_third_ge_299833 h_qpn)
      (fourthLargestPrimeFactor_ge_29 h_qpn))

/-- Unconditional lower bound `107 ≤ P^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) via the incremental fixed-max-prime
    verifier with the prime 17 split (`17^2 || N`, `17^8 | N`, `17 ∤ N`) and the prime 7
    split (`7^2 || N` when `3 ∤ N`, `7^4 || N`, `7^8 | N`, `7 ∤ N`, backed by `val_7_ne_6`)
    refuting `P^+(N) = 103` given `P^+(N) ≥ 103` and `P_2^+(N) ≥ 71` over 302
    prefix-sharded certificates (3,829 leaves, zero custom axioms, zero `sorry`,
    zero `native_decide`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_ge_107 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    107 ≤ largestPrimeFactor N :=
  verifyFixedMaxPrimeSharded_sound omegaBoundsHyp improvedPrimeFloorTable_valid 103 107 71
    Smoothness107Cert.smoothness107Primes 13 8
    Smoothness107Cert.smoothness107Specs
    Smoothness107Cert.smoothness107ShardCerts
    (by decide : 1 ≤ 71)
    Smoothness107Cert.smoothness107Pool_ok
    Smoothness107Cert.smoothness107Gap_ok
    Smoothness107Cert.smoothness107Skel_ok
    Smoothness107Cert.smoothness107Shards_ok
    (fun _ hq h3 h5 => UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
    N h_qpn (largestPrimeFactor_ge_103 h_qpn) (secondLargestPrimeFactor_ge_71 h_qpn)

/-- Unconditional existential prime witness for `P^+(N) ≥ 107`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `107 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_107 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 107 ≤ p := by
  have h107 : 107 ≤ largestPrimeFactor N := largestPrimeFactor_ge_107 h_qpn
  obtain ⟨p, hp_mem, hp_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 107) h107)
  exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem, hp_eq.symm ▸ h107⟩

/-- Unconditional product lower bound `7597 ≤ P^+(N) * P_2^+(N)` for every quasiperfect
    number `N` (`107 * 71 = 7597`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_mul_secondLargestPrimeFactor_ge_7597 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    7597 ≤ largestPrimeFactor N * secondLargestPrimeFactor N :=
  le_trans (by decide : 7597 ≤ 107 * 71)
    (Nat.mul_le_mul (largestPrimeFactor_ge_107 h_qpn) (secondLargestPrimeFactor_ge_71 h_qpn))

/-- Unconditional three-prime product bound `311477 ≤ P^+(N) * P_2^+(N) * P_3^+(N)`
    (`107 * 71 * 41 = 311477`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_mul_second_mul_third_ge_311477 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    311477 ≤ largestPrimeFactor N * secondLargestPrimeFactor N * thirdLargestPrimeFactor N :=
  le_trans (by decide : 311477 ≤ 7597 * 41)
    (Nat.mul_le_mul (largestPrimeFactor_mul_secondLargestPrimeFactor_ge_7597 h_qpn)
      (thirdLargestPrimeFactor_ge_41 h_qpn))

/-- Unconditional four-prime product bound `9032833 ≤ P^+(N) * P_2^+(N) * P_3^+(N) * P_4^+(N)`
    (`107 * 71 * 41 * 29 = 9032833`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_mul_second_mul_third_mul_fourth_ge_9032833 {N : ℕ}
    (h_qpn : IsQuasiperfect N) :
    9032833 ≤ largestPrimeFactor N * secondLargestPrimeFactor N * thirdLargestPrimeFactor N *
      fourthLargestPrimeFactor N :=
  le_trans (by decide : 9032833 ≤ 311477 * 29)
    (Nat.mul_le_mul (largestPrimeFactor_mul_second_mul_third_ge_311477 h_qpn)
      (fourthLargestPrimeFactor_ge_29 h_qpn))

end UALBF.QPN.LargestPrimeFactor
