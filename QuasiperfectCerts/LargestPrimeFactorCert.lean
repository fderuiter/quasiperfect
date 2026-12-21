import Quasiperfect.LargestPrimeFactor
import Quasiperfect.Kernel.SecondLargestVerifier
import Quasiperfect.Kernel.SmoothnessStraddleVerifier
import QuasiperfectCerts.Div3Omega8Cert
import QuasiperfectCerts.SecondLargest53CertAssembly
import QuasiperfectCerts.SecondLargest67CertAssembly
import QuasiperfectCerts.SigmaSmoothness139Cert
import QuasiperfectCerts.SigmaSmoothness281Cert
import QuasiperfectCerts.Smoothness101CertAssembly
import QuasiperfectCerts.Smoothness97CertAssembly
import QuasiperfectCerts.ThirdLargest29Cert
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
    UALBF.QPN.SecondLargest.verifySecondLargestBoundSharded_sound 67 97 192 97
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
    proved purely by Lean 4 kernel reduction (`rfl`) via the 0-leaf multi-prime
    cofactor certificate with exact `(9984/5141, 2)` abundancy trapping and the
    unconditional `3 ∣ N, 5 ∤ N → ω(N) ≥ 8` branch (zero custom axioms, zero
    `sorry`, zero `native_decide`). -/
@[ualbf_core_theorem]
theorem thirdLargestPrimeFactor_ge_29 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    29 ≤ thirdLargestPrimeFactor N := by
  have h97 : 97 ≤ largestPrimeFactor N := largestPrimeFactor_ge_97 h_qpn
  have h53 : 53 ≤ secondLargestPrimeFactor N := secondLargestPrimeFactor_ge_53 h_qpn
  obtain ⟨P1, hP1_mem, hP1_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 97) h97)
  obtain ⟨P2, hP2_erase, hP2_eq⟩ :=
    exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans (by decide : 1 ≤ 53) h53)
  have hP2_mem : P2 ∈ N.primeFactors := Finset.mem_of_mem_erase hP2_erase
  have hP1_ne_P2 : P1 ≠ P2 := by
    have hne := (Finset.mem_erase.mp hP2_erase).1
    rw [← hP1_eq] at hne
    exact hne.symm
  have hP1_ge : 97 ≤ P1 := hP1_eq.symm ▸ h97
  have hP2_ge : 53 ≤ P2 := hP2_eq.symm ▸ h53
  let stripped : Finset ℕ := {P1, P2}
  have hsub : stripped ⊆ N.primeFactors := by
    intro q hq
    simp only [stripped, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hcard : stripped.card = 2 := Finset.card_pair hP1_ne_P2
  have hge53 : ∀ q ∈ stripped, 53 ≤ q := by
    intro q hq
    simp only [stripped, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> omega
  have hsdiff_eq : N.primeFactors \ stripped = (N.primeFactors.erase P1).erase P2 := by
    ext q
    simp only [stripped, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase, not_or]
    tauto
  obtain ⟨hstarve, hovf⟩ :=
    UALBF.QPN.SecondLargest.abundancy_trap_cofactor_two_primes
      h_qpn hP1_mem hP2_mem hP1_ne_P2 hP1_ge hP2_ge
  rw [← hsdiff_eq] at hstarve hovf
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    UALBF.QPN.SecondLargest.verifyMultiPrimeBound_sound 29 2 53 9984 5141 true
      UALBF.QPN.SecondLargest.ThirdLargest29Cert.thirdLargest29Primes 0
      UALBF.QPN.SecondLargest.ThirdLargest29Cert.thirdLargest29Pool_ok
      UALBF.QPN.SecondLargest.ThirdLargest29Cert.thirdLargest29DFS_ok
      (fun _ N' hq h3 h5 =>
        UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 hq h3 h5)
      N stripped h_qpn hsub hcard hge53 hstarve hovf
  rw [hsdiff_eq, hP1_eq, hP2_eq] at hp_mem
  exact le_trans hp_ge (thirdLargestPrimeFactor_ge_of_mem hp_mem)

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
  verifyFixedMaxPrimeSharded_sound 97 101 67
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

end UALBF.QPN.LargestPrimeFactor
