import Quasiperfect.Kernel.HagisCohenVerifier.Primitives
import Quasiperfect.Kernel.HagisCohenVerifier.LastPrime
import Quasiperfect.Kernel.HagisCohenVerifier.Sweep
import Quasiperfect.Kernel.HagisCohenVerifier.Verify
/-!
# Soundness Proof for the Reflective Certificate Verifier (Hagis & Cohen 1982)

Re-exports the modular soundness proof for `Quasiperfect.Kernel.HagisCohenCore`
and provides the top-level omega-bound theorems.
-/

namespace UALBF.QPN.HagisCohen

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness

/-- Generalized 3-divisible soundness entry point: any verified certificate starting at
    `[{ p := 3, e := 4, fixed := false }]` with `lastP = 3` and `rem = k - 1`
    refutes all 3-divisible quasiperfect numbers with `≤ k` distinct prime factors. -/
theorem qpn_div_3_omega_bound_of_cert_k {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [{ p := 3, e := 4, fixed := false }] 3 (k - 1) = true) :
    False := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h3_ge4 : 4 ≤ N.factorization 3 := by
    have h4 := qpn_exp_mod8_3 h_qpn h3_mem (by decide)
    have h2 := qpn_factorization_ge_two h_qpn h3_mem
    omega
  have hs : ValidState N [{ p := 3, e := 4, fixed := false }] 3 (k - 1) := by
    refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨h3_mem, h3_ge4, fun h => by cases h⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; exact le_rfl
    · intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      by_cases hp3 : p = 3
      · left; simp [hp3]
      · right; have := hp_prime.two_le; omega
    · have hset : (([{ p := 3, e := 4, fixed := false }] : List Entry).map (·.p)).toFinset = {3} := by
        simp
      rw [hset, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h3_mem]
      omega
  exact verifyCert_sound h_qpn fuel c _ 3 (k - 1) hcert hs

/-- Top-level soundness entry point: any verified certificate starting at
    `[{ p := 3, e := 4, fixed := false }]` with `lastP = 3` and `rem = 5`
    refutes all 3-divisible quasiperfect numbers with `≤ 6` distinct prime factors. -/
theorem qpn_div_3_omega_bound_of_cert {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h_le6 : N.primeFactors.card ≤ 6)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [{ p := 3, e := 4, fixed := false }] 3 5 = true) :
    False :=
  qpn_div_3_omega_bound_of_cert_k h_qpn h3 6 h_le6 fuel c hcert

/-- Top-level soundness entry point for quasiperfect numbers coprime to 3:
    any verified certificate starting at `[]` with `lastP = 3` and `rem = k`
    refutes all quasiperfect numbers with `gcd(N, 3) = 1` and `≤ k` distinct prime factors. -/
theorem qpn_coprime_3_omega_bound_of_cert {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop : N.gcd 3 = 1)
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [] 3 k = true) :
    False := by
  have hs : ValidState N [] 3 k := by
    refine ⟨⟨by simp, fun x hx => by simp at hx⟩, fun x hx => by simp at hx, ?_, ?_⟩
    · intro p hp
      right
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        have h3dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h3gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3dvd (dvd_refl 3)
        rw [h_cop] at h3gcd
        omega
      have := hp_prime.two_le
      omega
    · simp [h_lek]
  exact verifyCert_sound h_qpn fuel c [] 3 k hcert hs

/-- Top-level soundness entry point for quasiperfect numbers coprime to 3 with an
    explicit Euler-ceiling hypothesis `(N : ℚ) / (N.totient : ℚ) < (ceilNum : ℚ) / (ceilDen : ℚ)`.
    Allows `Cert.eulerCeiling ceilNum ceilDen` leaves without importing `AbundancyBound.lean`. -/
theorem qpn_coprime_3_omega_bound_of_cert_with_ceiling {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop : N.gcd 3 = 1)
    (ceilNum ceilDen : ℕ)
    (h_ceil : (N : ℚ) / (N.totient : ℚ) < (ceilNum : ℚ) / (ceilDen : ℚ))
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCertWithCeiling ceilNum ceilDen fuel c [] 3 k = true) :
    False := by
  have hs : ValidState N [] 3 k := by
    refine ⟨⟨by simp, fun x hx => by simp at hx⟩, fun x hx => by simp at hx, ?_, ?_⟩
    · intro p hp
      right
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        have h3dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h3gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3dvd (dvd_refl 3)
        rw [h_cop] at h3gcd
        omega
      have := hp_prime.two_le
      omega
    · simp [h_lek]
  exact verifyCertWithCeiling_sound h_qpn ceilNum ceilDen (fun _ => h_ceil) fuel c [] 3 k hcert hs

/-- Top-level soundness entry point for quasiperfect numbers coprime to 15:
    any verified certificate starting at `[]` with `lastP = 5` and `rem = k`
    refutes all quasiperfect numbers with `gcd(N, 15) = 1` and `≤ k` distinct prime factors. -/
theorem qpn_coprime_15_omega_bound_of_cert {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_cop : N.gcd 15 = 1)
    (k : ℕ) (h_lek : N.primeFactors.card ≤ k)
    (fuel : ℕ) (c : Cert)
    (hcert : verifyCert fuel c [] 5 k = true) :
    False := by
  have hs : ValidState N [] 5 k := by
    refine ⟨⟨by simp, fun x hx => by simp at hx⟩, fun x hx => by simp at hx, ?_, ?_⟩
    · intro p hp
      right
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := by
        rintro rfl
        have h3dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h3gcd : 3 ∣ N.gcd 15 := Nat.dvd_gcd h3dvd (by decide)
        rw [h_cop] at h3gcd
        omega
      have hp_ne5 : p ≠ 5 := by
        rintro rfl
        have h5dvd : 5 ∣ N := Nat.dvd_of_mem_primeFactors hp
        have h5gcd : 5 ∣ N.gcd 15 := Nat.dvd_gcd h5dvd (by decide)
        rw [h_cop] at h5gcd
        omega
      have := hp_prime.two_le
      omega
    · simp [h_lek]
  exact verifyCert_sound h_qpn fuel c [] 5 k hcert hs

end UALBF.QPN.HagisCohen

