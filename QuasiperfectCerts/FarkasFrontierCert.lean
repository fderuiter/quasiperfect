import Quasiperfect.Kernel.FarkasLP

/-!
# Layer 3 Pure-Kernel Farkas-Dual LP Frontier Certificates

Isolates larger multi-row Farkas-dual LP certificates in Layer 3 (`QuasiperfectCerts/`)
and connects them to unconditional quasiperfect number lower bounds via
`UALBF.Certificate.FarkasLP.qpn_general_farkas_sound`.
-/

namespace UALBF.QPN.FarkasFrontierCert

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.Certificate.FarkasLP

/-- Prime basis for coprime-to-15 (`3 ∤ N`, `5 ∤ N`) refuting `ω(N) ≤ 14` in 16 linear rows. -/
def coprime15Omega15Basis : List Nat :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59]

/-- Typed QPN rows for the coprime-to-15 `ω(N) ≤ 14` regime (`tailPrime = 61`). -/
def coprime15Omega15Rows : List QPNLinearRow :=
  buildOmegaQPNRows coprime15Omega15Basis 61 14

/-- Dual multipliers for `coprime15Omega15Rows`. -/
def coprime15Omega15Mults : List QNum :=
  buildBaseMultipliers coprime15Omega15Basis 61

/-- Pure-kernel verification of the 16-row coprime-to-15 `ω(N) ≥ 15` Farkas certificate. -/
theorem coprime15Omega15_cert_valid :
    checkQPNFarkasCert coprime15Omega15Basis coprime15Omega15Rows coprime15Omega15Mults = true := by
  decide

/-- Single-certificate 16-row Farkas-dual LP proof that every quasiperfect number
    coprime to 15 has at least 15 distinct prime factors (`ω(N) ≥ 15`). -/
@[ualbf_core_theorem]
theorem farkas_coprime15_omega_ge_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : ¬ (3 ∣ N)) (h5 : ¬ (5 ∣ N)) :
    15 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 14 := by omega
  have htail : ∀ p ∈ N.primeFactors, p ∉ coprime15Omega15Basis → 61 ≤ p := by
    intro p hp hnot
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨⟨k, hk2⟩, _⟩ := qpn_is_odd_square h_qpn
      obtain ⟨m, hm⟩ := hp_dvd
      omega
    have hp_ne3 : p ≠ 3 := by rintro rfl; exact h3 hp_dvd
    have hp_ne5 : p ≠ 5 := by rintro rfl; exact h5 hp_dvd
    by_contra hlt61
    have hp_lt : p < 61 := by omega
    have hmem : p ∈ coprime15Omega15Basis := by
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
    exact hnot hmem
  refine qpn_general_farkas_sound h_qpn coprime15Omega15Basis coprime15Omega15Rows
    coprime15Omega15Mults coprime15Omega15_cert_valid ?_
  intro r hr
  unfold coprime15Omega15Rows buildOmegaQPNRows at hr
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
  · exact ⟨by decide, by decide, by decide, htail⟩
  · exact ⟨by decide, hk⟩
  · exact hj

end UALBF.QPN.FarkasFrontierCert
