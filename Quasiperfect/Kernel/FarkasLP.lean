import Quasiperfect.Kernel.FarkasLP.Core
import Quasiperfect.Kernel.FarkasLP.PadeBounds
import Quasiperfect.Kernel.FarkasLP.LogBounds
import Quasiperfect.Kernel.FarkasLP.RowSoundness

namespace UALBF.Certificate.FarkasLP
open UALBF
open NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties
open Finset

/-! ### Part 5: Concrete Discharging Soundness & Proof-Compression Theorems -/

/-- **QPN Farkas Discharging Soundness Theorem**:
    If `checkFarkasCert (buildOmegaFarkasCert basis tailPrime k) = true`, then no
    quasiperfect number `N` with `ω(N) ≤ k` can have all its prime factors outside
    `basis` bounded below by `tailPrime`. -/
@[ualbf_core_theorem]
theorem qpn_farkas_discharging_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (basis : List ℕ) (hnodup : basis.Nodup) (hge2 : ∀ p ∈ basis, 2 ≤ p)
    (tailPrime k : ℕ) (htail_ge2 : 2 ≤ tailPrime)
    (htail : ∀ p ∈ N.primeFactors, p ∉ basis → tailPrime ≤ p)
    (hk : N.primeFactors.card ≤ k)
    (hcert : checkFarkasCert (buildOmegaFarkasCert basis tailPrime k) = true) :
    False := by
  refine checkFarkasCert_sound (buildOmegaFarkasCert basis tailPrime k) hcert
    (qpnIndicator N basis) (qpnIndicator_nonneg N basis) ?_
  intro c hc
  unfold buildOmegaFarkasCert buildBaseConstraints at hc
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | rfl | ⟨j, hj, rfl⟩
  · exact row_sound_abundancy h_qpn basis tailPrime ⟨hnodup, hge2, htail_ge2, htail⟩
  · exact row_sound_cardinality basis k ⟨hnodup, hk⟩
  · exact row_sound_unitBound basis j hj

/-! ### Part 6: Kernel-Verified Proof-Compression Demonstrations (`ω(N) ≥ 8`, `ω(N) ≥ 9`) -/

theorem coprime15Omega9Cert_valid : checkFarkasCert coprime15Omega9Cert = true := by
  decide

/-- Single-certificate Farkas-dual LP proof that every QPN coprime to 15 has `ω(N) ≥ 9`. -/
@[ualbf_core_theorem]
theorem farkas_coprime15_omega_ge_9 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : ¬ (3 ∣ N)) (h5 : ¬ (5 ∣ N)) :
    9 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 8 := by omega
  refine qpn_farkas_discharging_sound h_qpn coprime15Basis (by decide)
    (by decide) 37 8 (by decide) ?_ hk coprime15Omega9Cert_valid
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
  by_contra hlt37
  have hp_lt : p < 37 := by omega
  have hmem : p ∈ coprime15Basis := by
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
  exact hnot hmem

theorem coprime21Omega9Cert_valid : checkFarkasCert coprime21Omega9Cert = true := by
  decide

/-- Single-certificate Farkas-dual LP proof that every QPN with `3 ∤ N` and `7 ∤ N`
    has `ω(N) ≥ 9` (compressing an entire branch of `ω ≥ 9` into 10 linear rows). -/
@[ualbf_core_theorem]
theorem farkas_coprime3_not7_omega_ge_9 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : ¬ (3 ∣ N)) (h7 : ¬ (7 ∣ N)) :
    9 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 8 := by omega
  refine qpn_farkas_discharging_sound h_qpn coprime21Basis (by decide)
    (by decide) 37 8 (by decide) ?_ hk coprime21Omega9Cert_valid
  intro p hp hnot
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨⟨k, hk2⟩, _⟩ := qpn_is_odd_square h_qpn
    obtain ⟨m, hm⟩ := hp_dvd
    omega
  have hp_ne3 : p ≠ 3 := by rintro rfl; exact h3 hp_dvd
  have hp_ne7 : p ≠ 7 := by rintro rfl; exact h7 hp_dvd
  by_contra hlt37
  have hp_lt : p < 37 := by omega
  have hmem : p ∈ coprime21Basis := by
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
  exact hnot hmem

theorem div3Omega8Cert_valid : checkFarkasCert div3Omega8Cert = true := by
  decide

/-- Single-certificate Farkas-dual LP proof that every QPN with `5, 7, 11, 13 ∤ N`
    has `ω(N) ≥ 8` (discharging the `3 ∣ N` tail regime in 9 linear rows). -/
@[ualbf_core_theorem]
theorem farkas_div3_tail_omega_ge_8 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h5 : ¬ (5 ∣ N)) (h7 : ¬ (7 ∣ N)) (h11 : ¬ (11 ∣ N)) (h13 : ¬ (13 ∣ N)) :
    8 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 7 := by omega
  refine qpn_farkas_discharging_sound h_qpn div3TailBasis (by decide)
    (by decide) 41 7 (by decide) ?_ hk div3Omega8Cert_valid
  intro p hp hnot
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨⟨k, hk2⟩, _⟩ := qpn_is_odd_square h_qpn
    obtain ⟨m, hm⟩ := hp_dvd
    omega
  have hp_ne5 : p ≠ 5 := by rintro rfl; exact h5 hp_dvd
  have hp_ne7 : p ≠ 7 := by rintro rfl; exact h7 hp_dvd
  have hp_ne11 : p ≠ 11 := by rintro rfl; exact h11 hp_dvd
  have hp_ne13 : p ≠ 13 := by rintro rfl; exact h13 hp_dvd
  by_contra hlt41
  have hp_lt : p < 41 := by omega
  have hmem : p ∈ div3TailBasis := by
    have hp_ge3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
  exact hnot hmem

end UALBF.Certificate.FarkasLP
