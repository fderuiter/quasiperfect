import Quasiperfect.Kernel.FarkasLP

/-!
# Tight Frontier Lower Bounds via Pure-Kernel General Farkas LP Soundness

Wires tight quasiperfect number frontier regimes directly to
`UALBF.Certificate.FarkasLP.qpn_general_farkas_sound` and pure-kernel `decide`:
1. `farkas_div3_tail_omega_ge_9`: refutes `5, 7, 11, 13 ∤ N` with `ω(N) ≤ 8`
   (covering the tight `3 ∣ N, {5, 7, 11, 13} ∤ N` regime with exact margin `-8.566e-3`,
   previously unreachable under the coarse cubic bound).
2. `farkas_coprime3_pair_excl_omega_ge_9` and `coprime3PairExclOmega9_not_qpn`:
   upgrades the pairwise cyclotomic exclusion certificate `x_5 + x_7 ≤ 1` from
   abstract LP validity to a machine-checked `¬ IsQuasiperfect N` theorem.
-/

namespace UALBF.QPN.FarkasFrontier

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.Certificate.FarkasLP

/-- Pure-kernel verification of the 9-row typed Farkas certificate refuting
    `{5, 7, 11, 13} ∤ N ∧ ω(N) ≤ 8`. -/
theorem div3TailOmega9_cert_valid :
    checkQPNFarkasCert div3TailBasis div3TailOmega9Rows div3TailOmega9Mults = true := by
  decide

/-- Single-certificate general Farkas-dual LP proof that every quasiperfect number
    with `5, 7, 11, 13 ∤ N` has `ω(N) ≥ 9` (refuting the tight `3 ∣ N`,
    `{5, 7, 11, 13} ∤ N`, `ω(N) ≤ 8` regime via Padé log-Euler bounds and
    9-digit `log 2`). -/
@[ualbf_core_theorem]
theorem farkas_div3_tail_omega_ge_9 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h5 : ¬ (5 ∣ N)) (h7 : ¬ (7 ∣ N)) (h11 : ¬ (11 ∣ N)) (h13 : ¬ (13 ∣ N)) :
    9 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 8 := by omega
  have htail : ∀ p ∈ N.primeFactors, p ∉ div3TailBasis → 41 ≤ p := by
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
  refine qpn_general_farkas_sound h_qpn div3TailBasis div3TailOmega9Rows div3TailOmega9Mults
    div3TailOmega9_cert_valid ?_
  intro r hr
  unfold div3TailOmega9Rows buildOmegaQPNRows at hr
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
  · exact ⟨by decide, by decide, by decide, htail⟩
  · exact ⟨by decide, hk⟩
  · exact hj

/-- Pure-kernel verification of the 11-row typed Farkas certificate with pairwise
    cyclotomic exclusion `x_5 + x_7 ≤ 1` refuting `3 ∤ N ∧ ω(N) ≤ 8`. -/
theorem coprime3PairExclOmega9_cert_valid :
    checkQPNFarkasCert coprime3PairExclBasis coprime3PairExclOmega9Rows
      coprime3PairExclOmega9Mults = true := by
  decide

/-- Single-certificate general Farkas-dual LP proof that every quasiperfect number
    with `3 ∤ N` and pairwise exclusion `¬ (5 ∣ N ∧ 7 ∣ N)` has `ω(N) ≥ 9`. -/
@[ualbf_core_theorem]
theorem farkas_coprime3_pair_excl_omega_ge_9 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : ¬ (3 ∣ N)) (hpair : ¬ (5 ∣ N ∧ 7 ∣ N)) :
    9 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 8 := by omega
  have htail : ∀ p ∈ N.primeFactors, p ∉ coprime3PairExclBasis → 31 ≤ p := by
    intro p hp hnot
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨⟨k, hk2⟩, _⟩ := qpn_is_odd_square h_qpn
      obtain ⟨m, hm⟩ := hp_dvd
      omega
    have hp_ne3 : p ≠ 3 := by rintro rfl; exact h3 hp_dvd
    by_contra hlt31
    have hp_lt : p < 31 := by omega
    have hmem : p ∈ coprime3PairExclBasis := by
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
    exact hnot hmem
  refine qpn_general_farkas_sound h_qpn coprime3PairExclBasis coprime3PairExclOmega9Rows
    coprime3PairExclOmega9Mults coprime3PairExclOmega9_cert_valid ?_
  intro r hr
  unfold coprime3PairExclOmega9Rows buildPairExclQPNRows buildOmegaQPNRows at hr
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | ⟨j, hj, rfl⟩) | rfl
  · exact ⟨by decide, by decide, by decide, htail⟩
  · exact ⟨by decide, hk⟩
  · exact hj
  · exact ⟨by decide, 5, 7, rfl, rfl, hpair⟩

/-- Machine-checked `¬ IsQuasiperfect N` upgrade of `coprime3PairExclOmega9Cert`:
    no number `N` with `3 ∤ N`, `¬ (5 ∣ N ∧ 7 ∣ N)`, and `ω(N) ≤ 8` is quasiperfect. -/
@[ualbf_core_theorem]
theorem coprime3PairExclOmega9_not_qpn {N : ℕ}
    (h3 : ¬ (3 ∣ N)) (hpair : ¬ (5 ∣ N ∧ 7 ∣ N)) (hk : N.primeFactors.card ≤ 8) :
    ¬ IsQuasiperfect N := by
  intro h_qpn
  have hge9 := farkas_coprime3_pair_excl_omega_ge_9 h_qpn h3 hpair
  omega

end UALBF.QPN.FarkasFrontier
