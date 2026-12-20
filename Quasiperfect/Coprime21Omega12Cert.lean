import Quasiperfect.Kernel.HagisCohenVerifier
import Quasiperfect.AbundancyBound
import Quasiperfect.PrasadSunitha
import Quasiperfect.BaselineLowerBound
import Quasiperfect.CoprimePartitionOmega
import Quasiperfect.Constants

/-!
# Pure-Kernel 12-Factor and Odd-Square Bounds for `gcd(N, 21) = 1`

Proves unconditionally that every quasiperfect number `N` with `gcd(N, 21) = 1`
has at least `12` distinct prime factors (`12 ≤ N.primeFactors.card`) and satisfies
`214336419915942309497657244696025 ≤ N` (`2.143 × 10^32`), purely by Lean 4
kernel reduction (`rfl` / `decide`) with zero custom axioms, zero `sorry`, and
zero `native_decide`.

For `gcd(N, 21) = 1` and `ω(N) ≤ 11`, `qpn_coprime_15_omega_bound` (`ω(N) ≥ 16`
when `gcd(N, 15) = 1`) forces `5 ∣ N`, which supplies the proven Euler ceiling
`qpn_totient_bound_div_5_coprime_3` (`N / φ(N) < 20067 / 10000`). Starting from
`es = [{ p := 5, e := 6, fixed := false }]`, `lastP = 7`, and `rem = 10`, the
0-split certificate refutes all 6 surviving eleven-prime completions across 4
prefixes via `Cert.abundant` (`L_min ≥ 2.0001545648 > 2`), all over-ceiling sets
via `Cert.eulerCeiling`, and all remaining tails via `Cert.deficient`.
-/

namespace UALBF.QPN.HagisCohen

open UALBF UALBF.QPN.AbundancyBound UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation

private abbrev A := Cert.abundant
private abbrev D := Cert.deficient
private abbrev B := Cert.branchNext
private abbrev EC := Cert.eulerCeiling
  UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM
  UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
private abbrev m8 := ExpWitness.mod8
private abbrev ct := ExpWitness.cattaneo

/-- Zero-split pure-kernel certificate refuting `gcd(N, 21) = 1 ∧ 5 ∣ N ∧ ω(N) ≤ 11`. -/
private def coprime21Omega12Cert : Cert :=
  (B [(11, 16, [(2, m8), (4, ct 5), (6, m8), (8, ct 7), (10, m8), (12, ct 1093), (14, m8)],
    (B [(13, 6, [(2, m8), (4, m8)],
      (B [(17, 2, [],
        (B [(19, 16, [(2, m8), (4, ct 151), (6, m8), (8, ct 127), (10, m8), (12, ct 599),
            (14, m8)],
          (B [(23, 4, [(2, ct 7)],
            (B [(29, 22, [(2, m8), (4, m8), (6, ct 7), (8, ct 13), (10, m8), (12, m8),
                (14, ct 13), (16, ct 3911), (18, m8), (20, m8)],
              (B [(31, 2, [],
                (B [(37, 30, [(2, m8), (4, m8), (6, ct 71), (8, ct 7), (10, m8), (12, m8),
                    (14, ct 7), (16, ct 613), (18, m8), (20, m8), (22, ct 47), (24, ct 4271),
                    (26, m8), (28, m8)],
                  (B [(41, 2, [],
                    (B [((42 + 1), 2, [], EC), (47, 2, [], EC), (53, 2, [], EC),
                        (59, 12, [(2, m8), (4, ct 151), (6, m8), (8, ct 3541), (10, m8)], A),
                        (61, 6, [(2, m8), (4, m8)], A)] 67 (D [67] 68))),
                    ((42 + 1), 4, [(2, m8)],
                      (B [(47, 2, [], EC),
                        (53, 30, [(2, m8), (4, m8), (6, ct 29), (8, ct 7), (10, m8), (12, m8),
                          (14, ct 7), (16, ct 647), (18, m8), (20, m8), (22, ct 47),
                          (24, ct 5581), (26, m8), (28, m8)], A),
                        (59, 12, [(2, m8), (4, ct 151), (6, m8), (8, ct 3541), (10, m8)], A)]
                        61 (D [61] 62))),
                    (47, 6, [(2, ct 37), (4, ct 31)],
                      (B [(53, 30, [(2, m8), (4, m8), (6, ct 29), (8, ct 7), (10, m8),
                          (12, m8), (14, ct 7), (16, ct 647), (18, m8), (20, m8), (22, ct 47),
                          (24, ct 5581), (26, m8), (28, m8)], A)] 59 (D [59] 60)))]
                    53 (D [53, 59] 60))),
                  (41, 2, [],
                    (B [((42 + 1), 4, [(2, m8)],
                      (B [(47, 6, [(2, ct 37), (4, ct 31)], A)] 53 (D [53] 54)))]
                      47 (D [47, 53] 54)))]
                  (42 + 1) (D [(42 + 1), 47, 53] 54)))]
                37 (D [37, 41, (42 + 1), 47] 48)))]
              31 (D [31, 37, 41, (42 + 1), 47] 48)))]
            29 (D [29, 31, 37, 41, (42 + 1), 47] 48)))]
          23 (D [23, 29, 31, 37, 41, (42 + 1), 47] 48)))]
        19 (D [19, 23, 29, 31, 37, 41, (42 + 1), 47] 48)))]
      17 (D [17, 19, 23, 29, 31, 37, 41, (42 + 1), 47] 48)))]
    13 (D [13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47] 48))

private theorem coprime21Omega12Cert_ok :
    verifyCertWithCeiling
      UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM
      UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 coprime21Omega12Cert [{ p := 5, e := 6, fixed := false }] 7 10 = true := rfl

/-- Unconditional 12-factor lower bound for all quasiperfect numbers coprime to `21`.
    Proved purely by Lean 4 kernel reduction (`rfl`) with zero exponent splits,
    zero custom axioms, zero `sorry`, and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_21_omega_ge_12 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 21 = 1) : 12 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le11 : N.primeFactors.card ≤ 11 := by omega
  have h_cop3 : N.gcd 3 = 1 :=
    Nat.eq_one_of_dvd_one (h_cop ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 3 ∣ 21))
  have h_div5 : 5 ∣ N := by
    by_contra h_ndiv5
    have h_cop15 : N.gcd 15 = 1 := by
      have h5 : Nat.Coprime 5 N := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h_ndiv5
      have h3 : Nat.Coprime N 3 := h_cop3
      exact Nat.Coprime.mul_right h3 h5.symm
    have h16 := qpn_coprime_15_omega_bound h_qpn h_cop15
    unfold UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND at h16
    omega
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h_div5, h_qpn.1.ne'⟩
  have h5_ge6 : 6 ≤ N.factorization 5 := val_ge_6_of_mod8_5 h_qpn h5_mem (by decide)
  have h_ceil := qpn_totient_bound_div_5_coprime_3 h_qpn h_cop3 h_div5
  have hs : ValidState N [{ p := 5, e := 6, fixed := false }] 7 10 := by
    refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨h5_mem, h5_ge6, fun h => by cases h⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      decide
    · intro p hp
      rcases qpn_coprime_21_primes h_qpn h_cop p hp with rfl | h11
      · left; simp
      · right; omega
    · have hset :
          (([{ p := 5, e := 6, fixed := false }] : List Entry).map (·.p)).toFinset = {5} := by
        simp
      rw [hset, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h5_mem]
      omega
  exact verifyCertWithCeiling_sound h_qpn
    UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM
    UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
    (fun _ => h_ceil) 15 coprime21Omega12Cert [{ p := 5, e := 6, fixed := false }] 7 10
    coprime21Omega12Cert_ok hs

/-- Pure odd-square magnitude floor for `gcd(N, 21) = 1` (`ω(N) ≥ 12`,
    exact 33-digit product `5^2 * 11^2 * 13^2 * ... * 47^2 = 214336419915942309497657244696025`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_21_sq {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 21 = 1) :
    214336419915942309497657244696025 ≤ N := by
  have h12 := qpn_coprime_21_omega_ge_12 h_qpn h_cop
  by_cases h5 : 5 ∈ N.primeFactors
  · let qs : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47]
    have h_er_lb : ∀ p ∈ N.primeFactors.erase 5, 11 ≤ p := by
      intro p hp
      have hne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
      rcases qpn_coprime_21_primes h_qpn h_cop p (Finset.mem_of_mem_erase hp) with rfl | h11
      · exact absurd rfl hne5
      · exact h11
    have h_er_card : qs.length ≤ (N.primeFactors.erase 5).card := by
      rw [Finset.card_erase_of_mem h5]
      have hlen : qs.length = 11 := by decide
      omega
    have h_tail := finset_prod_sq_ge_of_prime_chain qs (by decide) h_er_card
      (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1) h_er_lb
    have h_split : ∏ p ∈ N.primeFactors, p ^ 2 = 5 ^ 2 * ∏ p ∈ N.primeFactors.erase 5, p ^ 2 :=
      (Finset.mul_prod_erase N.primeFactors (fun p => p ^ 2) h5).symm
    calc 214336419915942309497657244696025
        ≤ 5 ^ 2 * (qs.map (· ^ 2)).prod := by decide
      _ ≤ 5 ^ 2 * ∏ p ∈ N.primeFactors.erase 5, p ^ 2 := Nat.mul_le_mul_left _ h_tail
      _ = ∏ p ∈ N.primeFactors, p ^ 2 := h_split.symm
      _ ≤ N := qpn_prod_primeFactors_sq_le h_qpn
  · let qs : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53]
    have h_ge11 : ∀ p ∈ N.primeFactors, 11 ≤ p := by
      intro p hp
      rcases qpn_coprime_21_primes h_qpn h_cop p hp with rfl | h11
      · exact absurd hp h5
      · exact h11
    exact le_trans
      (by decide : 214336419915942309497657244696025 ≤ (qs.map (· ^ 2)).prod)
      (qpn_prod_sq_ge_of_prime_chain h_qpn qs (by decide)
        (by
          have hlen : qs.length = 12 := by decide
          omega)
        h_ge11)

end UALBF.QPN.HagisCohen
