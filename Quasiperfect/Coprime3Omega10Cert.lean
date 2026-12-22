import Quasiperfect.Kernel.HagisCohenVerifier
import Quasiperfect.AbundancyBound
import Quasiperfect.CoprimePartitionOmega
import Quasiperfect.Coprime3Omega9Cert
import Quasiperfect.Coprime3Omega10CertAssembly
import Quasiperfect.Constants
/-!
# Pure-Kernel 10-Factor Bound for Quasiperfect Numbers Coprime to 3

Proves unconditionally that every quasiperfect number `N` with `gcd(N, 3) = 1`
has at least `10` distinct prime factors (`10 ≤ N.primeFactors.card`), purely by
Lean 4 kernel reduction (`rfl`/`decide`) with zero custom axioms, zero `sorry`,
and zero `native_decide`.

For `3 ∤ N` and `ω(N) ≤ 9`, `qpn_coprime_3_omega_ge_9` forces `ω(N) = 9`, while
`qpn_coprime_15_omega_bound` and `qpn_coprime_21_omega_ge_11` force `5 ∣ N` and
`7 ∣ N`. Partitioning into
the 16 subsets of `{11, 13, 17, 19}` dividing `N`, we apply the proven Euler
ceilings `qpn_totient_bound_div_5_coprime_3` (`20067 / 10000` when `19 ∤ N`) and
`qpn_totient_bound_coprime_3_div_19` (`200088 / 100000` when `19 ∣ N`), and
discharge all 16 cases via the independently verified Mathlib-free shards
`Coprime3Omega10CertShard0`..`Coprime3Omega10CertShard11` assembled in
`Coprime3Omega10CertAssembly`.
-/

namespace UALBF.QPN.HagisCohen

open UALBF UALBF.QPN.AbundancyBound UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen.Coprime3Omega10

private lemma prime_le_19_cases {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hne3 : p ≠ 3) (hle : p ≤ 19) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have h2 := hp.two_le
  have hcases :
      p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 13 ∨ p = 15 ∨ p = 17 ∨ p = 19 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma validState_from_small_primes {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_le9 : N.primeFactors.card ≤ 9)
    (ps : List ℕ) (hnd : ps.Nodup)
    (hmem : ∀ p ∈ ps, p ∈ N.primeFactors ∧ p ≤ 19)
    (hcov : ∀ p ∈ N.primeFactors, p ≤ 19 → p ∈ ps) :
    ValidState N (ps.map fun p => { p := p, e := 2, fixed := false }) 19 (9 - ps.length) := by
  set es : List Entry := ps.map fun p => { p := p, e := 2, fixed := false }
  have hmap_p : es.map (·.p) = ps := by
    simp [es, Function.comp_def]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hmap_p]; exact hnd
  · intro x hx
    simp only [es, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hp_mem := (hmem p hp).1
    exact ⟨hp_mem, qpn_factorization_ge_two h_qpn hp_mem, fun h => by cases h⟩
  · intro x hx
    simp only [es, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    exact (hmem p hp).2
  · intro p hp
    by_cases hle : p ≤ 19
    · left
      rw [hmap_p]
      exact List.mem_toFinset.mpr (hcov p hp hle)
    · right; omega
  · rw [hmap_p]
    have hsub : ps.toFinset ⊆ N.primeFactors := by
      intro p hp
      exact (hmem p (List.mem_toFinset.mp hp)).1
    have hcard_ps : ps.toFinset.card = ps.length := List.toFinset_card_of_nodup hnd
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    omega

private lemma coprime3_contra_case {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_le9 : N.primeFactors.card ≤ 9)
    (cn cd : ℕ)
    (h_ceil : (N : ℚ) / (N.totient : ℚ) < (cn : ℚ) / (cd : ℚ))
    (ps : List ℕ) (hnd : ps.Nodup)
    (hmem : ∀ p ∈ ps, p ∈ N.primeFactors ∧ p ≤ 19)
    (hcov : ∀ p ∈ N.primeFactors, p ≤ 19 → p ∈ ps)
    (c : Cert)
    (hc : verifyCertWithCeiling cn cd 22 c
      (ps.map fun p => { p := p, e := 2, fixed := false }) 19 (9 - ps.length) = true) :
    False :=
  verifyCertWithCeiling_sound h_qpn cn cd (fun _ => h_ceil) 22 c
    (ps.map fun p => { p := p, e := 2, fixed := false }) 19 (9 - ps.length) hc
    (validState_from_small_primes h_qpn h_le9 ps hnd hmem hcov)

/-- Unconditional 10-factor lower bound for all quasiperfect numbers coprime to 3.
    Proved purely by Lean 4 kernel reduction (`rfl`/`decide`) with zero custom axioms,
    zero `sorry`, and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_ge_10 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    10 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le9 : N.primeFactors.card ≤ 9 := by omega
  have h_ge9 : 9 ≤ N.primeFactors.card := qpn_coprime_3_omega_ge_9 h_qpn h_coprime
  have h_eq9 : N.primeFactors.card = 9 := by omega
  have h5 : 5 ∣ N := by
    by_contra h5_not
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5_not).symm
    have h_cop3 : N.Coprime 3 := h_coprime
    have h_cop15 : N.gcd 15 = 1 := h_cop3.mul_right h_cop5
    have h15 := UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound h_qpn h_cop15
    simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h15
    omega
  have h7 : 7 ∣ N := by
    by_contra h7_not
    have h_cop7 : N.Coprime 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7_not).symm
    have h_cop3 : N.Coprime 3 := h_coprime
    have h_cop21 : N.gcd 21 = 1 := h_cop3.mul_right h_cop7
    have h11 := UALBF.QPN.PrasadSunitha.qpn_coprime_21_omega_ge_11 h_qpn h_cop21
    omega
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h7_mem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hN_ne⟩
  have h_small : ∀ p ∈ N.primeFactors, p ≤ 19 →
      p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    intro p hp hle
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := by
      obtain ⟨k, hk⟩ := (qpn_is_odd_square h_qpn).1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hp_ne3 : p ≠ 3 := by
      rintro rfl
      have h3dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp
      have h3gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3dvd (dvd_refl 3)
      rw [h_coprime] at h3gcd
      omega
    exact prime_le_19_cases hp_prime hp_odd hp_ne3 hle
  have h_ceil5 := qpn_totient_bound_div_5_coprime_3 h_qpn h_coprime h5
  by_cases h19 : 19 ∣ N
  · have h19_mem : 19 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hN_ne⟩
    have h_ceil19 := qpn_totient_bound_coprime_3_div_19 h_qpn h_coprime h19
    by_cases h17 : 17 ∣ N
    · have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hN_ne⟩
      by_cases h13 : 13 ∣ N
      · have h13_mem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hN_ne⟩
        by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 17, 13, 11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            case_15_cert case_15_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 17, 13, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · simp
              · simp
              · simp)
            case_14_cert case_14_ok
      · by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 17, 11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · simp
              · simp)
            case_13_cert case_13_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 17, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · simp
              · simp)
            case_12_cert case_12_ok
    · by_cases h13 : 13 ∣ N
      · have h13_mem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hN_ne⟩
        by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 13, 11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · simp)
            case_11_cert case_11_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 13, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · simp)
            case_10_cert case_10_ok
      · by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · simp)
            case_9_cert case_9_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil19 [19, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · simp)
            case_8_cert case_8_ok
  · by_cases h17 : 17 ∣ N
    · have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hN_ne⟩
      by_cases h13 : 13 ∣ N
      · have h13_mem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hN_ne⟩
        by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [17, 13, 11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_7_cert case_7_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [17, 13, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_6_cert case_6_ok
      · by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [17, 11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_5_cert case_5_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [17, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_4_cert case_4_ok
    · by_cases h13 : 13 ∣ N
      · have h13_mem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hN_ne⟩
        by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [13, 11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_3_cert case_3_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [13, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_2_cert case_2_ok
      · by_cases h11 : 11 ∣ N
        · have h11_mem : 11 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hN_ne⟩
          exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [11, 7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_1_cert case_1_ok
        · exact coprime3_contra_case h_qpn h_le9 _ _ h_ceil5 [7, 5]
            (by decide)
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl <;> exact ⟨‹_›, by decide⟩)
            (fun p hp hle => by
              rcases h_small p hp hle with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h11
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h13
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h17
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) h19)
            case_0_cert case_0_ok

end UALBF.QPN.HagisCohen

namespace UALBF.QPN.PrasadSunitha

open UALBF

/-- Proved purely by Lean 4 kernel reduction (`UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10`):
    a quasiperfect number `N` coprime to 3 has at least `DIV_5_COPRIME_3_PROOF_BOUND` (= 10)
    distinct prime factors, with zero custom axioms, zero `sorry`, and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ N.primeFactors.card :=
  UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10 h_qpn h_coprime

/-- Proved here (not assumed) via `qpn_coprime_3_omega_bound`: a quasiperfect number `N`
    divisible by 5 but coprime to 3 has at least `DIV_5_COPRIME_3_PROOF_BOUND` (= 10)
    distinct prime factors. (The hypothesis `5 ∈ N.primeFactors` is kept for interface
    compatibility but is not needed by the proof.) -/
@[ualbf_core_theorem]
theorem qpn_div_5_coprime_3_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (_h_div_5 : 5 ∈ N.primeFactors) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ N.primeFactors.card :=
  qpn_coprime_3_omega_bound h_qpn h_coprime

end UALBF.QPN.PrasadSunitha
