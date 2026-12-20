import Quasiperfect.BasicProperties
import Quasiperfect.PrasadSunitha
import Quasiperfect.BaselineLowerBound
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Pure Euler-Product Coprime-Partition Omega and Odd-Square Bounds

Proves the pure Euler-product `ω(N)` lower bounds for the four higher coprime
partitions (`gcd(N, 21) = 1`, `gcd(N, 105) = 1`, `gcd(N, 1155) = 1`, and
`gcd(N, 15015) = 1`), the uniqueness of the extremal 41-prime set
`P_41 = {13, ..., 199}` for `gcd(N, 1155) = 1`, and the two pure-Euler exact
odd-square magnitude floors (`gcd(N, 105) = 1` and `gcd(N, 15015) = 1`).

The two certificate-refined rungs (`gcd(N, 21) = 1 → ω(N) ≥ 12` and
`gcd(N, 1155) = 1 → ω(N) ≥ 42`) and their odd-square magnitude floors are
formalized in `Quasiperfect/Coprime21Omega12Cert.lean` and
`Quasiperfect/Coprime1155Omega42Cert.lean`.
-/

namespace UALBF.QPN.PrasadSunitha

set_option maxRecDepth 4096

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.AnalyticalLowerBound

/-! ### Reusable List-Backed Euler-Product Comparison Helpers -/

private lemma prod_ratio_lt_two_of_list (ps : List ℕ)
    (h_nodup : ps.Nodup) (h_ge2 : ∀ p ∈ ps, 2 ≤ p)
    (h_nat : ps.prod < 2 * (ps.map (· - 1)).prod) :
    ∏ p ∈ ps.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_den_pos : (0 : ℚ) < ∏ p ∈ ps.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  rw [Finset.prod_div_distrib, div_lt_iff₀ h_den_pos]
  have h_num : (∏ p ∈ ps.toFinset, (p : ℚ)) = (ps.prod : ℚ) := by
    rw [← Nat.cast_prod, List.prod_toFinset (fun p => p) h_nodup]
    simp
  have h_den : (∏ p ∈ ps.toFinset, ((p : ℚ) - 1)) =
      (((ps.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) := by
    have h_eq : (∏ p ∈ ps.toFinset, ((p : ℚ) - 1)) =
        ∏ p ∈ ps.toFinset, (((p - 1 : ℕ) : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [h_eq, ← Nat.cast_prod, List.prod_toFinset (fun p : ℕ => p - 1) h_nodup]
  rw [h_num, h_den]
  exact_mod_cast h_nat

private lemma qpn_prime_not_dvd_of_gcd_one {N M p : ℕ}
    (h_cop : N.gcd M = 1) (hp : p ∈ N.primeFactors) (h_dvd_M : p ∣ M) : False := by
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have h_dvd_gcd : p ∣ N.gcd M := Nat.dvd_gcd hp_dvd h_dvd_M
  rw [h_cop] at h_dvd_gcd
  have hp_ge2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp_le1 : p ≤ 1 := Nat.le_of_dvd (by decide) h_dvd_gcd
  omega

private lemma qpn_prime_ne_two {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) : p ≠ 2 := by
  rintro rfl
  have h2_dvd : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := (qpn_is_odd_square h_qpn).1
  omega

/-! ### Prime-Factor Lower Bounds for Higher Coprime Partitions -/

/-- Every prime factor of a quasiperfect number `N` with `gcd(N, 21) = 1`
    satisfies `p = 5 ∨ 11 ≤ p`. -/
lemma qpn_coprime_21_primes {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 21 = 1) : ∀ p ∈ N.primeFactors, p = 5 ∨ 11 ≤ p := by
  intro p hp
  have h_prime := Nat.prime_of_mem_primeFactors hp
  have h_ne2 := qpn_prime_ne_two h_qpn hp
  have h_ne3 : p ≠ 3 := fun h =>
    qpn_prime_not_dvd_of_gcd_one h_cop hp (h ▸ (by decide : 3 ∣ 21))
  have h_ne7 : p ≠ 7 := fun h =>
    qpn_prime_not_dvd_of_gcd_one h_cop hp (h ▸ (by decide : 7 ∣ 21))
  by_cases h11 : 11 ≤ p
  · exact Or.inr h11
  · left
    have h_lt11 : p < 11 := by omega
    have h_ge2 : 2 ≤ p := h_prime.two_le
    interval_cases p <;> first | rfl | omega | (exfalso; exact absurd h_prime (by decide))

/-- Every prime factor of a quasiperfect number `N` with `gcd(N, 105) = 1`
    is at least `11`. -/
lemma qpn_coprime_105_primes_ge_11 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 105 = 1) : ∀ p ∈ N.primeFactors, 11 ≤ p := by
  intro p hp
  have h_cop21 : N.gcd 21 = 1 :=
    Nat.eq_one_of_dvd_one (h_cop ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 21 ∣ 105))
  have h_ne5 : p ≠ 5 := fun h =>
    qpn_prime_not_dvd_of_gcd_one h_cop hp (h ▸ (by decide : 5 ∣ 105))
  rcases qpn_coprime_21_primes h_qpn h_cop21 p hp with rfl | h11
  · exact absurd rfl h_ne5
  · exact h11

/-- Every prime factor of a quasiperfect number `N` with `gcd(N, 1155) = 1`
    is at least `13`. -/
lemma qpn_coprime_1155_primes_ge_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 1155 = 1) : ∀ p ∈ N.primeFactors, 13 ≤ p := by
  intro p hp
  have h_prime := Nat.prime_of_mem_primeFactors hp
  have h_cop105 : N.gcd 105 = 1 :=
    Nat.eq_one_of_dvd_one (h_cop ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 105 ∣ 1155))
  have h11 := qpn_coprime_105_primes_ge_11 h_qpn h_cop105 p hp
  have h_ne11 : p ≠ 11 := fun h =>
    qpn_prime_not_dvd_of_gcd_one h_cop hp (h ▸ (by decide : 11 ∣ 1155))
  have h_ne12 : p ≠ 12 := by rintro rfl; revert h_prime; decide
  omega

/-- Every prime factor of a quasiperfect number `N` with `gcd(N, 15015) = 1`
    is at least `17`. -/
lemma qpn_coprime_15015_primes_ge_17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 15015 = 1) : ∀ p ∈ N.primeFactors, 17 ≤ p := by
  intro p hp
  have h_prime := Nat.prime_of_mem_primeFactors hp
  have h_cop1155 : N.gcd 1155 = 1 :=
    Nat.eq_one_of_dvd_one (h_cop ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 1155 ∣ 15015))
  have h13 := qpn_coprime_1155_primes_ge_13 h_qpn h_cop1155 p hp
  have h_ne13 : p ≠ 13 := fun h =>
    qpn_prime_not_dvd_of_gcd_one h_cop hp (h ▸ (by decide : 13 ∣ 15015))
  by_cases h17 : 17 ≤ p
  · exact h17
  · exfalso
    interval_cases p <;> first | exact h_ne13 rfl | exact absurd h_prime (by decide)

/-! ### Extremal Prime Lists for the Four Coprime Partitions -/

def P10_cop21 : List ℕ :=
  [5, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def P26_cop105 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113]

def P27_cop105 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127]

def P40_cop1155 : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197]

def P41_cop1155 : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199]

def P61_cop15015 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331]

def P62_cop15015 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337]

/-! ### Pure Euler-Product `ω(N)` Lower Bounds -/

/-- Pure Euler-product lower bound for `gcd(N, 21) = 1`:
    `E(P_10) = 131710070791 / 66886041600 < 2`, forcing `ω(N) ≥ 11`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_21_omega_ge_11 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 21 = 1) : 11 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le10 : N.primeFactors.card ≤ P10_cop21.toFinset.card := by
    have hcard : P10_cop21.toFinset.card = 10 := by decide
    omega
  have h_head : ∀ p ∈ N.primeFactors, p ≤ 42 → p ∈ P10_cop21.toFinset := by
    intro p hp hle
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_rng := qpn_coprime_21_primes h_qpn h_cop p hp
    have h_dec : ∀ q ∈ Finset.Icc 5 42, q.Prime → (q = 5 ∨ 11 ≤ q) → q ∈ P10_cop21.toFinset := by
      decide
    exact h_dec p (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hp_prime hp_rng
  have h_le_prod := prod_ratio_le_of_head_subset N.primeFactors P10_cop21.toFinset (42 + 1)
    (by decide)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    h_head
    (by decide : ∀ p ∈ P10_cop21.toFinset, 2 ≤ p ∧ p ≤ (42 + 1) - 2)
    h_le10
  have h_lt2 : ∏ p ∈ P10_cop21.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    prod_ratio_lt_two_of_list P10_cop21 (by decide) (by decide) (by decide)
  linarith [qpn_prod_ratio_gt_two h_qpn]

/-- Pure Euler-product lower bound for `gcd(N, 105) = 1`:
    `E(P_26) < 2`, forcing `ω(N) ≥ 27`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_105_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 105 = 1) : 27 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le26 : N.primeFactors.card ≤ P26_cop105.toFinset.card := by
    have hcard : P26_cop105.toFinset.card = 26 := by decide
    omega
  have h_head : ∀ p ∈ N.primeFactors, p ≤ 126 → p ∈ P26_cop105.toFinset := by
    intro p hp hle
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp11 := qpn_coprime_105_primes_ge_11 h_qpn h_cop p hp
    have h_dec : ∀ q ∈ Finset.Icc 11 126, q.Prime → q ∈ P26_cop105.toFinset := by decide
    exact h_dec p (Finset.mem_Icc.mpr ⟨hp11, hle⟩) hp_prime
  have h_le_prod := prod_ratio_le_of_head_subset N.primeFactors P26_cop105.toFinset 127
    (by decide)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    h_head
    (by decide : ∀ p ∈ P26_cop105.toFinset, 2 ≤ p ∧ p ≤ 127 - 2)
    h_le26
  have h_lt2 : ∏ p ∈ P26_cop105.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    prod_ratio_lt_two_of_list P26_cop105 (by decide) (by decide) (by decide)
  linarith [qpn_prod_ratio_gt_two h_qpn]

/-- Pure Euler-product lower bound for `gcd(N, 1155) = 1`:
    `E(P_40) < 2`, forcing `ω(N) ≥ 41`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_1155_omega_ge_41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 1155 = 1) : 41 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le40 : N.primeFactors.card ≤ P40_cop1155.toFinset.card := by
    have hcard : P40_cop1155.toFinset.card = 40 := by decide
    omega
  have h_head : ∀ p ∈ N.primeFactors, p ≤ 198 → p ∈ P40_cop1155.toFinset := by
    intro p hp hle
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp13 := qpn_coprime_1155_primes_ge_13 h_qpn h_cop p hp
    have h_dec : ∀ q ∈ Finset.Icc 13 198, q.Prime → q ∈ P40_cop1155.toFinset := by decide
    exact h_dec p (Finset.mem_Icc.mpr ⟨hp13, hle⟩) hp_prime
  have h_le_prod := prod_ratio_le_of_head_subset N.primeFactors P40_cop1155.toFinset 199
    (by decide)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    h_head
    (by decide : ∀ p ∈ P40_cop1155.toFinset, 2 ≤ p ∧ p ≤ 199 - 2)
    h_le40
  have h_lt2 : ∏ p ∈ P40_cop1155.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    prod_ratio_lt_two_of_list P40_cop1155 (by decide) (by decide) (by decide)
  linarith [qpn_prod_ratio_gt_two h_qpn]

/-- Uniqueness of `P_41 = {13, ..., 199}` for `gcd(N, 1155) = 1` and `ω(N) ≤ 41`:
    any other 41-prime set coprime to `1155` contains a prime `q ≥ 211`, yielding
    `E(N) ≤ (211 / 210) · E(P_40) < 2`. -/
lemma qpn_coprime_1155_omega_le_41_eq_P41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 1155 = 1) (h_le41 : N.primeFactors.card ≤ 41) :
    N.primeFactors = P41_cop1155.toFinset := by
  have h_ge41 := qpn_coprime_1155_omega_ge_41 h_qpn h_cop
  have h_card41 : N.primeFactors.card = 41 := by omega
  have h_P41_card : P41_cop1155.toFinset.card = 41 := by decide
  by_contra h_ne
  have h_not_sub : ¬ (N.primeFactors ⊆ P41_cop1155.toFinset) := fun hsub =>
    h_ne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨q, hq_mem, hq_not_P41⟩ := Finset.not_subset.mp h_not_sub
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq13 := qpn_coprime_1155_primes_ge_13 h_qpn h_cop q hq_mem
  have hq_ge211 : 211 ≤ q := by
    by_contra hlt
    have h_dec : ∀ r ∈ Finset.Icc 13 210, r.Prime → r ∈ P41_cop1155.toFinset := by decide
    exact hq_not_P41 (h_dec q (Finset.mem_Icc.mpr ⟨hq13, by omega⟩) hq_prime)
  have h_er_card : (N.primeFactors.erase q).card ≤ P40_cop1155.toFinset.card := by
    have h40 : P40_cop1155.toFinset.card = 40 := by decide
    rw [Finset.card_erase_of_mem hq_mem]
    omega
  have h_er_head : ∀ p ∈ N.primeFactors.erase q, p ≤ 198 → p ∈ P40_cop1155.toFinset := by
    intro p hp hle
    have hp_mem := Finset.mem_of_mem_erase hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp13 := qpn_coprime_1155_primes_ge_13 h_qpn h_cop p hp_mem
    have h_dec : ∀ r ∈ Finset.Icc 13 198, r.Prime → r ∈ P40_cop1155.toFinset := by decide
    exact h_dec p (Finset.mem_Icc.mpr ⟨hp13, hle⟩) hp_prime
  have h_er_le := prod_ratio_le_of_head_subset (N.primeFactors.erase q) P40_cop1155.toFinset 199
    (by decide)
    (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le)
    h_er_head
    (by decide : ∀ p ∈ P40_cop1155.toFinset, 2 ≤ p ∧ p ≤ 199 - 2)
    h_er_card
  have hq_ratio : (q : ℚ) / ((q : ℚ) - 1) ≤ (211 : ℚ) / ((211 : ℚ) - 1) :=
    p_div_p_sub_one_le_generic 211 (by decide) hq_ge211
  have h_prod_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((q : ℚ) / ((q : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors.erase q, ((p : ℚ) / ((p : ℚ) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) hq_mem).symm
  have h_er_nonneg : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors.erase q, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
    exact div_nonneg (by linarith) (by linarith)
  have h_211_nonneg : (0 : ℚ) ≤ (211 : ℚ) / ((211 : ℚ) - 1) := by norm_num
  have h_prod_le :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ∏ p ∈ (211 :: P40_cop1155).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_ins :
        ∏ p ∈ (211 :: P40_cop1155).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) =
          ((211 : ℚ) / ((211 : ℚ) - 1)) *
            ∏ p ∈ P40_cop1155.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
      simp only [List.toFinset_cons]
      exact Finset.prod_insert (by decide : 211 ∉ P40_cop1155.toFinset)
    rw [h_prod_split, h_ins]
    exact mul_le_mul hq_ratio h_er_le h_er_nonneg h_211_nonneg
  have h_lt2 : ∏ p ∈ (211 :: P40_cop1155).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    prod_ratio_lt_two_of_list (211 :: P40_cop1155) (by decide) (by decide) (by decide)
  linarith [qpn_prod_ratio_gt_two h_qpn]

/-- Pure Euler-product lower bound for `gcd(N, 15015) = 1`:
    `E(P_61) < 2`, forcing `ω(N) ≥ 62`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_15015_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 15015 = 1) : 62 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le61 : N.primeFactors.card ≤ P61_cop15015.toFinset.card := by
    have hcard : P61_cop15015.toFinset.card = 61 := by decide
    omega
  have h_head : ∀ p ∈ N.primeFactors, p ≤ 336 → p ∈ P61_cop15015.toFinset := by
    intro p hp hle
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp17 := qpn_coprime_15015_primes_ge_17 h_qpn h_cop p hp
    have h_dec : ∀ q ∈ Finset.Icc 17 336, q.Prime → q ∈ P61_cop15015.toFinset := by decide
    exact h_dec p (Finset.mem_Icc.mpr ⟨hp17, hle⟩) hp_prime
  have h_le_prod := prod_ratio_le_of_head_subset N.primeFactors P61_cop15015.toFinset 337
    (by decide)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    h_head
    (by decide : ∀ p ∈ P61_cop15015.toFinset, 2 ≤ p ∧ p ≤ 337 - 2)
    h_le61
  have h_lt2 : ∏ p ∈ P61_cop15015.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    prod_ratio_lt_two_of_list P61_cop15015 (by decide) (by decide) (by decide)
  linarith [qpn_prod_ratio_gt_two h_qpn]

/-! ### Pure Odd-Square Magnitude Floors (`gcd(N, 105) = 1` and `gcd(N, 15015) = 1`) -/

/-- Pure odd-square magnitude floor for `gcd(N, 105) = 1` (`ω(N) ≥ 27`,
    exact 93-digit product `11^2 * 13^2 * ... * 127^2 ≈ 3.654 × 10^92`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_105_sq {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 105 = 1) :
    365442745950946528867461861143076719226788856704746281103792086927595675537238340947737947169 ≤
      N :=
  le_trans
    (by decide :
      365442745950946528867461861143076719226788856704746281103792086927595675537238340947737947169 ≤
        (P27_cop105.map (· ^ 2)).prod)
    (qpn_prod_sq_ge_of_prime_chain h_qpn P27_cop105 (by decide)
      (by
        have h27 := qpn_coprime_105_omega_bound h_qpn h_cop
        have hlen : P27_cop105.length = 27 := by decide
        omega)
      (qpn_coprime_105_primes_ge_11 h_qpn h_cop))

/-- Pure odd-square magnitude floor for `gcd(N, 15015) = 1` (`ω(N) ≥ 62`,
    exact 262-digit product `17^2 * 19^2 * ... * 337^2 ≈ 5.172 × 10^261`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_15015_sq {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 15015 = 1) :
    5172232518619191749860172512357740304569444140248401092342672590260837432100423346793017361174885463429175136039225843058093647027304045975958600807130627865799436090020810407831857261499516049488912487376857150793558751954647666529678416735775313380666908196849 ≤
      N :=
  le_trans
    (by decide :
      5172232518619191749860172512357740304569444140248401092342672590260837432100423346793017361174885463429175136039225843058093647027304045975958600807130627865799436090020810407831857261499516049488912487376857150793558751954647666529678416735775313380666908196849 ≤
        (P62_cop15015.map (· ^ 2)).prod)
    (qpn_prod_sq_ge_of_prime_chain h_qpn P62_cop15015 (by decide)
      (by
        have h62 := qpn_coprime_15015_omega_bound h_qpn h_cop
        have hlen : P62_cop15015.length = 62 := by decide
        omega)
      (qpn_coprime_15015_primes_ge_17 h_qpn h_cop))

end UALBF.QPN.PrasadSunitha
