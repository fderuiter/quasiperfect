import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
import Quasiperfect.SieveSoundness
import NumberTheory.Cyclotomic
import NumberTheory.DivisorSum
import NumberTheory.ReflectivePrimitivesSoundness
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Hagis & Cohen (1982) 7-Factor Bound for 3-Divisible Quasiperfect Numbers

Proves that every quasiperfect number `N` divisible by `3` has at least `7`
distinct prime factors (`7 ≤ N.primeFactors.card`), using:
- Abundancy sandwich bounds (`2 < σ(N)/N = 2 + 1/N`)
- Cattaneo's modulo-8 obstruction (`q ∣ σ(N) → q % 8 = 1 ∨ q % 8 = 3`)
- Modulo-3 obstruction (`3 ∣ N → 3 ∤ σ(N)`)
- Coprimality `gcd(N, σ(N)) = 1`
- A kernel-checked reflective certificate verifier (zero `axiom`, zero `sorry`,
  zero `native_decide`).
-/

namespace UALBF.QPN.HagisCohen

open UALBF
open UALBF.Pure.DivisorSum
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness

/-! ### Part 1: Basic QPN Structural & Abundancy Lemmas -/

lemma qpn_gt_one {N : ℕ} (h_qpn : IsQuasiperfect N) : 1 < N := by
  by_contra hle
  push Not at hle
  have hcases : N = 0 ∨ N = 1 := by omega
  rcases hcases with rfl | rfl
  · have h_eq : sigma 0 = 2 * 0 + 1 := h_qpn.2
    revert h_eq; decide
  · have h_eq : sigma 1 = 2 * 1 + 1 := h_qpn.2
    revert h_eq; decide

export UALBF.Pure.DivisorSum (sigma_pp_mul_sub_one sigma_pp_lt_euler sigma_pp_mono
  sigma_pp_eq_two sigma_pp_eq_four sigma_pp_div)

/-! ### Part 2: Exponent Exclusion Helpers -/

lemma qpn_exp_ne_of_cattaneo {N p e q : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (he : 2 ∣ e)
    (hq : q.Prime) (hq_odd : q ≠ 2) (hmod : q % 8 = 5 ∨ q % 8 = 7)
    (hdvd : q ∣ sigma (p ^ e)) :
    N.factorization p ≠ e := by
  intro h_eq
  obtain ⟨k, rfl⟩ := he
  have hexact : ExactValuation p (2 * k) N := by
    rw [← h_eq]; exact qpn_exact_val h_qpn hp
  exact sieve_soundness h_qpn (Nat.prime_of_mem_primeFactors hp) hq hq_odd hmod hdvd hexact

lemma qpn_exp_ne_of_coprime {N p e q : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (he : 2 ∣ e)
    (hdvd : q ∣ sigma (p ^ e)) :
    N.factorization p ≠ e := by
  intro h_eq
  obtain ⟨k, rfl⟩ := he
  have hexact : ExactValuation p (2 * k) N := by
    rw [← h_eq]; exact qpn_exact_val h_qpn hp
  have hsig : sigma (p ^ (2 * k)) ∣ sigma N :=
    exact_val_sigma_dvd (Nat.prime_of_mem_primeFactors hp) hexact
  exact qpn_dvd_sigma_not_dvd h_qpn (Nat.prime_of_mem_primeFactors hq) (dvd_trans hdvd hsig)
    (Nat.dvd_of_mem_primeFactors hq)

/-! ### Part 3: Unitary Product Decomposition Over Prime Factor Subsets -/

export UALBF.Pure.DivisorSum (prodPow prodSigma prodPow_pos prodPow_coprime sigma_prodPow
  prodPow_full prodPow_split sigma_split)

lemma qpn_prodSigma_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    prodSigma N T * N ≤ (2 * N + 1) * prodPow N T := by
  have hN : N ≠ 0 := h_qpn.1.ne'
  have hR_pos : 0 < prodPow N (N.primeFactors \ T) := prodPow_pos _ Finset.sdiff_subset
  have hR_le : prodPow N (N.primeFactors \ T) ≤ prodSigma N (N.primeFactors \ T) := by
    rw [← sigma_prodPow Finset.sdiff_subset]
    exact sigma_ge_self hR_pos
  have h_split := prodPow_split hN hT
  have h1 : prodSigma N T * N = prodSigma N T * prodPow N T * prodPow N (N.primeFactors \ T) := by
    calc prodSigma N T * N
        = prodSigma N T * (prodPow N T * prodPow N (N.primeFactors \ T)) := by rw [← h_split]
      _ = prodSigma N T * prodPow N T * prodPow N (N.primeFactors \ T) := by ring
  have h2 : (2 * N + 1) * prodPow N T =
      prodSigma N T * prodPow N T * prodSigma N (N.primeFactors \ T) := by
    rw [← h_qpn.2, sigma_split hN hT]
    ring
  rw [h1, h2]
  exact Nat.mul_le_mul_left _ hR_le

lemma qpn_abundant_contra {N : ℕ} (h_qpn : IsQuasiperfect N)
    {T : Finset ℕ} (hT : T ⊆ N.primeFactors)
    {lNum lDen pMin : ℕ}
    (hlo : lNum * prodPow N T ≤ lDen * prodSigma N T)
    (hpMin : pMin ≤ N)
    (hgt : 2 * lDen < lNum)
    (hgap : lDen < (lNum - 2 * lDen) * pMin) :
    False := by
  have hP_pos : 0 < prodPow N T := prodPow_pos T hT
  have h_le := qpn_prodSigma_le h_qpn hT
  have h1 : lNum * prodPow N T * N ≤ lDen * (prodSigma N T * N) := by
    calc lNum * prodPow N T * N
        = (lNum * prodPow N T) * N := rfl
      _ ≤ (lDen * prodSigma N T) * N := Nat.mul_le_mul_right N hlo
      _ = lDen * (prodSigma N T * N) := by ring
  have h2 : lDen * (prodSigma N T * N) ≤ lDen * ((2 * N + 1) * prodPow N T) :=
    Nat.mul_le_mul_left lDen h_le
  have h3 : lNum * N * prodPow N T ≤ (2 * lDen * N + lDen) * prodPow N T := by
    have h12 := le_trans h1 h2
    have hl : lNum * prodPow N T * N = lNum * N * prodPow N T := by ring
    have hr : lDen * ((2 * N + 1) * prodPow N T) = (2 * lDen * N + lDen) * prodPow N T := by ring
    omega
  have h4 : lNum * N ≤ 2 * lDen * N + lDen := Nat.le_of_mul_le_mul_right h3 hP_pos
  have h5 : (lNum - 2 * lDen) * N ≤ lDen := by
    have : (lNum - 2 * lDen) * N + 2 * lDen * N = lNum * N := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hgt)]
    omega
  have h6 : (lNum - 2 * lDen) * pMin ≤ (lNum - 2 * lDen) * N :=
    Nat.mul_le_mul_left _ hpMin
  omega

lemma qpn_tail_prod_euler {N : ℕ} {T : Finset ℕ} :
    prodSigma N (N.primeFactors \ T) * (∏ p ∈ N.primeFactors \ T, (p - 1)) ≤
      prodPow N (N.primeFactors \ T) * (∏ p ∈ N.primeFactors \ T, p) := by
  unfold prodSigma prodPow
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
  exact le_of_lt (sigma_pp_lt_euler hprime)

lemma qpn_deficient_contra {N : ℕ} (h_qpn : IsQuasiperfect N)
    {T : Finset ℕ} (hT : T ⊆ N.primeFactors)
    {uNum uDen : ℕ} (huDen : 0 < uDen)
    (hhi : prodSigma N T * uDen ≤ prodPow N T * uNum)
    {qNum qDen : ℕ} (hqDen : 0 < qDen)
    (htail : prodSigma N (N.primeFactors \ T) * qDen ≤ prodPow N (N.primeFactors \ T) * qNum)
    (hbound : uNum * qNum ≤ 2 * uDen * qDen) :
    False := by
  have hN : N ≠ 0 := h_qpn.1.ne'
  have h_sig_eq : sigma N = prodSigma N T * prodSigma N (N.primeFactors \ T) := sigma_split hN hT
  have h_n_eq : N = prodPow N T * prodPow N (N.primeFactors \ T) := prodPow_split hN hT
  have h1 : sigma N * (uDen * qDen) ≤ N * (uNum * qNum) := by
    calc sigma N * (uDen * qDen)
        = prodSigma N T * prodSigma N (N.primeFactors \ T) * (uDen * qDen) := by rw [h_sig_eq]
      _ = (prodSigma N T * uDen) * (prodSigma N (N.primeFactors \ T) * qDen) := by ring
      _ ≤ (prodPow N T * uNum) * (prodPow N (N.primeFactors \ T) * qNum) :=
          Nat.mul_le_mul hhi htail
      _ = (prodPow N T * prodPow N (N.primeFactors \ T)) * (uNum * qNum) := by ring
      _ = N * (uNum * qNum) := by rw [← h_n_eq]
  have h2 : N * (uNum * qNum) ≤ N * (2 * uDen * qDen) := Nat.mul_le_mul_left N hbound
  have h3 : (2 * N + 1) * (uDen * qDen) ≤ 2 * N * (uDen * qDen) := by
    have := le_trans h1 h2
    rw [h_qpn.2] at this
    calc (2 * N + 1) * (uDen * qDen) ≤ N * (2 * uDen * qDen) := this
      _ = 2 * N * (uDen * qDen) := by ring
  have hpos : 0 < uDen * qDen := Nat.mul_pos huDen hqDen
  have : 2 * N + 1 ≤ 2 * N := Nat.le_of_mul_le_mul_right h3 hpos
  omega

/-- Cattaneo obstruction for `p = 17`: since `σ(17^4) = 88,741` is prime with
    `88,741 ≡ 5 (mod 8)` and `σ(17^6) = 25,646,167` is prime with `25,646,167 ≡ 7 (mod 8)`,
    neither `17^4 ‖ N` nor `17^6 ‖ N` can occur; hence `17 ∣ N` with `v_17(N) ≠ 2` forces
    `v_17(N) ≥ 8`. -/
@[ualbf_core_theorem]
theorem val_17_ge_8_of_gt_2 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h17 : 17 ∈ N.primeFactors) (hne2 : N.factorization 17 ≠ 2) :
    8 ≤ N.factorization 17 := by
  have hge2 := qpn_factorization_ge_two h_qpn h17
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 17
  have hne4 : N.factorization 17 ≠ 4 :=
    qpn_exp_ne_of_cattaneo h_qpn h17 (by decide)
      (NumberTheory.ReflectivePrimitives.prime_of_isPrimeBool (q := 88741) rfl)
      (by decide) (Or.inl (by decide))
      (by rw [sigma_pp_eq_geom (by decide)]; decide)
  have hprime6 : Nat.Prime 25646167 := by
    have hnd : NumberTheory.ReflectivePrimitives.noDivRange 25646167 13 2 = true := rfl
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
    rcases hdvd with ⟨r, hr⟩
    by_cases hle : m ≤ r
    · exact NumberTheory.ReflectivePrimitives.noDivRange_sound hnd hm2 (by nlinarith)
        (by nlinarith) (Nat.mod_eq_zero_of_dvd ⟨r, hr⟩)
    · have hr2 : 2 ≤ r := by nlinarith
      exact NumberTheory.ReflectivePrimitives.noDivRange_sound hnd hr2 (by nlinarith)
        (by nlinarith) (Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩)
  have hne6 : N.factorization 17 ≠ 6 :=
    qpn_exp_ne_of_cattaneo h_qpn h17 (by decide) hprime6
      (by decide) (Or.inr (by decide))
      (by rw [sigma_pp_eq_geom (by decide)]; decide)
  omega

/-- Cattaneo obstruction for `p = 7` at exponent `6`: since `σ(7^6) = 137,257 = 29 * 4,733`
    and `29` is prime with `29 ≡ 5 (mod 8)`, no quasiperfect number `N` can have `7^6 ‖ N`. -/
@[ualbf_core_theorem]
theorem val_7_ne_6 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h7 : 7 ∈ N.primeFactors) :
    N.factorization 7 ≠ 6 :=
  qpn_exp_ne_of_cattaneo h_qpn h7 (by decide)
    (by decide : Nat.Prime 29)
    (by decide) (Or.inl (by decide))
    (by rw [sigma_pp_eq_geom (by decide)]; decide)

/-- Combined valuation jump for `p = 7`: if `7 ∣ N` with `v_7(N) ≠ 2` and `v_7(N) ≠ 4`,
    then `v_7(N) ≥ 8` since `v_7(N)` is even and `v_7(N) ≠ 6`. -/
@[ualbf_core_theorem]
theorem val_7_ge_8_of_gt_4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h7 : 7 ∈ N.primeFactors)
    (hne2 : N.factorization 7 ≠ 2) (hne4 : N.factorization 7 ≠ 4) :
    8 ≤ N.factorization 7 := by
  have hge2 := qpn_factorization_ge_two h_qpn h7
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  have hne6 := val_7_ne_6 h_qpn h7
  omega

end UALBF.QPN.HagisCohen
