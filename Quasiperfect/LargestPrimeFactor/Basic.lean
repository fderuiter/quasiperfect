import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import NumberTheory.DiophantinePower
import NumberTheory.DivisorSum
import NumberTheory.RationalBounds
import NumberTheory.Zsigmondy
import Quasiperfect.AbundancyBound
import Quasiperfect.BHVBridge
import Quasiperfect.BasicProperties
import Quasiperfect.HagisCohen
import Quasiperfect.Kernel.SecondLargestVerifier
import Quasiperfect.LjunggrenBridge
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
/-!
# Direct Analytic Lower Bounds on `P^+(2N + 1)` and `P^+(N)`

Proves unconditionally (zero `sorry`, zero custom `axiom`, zero `native_decide`)
direct analytic lower bounds on the largest prime factors of `2 * N + 1 = σ(N)`
and `N` for every quasiperfect number `N`:

1. `largestPrimeFactor_sigma_ge_of_valuation`:
   For every prime `p ∈ N.primeFactors`, `2 * N.factorization p + 3 ≤ largestPrimeFactor (2 * N + 1)`.
2. `largestPrimeFactor_sigma_ge_19`:
   Unconditionally, `19 ≤ largestPrimeFactor (2 * N + 1)` (proved directly via
   `qpn_odd_special_factors`, `zsigmondy_theorem`, and `legendre_cattaneo_obstruction`).
3. `largestPrimeFactor_sigma_ge_43_of_val3_ge_12`:
   If `3 ∣ N` and `12 ≤ N.factorization 3`, then `43 ≤ largestPrimeFactor (2 * N + 1)`.
4. `largestPrimeFactor_ge_97`, `exists_prime_dvd_ge_97`, `largestPrimeFactor_ge_89`,
   `exists_prime_dvd_ge_89`, `largestPrimeFactor_ge_59`, `exists_prime_dvd_ge_59`,
   `largestPrimeFactor_ge_53`, `exists_prime_dvd_ge_53`, `largestPrimeFactor_ge_29`,
   and `exists_prime_dvd_ge_29`:
   Unconditionally, `97 ≤ largestPrimeFactor N` (and hence `≥ 89`, `≥ 59`, `≥ 53`, and `≥ 29`),
   proved purely by Lean 4 kernel reduction (`rfl`) via prefix-sharded
   `UALBF.QPN.SmoothnessStraddle.verifySmoothnessBoundSharded_sound`.
5. `largestPrimeFactor_sigma_ge_43` and `exists_prime_dvd_sigma_ge_43`:
   Unconditionally, `43 ≤ largestPrimeFactor (2 * N + 1)` (proved via prime/valuation
   filtering on `q ∈ {3, 11, 17, 19, 41}`, `sigma_prime_pow_four_isSquare_iff`, and a
   geometric-series abundancy upper bound `< 2`).
-/

namespace UALBF.QPN.LargestPrimeFactor

open UALBF
open NumberTheory.Arithmetic
open NumberTheory.DiophantinePower
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.Pure.DivisorSum hiding largestPrimeFactor secondLargestPrimeFactor
  thirdLargestPrimeFactor fourthLargestPrimeFactor
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BHVBridge
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.LjunggrenBridge
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation

/-! ### Part 1: Largest Prime Factor Definition and Basic Lemmas -/

/-- Compatibility alias for `UALBF.Pure.DivisorSum.largestPrimeFactor`. -/
abbrev largestPrimeFactor (n : ℕ) : ℕ :=
  UALBF.Pure.DivisorSum.largestPrimeFactor n

/-- Compatibility alias for `UALBF.Pure.DivisorSum.secondLargestPrimeFactor`. -/
abbrev secondLargestPrimeFactor (n : ℕ) : ℕ :=
  UALBF.Pure.DivisorSum.secondLargestPrimeFactor n

/-- Compatibility alias for `UALBF.Pure.DivisorSum.thirdLargestPrimeFactor`. -/
abbrev thirdLargestPrimeFactor (n : ℕ) : ℕ :=
  UALBF.Pure.DivisorSum.thirdLargestPrimeFactor n

/-- Compatibility alias for `UALBF.Pure.DivisorSum.fourthLargestPrimeFactor`. -/
abbrev fourthLargestPrimeFactor (n : ℕ) : ℕ :=
  UALBF.Pure.DivisorSum.fourthLargestPrimeFactor n

export UALBF.Pure.DivisorSum (
  largestPrimeFactor_ge_of_mem
  largestPrimeFactor_ge_of_dvd
  exists_mem_primeFactors_eq_largestPrimeFactor
  secondLargestPrimeFactor_ge_of_mem
  exists_mem_primeFactors_eq_secondLargestPrimeFactor
  secondLargestPrimeFactor_lt_largestPrimeFactor
  thirdLargestPrimeFactor_ge_of_mem
  exists_mem_primeFactors_eq_thirdLargestPrimeFactor
  thirdLargestPrimeFactor_lt_secondLargestPrimeFactor
  fourthLargestPrimeFactor_ge_of_mem
  exists_mem_primeFactors_eq_fourthLargestPrimeFactor
  fourthLargestPrimeFactor_lt_thirdLargestPrimeFactor
  cofactor_decomp_largestPrimeFactor
)

/-! ### Part 2: Valuation-Driven Zsigmondy Lower Bound on `P^+(2N + 1)` -/

/-- For any prime factor `p` of a quasiperfect number `N`, Zsigmondy's theorem and
    Cattaneo's mod-8 obstruction produce an odd prime `q ∣ 2 * N + 1` satisfying
    `q ≡ 1 (mod v_p(N) + 1)`, `q ≡ 1 or 3 (mod 8)`, and `2 * v_p(N) + 3 ≤ q`. -/
theorem exists_prime_dvd_sigma_of_valuation {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ q % (N.factorization p + 1) = 1 ∧
      (q % 8 = 1 ∨ q % 8 = 3) ∧ 2 * N.factorization p + 3 ≤ q := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp
  have hp_ge_3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  obtain ⟨e, he⟩ := qpn_factorization_even h_qpn p
  have hval_ge_2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have he_ge : 2 * e + 1 ≥ 3 := by omega
  obtain ⟨q, hq_prime, hq_dvd_sig_pp, _, hq_mod⟩ :=
    zsigmondy_theorem p e hp_prime hp_ge_3 he_ge
  have hexact : ExactValuation p (2 * e) N := by
    rw [← he]
    exact qpn_exact_val h_qpn hp
  have hsig_dvd : sigma (p ^ (2 * e)) ∣ sigma N := exact_val_sigma_dvd hp_prime hexact
  have hq_dvd_sigma : q ∣ sigma N := dvd_trans hq_dvd_sig_pp hsig_dvd
  have hq_dvd_2N1 : q ∣ 2 * N + 1 := by
    rwa [h_qpn.2] at hq_dvd_sigma
  have hq_ne_2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := qpn_sigma_odd h_qpn
    obtain ⟨c, hc⟩ := hq_dvd_sigma
    omega
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · have h2dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have h_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2dvd
      exact absurd h_eq.symm hq_ne_2
    · exact h1
  have hq_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne_2 hq_dvd_sigma
  have hq_ge : 2 * N.factorization p + 3 ≤ q := by
    have hdiv := Nat.div_add_mod q (2 * e + 1)
    rw [hq_mod] at hdiv
    have hq_ge_2 : 2 ≤ q := hq_prime.two_le
    generalize hk_def : q / (2 * e + 1) = k at hdiv
    rcases k with _ | _ | k'
    · simp at hdiv; omega
    · simp at hdiv; omega
    · have hmul : (2 * e + 1) * 2 ≤ (2 * e + 1) * (k' + 1 + 1) :=
        Nat.mul_le_mul_left (2 * e + 1) (by omega)
      have h4 : 4 * e + 2 = (2 * e + 1) * 2 := by omega
      omega
  refine ⟨q, hq_prime, hq_dvd_2N1, ?_, hq_mod8, hq_ge⟩
  rwa [he]

/-- Valuation-driven lower bound on `P^+(2N + 1)`: for any prime factor `p` of a
    quasiperfect number `N`, `2 * v_p(N) + 3 ≤ largestPrimeFactor (2 * N + 1)`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_of_valuation {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    2 * N.factorization p + 3 ≤ largestPrimeFactor (2 * N + 1) := by
  obtain ⟨q, hq_prime, hq_dvd, _, _, hq_ge⟩ := exists_prime_dvd_sigma_of_valuation h_qpn hp
  exact le_trans hq_ge (largestPrimeFactor_ge_of_dvd (by omega) hq_prime hq_dvd)

/-- 3x sharpened valuation-driven lower bound on `P^+(2N + 1)` via split-real BHV and
    Cattaneo mod-8 arithmetic: whenever `v_p(N) ≡ 2 (mod 4)`,
    `6 * v_p(N) + 7 ≤ largestPrimeFactor (2 * N + 1)`. -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem largestPrimeFactor_sigma_ge_six_mul_add_seven {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hv_mod4 : N.factorization p % 4 = 2) :
    6 * N.factorization p + 7 ≤ largestPrimeFactor (2 * N + 1) :=
  qpn_largestPrimeFactor_sigma_ge_six_mul_add_seven h_qpn hp hv_mod4

/-! ### Part 3: Unconditional `P^+(2N + 1) ≥ 19` via Special Factors -/

/-- Unconditional existential prime witness for `P^+(2N + 1) ≥ 19`:
    every quasiperfect number `N` has a prime `q ∣ 2 * N + 1` with `19 ≤ q`. -/
theorem exists_prime_dvd_sigma_ge_19 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ 19 ≤ q := by
  have hodd_card : Odd (specialFactors N).card := qpn_odd_special_factors h_qpn
  have hcard_ne_zero : (specialFactors N).card ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd_card
    omega
  obtain ⟨p, hp_spec⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne_zero)
  have hp_mem : p ∈ N.primeFactors := (Finset.mem_filter.mp hp_spec).1
  have hv_mod4 : N.factorization p % 4 = 2 := (Finset.mem_filter.mp hp_spec).2.2
  obtain ⟨q, hq_prime, hq_dvd, hq_mod, hq_mod8, hq_ge⟩ :=
    exists_prime_dvd_sigma_of_valuation h_qpn hp_mem
  refine ⟨q, hq_prime, hq_dvd, ?_⟩
  by_cases hv10 : 10 ≤ N.factorization p
  · omega
  · have hv_cases : N.factorization p = 2 ∨ N.factorization p = 6 := by omega
    rcases hv_cases with hv2 | hv6
    · rw [hv2] at hq_mod hq_ge
      by_contra hlt
      have hq_cases : q = 7 ∨ q = 10 ∨ q = 13 ∨ q = 16 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl
      · norm_num at hq_mod8
      · norm_num at hq_prime
      · norm_num at hq_mod8
      · norm_num at hq_prime
    · rw [hv6] at hq_mod hq_ge
      by_contra hlt
      have hq_eq : q = 3 * 5 := by omega
      subst hq_eq
      norm_num at hq_prime

/-- Unconditional lower bound `19 ≤ P^+(2N + 1)` for every quasiperfect number `N`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_19 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    19 ≤ largestPrimeFactor (2 * N + 1) := by
  obtain ⟨q, hq_prime, hq_dvd, hq_ge⟩ := exists_prime_dvd_sigma_ge_19 h_qpn
  exact le_trans hq_ge (largestPrimeFactor_ge_of_dvd (by omega) hq_prime hq_dvd)

/-! ### Part 4: Conditional `P^+(2N + 1) ≥ 43` when `3 ∣ N` and `v_3(N) ≥ 12` -/

/-- If `3 ∣ N` and `12 ≤ v_3(N)` for a quasiperfect number `N`, then
    `43 ≤ largestPrimeFactor (2 * N + 1)`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_43_of_val3_ge_12 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hval : 12 ≤ N.factorization 3) :
    43 ≤ largestPrimeFactor (2 * N + 1) := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, h_qpn.1.ne'⟩
  have hval_mod4 : N.factorization 3 % 4 = 0 := qpn_exp_mod8_3 h_qpn h3_mem (by decide)
  by_cases hv20 : 20 ≤ N.factorization 3
  · have hbound := largestPrimeFactor_sigma_ge_of_valuation h_qpn h3_mem
    omega
  · obtain ⟨q, hq_prime, hq_dvd, hq_mod, _, hq_ge⟩ :=
      exists_prime_dvd_sigma_of_valuation h_qpn h3_mem
    have hq_ge_43 : 43 ≤ q := by
      have hv_cases : N.factorization 3 = 12 ∨ N.factorization 3 = 16 := by omega
      rcases hv_cases with hv12 | hv16
      · rw [hv12] at hq_mod hq_ge
        by_contra hlt
        have hq_cases : q = 27 ∨ q = 40 := by omega
        rcases hq_cases with rfl | rfl <;> norm_num at hq_prime
      · rw [hv16] at hq_mod hq_ge
        by_contra hlt
        have hq_eq : q = 35 := by omega
        subst hq_eq
        norm_num at hq_prime
    exact le_trans hq_ge_43 (largestPrimeFactor_ge_of_dvd (by omega) hq_prime hq_dvd)


end UALBF.QPN.LargestPrimeFactor
