import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import UALBF.Basic
import UALBF.Engine.SieveSoundness
import UALBF.Pure.Arithmetic
import UALBF.Pure.DiophantinePower
import UALBF.Pure.RationalBounds
import UALBF.Pure.Zsigmondy
import UALBF.QPN.AbundancyBound
import UALBF.QPN.BasicProperties
import UALBF.QPN.SmoothnessStraddleVerifier
import UALBF.QPN.HagisCohen
import UALBF.QPN.HagisCohenCert
import UALBF.QPN.Obstruction
import UALBF.QPN.PrasadSunitha
import UALBF.QPN.Valuation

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
4. `largestPrimeFactor_ge_59`, `exists_prime_dvd_ge_59`, `largestPrimeFactor_ge_53`,
   `exists_prime_dvd_ge_53`, `largestPrimeFactor_ge_29`, and `exists_prime_dvd_ge_29`:
   Unconditionally, `59 ≤ largestPrimeFactor N` (and hence `≥ 53` and `≥ 29`), proved
   purely by Lean 4 kernel reduction (`rfl`) via `UALBF.QPN.SmoothnessStraddle.verifySmoothnessBound_sound`.
5. `largestPrimeFactor_sigma_ge_43` and `exists_prime_dvd_sigma_ge_43`:
   Unconditionally, `43 ≤ largestPrimeFactor (2 * N + 1)` (proved via prime/valuation
   filtering on `q ∈ {3, 11, 17, 19, 41}`, `sigma_prime_pow_four_isSquare_iff`, and a
   geometric-series abundancy upper bound `< 2`).
-/

namespace UALBF.QPN.LargestPrimeFactor

open UALBF
open UALBF.Engine.SieveSoundness
open UALBF.Pure.Arithmetic
open UALBF.Pure.DiophantinePower
open UALBF.Pure.RationalBounds
open UALBF.Pure.Zsigmondy
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.Valuation

/-! ### Part 1: Largest Prime Factor Definition and Basic Lemmas -/

/-- The largest prime factor `P^+(n)` of a natural number `n`, defined as the
    supremum of `n.primeFactors` (returning `0` when `n ≤ 1`). -/
def largestPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.sup id

/-- Any prime factor `q ∈ n.primeFactors` is at most `largestPrimeFactor n`. -/
theorem largestPrimeFactor_ge_of_mem {n q : ℕ} (hq : q ∈ n.primeFactors) :
    q ≤ largestPrimeFactor n :=
  Finset.le_sup (f := id) hq

/-- Any prime `q ∣ n` for `n ≠ 0` is at most `largestPrimeFactor n`. -/
theorem largestPrimeFactor_ge_of_dvd {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hdvd : q ∣ n) :
    q ≤ largestPrimeFactor n :=
  largestPrimeFactor_ge_of_mem (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn⟩)

/-- Whenever `1 ≤ largestPrimeFactor n`, the supremum is attained by a prime factor of `n`. -/
theorem exists_mem_primeFactors_eq_largestPrimeFactor {n : ℕ} (hpos : 1 ≤ largestPrimeFactor n) :
    ∃ q ∈ n.primeFactors, q = largestPrimeFactor n := by
  have hne : n.primeFactors.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : largestPrimeFactor n = 0 := by simp [largestPrimeFactor, h_empty]
    omega
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  exact ⟨q, hq_mem, hq_eq.symm⟩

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

/-! ### Part 5: Unconditional `P^+(N) ≥ 59`, `≥ 53`, and `≥ 29` via Reflective Smoothness Straddling -/

private abbrev m8 := SmoothnessStraddle.ExpWitness.mod8
private abbrev m3 := SmoothnessStraddle.ExpWitness.mod3
private abbrev cp := SmoothnessStraddle.ExpWitness.coprime
private abbrev pm := SmoothnessStraddle.ExpWitness.primeMod8
private abbrev st := SmoothnessStraddle.StraddleTree.starve
private abbrev ov := SmoothnessStraddle.StraddleTree.overflow
private abbrev sp := SmoothnessStraddle.StraddleTree.split
private abbrev bn := @SmoothnessStraddle.BTree.node SmoothnessStraddle.SubsetStraddleCert
private abbrev be : SmoothnessStraddle.BTree SmoothnessStraddle.SubsetStraddleCert :=
  SmoothnessStraddle.BTree.empty

-- Generated 118 surviving subsets for B = 59
private def smoothness59Cert : SmoothnessStraddle.BTree SmoothnessStraddle.SubsetStraddleCert :=
(bn 19889 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (pm 7)]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 13081 ⟨[(10, [(pm 37), (cp 31), (cp 43), (pm 37)]), (4, [m8]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  (bn 9833 ⟨[(6, [(cp 37), (cp 31)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 6937 ⟨[(4, [m8]), (2, []), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  (bn 5033 ⟨[(4, [m8]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 1993 ⟨[(16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 1905 ⟨[(16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 6 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 3313 ⟨[(2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 6 12 [m8, (cp 13), m8] st ov)⟩
  be
  be))
  (bn 6062 ⟨[(4, [m8]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [(cp 7)]), (2, []), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], ov⟩
  (bn 5361 ⟨[(4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 6 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 6761 ⟨[(4, [m8]), (2, []), (6, [m3, (cp 11)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)))
  (bn 7966 ⟨[(4, [m8]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], ov⟩
  (bn 7633 ⟨[(4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 7086 ⟨[(4, [m8]), (2, []), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [(cp 7)]), (2, []), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 7 4 [] st ov)⟩
  be
  be)
  (bn 7790 ⟨[(4, [m8]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 9457 ⟨[(6, [(cp 37), (pm 31)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 6 12 [m8, (cp 13), m8] st ov)⟩
  (bn 9129 ⟨[(6, [(pm 37), (cp 31)]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)
  be)))
  (bn 11886 ⟨[(6, [(cp 37), (cp 31)]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 10857 ⟨[(6, [(pm 37), (cp 31)]), (2, []), (6, [m3, (cp 11)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 10158 ⟨[(6, [(cp 37), (cp 31)]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [(cp 7)]), (2, []), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 7 4 [] st ov)⟩
  (bn 10009 ⟨[(6, [(cp 37), (cp 31)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  be
  be)
  (bn 10601 ⟨[(6, [(pm 37), (cp 11)]), (2, []), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be))
  (bn 11033 ⟨[(6, [(pm 37), (cp 31)]), (2, []), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  (bn 10998 ⟨[(6, [(pm 37), (cp 31)]), (2, []), (2, []), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be)
  (bn 11630 ⟨[(6, [(cp 37), (cp 11)]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be)))
  (bn 12649 ⟨[(10, [(pm 37), (cp 11), (cp 43), (cp 19)]), (4, [m8]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 12062 ⟨[(6, [(cp 37), (cp 31)]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 7 4 [] st ov)⟩
  (bn 11953 ⟨[(6, [(cp 37), (cp 31)]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 12105 ⟨[(6, [(cp 37), (cp 31)]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be))
  (bn 13046 ⟨[(10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (2, []), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 12905 ⟨[(10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (6, [m3, (cp 11)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], (sp 4 10 [m8, m8, (cp 19)] st ov)⟩
  be
  be)
  be))))
  (bn 15657 ⟨[(10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 14769 ⟨[(10, [(pm 37), (pm 31), (cp 43), (pm 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 14001 ⟨[(10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 13465 ⟨[(10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  (bn 13265 ⟨[(10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 13678 ⟨[(10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 11)]), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 14294 ⟨[(10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 7)]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 14153 ⟨[(10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)
  (bn 14489 ⟨[(10, [(pm 37), (cp 11), (cp 43), (pm 37)]), (4, [m8]), (2, []), (4, [(pm 7)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  be
  be)))
  (bn 15473 ⟨[(10, [(cp 37), (pm 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] (sp 5 10 [m8, m8, (cp 19)] st ov) ov)⟩
  (bn 15318 ⟨[(10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (2, []), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 15109 ⟨[(10, [(pm 37), (cp 31), (cp 43), (pm 37)]), (4, [m8]), (2, []), (6, [m3, (pm 5)]), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [m3]), (4, [m8])], (sp 6 12 [m8, (pm 13), m8] st ov)⟩
  be
  be)
  (bn 15354 ⟨[(10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (2, []), (2, []), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 19), m8]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 15561 ⟨[(10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 15518 ⟨[(10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (4, [(cp 7)]), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 7 4 [] st ov)⟩
  be
  be)
  be)))
  (bn 18166 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 7)]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 7)]), (2, []), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 16273 ⟨[(10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (6, [m8, m8]), (4, [m8])], (sp 8 12 [m8, (cp 13), m8] st ov)⟩
  (bn 15841 ⟨[(10, [(cp 37), (pm 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (4, [m8])], (sp 8 12 [m8, (pm 13), m8] st ov)⟩
  (bn 15798 ⟨[(10, [(cp 37), (pm 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (2, []), (6, [m8, m8]), (2, []), (6, [m8, m8])], (sp 8 4 [] st ov)⟩
  be
  be)
  (bn 16097 ⟨[(10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (4, [m8])], (sp 8 12 [m8, (pm 13), m8] st ov)⟩
  be
  be))
  (bn 17769 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 17137 ⟨[(16, [m8, m8, (pm 29), (pm 7), m8, m8, (pm 7)]), (6, [m3, (pm 5)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 6 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 18025 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)))
  (bn 19409 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (pm 7)]), (2, []), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 18793 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 18201 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  be
  be)
  (bn 18934 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 7)]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 19822 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 19609 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  be
  be)
  be)))))
  (bn 28366 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (6, [(cp 37), (cp 31)]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 23753 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 22193 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (pm 7)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 20982 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 7)]), (4, [m8]), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 20297 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 20145 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (pm 7)]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 20438 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 7)]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 21657 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  (bn 21457 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (pm 7)]), (4, [m8]), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 21937 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (pm 7)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)))
  (bn 23301 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 7)]), (4, [m8]), (2, []), (6, [m3, (pm 5)]), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [m3]), (4, [m8])], (sp 6 12 [m8, (pm 13), m8] st ov)⟩
  (bn 22486 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 7)]), (4, [m8]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 7)]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 22277 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 7)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [m3]), (4, [m8])], ov⟩
  be
  be)
  (bn 22522 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (4, [m8]), (16, [m8, m8, (pm 71), (pm 7), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 19), m8]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 23665 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (pm 7)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 23337 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (cp 11)]), (4, [m8]), (2, []), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)
  be)))
  (bn 26618 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (6, [(cp 37), (cp 31)]), (16, [m8, m8, (pm 71), (pm 7), m8, m8, (cp 11)]), (2, []), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 19), m8]), (6, [m8, m8])], ov⟩
  (bn 25753 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (6, [(cp 37), (cp 11)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  (bn 24366 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (2, []), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 8 4 [] st ov)⟩
  (bn 24033 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (pm 7)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (4, [m8])], (sp 8 12 [m8, (pm 13), m8] st ov)⟩
  be
  be)
  (bn 25454 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 11)]), (6, [(pm 37), (cp 31)]), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 26373 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 7)]), (6, [(cp 37), (cp 31)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [m3]), (4, [m8])], (sp 6 12 [m8, (pm 13), m8] st ov)⟩
  (bn 26033 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (pm 7)]), (6, [(cp 37), (pm 31)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (4, [(pm 7)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  (bn 26409 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (6, [(cp 37), (cp 31)]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)))
  (bn 27574 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 7)]), (6, [(pm 37), (cp 31)]), (2, []), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (2, []), (6, [m8, m8]), (2, []), (6, [m8, m8])], (sp 8 4 [] st ov)⟩
  (bn 27337 ⟨[(16, [m8, m8, (pm 29), (pm 7), m8, m8, (cp 11)]), (6, [(pm 37), (cp 31)]), (2, []), (6, [m3, (cp 11)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 27294 ⟨[(16, [m8, m8, (pm 29), (cp 7), m8, m8, (cp 11)]), (6, [(pm 37), (cp 31)]), (2, []), (2, []), (4, [(cp 7)]), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 7 4 [] st ov)⟩
  be
  be)
  (bn 27433 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (cp 11)]), (6, [(pm 37), (cp 31)]), (2, []), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be))
  (bn 27781 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 7)]), (6, [(cp 37), (pm 31)]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(cp 7)]), (4, [m3]), (4, [m8])], (sp 6 12 [m8, (pm 13), m8] st ov)⟩
  (bn 27617 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (pm 7)]), (6, [(pm 37), (cp 31)]), (2, []), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (4, [m8])], ov⟩
  be
  be)
  be))))
  (bn 30814 ⟨[(16, [m8, m8, (pm 29), (cp 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 11), (cp 43), (cp 19)]), (4, [m8]), (2, []), (12, [m8, (pm 151), m8, (pm 127), m8]), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 29622 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 7)]), (10, [(pm 37), (cp 31), (cp 43), (pm 37)]), (4, [m8]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (2, []), (6, [m8, m8]), (2, []), (6, [m8, m8])], (sp 8 4 [] st ov)⟩
  (bn 29297 ⟨[(16, [m8, m8, (pm 29), (pm 7), m8, m8, (pm 7)]), (10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (6, [m3, (pm 5)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 7 12 [m8, (cp 13), m8] st ov)⟩
  (bn 28910 ⟨[(16, [m8, m8, (pm 29), (cp 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 11), (cp 43), (cp 19)]), (4, [m8]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 28462 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (6, [(cp 37), (cp 31)]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (2, []), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 8 4 [] st ov)⟩
  be
  be)
  (bn 29086 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 11), (cp 43), (pm 37)]), (4, [m8]), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (4, [(cp 7)]), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 29385 ⟨[(16, [m8, m8, (pm 29), (pm 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (6, [m3, (cp 11)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (12, [m8, (pm 5), m8, (cp 19), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 29342 ⟨[(16, [m8, m8, (pm 29), (cp 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 31), (cp 43), (pm 37)]), (4, [m8]), (2, []), (4, [(cp 7)]), (6, [m8, m8]), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 7 4 [] st ov)⟩
  be
  be)
  (bn 29481 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 31), (cp 43), (pm 37)]), (4, [m8]), (6, [m3, (cp 11)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)))
  (bn 30326 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 7)]), (10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 7)]), (2, []), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 29829 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 7)]), (10, [(cp 37), (pm 31), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(cp 7)]), (4, [m3]), (4, [m8])], (sp 6 12 [m8, (pm 13), m8] st ov)⟩
  (bn 29665 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (pm 7)]), (10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (12, [m8, (pm 151), m8, m3, m8]), (2, []), (4, [m8])], (sp 8 12 [m8, (pm 13), m8] st ov)⟩
  be
  be)
  (bn 29865 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (4, [(pm 7)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be))
  (bn 30694 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 7)]), (10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 7)]), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 30414 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 11)]), (2, []), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be)
  be)))
  (bn 31918 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (4, [(cp 7)]), (2, []), (12, [m8, (cp 5), m8, (cp 7), m8]), (2, []), (6, [m8, m8])], (sp 8 4 [] st ov)⟩
  (bn 31350 ⟨[(16, [m8, m8, (pm 29), (cp 7), m8, m8, (cp 7)]), (10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (2, []), (2, []), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 31094 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 7)]), (10, [(pm 37), (pm 31), (cp 43), (cp 19)]), (4, [m8]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (2, []), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  (bn 30889 ⟨[(16, [m8, m8, (pm 29), (pm 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 11), (cp 43), (pm 37)]), (4, [m8]), (2, []), (4, [(pm 7)]), (2, []), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  be
  be)
  (bn 31182 ⟨[(16, [m8, m8, (cp 29), (cp 7), m8, m8, (cp 11)]), (10, [(pm 37), (cp 11), (cp 43), (cp 19)]), (4, [m8]), (2, []), (16, [m8, m8, (cp 7), (pm 13), m8, m8, (pm 13)]), (4, [(cp 7)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (12, [m8, (cp 5), m8, (cp 19), m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be))
  (bn 31769 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m8, m8]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (cp 13), m8])], ov⟩
  (bn 31569 ⟨[(16, [m8, m8, (cp 29), (pm 7), m8, m8, (pm 7)]), (10, [(pm 37), (cp 31), (cp 43), (cp 19)]), (4, [m8]), (2, []), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (12, [m8, (pm 151), m8, m3, m8]), (6, [m8, m8]), (4, [m8])], (sp 8 12 [m8, (cp 13), m8] st ov)⟩
  be
  be)
  be))
  (bn 32393 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (cp 11)]), (10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (cp 11)]), (4, [(pm 7)]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 32137 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 11)]), (10, [(cp 37), (cp 11), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (12, [m8, (pm 5), m8, (pm 7), m8]), (12, [m8, (cp 11), m8, (pm 13), m8])], ov⟩
  (bn 32049 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (pm 7)]), (10, [(cp 37), (pm 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (16, [m8, m8, (pm 7), (cp 13), m8, m8, (cp 13)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 8 12 [m8, (cp 13), m8] (sp 6 8 [m8, m8] st ov) ov)⟩
  be
  be)
  (bn 32305 ⟨[(16, [m8, m8, (pm 29), (cp 37), m8, m8, (pm 7)]), (10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (2, []), (6, [m8, m8]), (4, [m8])], (sp 8 12 [m8, (cp 13), m8] st ov)⟩
  be
  be))
  (bn 32673 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (pm 7)]), (10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), m3, m8, m8, m3]), (6, [m3, (pm 5)]), (16, [m8, m8, (pm 7), (pm 13), m8, m8, (pm 13)]), (4, [(pm 7)]), (2, []), (4, [m8])], (sp 9 12 [m8, (pm 13), m8] st ov)⟩
  (bn 32598 ⟨[(16, [m8, m8, (cp 29), (cp 37), m8, m8, (cp 7)]), (10, [(cp 37), (cp 31), (cp 43), (cp 37)]), (4, [m8]), (2, []), (16, [m8, m8, (pm 71), (cp 7), m8, m8, (cp 41)]), (2, []), (16, [m8, m8, (cp 7), (cp 13), m8, m8, (cp 13)]), (12, [m8, (pm 151), m8, (pm 127), m8]), (6, [m8, m8]), (4, [(cp 19)]), (6, [m8, m8])], ov⟩
  be
  be)
  be))))))


private theorem smoothness59Cert_ok :
    verifySmoothnessBound 59 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] 8
      smoothness59Cert = true := rfl

/-- Unconditional lower bound `59 ≤ P^+(N)` for every quasiperfect number `N`,
    proved purely by Lean 4 kernel reduction (`rfl`) with zero custom axioms,
    zero `sorry`, and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_ge_59 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    59 ≤ largestPrimeFactor N := by
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    verifySmoothnessBound_sound 59 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] 8
      smoothness59Cert smoothness59Cert_ok N h_qpn
  exact le_trans hp_ge (largestPrimeFactor_ge_of_mem hp_mem)

/-- Unconditional existential prime witness for `P^+(N) ≥ 59`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `59 ≤ p`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_ge_59 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 59 ≤ p := by
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    verifySmoothnessBound_sound 59 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] 8
      smoothness59Cert smoothness59Cert_ok N h_qpn
  exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem, hp_ge⟩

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

/-! ### Part 6: Unconditional `P^+(2N + 1) ≥ 43` via Cyclotomic & Geometric Tail Bounds -/

/-- Every odd prime `q ≤ 41` satisfying `q ≡ 1 or 3 (mod 8)` lies in `{3, 11, 17, 19, 41}`. -/
private lemma allowed_prime_le_41 {q : ℕ} (hq : q.Prime) (hq_ne2 : q ≠ 2)
    (hmod8 : q % 8 = 1 ∨ q % 8 = 3) (hle : q ≤ 41) :
    q = 3 ∨ q = 11 ∨ q = 17 ∨ q = 19 ∨ q = 41 := by
  interval_cases q <;> simp_all (config := { decide := true })

/-- Explicit `σ(p^2) = p^2 + p + 1` for prime `p`. -/
private lemma sigma_prime_sq_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 2) = p ^ 2 + p + 1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- Explicit `σ(p^4) = p^4 + p^3 + p^2 + p + 1` for prime `p`. -/
private lemma sigma_prime_pow_four_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Explicit factorization `σ(p^8) = (p^2 + p + 1) * (p^6 + p^3 + 1)` for prime `p`. -/
private lemma sigma_prime_pow_eight_eq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 8) = (p ^ 2 + p + 1) * (p ^ 6 + p ^ 3 + 1) := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Helper: `(x ^ 2 + x + 1) % m = ((x % m) ^ 2 + (x % m) + 1) % m`. -/
private lemma sq_add_self_add_one_mod (x m : ℕ) :
    (x ^ 2 + x + 1) % m = ((x % m) ^ 2 + (x % m) + 1) % m := by
  have hdiv : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  conv_lhs => rw [hdiv]
  have hexp :
      (m * (x / m) + x % m) ^ 2 + (m * (x / m) + x % m) + 1 =
        ((x % m) ^ 2 + (x % m) + 1) +
          m * (m * (x / m) ^ 2 + 2 * (x / m) * (x % m) + (x / m)) := by
    ring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- Helper: `(x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % m` depends only on `x % m`. -/
private lemma pow_four_sum_mod (x m : ℕ) :
    (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % m =
      ((x % m) ^ 4 + (x % m) ^ 3 + (x % m) ^ 2 + (x % m) + 1) % m := by
  have hdiv : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  conv_lhs => rw [hdiv]
  set q := x / m
  set r := x % m
  have hexp :
      (m * q + r) ^ 4 + (m * q + r) ^ 3 + (m * q + r) ^ 2 + (m * q + r) + 1 =
        (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) +
          m * (q * (m ^ 3 * q ^ 3 + 4 * m ^ 2 * q ^ 2 * r + 6 * m * q * r ^ 2 + 4 * r ^ 3 +
            m ^ 2 * q ^ 2 + 3 * m * q * r + 3 * r ^ 2 + m * q + 2 * r + 1)) := by
    ring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- None of `11`, `17`, `41` ever divides `x ^ 2 + x + 1`. -/
private lemma not_dvd_sq_add_self_add_one_11_17_41 (x : ℕ) :
    ¬ (11 ∣ x ^ 2 + x + 1) ∧ ¬ (17 ∣ x ^ 2 + x + 1) ∧ ¬ (41 ∣ x ^ 2 + x + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (x ^ 2 + x + 1) % 11 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [sq_add_self_add_one_mod] at h0
    have hmem : x % 11 ∈ Finset.range 11 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 11, (r ^ 2 + r + 1) % 11 ≠ 0 := by decide
    exact hall (x % 11) hmem h0
  · intro h
    have h0 : (x ^ 2 + x + 1) % 17 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [sq_add_self_add_one_mod] at h0
    have hmem : x % 17 ∈ Finset.range 17 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 17, (r ^ 2 + r + 1) % 17 ≠ 0 := by decide
    exact hall (x % 17) hmem h0
  · intro h
    have h0 : (x ^ 2 + x + 1) % 41 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [sq_add_self_add_one_mod] at h0
    have hmem : x % 41 ∈ Finset.range 41 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 41, (r ^ 2 + r + 1) % 41 ≠ 0 := by decide
    exact hall (x % 41) hmem h0

/-- None of `3`, `17`, `19` ever divides `x ^ 4 + x ^ 3 + x ^ 2 + x + 1`. -/
private lemma not_dvd_pow_four_sum_3_17_19 (x : ℕ) :
    ¬ (3 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) ∧
    ¬ (17 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) ∧
    ¬ (19 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [pow_four_sum_mod] at h0
    have hmem : x % 3 ∈ Finset.range 3 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 3, (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 3 ≠ 0 := by decide
    exact hall (x % 3) hmem h0
  · intro h
    have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 17 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [pow_four_sum_mod] at h0
    have hmem : x % 17 ∈ Finset.range 17 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 17, (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 17 ≠ 0 := by decide
    exact hall (x % 17) hmem h0
  · intro h
    have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [pow_four_sum_mod] at h0
    have hmem : x % 19 ∈ Finset.range 19 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
    have hall : ∀ r ∈ Finset.range 19, (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % 19 ≠ 0 := by decide
    exact hall (x % 19) hmem h0

/-- No natural number `x` satisfies both `19 ∣ x ^ 2 + x + 1` and `19 ∣ x ^ 6 + x ^ 3 + 1`. -/
private lemma not_19_dvd_sq_and_pow6 (x : ℕ) :
    ¬ (19 ∣ x ^ 2 + x + 1 ∧ 19 ∣ x ^ 6 + x ^ 3 + 1) := by
  rintro ⟨h1, h2⟩
  have h1_mod : (x ^ 2 + x + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h1
  have h2_mod : (x ^ 6 + x ^ 3 + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h2
  rw [sq_add_self_add_one_mod] at h1_mod
  have hcube_mod : (x ^ 3) % 19 = ((x % 19) ^ 3) % 19 := by
    rw [pow_succ, pow_two, Nat.mul_mod, Nat.mul_mod x x]
    simp [pow_succ, Nat.mul_mod]
  have h2_red : (x ^ 6 + x ^ 3 + 1) % 19 = (((x % 19) ^ 3) ^ 2 + (x % 19) ^ 3 + 1) % 19 := by
    have h6 : x ^ 6 + x ^ 3 + 1 = (x ^ 3) ^ 2 + x ^ 3 + 1 := by ring
    rw [h6, sq_add_self_add_one_mod (x ^ 3) 19, hcube_mod]
    symm
    exact sq_add_self_add_one_mod ((x % 19) ^ 3) 19
  rw [h2_red] at h2_mod
  have hmem : x % 19 ∈ Finset.range 19 := Finset.mem_range.mpr (Nat.mod_lt x (by decide))
  have hall : ∀ r ∈ Finset.range 19,
      ¬ ((r ^ 2 + r + 1) % 19 = 0 ∧ ((r ^ 3) ^ 2 + r ^ 3 + 1) % 19 = 0) := by decide
  exact hall (x % 19) hmem ⟨h1_mod, h2_mod⟩

/-- If `m ≠ 0` and `m.primeFactors ⊆ {q₁, q₂}` with `q₁ ≠ q₂`, then
    `m = q₁ ^ (m.factorization q₁) * q₂ ^ (m.factorization q₂)`. -/
private lemma eq_mul_pow_of_primeFactors_subset_two {m q₁ q₂ : ℕ} (hm : m ≠ 0) (hne : q₁ ≠ q₂)
    (hsub : m.primeFactors ⊆ {q₁, q₂}) :
    m = q₁ ^ (m.factorization q₁) * q₂ ^ (m.factorization q₂) := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  have heq : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) =
      ∏ q ∈ ({q₁, q₂} : Finset ℕ), q ^ (m.factorization q) := by
    apply Finset.prod_subset hsub
    intro q _ hq_not
    have h0 : m.factorization q = 0 := Finsupp.notMem_support_iff.mp hq_not
    rw [h0, pow_zero]
  rw [heq, Finset.prod_pair hne] at hprod
  exact hprod.symm

/-- If `largestPrimeFactor (2 * N + 1) < 43`, every prime factor `q ∣ sigma N` lies in
    `{3, 11, 17, 19, 41}`. -/
private lemma prime_dvd_sigma_allowed {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hq : q.Prime) (hdvd : q ∣ sigma N) :
    q = 3 ∨ q = 11 ∨ q = 17 ∨ q = 19 ∨ q = 41 := by
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := qpn_sigma_odd h_qpn
    obtain ⟨c, hc⟩ := hdvd
    omega
  have hmod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq hq_ne2 hdvd
  have hq_dvd_2N1 : q ∣ 2 * N + 1 := by rwa [h_qpn.2] at hdvd
  have hq_le : q ≤ largestPrimeFactor (2 * N + 1) :=
    largestPrimeFactor_ge_of_dvd (by omega) hq hq_dvd_2N1
  have hq_le41 : q ≤ 41 := by
    have hlt43 : q < 43 := lt_of_le_of_lt hq_le h_lt
    have hne42 : q ≠ 42 := by rintro rfl; norm_num at hq
    omega
  exact allowed_prime_le_41 hq hq_ne2 hmod8 hq_le41

/-- If `largestPrimeFactor (2 * N + 1) < 43`, then every `p ∈ N.primeFactors` has
    `v_p(N) ∈ {2, 4, 8}`. -/
private lemma val_cases_of_lpf_lt_43 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors) :
    N.factorization p = 2 ∨ N.factorization p = 4 ∨ N.factorization p = 8 := by
  obtain ⟨q, hq_prime, hq_dvd, hq_mod, _, hq_ge⟩ :=
    exists_prime_dvd_sigma_of_valuation h_qpn hp
  have hq_dvd_sig : q ∣ sigma N := by rwa [h_qpn.2]
  have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime hq_dvd_sig
  have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  obtain ⟨e, he⟩ := qpn_factorization_even h_qpn p
  set v := N.factorization p
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl
  · omega
  · have hv_lt : v ≤ 4 := by omega
    have hcases : v = 2 ∨ v = 4 := by omega
    rcases hcases with h2 | h4
    · rw [h2] at hq_mod; norm_num at hq_mod
    · exact Or.inr (Or.inl h4)
  · have hv_lt : v ≤ 7 := by omega
    have hcases : v = 2 ∨ v = 4 ∨ v = 6 := by omega
    rcases hcases with h | h | h <;> rw [h] at hq_mod <;> norm_num at hq_mod
  · have hv_lt : v ≤ 8 := by omega
    have hcases : v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 := by omega
    rcases hcases with h2 | h4 | h6 | h8
    · exact Or.inl h2
    · rw [h4] at hq_mod; norm_num at hq_mod
    · rw [h6] at hq_mod; norm_num at hq_mod
    · exact Or.inr (Or.inr h8)
  · have hv_lt : v ≤ 19 := by omega
    have hcases : v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 ∨ v = 10 ∨ v = 12 ∨ v = 14 ∨ v = 16 ∨ v = 18 := by
      omega
    rcases hcases with h | h | h | h | h | h | h | h | h
    · rw [h] at hq_mod; norm_num at hq_mod
    · exact Or.inr (Or.inl h)
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod
    · rw [h] at hq_mod; norm_num at hq_mod

/-- If `x ≥ 2` and `x ^ 2 + x + 1 ∣ sigma N` under `largestPrimeFactor (2 * N + 1) < 43`,
    then `19 ∣ x ^ 2 + x + 1`. -/
private lemma nineteen_dvd_sq_add_self_add_one {N x : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hx : 2 ≤ x)
    (hdvd : x ^ 2 + x + 1 ∣ sigma N) :
    19 ∣ x ^ 2 + x + 1 := by
  set m := x ^ 2 + x + 1
  have hm_ne0 : m ≠ 0 := by positivity
  have hsub : m.primeFactors ⊆ {3, 19} := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m := Nat.dvd_of_mem_primeFactors hq
    have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime (dvd_trans hq_dvd_m hdvd)
    have hnot := not_dvd_sq_add_self_add_one_11_17_41 x
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact False.elim (hnot.1 hq_dvd_m)
    · exact False.elim (hnot.2.1 hq_dvd_m)
    · simp
    · exact False.elim (hnot.2.2 hq_dvd_m)
  have hm_eq := eq_mul_pow_of_primeFactors_subset_two hm_ne0 (by decide : (3 : ℕ) ≠ 19) hsub
  have ha_le1 : m.factorization 3 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ m.factorization 3 := by omega
    have h9 : 3 ^ 2 ∣ m := (Nat.prime_three.pow_dvd_iff_le_factorization hm_ne0).mpr h2
    exact not_nine_dvd_sq_add_self_add_one x (by simpa using h9)
  have hb_ge1 : 1 ≤ m.factorization 19 := by
    by_contra hlt
    have hb0 : m.factorization 19 = 0 := by omega
    rw [hb0, pow_zero, mul_one] at hm_eq
    have hle3 : m ≤ 3 := by
      rw [hm_eq]
      calc 3 ^ m.factorization 3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) ha_le1
        _ = 3 := by norm_num
    dsimp only [m] at hle3
    nlinarith
  have h19 : 19 ^ 1 ∣ m :=
    ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hm_ne0).mpr hb_ge1
  simpa using h19

/-- Under `largestPrimeFactor (2 * N + 1) < 43`, no `p ∈ N.primeFactors` has `v_p(N) = 8`. -/
private lemma val_ne_8_of_lpf_lt_43 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors) :
    N.factorization p ≠ 8 := by
  intro hv8
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hsig_dvd : sigma (p ^ 8) ∣ sigma N := by
    have hexact : ExactValuation p (2 * 4) N := by
      have hv8' : N.factorization p = 2 * 4 := by omega
      rw [← hv8']
      exact qpn_exact_val h_qpn hp
    exact exact_val_sigma_dvd hp_prime hexact
  rw [sigma_prime_pow_eight_eq hp_prime] at hsig_dvd
  have h1_dvd : p ^ 2 + p + 1 ∣ sigma N :=
    dvd_trans (dvd_mul_right _ _) hsig_dvd
  have h2_dvd : (p ^ 3) ^ 2 + p ^ 3 + 1 ∣ sigma N := by
    have hpow : (p ^ 3) ^ 2 + p ^ 3 + 1 = p ^ 6 + p ^ 3 + 1 := by ring
    rw [hpow]
    exact dvd_trans (dvd_mul_left _ _) hsig_dvd
  have h19_1 : 19 ∣ p ^ 2 + p + 1 :=
    nineteen_dvd_sq_add_self_add_one h_qpn h_lt hp_ge2 h1_dvd
  have hp3_ge2 : 2 ≤ p ^ 3 :=
    calc 2 ≤ p := hp_ge2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h19_2 : 19 ∣ p ^ 6 + p ^ 3 + 1 := by
    have h := nineteen_dvd_sq_add_self_add_one h_qpn h_lt hp3_ge2 h2_dvd
    have hpow : (p ^ 3) ^ 2 + p ^ 3 + 1 = p ^ 6 + p ^ 3 + 1 := by ring
    rwa [hpow] at h
  exact not_19_dvd_sq_and_pow6 p ⟨h19_1, h19_2⟩

/-- Classification of `v_p(N) = 2` under `largestPrimeFactor (2 * N + 1) < 43`:
    `p ^ 2 + p + 1 = 3 ^ a * 19 ^ b` with `a ∈ {0, 1}`, `b ≥ 1`, `p ≠ 3`, and if `p ≠ 7`
    then `b ≥ 3`. -/
private lemma v2_classification {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors)
    (hv2 : N.factorization p = 2) :
    let m := p ^ 2 + p + 1
    let a := m.factorization 3
    let b := m.factorization 19
    a ≤ 1 ∧ 1 ≤ b ∧ m = 3 ^ a * 19 ^ b ∧ p ≠ 3 ∧ (p ≠ 7 → 3 ≤ b) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hsig_dvd : p ^ 2 + p + 1 ∣ sigma N := by
    have hexact : ExactValuation p (2 * 1) N := by
      have hv2' : N.factorization p = 2 * 1 := by omega
      rw [← hv2']
      exact qpn_exact_val h_qpn hp
    have h := exact_val_sigma_dvd hp_prime hexact
    rwa [show 2 * 1 = 2 by rfl, sigma_prime_sq_eq hp_prime] at h
  set m := p ^ 2 + p + 1
  have hm_ne0 : m ≠ 0 := by positivity
  have hsub : m.primeFactors ⊆ {3, 19} := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m := Nat.dvd_of_mem_primeFactors hq
    have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime (dvd_trans hq_dvd_m hsig_dvd)
    have hnot := not_dvd_sq_add_self_add_one_11_17_41 p
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact False.elim (hnot.1 hq_dvd_m)
    · exact False.elim (hnot.2.1 hq_dvd_m)
    · simp
    · exact False.elim (hnot.2.2 hq_dvd_m)
  have hm_eq := eq_mul_pow_of_primeFactors_subset_two hm_ne0 (by decide : (3 : ℕ) ≠ 19) hsub
  have ha_le1 : m.factorization 3 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ m.factorization 3 := by omega
    have h9 : 3 ^ 2 ∣ m := (Nat.prime_three.pow_dvd_iff_le_factorization hm_ne0).mpr h2
    exact not_nine_dvd_sq_add_self_add_one p (by simpa using h9)
  have hb_ge1 : 1 ≤ m.factorization 19 := by
    have h19 := nineteen_dvd_sq_add_self_add_one h_qpn h_lt hp_ge2 hsig_dvd
    exact ((by decide : Nat.Prime 19).dvd_iff_one_le_factorization hm_ne0).mp h19
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    have h13 : 13 ∣ sigma N := by simpa [m] using hsig_dvd
    have hcases := prime_dvd_sigma_allowed h_qpn h_lt (by decide : Nat.Prime 13) h13
    omega
  refine ⟨ha_le1, hb_ge1, hm_eq, hp_ne3, ?_⟩
  intro hp_ne7
  by_contra hlt3
  have ha_cases : m.factorization 3 = 0 ∨ m.factorization 3 = 1 := by omega
  have hb_cases : m.factorization 19 = 1 ∨ m.factorization 19 = 2 := by omega
  rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb
  · rw [ha, hb] at hm_eq
    have h19 : p ^ 2 + p + 1 = 19 := by simpa [m] using hm_eq
    have hp_le3 : p ≤ 3 := by nlinarith
    have hp_ge4 : 4 ≤ p := by nlinarith
    omega
  · rw [ha, hb] at hm_eq
    have h361 : p ^ 2 + p + 1 = 361 := by simpa [m] using hm_eq
    have hp_le18 : p ≤ 18 := by nlinarith
    have hp_ge19 : 19 ≤ p := by nlinarith
    omega
  · rw [ha, hb] at hm_eq
    have h57 : p ^ 2 + p + 1 = 57 := by simpa [m] using hm_eq
    have hp_le7 : p ≤ 7 := by nlinarith
    have hp_ge7 : 7 ≤ p := by nlinarith
    omega
  · rw [ha, hb] at hm_eq
    have h1083 : p ^ 2 + p + 1 = 1083 := by simpa [m] using hm_eq
    have hp_le32 : p ≤ 32 := by nlinarith
    have hp_ge33 : 33 ≤ p := by nlinarith
    omega

/-- For any `c : ℕ`, `(11 ^ c * 41 ^ b) % 8` is `1` if `Even c` and `3` if `Odd c`. -/
private lemma eleven_pow_mul_fortyone_pow_mod_8 (c b : ℕ) :
    (11 ^ c * 41 ^ b) % 8 = if Even c then 1 else 3 := by
  have h41 : 41 ^ b % 8 = 1 := by
    induction b with
    | zero => decide
    | succ b ih => rw [pow_succ, Nat.mul_mod, ih]
  have h11 : 11 ^ c % 8 = if Even c then 1 else 3 := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hc : Even c
      · have hnot : ¬ Even (c + 1) := by rcases hc with ⟨k, rfl⟩; rintro ⟨l, hl⟩; omega
        simp [hc, hnot]
      · have hev : Even (c + 1) := by
          rcases Nat.even_or_odd c with h | ⟨k, rfl⟩
          · exact False.elim (hc h)
          · exact ⟨k + 1, by omega⟩
        simp [hc, hev]
  rw [Nat.mul_mod, h11, h41]
  split_ifs <;> decide

/-- Monotonicity of `x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1` on `ℕ`. -/
private lemma pow_four_sum_mono {a b : ℕ} (h : a ≤ b) :
    a ^ 4 + a ^ 3 + a ^ 2 + a + 1 ≤ b ^ 4 + b ^ 3 + b ^ 2 + b + 1 := by
  have h2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h 3
  have h4 : a ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left h 4
  omega

/-- No `p : ℕ` satisfies `p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = R` when `a ^ 4 + ... + 1 < R`
    and `R < (a + 1) ^ 4 + ... + 1`. -/
private lemma pow_four_sum_ne_between {p a R : ℕ}
    (hlo : a ^ 4 + a ^ 3 + a ^ 2 + a + 1 < R)
    (hhi : R < (a + 1) ^ 4 + (a + 1) ^ 3 + (a + 1) ^ 2 + (a + 1) + 1) :
    p ^ 4 + p ^ 3 + p ^ 2 + p + 1 ≠ R := by
  intro heq
  rcases le_or_gt p a with hle | hgt
  · have := pow_four_sum_mono hle
    omega
  · have := pow_four_sum_mono (by omega : a + 1 ≤ p)
    omega

/-- Classification of `v_p(N) = 4` under `largestPrimeFactor (2 * N + 1) < 43`:
    `p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 11 ^ (2 * u) * 41 ^ b`, `p ≠ 7`, and if `p ≠ 3` then
    `b` is odd and `(u, b)` avoids `{(0, 1), (1, 1), (2, 1), (0, 3)}`. -/
private lemma v4_classification {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lt : largestPrimeFactor (2 * N + 1) < 43) (hp : p ∈ N.primeFactors)
    (hv4 : N.factorization p = 4) :
    let m := p ^ 4 + p ^ 3 + p ^ 2 + p + 1
    let u := m.factorization 11 / 2
    let b := m.factorization 41
    Even (m.factorization 11) ∧ m = 11 ^ (2 * u) * 41 ^ b ∧ p ≠ 7 ∧
      (p ≠ 3 → Odd b ∧ ((b = 1 ∧ 3 ≤ u) ∨ (b = 3 ∧ 1 ≤ u) ∨ 5 ≤ b)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp
  have hsig_dvd : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 ∣ sigma N := by
    have hexact : ExactValuation p (2 * 2) N := by
      have hv4' : N.factorization p = 2 * 2 := by omega
      rw [← hv4']
      exact qpn_exact_val h_qpn hp
    have h := exact_val_sigma_dvd hp_prime hexact
    rwa [show 2 * 2 = 4 by rfl, sigma_prime_pow_four_eq hp_prime] at h
  set m := p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  have hm_ne0 : m ≠ 0 := by positivity
  have hsub : m.primeFactors ⊆ {11, 41} := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m := Nat.dvd_of_mem_primeFactors hq
    have hq_cases := prime_dvd_sigma_allowed h_qpn h_lt hq_prime (dvd_trans hq_dvd_m hsig_dvd)
    have hnot := not_dvd_pow_four_sum_3_17_19 p
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hnot.1 hq_dvd_m)
    · simp
    · exact False.elim (hnot.2.1 hq_dvd_m)
    · exact False.elim (hnot.2.2 hq_dvd_m)
    · simp
  have hm_eq := eq_mul_pow_of_primeFactors_subset_two hm_ne0 (by decide : (11 : ℕ) ≠ 41) hsub
  have hm_mod8_cases : m % 8 = 1 ∨ m % 8 = 5 := by
    have hred := pow_four_sum_mod p 8
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hp8 with h | h | h | h <;> rw [h] at hred <;> simp [m] at hred ⊢ <;> omega
  have hm_mod8_13 : m % 8 = 1 ∨ m % 8 = 3 := by
    rw [hm_eq, eleven_pow_mul_fortyone_pow_mod_8]
    split_ifs <;> simp
  have hm_mod8 : m % 8 = 1 := by omega
  have hc_even : Even (m.factorization 11) := by
    rw [hm_eq, eleven_pow_mul_fortyone_pow_mod_8] at hm_mod8
    by_contra hnot
    simp [hnot] at hm_mod8
  have hc_eq : m.factorization 11 = 2 * (m.factorization 11 / 2) := by
    rcases hc_even with ⟨k, hk⟩
    omega
  have hm_eq' : m = 11 ^ (2 * (m.factorization 11 / 2)) * 41 ^ (m.factorization 41) := by
    conv_lhs => rw [hm_eq]
    rw [← hc_eq]
  have hp_ne7 : p ≠ 7 := by
    rintro rfl
    have h2801 : 2801 ∣ sigma N := by simpa [m] using hsig_dvd
    have h2801_eq : 2801 = 11 ^ (2 * (m.factorization 11 / 2)) * 41 ^ (m.factorization 41) := by
      simpa [m] using hm_eq'
    have hnot11 : ¬ (11 ∣ 2801) := by decide
    have hnot41 : ¬ (41 ∣ 2801) := by decide
    have hu0 : m.factorization 11 / 2 = 0 := by
      by_contra hne
      have h11 : 11 ∣ 2801 := by
        rw [h2801_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 11 (by omega)) _
      exact hnot11 h11
    have hb0 : m.factorization 41 = 0 := by
      by_contra hne
      have h41 : 41 ∣ 2801 := by
        rw [h2801_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self 41 hne) _
      exact hnot41 h41
    rw [hu0, hb0] at h2801_eq
    norm_num at h2801_eq
  refine ⟨hc_even, hm_eq', hp_ne7, ?_⟩
  intro hp_ne3
  have hb_odd : Odd (m.factorization 41) := by
    rcases Nat.even_or_odd (m.factorization 41) with ⟨k, hk⟩ | hodd
    · exfalso
      have hsq : IsSquare (sigma (p ^ 4)) := by
        rw [sigma_prime_pow_four_eq hp_prime]
        refine ⟨11 ^ (m.factorization 11 / 2) * 41 ^ k, ?_⟩
        calc m = 11 ^ (2 * (m.factorization 11 / 2)) * 41 ^ (k + k) := by rw [← hk]; exact hm_eq'
          _ = (11 ^ (m.factorization 11 / 2) * 41 ^ k) *
              (11 ^ (m.factorization 11 / 2) * 41 ^ k) := by ring
      exact hp_ne3 ((sigma_prime_pow_four_isSquare_iff hp_prime).mp hsq)
    · exact hodd
  refine ⟨hb_odd, ?_⟩
  set u := m.factorization 11 / 2
  set b := m.factorization 41
  by_cases hb5 : 5 ≤ b
  · exact Or.inr (Or.inr hb5)
  · have hb_cases : b = 1 ∨ b = 3 := by
      rcases hb_odd with ⟨k, hk⟩
      omega
    rcases hb_cases with hb1 | hb3
    · left
      refine ⟨hb1, ?_⟩
      by_contra hlt3
      have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases hu_cases with hu0 | hu1 | hu2
      · rw [hu0, hb1] at hm_eq'
        have h41 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 41 := by simpa [m] using hm_eq'
        exact pow_four_sum_ne_between (a := 2) (by decide) (by decide) h41
      · rw [hu1, hb1] at hm_eq'
        have h4961 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 4961 := by simpa [m] using hm_eq'
        exact pow_four_sum_ne_between (a := 8) (by decide) (by decide) h4961
      · rw [hu2, hb1] at hm_eq'
        have h600281 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 600281 := by simpa [m] using hm_eq'
        exact pow_four_sum_ne_between (a := 27) (by decide) (by decide) h600281
    · right; left
      refine ⟨hb3, ?_⟩
      by_contra hlt1
      have hu0 : u = 0 := by omega
      rw [hu0, hb3] at hm_eq'
      have h68921 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 68921 := by simpa [m] using hm_eq'
      exact pow_four_sum_ne_between (a := 15) (by decide) (by decide) h68921

/-- Multiplicative factorization of `abundancy_index N` over `N.primeFactors`. -/
private lemma abundancy_index_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    abundancy_index N =
      ∏ p ∈ N.primeFactors,
        (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) := by
  classical
  have hsigma : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
    have hsub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
        sigma (∏ p ∈ T, p ^ N.factorization p) = ∏ p ∈ T, sigma (p ^ N.factorization p) := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp [sigma]
      | @insert p s hps ih =>
        intro hs_sub
        have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
        have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hcop : Nat.Coprime (p ^ N.factorization p) (∏ q ∈ s, q ^ N.factorization q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          apply Nat.Coprime.pow
          have hq_prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun heq => hps (heq ▸ hq))
        rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs_mem]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop
    have hfull : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
      Nat.prod_factorization_pow_eq_self hN
    conv_lhs => rw [← hfull]
    exact hsub N.primeFactors (Finset.Subset.refl _)
  unfold abundancy_index
  have hN_prod : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
    Nat.prod_factorization_pow_eq_self hN
  rw [Finset.prod_div_distrib, ← Nat.cast_prod]
  have hden : (∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℚ)) = (N : ℚ) := by
    rw [← Nat.cast_prod, hN_prod]
  have hden' : (∏ p ∈ N.primeFactors, (p : ℚ) ^ N.factorization p) = (N : ℚ) := by
    simpa only [Nat.cast_pow] using hden
  rw [hden', hsigma]

/-- For every prime `p` and `v : ℕ`, `σ(p ^ v) / p ^ v ≤ 1 + 1 / (p - 1)`. -/
private lemma sigma_pp_div_le_one_add_inv_pred {p v : ℕ} (hp : p.Prime) :
    (sigma (p ^ v) : ℚ) / (p ^ v : ℚ) ≤ 1 + 1 / ((p : ℚ) - 1) := by
  have hp2_nat : 2 ≤ p := hp.two_le
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2_nat
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpv_pos : (0 : ℚ) < (p : ℚ) ^ v := pow_pos hp_pos v
  have hgeom : (sigma (p ^ v) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (v + 1) - 1 := by
    have hnat := nat_geom_sum p (v + 1) (by omega : 1 ≤ p)
    have hsig : sigma (p ^ v) = ∑ i ∈ Finset.range (v + 1), p ^ i := by
      unfold sigma
      exact Nat.sum_divisors_prime_pow hp
    rw [← hsig] at hnat
    have hcast : (((p - 1) * sigma (p ^ v) + 1 : ℕ) : ℚ) = ((p ^ (v + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p)] at hcast
    linarith
  have h1 : (1 : ℚ) + 1 / ((p : ℚ) - 1) = (p : ℚ) / ((p : ℚ) - 1) := by
    field_simp
    ring
  rw [h1, div_le_div_iff₀ hpv_pos hp_sub]
  rw [hgeom, pow_succ]
  linarith

/-- Helper: if `c * r ^ k ≤ p - 1` with `c > 0`, `r > 0`, then
    `1 / (p - 1) ≤ (1 / c) * (1 / r) ^ k` over `ℚ`. -/
private lemma inv_pred_le_geom {p c r k : ℕ} (hc : 0 < c) (hr : 0 < r)
    (hle : c * r ^ k + 1 ≤ p) :
    (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (c : ℚ)) * ((1 / (r : ℚ)) ^ k) := by
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hcr_pos : (0 : ℚ) < (c : ℚ) * (r : ℚ) ^ k := mul_pos hc_pos (pow_pos hr_pos k)
  have hle_q : (c : ℚ) * (r : ℚ) ^ k ≤ (p : ℚ) - 1 := by
    have h1 : ((c * r ^ k + 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hle
    push_cast at h1
    linarith
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := lt_of_lt_of_le hcr_pos hle_q
  calc (1 : ℚ) / ((p : ℚ) - 1)
      ≤ 1 / ((c : ℚ) * (r : ℚ) ^ k) := div_le_div_of_nonneg_left zero_le_one hcr_pos hle_q
    _ = (1 / (c : ℚ)) * ((1 / (r : ℚ)) ^ k) := by
      rw [one_div_pow, one_div_mul_one_div]

/-- Helper: two-variable version `c * r₁ ^ k₁ * r₂ ^ k₂ + 1 ≤ p` gives
    `1 / (p - 1) ≤ (1 / c) * ((1 / r₁) ^ k₁ * (1 / r₂) ^ k₂)`. -/
private lemma inv_pred_le_geom2 {p c r₁ r₂ k₁ k₂ : ℕ} (hc : 0 < c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hle : c * r₁ ^ k₁ * r₂ ^ k₂ + 1 ≤ p) :
    (1 : ℚ) / ((p : ℚ) - 1) ≤
      (1 / (c : ℚ)) * (((1 / (r₁ : ℚ)) ^ k₁) * ((1 / (r₂ : ℚ)) ^ k₂)) := by
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hr₁_pos : (0 : ℚ) < (r₁ : ℚ) := by exact_mod_cast hr₁
  have hr₂_pos : (0 : ℚ) < (r₂ : ℚ) := by exact_mod_cast hr₂
  have hprod_pos : (0 : ℚ) < (c : ℚ) * (r₁ : ℚ) ^ k₁ * (r₂ : ℚ) ^ k₂ :=
    mul_pos (mul_pos hc_pos (pow_pos hr₁_pos k₁)) (pow_pos hr₂_pos k₂)
  have hle_q : (c : ℚ) * (r₁ : ℚ) ^ k₁ * (r₂ : ℚ) ^ k₂ ≤ (p : ℚ) - 1 := by
    have h1 : ((c * r₁ ^ k₁ * r₂ ^ k₂ + 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hle
    push_cast at h1
    linarith
  calc (1 : ℚ) / ((p : ℚ) - 1)
      ≤ 1 / ((c : ℚ) * (r₁ : ℚ) ^ k₁ * (r₂ : ℚ) ^ k₂) :=
        div_le_div_of_nonneg_left zero_le_one hprod_pos hle_q
    _ = (1 / (c : ℚ)) * (((1 / (r₁ : ℚ)) ^ k₁) * ((1 / (r₂ : ℚ)) ^ k₂)) := by
      rw [one_div_pow, one_div_pow, one_div_mul_one_div, one_div_mul_one_div, mul_assoc]

/-- Strict monotonicity of `x ↦ x ^ 2 + x + 1` on `ℕ`. -/
private lemma sq_add_self_add_one_inj {p q : ℕ} (h : p ^ 2 + p + 1 = q ^ 2 + q + 1) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · nlinarith
  · exact heq
  · nlinarith

/-- Strict monotonicity of `x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1` on `ℕ`. -/
private lemma pow_four_sum_inj {p q : ℕ}
    (h : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have h2 : p ^ 2 < q ^ 2 := by nlinarith
    have h3 : p ^ 3 < q ^ 3 := by nlinarith
    have h4 : p ^ 4 < q ^ 4 := by nlinarith
    omega
  · exact heq
  · have h2 : q ^ 2 < p ^ 2 := by nlinarith
    have h3 : q ^ 3 < p ^ 3 := by nlinarith
    have h4 : q ^ 4 < p ^ 4 := by nlinarith
    omega

/-- Nonnegative union sum bound: `∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x`. -/
private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℚ}
    (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

/-- Unconditional lower bound `43 ≤ P^+(2N + 1)` for every quasiperfect number `N`. -/
@[ualbf_core_theorem]
theorem largestPrimeFactor_sigma_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    43 ≤ largestPrimeFactor (2 * N + 1) := by
  classical
  by_contra h_lt
  push Not at h_lt
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  set T := (N.primeFactors.erase 3).erase 7
  -- Every p ∈ T has v_p(N) ∈ {2, 4} and p ∉ {3, 7}.
  have hT_mem : ∀ p ∈ T, p ∈ N.primeFactors ∧ p ≠ 3 ∧ p ≠ 7 := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨h2.2, h2.1, h1.1⟩
  have hT_val : ∀ p ∈ T, N.factorization p = 2 ∨ N.factorization p = 4 := by
    intro p hp
    have hp_mem := (hT_mem p hp).1
    rcases val_cases_of_lpf_lt_43 h_qpn h_lt hp_mem with h2 | h4 | h8
    · exact Or.inl h2
    · exact Or.inr h4
    · exact False.elim (val_ne_8_of_lpf_lt_43 h_qpn h_lt hp_mem h8)
  -- Define the 5 tail subsets of T.
  let m2 : ℕ → ℕ := fun p => p ^ 2 + p + 1
  let m4 : ℕ → ℕ := fun p => p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  let T_2_0 := T.filter (fun p => N.factorization p = 2 ∧ (m2 p).factorization 3 = 0)
  let T_2_1 := T.filter (fun p => N.factorization p = 2 ∧ (m2 p).factorization 3 = 1)
  let T_4_1 := T.filter (fun p => N.factorization p = 4 ∧ (m4 p).factorization 41 = 1)
  let T_4_3 := T.filter (fun p => N.factorization p = 4 ∧ (m4 p).factorization 41 = 3)
  let T_4_5 := T.filter (fun p => N.factorization p = 4 ∧ 5 ≤ (m4 p).factorization 41)
  -- Cover T by the 5 subsets.
  have hT_cover : T ⊆ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))) := by
    intro p hp
    obtain ⟨hp_mem, hp_ne3, hp_ne7⟩ := hT_mem p hp
    rcases hT_val p hp with hv2 | hv4
    · have hcl := v2_classification h_qpn h_lt hp_mem hv2
      have ha_le1 : (m2 p).factorization 3 ≤ 1 := hcl.1
      have ha_cases : (m2 p).factorization 3 = 0 ∨ (m2 p).factorization 3 = 1 := by omega
      rcases ha_cases with ha0 | ha1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hv2, ha0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, hv2, ha1⟩))
    · have hcl := v4_classification h_qpn h_lt hp_mem hv4
      rcases (hcl.2.2.2 hp_ne3).2 with ⟨hb1, _⟩ | ⟨hb3, _⟩ | hb5
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hv4, hb1⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp, hv4, hb3⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, hv4, hb5⟩))))
  -- Nonnegativity of 1 / (p - 1) on T.
  have hinv_nn : ∀ p ∈ T, (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors (hT_mem p hp).1
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    apply div_nonneg zero_le_one
    linarith
  -- Bound 1: T_2_0 (∑ ≤ 4 / 243).
  have hsum_2_0 : ∑ p ∈ T_2_0, (1 : ℚ) / ((p : ℚ) - 1) ≤ 4 / 243 := by
    let f : ℕ → ℕ := fun p => (m2 p).factorization 19 - 3
    have hf_inj : Set.InjOn f T_2_0 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v2_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v2_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hbq : 3 ≤ (m2 q).factorization 19 := hq_cl.2.2.2.2 (hT_mem q hq_f.1).2.2
      have hb_eq : (m2 p).factorization 19 = (m2 q).factorization 19 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m2 p = m2 q := by
        dsimp only [m2]
        rw [hp_cl.2.2.1, hq_cl.2.2.1]
        dsimp only [m2] at hp_f hq_f hb_eq
        rw [hp_f.2.2, hq_f.2.2, hb_eq]
      exact sq_add_self_add_one_inj hm_eq
    have hterm : ∀ p ∈ T_2_0,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (81 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v2_classification h_qpn h_lt hp_mem hp_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hm_eq : p ^ 2 + p + 1 = 19 ^ (f p + 3) := by
        have h := hp_cl.2.2.1
        rw [hp_f.2.2, pow_zero, one_mul] at h
        have hadd : f p + 3 = (m2 p).factorization 19 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_sq : (82 * 4 ^ (f p)) ^ 2 ≤ 19 ^ (f p + 3) := by
        calc (82 * 4 ^ (f p)) ^ 2 = 6724 * 16 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 2, pow_mul]; norm_num
          _ ≤ 6859 * 19 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 19 ^ (f p + 3) := by rw [pow_add]; ring
      have hp_ge : 82 * 4 ^ (f p) ≤ p :=
        le_of_sq_le_sq_add_self_add_one hp_prime.one_lt.le hm_eq hM_sq
      have hpow_ge1 : 1 ≤ 4 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 81 * 4 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_2_0, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_2_0, (1 / (81 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (81 : ℚ)) * ∑ p ∈ T_2_0, ((1 / (4 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (81 : ℚ)) * (4 / 3) :=
        mul_le_mul_of_nonneg_left (sum_inv_four_pow_le_of_injOn T_2_0 f hf_inj) (by norm_num)
      _ = 4 / 243 := by norm_num
  -- Bound 2: T_2_1 (∑ ≤ 2 / 213).
  have hsum_2_1 : ∑ p ∈ T_2_1, (1 : ℚ) / ((p : ℚ) - 1) ≤ 2 / 213 := by
    let f : ℕ → ℕ := fun p => (m2 p).factorization 19 - 3
    have hf_inj : Set.InjOn f T_2_1 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v2_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v2_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hbq : 3 ≤ (m2 q).factorization 19 := hq_cl.2.2.2.2 (hT_mem q hq_f.1).2.2
      have hb_eq : (m2 p).factorization 19 = (m2 q).factorization 19 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m2 p = m2 q := by
        dsimp only [m2]
        rw [hp_cl.2.2.1, hq_cl.2.2.1]
        dsimp only [m2] at hp_f hq_f hb_eq
        rw [hp_f.2.2, hq_f.2.2, hb_eq]
      exact sq_add_self_add_one_inj hm_eq
    have hterm : ∀ p ∈ T_2_1,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (142 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v2_classification h_qpn h_lt hp_mem hp_f.2.1
      have hbp : 3 ≤ (m2 p).factorization 19 := hp_cl.2.2.2.2 (hT_mem p hp_f.1).2.2
      have hm_eq : p ^ 2 + p + 1 = 3 * 19 ^ (f p + 3) := by
        have h := hp_cl.2.2.1
        rw [hp_f.2.2, pow_one] at h
        have hadd : f p + 3 = (m2 p).factorization 19 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_sq : (143 * 4 ^ (f p)) ^ 2 ≤ 3 * 19 ^ (f p + 3) := by
        calc (143 * 4 ^ (f p)) ^ 2 = 20449 * 16 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 2, pow_mul]; norm_num
          _ ≤ 20577 * 19 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 3 * 19 ^ (f p + 3) := by rw [pow_add]; ring
      have hp_ge : 143 * 4 ^ (f p) ≤ p :=
        le_of_sq_le_sq_add_self_add_one hp_prime.one_lt.le hm_eq hM_sq
      have hpow_ge1 : 1 ≤ 4 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 142 * 4 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_2_1, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_2_1, (1 / (142 : ℚ)) * ((1 / (4 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (142 : ℚ)) * ∑ p ∈ T_2_1, ((1 / (4 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (142 : ℚ)) * (4 / 3) :=
        mul_le_mul_of_nonneg_left (sum_inv_four_pow_le_of_injOn T_2_1 f hf_inj) (by norm_num)
      _ = 2 / 213 := by norm_num
  -- Bound 3: T_4_1 (∑ ≤ 3 / 182).
  have hsum_4_1 : ∑ p ∈ T_4_1, (1 : ℚ) / ((p : ℚ) - 1) ≤ 3 / 182 := by
    let f : ℕ → ℕ := fun p => (m4 p).factorization 11 / 2 - 3
    have hu_ge3 : ∀ p ∈ T_4_1, 3 ≤ (m4 p).factorization 11 / 2 := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hb1_f : (m4 p).factorization 41 = 1 := hp_f.2.2
      rcases (hp_cl.2.2.2 (hT_mem p hp_f.1).2.1).2 with ⟨_, hu3⟩ | ⟨hb3, _⟩ | hb5
      · exact hu3
      · dsimp only [m4] at hb1_f; omega
      · dsimp only [m4] at hb1_f; omega
    have hf_inj : Set.InjOn f T_4_1 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v4_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hup := hu_ge3 p hp
      have huq := hu_ge3 q hq
      have hu_eq : (m4 p).factorization 11 / 2 = (m4 q).factorization 11 / 2 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m4 p = m4 q := by
        dsimp only [m4]
        rw [hp_cl.2.1, hq_cl.2.1]
        dsimp only [m4] at hp_f hq_f hu_eq
        rw [hp_f.2.2, hq_f.2.2, hu_eq]
      exact pow_four_sum_inj hm_eq
    have hterm : ∀ p ∈ T_4_1,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (91 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v4_classification h_qpn h_lt hp_mem hp_f.2.1
      have hup := hu_ge3 p hp
      have hm_eq : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 11 ^ (2 * (f p + 3)) * 41 := by
        have h := hp_cl.2.1
        rw [hp_f.2.2, pow_one] at h
        have hadd : f p + 3 = (m4 p).factorization 11 / 2 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_4 : (92 * 3 ^ (f p)) ^ 4 ≤ 11 ^ (2 * (f p + 3)) * 41 := by
        calc (92 * 3 ^ (f p)) ^ 4 = 71639296 * 81 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 4, pow_mul]; norm_num
          _ ≤ 72634001 * 121 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 11 ^ (2 * (f p + 3)) * 41 := by
            rw [show 2 * (f p + 3) = 2 * f p + 6 by omega, pow_add, pow_mul]
            ring
      have hp_ge : 92 * 3 ^ (f p) ≤ p :=
        le_of_pow_four_le_pow_four_sum hp_prime.one_lt.le hm_eq hM_4
      have hpow_ge1 : 1 ≤ 3 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 91 * 3 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_4_1, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_4_1, (1 / (91 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (91 : ℚ)) * ∑ p ∈ T_4_1, ((1 / (3 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (91 : ℚ)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_three_pow_le_of_injOn T_4_1 f hf_inj) (by norm_num)
      _ = 3 / 182 := by norm_num
  -- Bound 4: T_4_3 (∑ ≤ 3 / 104).
  have hsum_4_3 : ∑ p ∈ T_4_3, (1 : ℚ) / ((p : ℚ) - 1) ≤ 3 / 104 := by
    let f : ℕ → ℕ := fun p => (m4 p).factorization 11 / 2 - 1
    have hu_ge1 : ∀ p ∈ T_4_3, 1 ≤ (m4 p).factorization 11 / 2 := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hb3_f : (m4 p).factorization 41 = 3 := hp_f.2.2
      rcases (hp_cl.2.2.2 (hT_mem p hp_f.1).2.1).2 with ⟨hb1, _⟩ | ⟨_, hu1⟩ | hb5
      · dsimp only [m4] at hb3_f; omega
      · exact hu1
      · dsimp only [m4] at hb3_f; omega
    have hf_inj : Set.InjOn f T_4_3 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v4_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have hup := hu_ge1 p hp
      have huq := hu_ge1 q hq
      have hu_eq : (m4 p).factorization 11 / 2 = (m4 q).factorization 11 / 2 := by
        dsimp only [f] at hfg; omega
      have hm_eq : m4 p = m4 q := by
        dsimp only [m4]
        rw [hp_cl.2.1, hq_cl.2.1]
        dsimp only [m4] at hp_f hq_f hu_eq
        rw [hp_f.2.2, hq_f.2.2, hu_eq]
      exact pow_four_sum_inj hm_eq
    have hterm : ∀ p ∈ T_4_3,
        (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / (52 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v4_classification h_qpn h_lt hp_mem hp_f.2.1
      have hup := hu_ge1 p hp
      have hm_eq : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 11 ^ (2 * (f p + 1)) * 41 ^ 3 := by
        have h := hp_cl.2.1
        rw [hp_f.2.2] at h
        have hadd : f p + 1 = (m4 p).factorization 11 / 2 := by dsimp only [f]; omega
        rwa [hadd]
      have hM_4 : (53 * 3 ^ (f p)) ^ 4 ≤ 11 ^ (2 * (f p + 1)) * 41 ^ 3 := by
        calc (53 * 3 ^ (f p)) ^ 4 = 7890481 * 81 ^ (f p) := by
              rw [mul_pow, ← pow_mul, mul_comm (f p) 4, pow_mul]; norm_num
          _ ≤ 8339441 * 121 ^ (f p) :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
          _ = 11 ^ (2 * (f p + 1)) * 41 ^ 3 := by
            rw [show 2 * (f p + 1) = 2 * f p + 2 by omega, pow_add, pow_mul]
            ring
      have hp_ge : 53 * 3 ^ (f p) ≤ p :=
        le_of_pow_four_le_pow_four_sum hp_prime.one_lt.le hm_eq hM_4
      have hpow_ge1 : 1 ≤ 3 ^ (f p) := Nat.one_le_pow _ _ (by decide)
      have hle : 52 * 3 ^ (f p) + 1 ≤ p := by omega
      exact inv_pred_le_geom (by decide) (by decide) hle
    calc ∑ p ∈ T_4_3, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_4_3, (1 / (52 : ℚ)) * ((1 / (3 : ℚ)) ^ (f p)) := Finset.sum_le_sum hterm
      _ = (1 / (52 : ℚ)) * ∑ p ∈ T_4_3, ((1 / (3 : ℚ)) ^ (f p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (52 : ℚ)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_three_pow_le_of_injOn T_4_3 f hf_inj) (by norm_num)
      _ = 3 / 104 := by norm_num
  -- Bound 5: T_4_5 (∑ ≤ 3 / 170).
  have hsum_4_5 : ∑ p ∈ T_4_5, (1 : ℚ) / ((p : ℚ) - 1) ≤ 3 / 170 := by
    let f : ℕ → ℕ × ℕ := fun p => ((m4 p).factorization 41 / 2 - 2, (m4 p).factorization 11 / 2)
    have hb_form : ∀ p ∈ T_4_5, (m4 p).factorization 41 = 2 * ((f p).1 + 2) + 1 := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      obtain ⟨k, hk⟩ := (hp_cl.2.2.2 (hT_mem p hp_f.1).2.1).1
      have h5 : 5 ≤ (m4 p).factorization 41 := hp_f.2.2
      dsimp only [f, m4] at h5 ⊢
      omega
    have hf_inj : Set.InjOn f T_4_5 := by
      intro p hp q hq hfg
      have hp_f := Finset.mem_filter.mp hp
      have hq_f := Finset.mem_filter.mp hq
      have hp_cl := v4_classification h_qpn h_lt (hT_mem p hp_f.1).1 hp_f.2.1
      have hq_cl := v4_classification h_qpn h_lt (hT_mem q hq_f.1).1 hq_f.2.1
      have h1 : (f p).1 = (f q).1 := congr_arg Prod.fst hfg
      have h2 : (f p).2 = (f q).2 := congr_arg Prod.snd hfg
      have hb_eq : (m4 p).factorization 41 = (m4 q).factorization 41 := by
        rw [hb_form p hp, hb_form q hq, h1]
      have hu_eq : (m4 p).factorization 11 / 2 = (m4 q).factorization 11 / 2 := h2
      have hm_eq : m4 p = m4 q := by
        dsimp only [m4]
        rw [hp_cl.2.1, hq_cl.2.1]
        dsimp only [m4] at hb_eq hu_eq
        rw [hb_eq, hu_eq]
      exact pow_four_sum_inj hm_eq
    have hterm : ∀ p ∈ T_4_5,
        (1 : ℚ) / ((p : ℚ) - 1) ≤
          (1 / (102 : ℚ)) * (((1 / (6 : ℚ)) ^ (f p).1) * ((1 / (3 : ℚ)) ^ (f p).2)) := by
      intro p hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_mem := (hT_mem p hp_f.1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_cl := v4_classification h_qpn h_lt hp_mem hp_f.2.1
      have hm_eq :
          p ^ 4 + p ^ 3 + p ^ 2 + p + 1 = 11 ^ (2 * (f p).2) * 41 ^ (2 * ((f p).1 + 2) + 1) := by
        have h := hp_cl.2.1
        rw [hb_form p hp] at h
        exact h
      have hM_4 :
          (103 * 6 ^ (f p).1 * 3 ^ (f p).2) ^ 4 ≤
            11 ^ (2 * (f p).2) * 41 ^ (2 * ((f p).1 + 2) + 1) := by
        calc (103 * 6 ^ (f p).1 * 3 ^ (f p).2) ^ 4
            = 112550881 * 1296 ^ (f p).1 * 81 ^ (f p).2 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (f p).1 4,
                mul_comm (f p).2 4, pow_mul, pow_mul]
              norm_num
          _ ≤ 115856201 * 1681 ^ (f p).1 * 121 ^ (f p).2 := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul (by decide)
              exact Nat.pow_le_pow_left (by decide) _
            · exact Nat.pow_le_pow_left (by decide) _
          _ = 11 ^ (2 * (f p).2) * 41 ^ (2 * ((f p).1 + 2) + 1) := by
            rw [show 2 * ((f p).1 + 2) + 1 = 2 * (f p).1 + 5 by omega, pow_add, pow_mul, pow_mul]
            ring
      have hp_ge : 103 * 6 ^ (f p).1 * 3 ^ (f p).2 ≤ p :=
        le_of_pow_four_le_pow_four_sum hp_prime.one_lt.le hm_eq hM_4
      have hpow_ge1 : 1 ≤ 6 ^ (f p).1 * 3 ^ (f p).2 :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
      have hle : 102 * 6 ^ (f p).1 * 3 ^ (f p).2 + 1 ≤ p := by nlinarith
      exact inv_pred_le_geom2 (by decide) (by decide) (by decide) hle
    have hgeom2 := sum_pow_mul_pow_le_of_injOn T_4_5 f hf_inj
      (r₁ := (1 : ℚ) / 6) (by norm_num) (by norm_num)
      (r₂ := (1 : ℚ) / 3) (by norm_num) (by norm_num)
    calc ∑ p ∈ T_4_5, (1 : ℚ) / ((p : ℚ) - 1)
        ≤ ∑ p ∈ T_4_5,
            (1 / (102 : ℚ)) * (((1 / (6 : ℚ)) ^ (f p).1) * ((1 / (3 : ℚ)) ^ (f p).2)) :=
          Finset.sum_le_sum hterm
      _ = (1 / (102 : ℚ)) *
            ∑ p ∈ T_4_5, (((1 / (6 : ℚ)) ^ (f p).1) * ((1 / (3 : ℚ)) ^ (f p).2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (102 : ℚ)) * ((1 / (1 - (1 : ℚ) / 6)) * (1 / (1 - (1 : ℚ) / 3))) :=
        mul_le_mul_of_nonneg_left hgeom2 (by norm_num)
      _ = 3 / 170 := by norm_num
  -- Combine all 5 tail sums: ∑_{p ∈ T} 1/(p - 1) ≤ 9 / 100.
  have hsum_T_le : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 9 / 100 := by
    have hmem_T_of_union : ∀ p ∈ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))), p ∈ T := by
      intro p hp
      simp only [Finset.mem_union] at hp
      rcases hp with h | h | h | h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hle_union : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤
        ∑ p ∈ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))), (1 : ℚ) / ((p : ℚ) - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_cover (fun p hp _ => hinv_nn p (hmem_T_of_union p hp))
    have hle_split :
        ∑ p ∈ T_2_0 ∪ (T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5))), (1 : ℚ) / ((p : ℚ) - 1) ≤
          (∑ p ∈ T_2_0, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_2_1, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_4_1, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_4_3, (1 : ℚ) / ((p : ℚ) - 1)) +
          (∑ p ∈ T_4_5, (1 : ℚ) / ((p : ℚ) - 1)) := by
      have h1 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_2_0) (s₂ := T_2_1 ∪ (T_4_1 ∪ (T_4_3 ∪ T_4_5)))
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      have h2 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_2_1) (s₂ := T_4_1 ∪ (T_4_3 ∪ T_4_5))
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      have h3 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_4_1) (s₂ := T_4_3 ∪ T_4_5)
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      have h4 := sum_union_le_of_nonneg (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 1))
        (s₁ := T_4_3) (s₂ := T_4_5)
        (fun p hp => hinv_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1)
      linarith
    linarith [hle_union, hle_split, hsum_2_0, hsum_2_1, hsum_4_1, hsum_4_3, hsum_4_5]
  -- Bound the tail product via prod_one_plus_le_inv: ∏_{p ∈ T} σ(p^v)/p^v ≤ 100 / 91.
  have hprod_T_le :
      ∏ p ∈ T, (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) ≤ 100 / 91 := by
    have hstep1 :
        ∏ p ∈ T, (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) ≤
          ∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_le_prod
      · intro p _; positivity
      · intro p hp
        exact sigma_pp_div_le_one_add_inv_pred (Nat.prime_of_mem_primeFactors (hT_mem p hp).1)
    have hsum_lt1 : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) < 1 := by linarith
    have hweier := prod_one_plus_le_inv T (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn hsum_lt1
    have hinv_le : 1 / (1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 100 / 91 := by
      have hden_pos : (0 : ℚ) < 1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) := by linarith
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 91)]
      linarith
    exact le_trans hstep1 (le_trans hweier hinv_le)
  -- Bound the full abundancy product by pulling out 3 (≤ 121/81) and 7 (≤ 57/49).
  let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
  have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
  have hprod_erase3_le : ∏ p ∈ N.primeFactors.erase 3, fAb p ≤ (57 / 49) * (100 / 91) := by
    by_cases h7 : 7 ∈ N.primeFactors.erase 3
    · rw [← Finset.mul_prod_erase _ fAb h7]
      have h7_mem : 7 ∈ N.primeFactors := (Finset.mem_erase.mp h7).2
      have hv7 : N.factorization 7 = 2 := by
        rcases val_cases_of_lpf_lt_43 h_qpn h_lt h7_mem with h2 | h4 | h8
        · exact h2
        · exact False.elim ((v4_classification h_qpn h_lt h7_mem h4).2.2.1 rfl)
        · exact False.elim (val_ne_8_of_lpf_lt_43 h_qpn h_lt h7_mem h8)
      have hf7 : fAb 7 = 57 / 49 := by
        dsimp only [fAb]
        rw [hv7, sigma_prime_sq_eq (by decide : Nat.Prime 7)]
        norm_num
      rw [hf7]
      exact mul_le_mul_of_nonneg_left hprod_T_le (by norm_num)
    · have hTeq : T = N.primeFactors.erase 3 := Finset.erase_eq_of_notMem h7
      rw [← hTeq]
      have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
        _ ≤ (57 / 49) * (100 / 91) :=
          mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
  have habund_le : abundancy_index N ≤ (121 / 81) * ((57 / 49) * (100 / 91)) := by
    rw [abundancy_index_eq_prod_primeFactors hN_ne0]
    by_cases h3 : 3 ∈ N.primeFactors
    · rw [← Finset.mul_prod_erase _ fAb h3]
      have hv3 : N.factorization 3 = 4 := by
        rcases val_cases_of_lpf_lt_43 h_qpn h_lt h3 with h2 | h4 | h8
        · exact False.elim ((v2_classification h_qpn h_lt h3 h2).2.2.2.1 rfl)
        · exact h4
        · exact False.elim (val_ne_8_of_lpf_lt_43 h_qpn h_lt h3 h8)
      have hf3 : fAb 3 = 121 / 81 := by
        dsimp only [fAb]
        rw [hv3, sigma_prime_pow_four_eq Nat.prime_three]
        norm_num
      rw [hf3]
      exact mul_le_mul_of_nonneg_left hprod_erase3_le (by norm_num)
    · have hEeq : N.primeFactors.erase 3 = N.primeFactors := Finset.erase_eq_of_notMem h3
      rw [← hEeq]
      have hE_nn : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors.erase 3, fAb p :=
        Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc ∏ p ∈ N.primeFactors.erase 3, fAb p
          = 1 * ∏ p ∈ N.primeFactors.erase 3, fAb p := (one_mul _).symm
        _ ≤ (121 / 81) * ((57 / 49) * (100 / 91)) :=
          mul_le_mul (by norm_num) hprod_erase3_le hE_nn (by norm_num)
  -- Contradiction with abundancy_index N = 2 + 1 / N > 2.
  have htarget := qpn_abundancy_target h_qpn
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have habund_gt2 : (2 : ℚ) < abundancy_index N := by
    rw [htarget]
    have hinv : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos
    linarith
  have hupper_lt2 : (121 / 81 : ℚ) * ((57 / 49) * (100 / 91)) < 2 := by norm_num
  linarith

/-- Unconditional existential prime witness for `P^+(2N + 1) ≥ 43`:
    every quasiperfect number `N` has a prime `q ∣ 2 * N + 1` with `43 ≤ q`. -/
@[ualbf_core_theorem]
theorem exists_prime_dvd_sigma_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ 43 ≤ q := by
  have hge := largestPrimeFactor_sigma_ge_43 h_qpn
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 43) hge)
  exact ⟨q, Nat.prime_of_mem_primeFactors hq_mem, Nat.dvd_of_mem_primeFactors hq_mem,
    hq_eq.symm ▸ hge⟩

end UALBF.QPN.LargestPrimeFactor
