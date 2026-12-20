import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.PrasadSunitha
import Quasiperfect.Constants
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Pure Odd-Square Baseline Lower Bounds on Quasiperfect Numbers

Lightweight Layer 2 module proving the pure odd-square baseline lower bounds
(`qpn_lower_bound_unconditional_sq` and `qpn_lower_bound_coprime_15_sq`) solely
from `BasicProperties` and `PrasadSunitha`, with no dependency on
`AbundancyBound`, `Coprime3Omega9Cert`, or `ValuationOrderCert`.

Separating this baseline from `UALBF.QPN.AnalyticalLowerBound` allows
`UALBF.QPN.AbundancyBound` to establish `10^6 < N` without creating an import
cycle with `UALBF.QPN.Coprime3Omega9Cert` and `UALBF.QPN.AnalyticalLowerBound`.

## Main Theorems
- `qpn_lower_bound_unconditional_sq`: `23520996524025 ≤ N` (`3^2 * ... * 19^2`)
- `qpn_lower_bound_coprime_15_sq`:
  `N.gcd 15 = 1 → 15285071557677427358507559514565648611799881 ≤ N`
  (`7^2 * 11^2 * ... * 61^2`)
-/

namespace UALBF.QPN.AnalyticalLowerBound

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha
open Finset

/-- Every quasiperfect number `N` satisfies `∏ p ∈ N.primeFactors, p ^ 2 ≤ N`,
    since `N` is a positive odd perfect square with `N.factorization p ≥ 2`
    for every prime factor `p`. -/
lemma qpn_prod_primeFactors_sq_le {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∏ p ∈ N.primeFactors, p ^ 2 ≤ N := by
  have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
    (Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt h_qpn.1)).symm
  conv_rhs => rw [h_fac]
  exact Finset.prod_le_prod' fun p hp =>
    Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos (qpn_factorization_ge_two h_qpn hp)

/-- `isLowerPrimeChain lb qs` holds when every gap `[lb, q₀)`, `[q₀ + 1, q₁)`, ...
    contains no primes, guaranteeing that any strictly increasing list of primes
    `≥ lb` dominates `qs` elementwise. -/
def isLowerPrimeChain : ℕ → List ℕ → Prop
  | _, [] => True
  | lb, q :: rest => (∀ n ∈ Finset.Ico lb q, ¬ n.Prime) ∧ isLowerPrimeChain (q + 1) rest

instance instDecidableIsLowerPrimeChain :
    ∀ (lb : ℕ) (qs : List ℕ), Decidable (isLowerPrimeChain lb qs)
  | _, [] => isTrue trivial
  | _, q :: rest =>
      @instDecidableAnd _ _ inferInstance (instDecidableIsLowerPrimeChain (q + 1) rest)

private lemma list_prod_sq_pos (ps : List ℕ) (h_prime : ∀ p ∈ ps, p.Prime) :
    1 ≤ (ps.map (· ^ 2)).prod := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.one_le_pow 2 p (h_prime p List.mem_cons_self).pos)
      (ih fun q hq => h_prime q (List.mem_cons_of_mem p hq))

private lemma prod_sq_le_of_chain :
    ∀ (qs ps : List ℕ) (lb : ℕ),
      isLowerPrimeChain lb qs → qs.length ≤ ps.length →
      ps.Pairwise (· ≤ ·) → ps.Nodup →
      (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, lb ≤ p) →
      (qs.map (· ^ 2)).prod ≤ (ps.map (· ^ 2)).prod
  | [], ps, _, _, _, _, _, h_prime, _ => by simpa using list_prod_sq_pos ps h_prime
  | _ :: _, [], _, _, h_len, _, _, _, _ => by simp at h_len
  | q :: qrest, p :: prest, lb, ⟨h_gap, h_chain⟩, h_len, h_sorted, h_nodup, h_prime, h_lb => by
      simp only [List.map_cons, List.prod_cons]
      have hqp : q ≤ p := by
        by_contra h_lt
        exact h_gap p (Finset.mem_Ico.mpr ⟨h_lb p List.mem_cons_self, Nat.lt_of_not_ge h_lt⟩)
          (h_prime p List.mem_cons_self)
      have h_sorted_cons := List.pairwise_cons.mp h_sorted
      have h_nodup_cons := List.nodup_cons.mp h_nodup
      have h_rest := prod_sq_le_of_chain qrest prest (q + 1) h_chain
        (Nat.le_of_succ_le_succ h_len) h_sorted_cons.2 h_nodup_cons.2
        (fun x hx => h_prime x (List.mem_cons_of_mem p hx))
        (fun x hx => by
          have hle := h_sorted_cons.1 x hx
          have hne : p ≠ x := fun h => h_nodup_cons.1 (h ▸ hx)
          omega)
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hqp 2) h_rest

/-- Monotone prime-square product lemma for any finite set `S` of primes `≥ lb`:
    if `qs` is a consecutive prime chain starting at `lb` with `qs.length ≤ S.card`,
    then `(qs.map (· ^ 2)).prod ≤ ∏ p ∈ S, p ^ 2`. -/
lemma finset_prod_sq_ge_of_prime_chain {S : Finset ℕ} {lb : ℕ}
    (qs : List ℕ) (h_chain : isLowerPrimeChain lb qs)
    (h_card : qs.length ≤ S.card)
    (h_prime : ∀ p ∈ S, p.Prime)
    (h_lb : ∀ p ∈ S, lb ≤ p) :
    (qs.map (· ^ 2)).prod ≤ ∏ p ∈ S, p ^ 2 := by
  let ps := S.sort (· ≤ ·)
  have h_len : qs.length ≤ ps.length := by simpa [ps] using h_card
  have h_prod_eq : (ps.map (· ^ 2)).prod = ∏ p ∈ S, p ^ 2 := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  calc (qs.map (· ^ 2)).prod
      ≤ (ps.map (· ^ 2)).prod :=
        prod_sq_le_of_chain qs ps lb h_chain h_len
          (Finset.pairwise_sort S (· ≤ ·)) (Finset.sort_nodup S (· ≤ ·))
          (fun p hp => h_prime p ((Finset.mem_sort (· ≤ ·)).mp hp))
          (fun p hp => h_lb p ((Finset.mem_sort (· ≤ ·)).mp hp))
    _ = ∏ p ∈ S, p ^ 2 := h_prod_eq

/-- Monotone odd-prime square product lemma: if a quasiperfect number `N` has
    every prime factor `≥ lb` and at least `qs.length` distinct prime factors,
    where `qs` is a consecutive prime chain starting at `lb`, then
    `(qs.map (· ^ 2)).prod ≤ N`. -/
lemma qpn_prod_sq_ge_of_prime_chain {N lb : ℕ} (h_qpn : IsQuasiperfect N)
    (qs : List ℕ) (h_chain : isLowerPrimeChain lb qs)
    (h_card : qs.length ≤ N.primeFactors.card)
    (h_lb : ∀ p ∈ N.primeFactors, lb ≤ p) :
    (qs.map (· ^ 2)).prod ≤ N :=
  le_trans
    (finset_prod_sq_ge_of_prime_chain qs h_chain h_card
      (fun _ hp => (Nat.mem_primeFactors.mp hp).1) h_lb)
    (qpn_prod_primeFactors_sq_le h_qpn)

/-- Unconditional pure odd-square baseline lower bound on any quasiperfect number `N`:
    `N ≥ 23520996524025` (`3^2 * 5^2 * 7^2 * 11^2 * 13^2 * 17^2 * 19^2`),
    combining `qpn_is_odd_square`, `qpn_factorization_ge_two`, and
    `qpn_hagis1982_omega_bound` (`ω(N) ≥ 7`) without valuation floors. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_unconditional_sq {N : ℕ} (h_qpn : IsQuasiperfect N) :
    23520996524025 ≤ N := by
  have h_odd : Odd N := (qpn_is_odd_square h_qpn).1
  have h_omega : 7 ≤ N.primeFactors.card := qpn_hagis1982_omega_bound h_qpn
  have h_ge3 : ∀ p ∈ N.primeFactors, 3 ≤ p := fun p hp => by
    have ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have h2 : p ≠ 2 := fun h => by
      subst h; rcases h_odd with ⟨m, hm⟩; rcases hp_dvd with ⟨q, hq⟩; omega
    have := hp_prime.two_le; omega
  exact le_trans (by decide : 23520996524025 ≤ ([3, 5, 7, 11, 13, 17, 19].map (· ^ 2)).prod)
    (qpn_prod_sq_ge_of_prime_chain h_qpn [3, 5, 7, 11, 13, 17, 19]
      (by decide) (by simpa using h_omega) h_ge3)

/-- Pure odd-square baseline lower bound for any quasiperfect number `N` with `gcd(N, 15) = 1`:
    `N ≥ 15285071557677427358507559514565648611799881` (`7^2 * 11^2 * ... * 61^2`),
    combining `qpn_is_odd_square`, `qpn_factorization_ge_two`, and
    `qpn_coprime_15_omega_bound` (`ω(N) ≥ 15`) without valuation floors. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_15_sq {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    15285071557677427358507559514565648611799881 ≤ N :=
  le_trans
    (by decide : 15285071557677427358507559514565648611799881 ≤
      ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].map (· ^ 2)).prod)
    (qpn_prod_sq_ge_of_prime_chain h_qpn
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] (by decide)
      (by
        have h16 := qpn_coprime_15_omega_bound h_qpn h_coprime
        simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h16
        have hlen : [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].length = 15 := by
          decide
        omega)
      (qpn_coprime_15_primes_ge_7 h_qpn h_coprime))

end UALBF.QPN.AnalyticalLowerBound
