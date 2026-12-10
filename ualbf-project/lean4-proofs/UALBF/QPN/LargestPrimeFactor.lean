import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import UALBF.Basic
import UALBF.Engine.SieveSoundness
import UALBF.Pure.Zsigmondy
import UALBF.QPN.BasicProperties
import UALBF.QPN.Coprime3Omega8Cert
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
4. `largestPrimeFactor_ge_29`:
   Unconditionally, `29 ≤ largestPrimeFactor N` (proved via `qpn_coprime_3_omega_ge_8`,
   `qpn_div_3_omega_bound`, valuation lower bounds, and `qpn_abundant_contra`).
-/

namespace UALBF.QPN.LargestPrimeFactor

open UALBF
open UALBF.Engine.SieveSoundness
open UALBF.Pure.Zsigmondy
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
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
theorem largestPrimeFactor_sigma_ge_19 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    19 ≤ largestPrimeFactor (2 * N + 1) := by
  obtain ⟨q, hq_prime, hq_dvd, hq_ge⟩ := exists_prime_dvd_sigma_ge_19 h_qpn
  exact le_trans hq_ge (largestPrimeFactor_ge_of_dvd (by omega) hq_prime hq_dvd)

/-! ### Part 4: Conditional `P^+(2N + 1) ≥ 43` when `3 ∣ N` and `v_3(N) ≥ 12` -/

/-- If `3 ∣ N` and `12 ≤ v_3(N)` for a quasiperfect number `N`, then
    `43 ≤ largestPrimeFactor (2 * N + 1)`. -/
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

/-! ### Part 5: Unconditional `P^+(N) ≥ 29` via Abundancy Refutation -/

/-- Every odd prime `< 29` lies in `{3, 5, 7, 11, 13, 17, 19, 23}`. -/
private lemma odd_prime_lt_29_mem {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) (hlt : p < 29) :
    p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 13 ∨ p = 3 * 5 ∨
      p = 17 ∨ p = 19 ∨ p = 21 ∨ p = 23 ∨ p = 25 ∨ p = 27 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · norm_num at hp
  · simp
  · simp
  · norm_num at hp
  · simp
  · simp
  · norm_num at hp
  · simp
  · norm_num at hp
  · norm_num at hp

/-- Lower bound on `prodSigma N T / prodPow N T` from componentwise exponent lower bounds. -/
private lemma prod_sigma_ge_of_exp_le {N : ℕ} {T : Finset ℕ} (hT : T ⊆ N.primeFactors)
    (e : ℕ → ℕ) (he : ∀ p ∈ T, e p ≤ N.factorization p) :
    (∏ p ∈ T, sigma (p ^ e p)) * prodPow N T ≤
      (∏ p ∈ T, p ^ e p) * prodSigma N T := by
  unfold prodPow prodSigma
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  exact sigma_pp_mono (Nat.prime_of_mem_primeFactors (hT hp)) (he p hp)

/-- Convenience wrapper for `qpn_abundant_contra` driven by an explicit prime subset `T`,
    componentwise exponent lower bounds `e`, and a small lower bound `pMin ≤ N`. -/
private lemma qpn_abundant_contra_of_exp_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    {T : Finset ℕ} (hT : T ⊆ N.primeFactors)
    (e : ℕ → ℕ) (he : ∀ p ∈ T, e p ≤ N.factorization p)
    {lNum lDen pMin : ℕ}
    (hNum : (∏ p ∈ T, sigma (p ^ e p)) = lNum)
    (hDen : (∏ p ∈ T, p ^ e p) = lDen)
    (hpMin : pMin ≤ N)
    (hgt : 2 * lDen < lNum)
    (hgap : lDen < (lNum - 2 * lDen) * pMin) :
    False := by
  have hlo : lNum * prodPow N T ≤ lDen * prodSigma N T := by
    rw [← hNum, ← hDen]
    exact prod_sigma_ge_of_exp_le hT e he
  exact qpn_abundant_contra h_qpn hT hlo hpMin hgt hgap

/-- Explicit `σ(p^e)` evaluation helpers via `sigma_pp_div`. -/
private lemma sigma_3_4 : sigma (3 ^ 4) = 121 := by
  rw [sigma_pp_div (by decide : Nat.Prime 3)]; norm_num

private lemma sigma_5_6 : sigma (5 ^ 6) = 19531 := by
  rw [sigma_pp_div (by decide : Nat.Prime 5)]; norm_num

private lemma sigma_7_4 : sigma (7 ^ 4) = 2801 := by
  rw [sigma_pp_div (by decide : Nat.Prime 7)]; norm_num

private lemma sigma_11_4 : sigma (11 ^ 4) = 16105 := by
  rw [sigma_pp_div (by decide : Nat.Prime 11)]; norm_num

private lemma sigma_13_6 : sigma (13 ^ 6) = 5229043 := by
  rw [sigma_pp_div (by decide : Nat.Prime 13)]; norm_num

private lemma sigma_17_2 : sigma (17 ^ 2) = 307 := by
  rw [sigma_pp_div (by decide : Nat.Prime 17)]; norm_num

private lemma sigma_19_2 : sigma (19 ^ 2) = 381 := by
  rw [sigma_pp_div (by decide : Nat.Prime 19)]; norm_num

private lemma sigma_23_2 : sigma (23 ^ 2) = 553 := by
  rw [sigma_pp_div (by decide : Nat.Prime 23)]; norm_num

/-- Unconditional lower bound `29 ≤ P^+(N)` for every quasiperfect number `N`. -/
theorem largestPrimeFactor_ge_29 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    29 ≤ largestPrimeFactor N := by
  by_contra h_lt
  push Not at h_lt
  have h_sub8 : N.primeFactors ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd := qpn_prime_odd h_qpn hp
    have hp_le := largestPrimeFactor_ge_of_mem hp
    exact odd_prime_lt_29_mem hp_prime hp_odd (by omega)
  by_cases h3 : 3 ∣ N
  · have hcard7 : 7 ≤ N.primeFactors.card := qpn_div_3_omega_bound h_qpn h3
    have h3_mem : 3 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, h_qpn.1.ne'⟩
    have hN_ge_81 : 81 ≤ N := by
      have h4 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
      have hdvd : 3 ^ 4 ∣ N :=
        (Nat.prime_three.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr h4
      exact Nat.le_of_dvd h_qpn.1 hdvd
    by_cases h5 : 5 ∈ N.primeFactors
    · by_cases h7 : 7 ∈ N.primeFactors
      · -- Case 1: {3, 5, 7} ⊆ N.primeFactors (abundancy ≥ 6619466251 / 3038765625 > 2)
        let T : Finset ℕ := {3, 5, 7}
        let e : ℕ → ℕ := fun p => if p = 5 then 6 else 4
        have hT : T ⊆ N.primeFactors := by
          intro p hp
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact h3_mem
          · exact h5
          · exact h7
        have he : ∀ p ∈ T, e p ≤ N.factorization p := by
          intro p hp
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact val_3_ge_4 h_qpn h3_mem
          · exact val_5_ge_6 h_qpn h5
          · exact val_7_ge_4 h_qpn h3 h7
        have hNum : (∏ p ∈ T, sigma (p ^ e p)) = 121 * 19531 * 2801 := by
          dsimp only [T]
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
          have he3 : e 3 = 4 := by decide
          have he5 : e 5 = 6 := by decide
          have he7 : e 7 = 4 := by decide
          rw [he3, he5, he7, sigma_3_4, sigma_5_6, sigma_7_4]
          norm_num
        have hDen : (∏ p ∈ T, p ^ e p) = 3 ^ 4 * 5 ^ 6 * 7 ^ 4 := by
          dsimp only [T]
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
          have he3 : e 3 = 4 := by decide
          have he5 : e 5 = 6 := by decide
          have he7 : e 7 = 4 := by decide
          rw [he3, he5, he7]
          norm_num
        exact qpn_abundant_contra_of_exp_le h_qpn hT e he hNum hDen hN_ge_81
          (by norm_num) (by norm_num)
      · -- Case 2: 7 ∉ N.primeFactors, forcing N.primeFactors = {3, 5, 11, 13, 17, 19, 23}
        let T : Finset ℕ := {3, 5, 11, 13, 17, 19, 23}
        have h_sub7 : N.primeFactors ⊆ T := by
          intro p hp
          have hmem : p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 7 :=
            Finset.mem_erase.mpr ⟨fun h => h7 (h ▸ hp), h_sub8 hp⟩
          have heq : ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 7 = T := by decide
          rwa [heq] at hmem
        have hT_eq : N.primeFactors = T :=
          Finset.eq_of_subset_of_card_le h_sub7 (by
            have hT_card : T.card = 7 := by decide
            omega)
        have hT : T ⊆ N.primeFactors := by rw [hT_eq]
        let e : ℕ → ℕ := fun p =>
          if p = 3 then 4 else if p = 5 then 6 else if p = 11 then 4
          else if p = 13 then 6 else 2
        have he : ∀ p ∈ T, e p ≤ N.factorization p := by
          intro p hp
          have hp_mem : p ∈ N.primeFactors := hT hp
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact val_3_ge_4 h_qpn hp_mem
          · exact val_5_ge_6 h_qpn hp_mem
          · exact val_11_ge_4 h_qpn hp_mem
          · exact val_13_ge_6 h_qpn hp_mem
          · exact qpn_factorization_ge_two h_qpn hp_mem
          · exact qpn_factorization_ge_two h_qpn hp_mem
          · exact qpn_factorization_ge_two h_qpn hp_mem
        have hNum : (∏ p ∈ T, sigma (p ^ e p)) =
            121 * 19531 * 16105 * 5229043 * 307 * 381 * 553 := by
          dsimp only [T]
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_singleton]
          have he3 : e 3 = 4 := by decide
          have he5 : e 5 = 6 := by decide
          have he11 : e 11 = 4 := by decide
          have he13 : e 13 = 6 := by decide
          have he17 : e 17 = 2 := by decide
          have he19 : e 19 = 2 := by decide
          have he23 : e 23 = 2 := by decide
          rw [he3, he5, he11, he13, he17, he19, he23,
            sigma_3_4, sigma_5_6, sigma_11_4, sigma_13_6, sigma_17_2, sigma_19_2, sigma_23_2]
          norm_num
        have hDen : (∏ p ∈ T, p ^ e p) =
            3 ^ 4 * 5 ^ 6 * 11 ^ 4 * 13 ^ 6 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 := by
          dsimp only [T]
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_singleton]
          have he3 : e 3 = 4 := by decide
          have he5 : e 5 = 6 := by decide
          have he11 : e 11 = 4 := by decide
          have he13 : e 13 = 6 := by decide
          have he17 : e 17 = 2 := by decide
          have he19 : e 19 = 2 := by decide
          have he23 : e 23 = 2 := by decide
          rw [he3, he5, he11, he13, he17, he19, he23]
          norm_num
        exact qpn_abundant_contra_of_exp_le h_qpn hT e he hNum hDen hN_ge_81
          (by norm_num) (by norm_num)
    · -- Case 3: 5 ∉ N.primeFactors, forcing N.primeFactors = {3, 7, 11, 13, 17, 19, 23}
      let T : Finset ℕ := {3, 7, 11, 13, 17, 19, 23}
      have h_sub7 : N.primeFactors ⊆ T := by
        intro p hp
        have hmem : p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 5 :=
          Finset.mem_erase.mpr ⟨fun h => h5 (h ▸ hp), h_sub8 hp⟩
        have heq : ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 5 = T := by decide
        rwa [heq] at hmem
      have hT_eq : N.primeFactors = T :=
        Finset.eq_of_subset_of_card_le h_sub7 (by
          have hT_card : T.card = 7 := by decide
          omega)
      have hT : T ⊆ N.primeFactors := by rw [hT_eq]
      let e : ℕ → ℕ := fun p =>
        if p = 3 then 4 else if p = 7 then 4 else if p = 11 then 4
        else if p = 13 then 6 else 2
      have he : ∀ p ∈ T, e p ≤ N.factorization p := by
        intro p hp
        have hp_mem : p ∈ N.primeFactors := hT hp
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact val_3_ge_4 h_qpn hp_mem
        · exact val_7_ge_4 h_qpn h3 hp_mem
        · exact val_11_ge_4 h_qpn hp_mem
        · exact val_13_ge_6 h_qpn hp_mem
        · exact qpn_factorization_ge_two h_qpn hp_mem
        · exact qpn_factorization_ge_two h_qpn hp_mem
        · exact qpn_factorization_ge_two h_qpn hp_mem
      have hNum : (∏ p ∈ T, sigma (p ^ e p)) =
          121 * 2801 * 16105 * 5229043 * 307 * 381 * 553 := by
        dsimp only [T]
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_singleton]
        have he3 : e 3 = 4 := by decide
        have he7 : e 7 = 4 := by decide
        have he11 : e 11 = 4 := by decide
        have he13 : e 13 = 6 := by decide
        have he17 : e 17 = 2 := by decide
        have he19 : e 19 = 2 := by decide
        have he23 : e 23 = 2 := by decide
        rw [he3, he7, he11, he13, he17, he19, he23,
          sigma_3_4, sigma_7_4, sigma_11_4, sigma_13_6, sigma_17_2, sigma_19_2, sigma_23_2]
        norm_num
      have hDen : (∏ p ∈ T, p ^ e p) =
          3 ^ 4 * 7 ^ 4 * 11 ^ 4 * 13 ^ 6 * 17 ^ 2 * 19 ^ 2 * 23 ^ 2 := by
        dsimp only [T]
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_singleton]
        have he3 : e 3 = 4 := by decide
        have he7 : e 7 = 4 := by decide
        have he11 : e 11 = 4 := by decide
        have he13 : e 13 = 6 := by decide
        have he17 : e 17 = 2 := by decide
        have he19 : e 19 = 2 := by decide
        have he23 : e 23 = 2 := by decide
        rw [he3, he7, he11, he13, he17, he19, he23]
        norm_num
      exact qpn_abundant_contra_of_exp_le h_qpn hT e he hNum hDen hN_ge_81
        (by norm_num) (by norm_num)
  · -- Case 4: 3 ∤ N, so N.primeFactors ⊆ {5, 7, 11, 13, 17, 19, 23} has card ≤ 7,
    -- contradicting qpn_coprime_3_omega_ge_8
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm.gcd_eq_one
    have hcard8 : 8 ≤ N.primeFactors.card := qpn_coprime_3_omega_ge_8 h_qpn h_coprime
    have h_sub7 : N.primeFactors ⊆ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
      intro p hp
      have hmem : p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 3 :=
        Finset.mem_erase.mpr ⟨fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp), h_sub8 hp⟩
      have heq : ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ).erase 3 =
          ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by decide
      rwa [heq] at hmem
    have hle7 : N.primeFactors.card ≤ 7 := by
      calc N.primeFactors.card
          ≤ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ).card := Finset.card_le_card h_sub7
        _ = 7 := by decide
    omega

/-- Unconditional existential prime witness for `P^+(N) ≥ 29`:
    every quasiperfect number `N` has a prime factor `p ∣ N` with `29 ≤ p`. -/
theorem exists_prime_dvd_ge_29 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 29 ≤ p := by
  have hge := largestPrimeFactor_ge_29 h_qpn
  obtain ⟨p, hp_mem, hp_eq⟩ :=
    exists_mem_primeFactors_eq_largestPrimeFactor (le_trans (by decide : 1 ≤ 29) hge)
  exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem,
    hp_eq.symm ▸ hge⟩

end UALBF.QPN.LargestPrimeFactor
