import UALBF.Basic
import UALBF.QPN.BasicProperties
import UALBF.QPN.Valuation
import UALBF.QPN.PrasadSunitha
import UALBF.ManifestConstants
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
# Analytical Lower Bounds on Quasiperfect Numbers

Derives exact, machine-checked unconditional and branch-specific lower bounds on
any quasiperfect number `N` purely from proven Layer 2 theorems:

- `qpn_is_odd_square` & `qpn_factorization_ge_two` (`BasicProperties.lean`):
  every prime factor `p ∣ N` is odd with `v_p(N) ≥ 2`.
- `qpn_exp_mod8_3`, `val_ge_6_of_mod8_5`, `qpn_exp_ge_four_of_mod` (`Valuation.lean`):
  - `p ≡ 5 (mod 8) → v_p(N) ≥ 6`
  - `p ≡ 3 (mod 8) → v_p(N) ≥ 4`
  - `3 ∣ N ∧ p ≡ 1 (mod 3) → v_p(N) ≥ 4` (strictly gated on `3 ∣ N`)
- `qpn_hagis1982_omega_bound`, `qpn_coprime_3_omega_bound`, `qpn_coprime_15_omega_bound`
  (`PrasadSunitha.lean`):
  - `3 ∣ N → ω(N) ≥ 7`
  - `3 ∤ N → ω(N) ≥ 8`
  - `gcd(N, 15) = 1 → ω(N) ≥ 15`

## Main Theorems

### Valuation-Floor Bounds
- `qpn_lower_bound_div_3`: `3 ∣ N → 556558500778302984129 ≤ N`
- `qpn_lower_bound_div_5_coprime_3`: `N.gcd 3 = 1 → 5 ∣ N → 2105586731733234000015625 ≤ N`
- `qpn_lower_bound_coprime_15`: `N.gcd 15 = 1 → 10685282602669324523155836166608201329511475446500449 ≤ N`
- `qpn_lower_bound_coprime_3`: `N.gcd 3 = 1 → 2105586731733234000015625 ≤ N`
- `qpn_lower_bound_unconditional`: `556558500778302984129 ≤ N`

### Pure Odd-Square Baseline Bounds
- `qpn_lower_bound_unconditional_sq`: `23520996524025 ≤ N` (`3^2 * ... * 19^2`)
- `qpn_lower_bound_coprime_15_sq`: `N.gcd 15 = 1 → 15285071557677427358507559514565648611799881 ≤ N`
  (`7^2 * 11^2 * ... * 61^2`)
-/

namespace UALBF.QPN.AnalyticalLowerBound

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.PrasadSunitha
open Finset

/-! ### Per-Prime Valuation Floors -/

/-- Minimum exponent forced on a prime factor `p ∣ N` of a quasiperfect number `N`.
    When `div3 = true`, additionally enforces the Hagis–Cohen `p ≡ 1 (mod 3)` rule
    (`qpn_exp_ge_four_of_mod`), which requires `3 ∣ N`. -/
def minPrimeExp (div3 : Bool) (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 3 then 4
  else if div3 && (p % 3 == 1) then 4
  else 2

/-- Minimum prime-power contribution `p ^ minPrimeExp div3 p` forced on a prime `p ∣ N`. -/
def minPrimePower (div3 : Bool) (p : ℕ) : ℕ :=
  p ^ minPrimeExp div3 p

lemma minPrimeExp_ge_two (div3 : Bool) (p : ℕ) : 2 ≤ minPrimeExp div3 p := by
  unfold minPrimeExp
  split_ifs <;> omega

lemma sq_le_minPrimePower (div3 : Bool) {p : ℕ} (hp : 1 ≤ p) :
    p ^ 2 ≤ minPrimePower div3 p :=
  Nat.pow_le_pow_right hp (minPrimeExp_ge_two div3 p)

lemma minPrimeExp_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) (hp : p ∈ N.primeFactors) :
    minPrimeExp div3 p ≤ N.factorization p := by
  unfold minPrimeExp
  by_cases h5 : p % 8 = 5
  · rw [if_pos h5]
    exact val_ge_6_of_mod8_5 h_qpn hp h5
  · rw [if_neg h5]
    by_cases h3 : p % 8 = 3
    · rw [if_pos h3]
      have hge2 := qpn_factorization_ge_two h_qpn hp
      have hmod4 := qpn_exp_mod8_3 h_qpn hp h3
      omega
    · rw [if_neg h3]
      by_cases hcond : (div3 && (p % 3 == 1)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact qpn_exp_ge_four_of_mod h_qpn (hdiv3 hcond.1) hp (Or.inr (Or.inr hcond.2))
      · rw [if_neg hcond]
        exact qpn_factorization_ge_two h_qpn hp

/-- For any quasiperfect number `N`, the product of `minPrimePower div3 p` over all
    prime factors `p ∈ N.primeFactors` is at most `N`. -/
lemma prod_minPrimePower_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (div3 : Bool) (hdiv3 : div3 = true → 3 ∣ N) :
    ∏ p ∈ N.primeFactors, minPrimePower div3 p ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
    calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
      _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
  conv_rhs => rw [h_fac]
  apply Finset.prod_le_prod'
  intro p hp
  have hp_pos : 0 < p := (Nat.mem_primeFactors.mp hp).1.pos
  exact Nat.pow_le_pow_right hp_pos (minPrimeExp_le_factorization h_qpn div3 hdiv3 hp)

/-! ### Finite-Threshold Product-Minimization Lemma -/

/-- Product-minimization lemma: if `W` has `W.card ≤ S.card`, every element of `W` has
    weight `f p ≤ M` (with `1 ≤ M`), and every element of `S \ W` has weight `f p ≥ M`,
    then `∏ p ∈ W, f p ≤ ∏ p ∈ S, f p`. -/
lemma prod_ge_of_winner_set {W S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hM : 1 ≤ M)
    (hcard : W.card ≤ S.card)
    (hW_le : ∀ p ∈ W, f p ≤ M)
    (hS_ge : ∀ p ∈ S, p ∉ W → M ≤ f p) :
    ∏ p ∈ W, f p ≤ ∏ p ∈ S, f p := by
  have hW_split : ∏ p ∈ W, f p = (∏ p ∈ W ∩ S, f p) * (∏ p ∈ W \ S, f p) :=
    (Finset.prod_inter_mul_prod_diff W S f).symm
  have hS_split : ∏ p ∈ S, f p = (∏ p ∈ S ∩ W, f p) * (∏ p ∈ S \ W, f p) :=
    (Finset.prod_inter_mul_prod_diff S W f).symm
  have hcard_diff : (W \ S).card ≤ (S \ W).card := by
    have h1 := Finset.card_inter_add_card_sdiff W S
    have h2 := Finset.card_inter_add_card_sdiff S W
    rw [Finset.inter_comm] at h2
    omega
  have h_le_M : ∏ p ∈ W \ S, f p ≤ M ^ (W \ S).card := by
    calc ∏ p ∈ W \ S, f p
        ≤ ∏ _p ∈ W \ S, M := by
          apply Finset.prod_le_prod'
          intro p hp
          exact hW_le p (Finset.mem_sdiff.mp hp).1
      _ = M ^ (W \ S).card := Finset.prod_const M
  have h_M_pow : M ^ (W \ S).card ≤ M ^ (S \ W).card :=
    Nat.pow_le_pow_right hM hcard_diff
  have h_M_le : M ^ (S \ W).card ≤ ∏ p ∈ S \ W, f p := by
    calc M ^ (S \ W).card
        = ∏ _p ∈ S \ W, M := (Finset.prod_const M).symm
      _ ≤ ∏ p ∈ S \ W, f p := by
          apply Finset.prod_le_prod'
          intro p hp
          have hmem := Finset.mem_sdiff.mp hp
          exact hS_ge p hmem.1 hmem.2
  rw [hW_split, hS_split, Finset.inter_comm S W]
  exact Nat.mul_le_mul_left _ (le_trans h_le_M (le_trans h_M_pow h_M_le))

/-- Fast necessary condition for primality of `p ≥ 5`: every prime `p ≥ 5` is either
    in `{5, 7, 11}` or coprime to `2, 3, 5, 7, 11`. Below `13^2 = 169`, this is exact. -/
private def primeCand (p : ℕ) : Bool :=
  p == 5 || p == 7 || p == 11 ||
  (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0)

private lemma primeCand_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    primeCand p = true := by
  have hnotdvd : ∀ q : ℕ, q.Prime → q ≠ p → p % q ≠ 0 := by
    intro q hq hne h0
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd)
  by_cases h5 : p = 5
  · subst h5; decide
  by_cases h7 : p = 7
  · subst h7; decide
  by_cases h11 : p = 11
  · subst h11; decide
  have h2 : p % 2 ≠ 0 := hnotdvd 2 (by decide) (by omega)
  have h3 : p % 3 ≠ 0 := hnotdvd 3 (by decide) (by omega)
  have h5' : p % 5 ≠ 0 := hnotdvd 5 (by decide) (by omega)
  have h7' : p % 7 ≠ 0 := hnotdvd 7 (by decide) (by omega)
  have h11' : p % 11 ≠ 0 := hnotdvd 11 (by decide) (by omega)
  unfold primeCand
  simp [h5, h7, h11, h3, h5', h7', h11']
  omega

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ∉ W` satisfies `M ≤ minPrimePower div3 n`. -/
private def checkSmallBelow (div3 : Bool) (p_min M : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (M ≤ minPrimePower div3 n)
    else true) && checkSmallBelow div3 p_min M W n

private lemma checkSmallBelow_sound (div3 : Bool) (p_min M : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkSmallBelow div3 p_min M W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W → M ≤ minPrimePower div3 p
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkSmallBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkSmallBelow_sound div3 p_min M W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

/-- Cutoff specialization at `T = 131` (`131 ^ 2 = 17161 > 127 ^ 2 = 16129`):
    for any set `S` of primes `≥ p_min` (with `5 ≤ p_min`) and `W.card ≤ S.card`,
    if `M ≤ 131 ^ 2` and `checkSmallBelow div3 p_min M WList 131 = true`
    (where `W = WList.toFinset`),
    then `∏ p ∈ W, minPrimePower div3 p ≤ ∏ p ∈ S, minPrimePower div3 p`. -/
lemma prod_minPrimePower_ge_of_cutoff {WList : List ℕ} {S : Finset ℕ} {div3 : Bool} {p_min M : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hM_pos : 1 ≤ M)
    (hM_cut : M ≤ 131 ^ 2)
    (hcard : WList.toFinset.card ≤ S.card)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ p_min ≤ p)
    (hW_le : ∀ p ∈ WList.toFinset, minPrimePower div3 p ≤ M)
    (h_small : checkSmallBelow div3 p_min M WList 131 = true) :
    ∏ p ∈ WList.toFinset, minPrimePower div3 p ≤ ∏ p ∈ S, minPrimePower div3 p := by
  apply prod_ge_of_winner_set hM_pos hcard hW_le
  intro p hpS hpW
  obtain ⟨hp_prime, hp_min⟩ := hS_prime p hpS
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < 131
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact checkSmallBelow_sound div3 p_min M WList 131 h_small p hlt
      (primeCand_of_prime hp_prime hp5) hp_min hp_not_list
  · have hge : 131 ≤ p := Nat.le_of_not_lt hlt
    calc M ≤ 131 ^ 2 := hM_cut
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      _ ≤ minPrimePower div3 p := sq_le_minPrimePower div3 hp_prime.one_le

/-! ### Branch 1: `3 ∣ N` (`ω(N) ≥ 7`, `N ≥ 556558500778302984129`) -/

/-- Six smallest-weighted prime factors other than 3 when `3 ∣ N`:
    `17^2, 23^2, 41^2, 47^2, 7^4, 71^2` (maximum weight `71^2 = 5041`). -/
private def W_div3_list : List ℕ := [7, 17, 23, 41, 47, 71]

private lemma W_div3_card : W_div3_list.toFinset.card = 6 := by decide
private lemma W_div3_le : ∀ p ∈ W_div3_list.toFinset, minPrimePower true p ≤ 5041 := by decide
private lemma small_div3_ge : checkSmallBelow true 5 5041 W_div3_list 131 = true := by decide
private lemma prod_W_div3 :
    minPrimePower true 3 * ∏ p ∈ W_div3_list.toFinset, minPrimePower true p =
      556558500778302984129 := by
  decide

/-- Analytical lower bound for quasiperfect numbers divisible by 3:
    `N ≥ 3^4 * 7^4 * 17^2 * 23^2 * 41^2 * 47^2 * 71^2 = 556558500778302984129`. -/
theorem qpn_lower_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    556558500778302984129 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  set S := N.primeFactors.erase 3
  have hS_card : W_div3_list.toFinset.card ≤ S.card := by
    rw [W_div3_card, Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne3 : p ≠ 3 := hmem.1
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_sub :
      ∏ p ∈ W_div3_list.toFinset, minPrimePower true p ≤ ∏ p ∈ S, minPrimePower true p :=
    prod_minPrimePower_ge_of_cutoff (by decide) (by decide) (by decide) hS_card hS_prime
      W_div3_le small_div3_ge
  have h_prod_split :
      minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem
  calc 556558500778302984129
      = minPrimePower true 3 * ∏ p ∈ W_div3_list.toFinset, minPrimePower true p :=
          prod_W_div3.symm
    _ ≤ minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_prod_split
    _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

/-! ### Branch 2: `3 ∤ N` and `5 ∣ N` (`ω(N) ≥ 8`, `N ≥ 2105586731733234000015625`) -/

/-- Seven smallest-weighted prime factors other than 5 when `3 ∤ N` and `5 ∣ N`:
    `7^2, 17^2, 23^2, 31^2, 41^2, 47^2, 71^2` (maximum weight `71^2 = 5041`). -/
private def W_div5_list : List ℕ := [7, 17, 23, 31, 41, 47, 71]

private lemma W_div5_card : W_div5_list.toFinset.card = 7 := by decide
private lemma W_div5_le : ∀ p ∈ W_div5_list.toFinset, minPrimePower false p ≤ 5041 := by decide
private lemma small_div5_ge : checkSmallBelow false 7 5041 W_div5_list 131 = true := by decide
private lemma prod_W_div5 :
    minPrimePower false 5 * ∏ p ∈ W_div5_list.toFinset, minPrimePower false p =
      2105586731733234000015625 := by
  decide

/-- Analytical lower bound for quasiperfect numbers with `gcd(N, 3) = 1` and `5 ∣ N`:
    `N ≥ 5^6 * 7^2 * 17^2 * 23^2 * 31^2 * 41^2 * 47^2 * 71^2 = 2105586731733234000015625`. -/
theorem qpn_lower_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    2105586731733234000015625 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h_omega : 8 ≤ N.primeFactors.card := by
    have h := qpn_coprime_3_omega_bound h_qpn h_cop3
    simp only [UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at h
    exact h
  set S := N.primeFactors.erase 5
  have hS_card : W_div5_list.toFinset.card ≤ S.card := by
    rw [W_div5_card, Finset.card_erase_of_mem h5_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne5 : p ≠ 5 := hmem.1
    have hp_ne3 : p ≠ 3 := by
      intro heq
      rw [heq] at hp_dvd
      have h3_dvd_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd hp_dvd (dvd_refl 3)
      rw [h_cop3] at h3_dvd_gcd
      omega
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_sub :
      ∏ p ∈ W_div5_list.toFinset, minPrimePower false p ≤ ∏ p ∈ S, minPrimePower false p :=
    prod_minPrimePower_ge_of_cutoff (by decide) (by decide) (by decide) hS_card hS_prime
      W_div5_le small_div5_ge
  have h_prod_split :
      minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p =
        ∏ p ∈ N.primeFactors, minPrimePower false p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower false) h5_mem
  calc 2105586731733234000015625
      = minPrimePower false 5 * ∏ p ∈ W_div5_list.toFinset, minPrimePower false p :=
          prod_W_div5.symm
    _ ≤ minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p := Nat.mul_le_mul_left _ h_sub
    _ = ∏ p ∈ N.primeFactors, minPrimePower false p := h_prod_split
    _ ≤ N := prod_minPrimePower_le h_qpn false (fun h => by cases h)

/-! ### Branch 3: `gcd(N, 15) = 1` (`ω(N) ≥ 15`, `N ≥ 10685282602669324523155836166608201329511475446500449`) -/

/-- Fifteen smallest-weighted prime factors ≥ 7 when `gcd(N, 15) = 1`:
    `7^2, 17^2, 23^2, 31^2, 41^2, 47^2, 71^2, 73^2, 79^2, 89^2, 97^2, 103^2, 113^2, 11^4, 127^2`
    (maximum weight `127^2 = 16129`). -/
private def W_cop15_list : List ℕ :=
  [7, 11, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 103, 113, 127]

private lemma W_cop15_card :
    W_cop15_list.toFinset.card = UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND := by
  decide
private lemma W_cop15_le : ∀ p ∈ W_cop15_list.toFinset, minPrimePower false p ≤ 16129 := by decide
private lemma small_cop15_ge : checkSmallBelow false 7 16129 W_cop15_list 131 = true := by decide
private lemma prod_W_cop15 :
    ∏ p ∈ W_cop15_list.toFinset, minPrimePower false p =
      10685282602669324523155836166608201329511475446500449 := by
  decide

/-- Analytical lower bound for quasiperfect numbers with `gcd(N, 15) = 1`:
    `N ≥ 7^2 * 11^4 * 17^2 * ... * 127^2 = 10685282602669324523155836166608201329511475446500449`. -/
theorem qpn_lower_bound_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop15 : N.gcd 15 = 1) :
    10685282602669324523155836166608201329511475446500449 ≤ N := by
  have hS_card : W_cop15_list.toFinset.card ≤ N.primeFactors.card := by
    rw [W_cop15_card]
    exact qpn_coprime_15_omega_bound h_qpn h_cop15
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_cop15
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 7 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge7 p hp⟩
  have h_sub :
      ∏ p ∈ W_cop15_list.toFinset, minPrimePower false p ≤
        ∏ p ∈ N.primeFactors, minPrimePower false p :=
    prod_minPrimePower_ge_of_cutoff (by decide) (by decide) (by decide) hS_card hS_prime
      W_cop15_le small_cop15_ge
  calc 10685282602669324523155836166608201329511475446500449
      = ∏ p ∈ W_cop15_list.toFinset, minPrimePower false p := prod_W_cop15.symm
    _ ≤ ∏ p ∈ N.primeFactors, minPrimePower false p := h_sub
    _ ≤ N := prod_minPrimePower_le h_qpn false (fun h => by cases h)

/-! ### Combined Coprime-to-3 and Unconditional Bounds -/

/-- Analytical lower bound for any quasiperfect number coprime to 3:
    `N ≥ 2105586731733234000015625` (minimum of the `5 ∣ N` and `gcd(N, 15) = 1` branches). -/
theorem qpn_lower_bound_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) :
    2105586731733234000015625 ≤ N := by
  by_cases h5 : 5 ∣ N
  · exact qpn_lower_bound_div_5_coprime_3 h_qpn h_cop3 h5
  · have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := (h_cop3'.mul_right h_cop5).gcd_eq_one
    have h15 := qpn_lower_bound_coprime_15 h_qpn h_cop15
    omega

/-- Unconditional analytical lower bound for every quasiperfect number `N`:
    `N ≥ 556558500778302984129` (`> 5.56 × 10^20`), raising the machine-checked
    unconditional lower bound in Lean 4 by over 10 orders of magnitude without search
    certificates. -/
theorem qpn_lower_bound_unconditional {N : ℕ} (h_qpn : IsQuasiperfect N) :
    556558500778302984129 ≤ N := by
  by_cases h3 : 3 ∣ N
  · exact qpn_lower_bound_div_3 h_qpn h3
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    have hc3 := qpn_lower_bound_coprime_3 h_qpn h_cop3
    omega

/-! ### Pure Odd-Square Baseline Bounds -/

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
private def isLowerPrimeChain : ℕ → List ℕ → Prop
  | _, [] => True
  | lb, q :: rest => (∀ n ∈ Finset.Ico lb q, ¬ n.Prime) ∧ isLowerPrimeChain (q + 1) rest

private instance instDecidableIsLowerPrimeChain :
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

/-- Monotone odd-prime square product lemma: if a quasiperfect number `N` has
    every prime factor `≥ lb` and at least `qs.length` distinct prime factors,
    where `qs` is a consecutive prime chain starting at `lb`, then
    `(qs.map (· ^ 2)).prod ≤ N`. -/
lemma qpn_prod_sq_ge_of_prime_chain {N lb : ℕ} (h_qpn : IsQuasiperfect N)
    (qs : List ℕ) (h_chain : isLowerPrimeChain lb qs)
    (h_card : qs.length ≤ N.primeFactors.card)
    (h_lb : ∀ p ∈ N.primeFactors, lb ≤ p) :
    (qs.map (· ^ 2)).prod ≤ N := by
  let ps := N.primeFactors.sort (· ≤ ·)
  have h_len : qs.length ≤ ps.length := by simpa [ps] using h_card
  have h_prod_eq : (ps.map (· ^ 2)).prod = ∏ p ∈ N.primeFactors, p ^ 2 := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  calc (qs.map (· ^ 2)).prod
      ≤ (ps.map (· ^ 2)).prod :=
        prod_sq_le_of_chain qs ps lb h_chain h_len
          (Finset.pairwise_sort N.primeFactors (· ≤ ·)) (Finset.sort_nodup N.primeFactors (· ≤ ·))
          (fun p hp => (Nat.mem_primeFactors.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).1)
          (fun p hp => h_lb p ((Finset.mem_sort (· ≤ ·)).mp hp))
    _ = ∏ p ∈ N.primeFactors, p ^ 2 := h_prod_eq
    _ ≤ N := qpn_prod_primeFactors_sq_le h_qpn

/-- Unconditional pure odd-square baseline lower bound on any quasiperfect number `N`:
    `N ≥ 23520996524025` (`3^2 * 5^2 * 7^2 * 11^2 * 13^2 * 17^2 * 19^2`),
    combining `qpn_is_odd_square`, `qpn_factorization_ge_two`, and
    `qpn_hagis1982_omega_bound` (`ω(N) ≥ 7`) without valuation floors. -/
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
theorem qpn_lower_bound_coprime_15_sq {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    15285071557677427358507559514565648611799881 ≤ N :=
  le_trans
    (by decide : 15285071557677427358507559514565648611799881 ≤
      ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].map (· ^ 2)).prod)
    (qpn_prod_sq_ge_of_prime_chain h_qpn
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] (by decide)
      (by simpa [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] using
        qpn_coprime_15_omega_bound h_qpn h_coprime)
      (qpn_coprime_15_primes_ge_7 h_qpn h_coprime))

end UALBF.QPN.AnalyticalLowerBound
