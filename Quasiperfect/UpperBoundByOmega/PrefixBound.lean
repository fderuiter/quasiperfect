import Quasiperfect.UpperBoundByOmega.UVInduction

/-!
# Gap-Preserving Prefix-Aware Upper Bounds

Proves `qpn_prefix_upper_bound` and `qpn_prefix_upper_bound_le`, preserving the exact
`2 * A - sigma A` abundancy gap and `C = 1` scale (whenever `m ≤ sigma A + 1`) as well
as the halved `m = 1` base case `2 * A ^ 2 + A * ((2 * A - 1) / (2 * A - sigma A))`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-- Rational ceiling division bound: `(n : ℚ) / (d : ℚ) ≤ (((n + (d - 1)) / d : ℕ) : ℚ)`
    for any `1 ≤ d`. -/
private lemma div_le_ceilDiv_cast {n d : ℕ} (hd : 1 ≤ d) :
    (n : ℚ) / (d : ℚ) ≤ (((n + (d - 1)) / d : ℕ) : ℚ) := by
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_q]
  have hnat : n ≤ ((n + (d - 1)) / d) * d := by
    have hdiv := Nat.div_add_mod (n + (d - 1)) d
    rw [Nat.mul_comm] at hdiv
    have hmod : (n + (d - 1)) % d < d := Nat.mod_lt _ (by omega)
    omega
  exact_mod_cast hnat

/-- **Gap-Preserving Prefix-Aware Upper Bound**: for any quasiperfect `N` and
    `S ⊆ N.primeFactors` with `m = (N.primeFactors \ S).card ≥ 1`,
    `N < omegaUpperBoundAux m A (sigma A)` where `A = ∏ p ∈ S, p ^ N.factorization p`. -/
theorem qpn_prefix_upper_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (S : Finset ℕ), S ⊆ N.primeFactors →
      (N.primeFactors \ S).card = m →
      N < omegaUpperBoundAux m (∏ p ∈ S, p ^ N.factorization p)
        (sigma (∏ p ∈ S, p ^ N.factorization p)) := by
  intro m hm S hS hcard
  set A := ∏ p ∈ S, p ^ N.factorization p
  have hsigA_lt : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hS (by omega)
  match m with
  | 0 => omega
  | 1 =>
    unfold omegaUpperBoundAux
    simp only [hsigA_lt, ↓reduceIte]
    exact qpn_prefix_base_case h_qpn hS hcard
  | m' + 2 =>
    set M := m' + 2
    set C := if M ≤ sigma A + 1 then 1 else M
    have hC1 : 1 ≤ C := by dsimp only [C]; split_ifs <;> omega
    have hscale : (N.primeFactors \ (S ∪ ∅)).card ≤
        sigma A * (∏ p ∈ (∅ : Finset ℕ), p) + 1 ∨
        (N.primeFactors \ (S ∪ ∅)).card ≤ C := by
      simp only [Finset.union_empty, Finset.prod_empty, mul_one, hcard]
      by_cases hle : M ≤ sigma A + 1
      · exact Or.inl hle
      · right; dsimp only [C]; rw [if_neg hle]
    have hUV := qpn_uv_upper_bound h_qpn C hC1 (2 * M) S ∅ hS (Finset.empty_subset _)
      (Finset.disjoint_empty_right S) (by simp [hcard]) (by simp [hcard]; omega) hscale
    have hN_q := hUV.1 (by simpa only [Finset.prod_empty, mul_one] using hsigA_lt)
    simp only [Finset.prod_empty, mul_one, Finset.union_empty, Finset.card_empty,
      add_zero, hcard] at hN_q
    set g := 2 * A - sigma A
    have hg1 : 1 ≤ g := by omega
    have hnum_eq : (C : ℚ) * (((2 * A : ℕ) : ℚ) ^ 2 / (g : ℚ)) =
        ((4 * C * A ^ 2 : ℕ) : ℚ) / (g : ℚ) := by
      push_cast; ring
    have hle : (C : ℚ) * (((2 * A : ℕ) : ℚ) ^ 2 / (g : ℚ)) ≤
        (((4 * C * A ^ 2 + (g - 1)) / g : ℕ) : ℚ) := by
      rw [hnum_eq]
      exact div_le_ceilDiv_cast hg1
    have hlt_q : (N : ℚ) <
        ((((4 * C * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * M - 1)) : ℕ) : ℚ) := by
      rw [Nat.cast_pow]
      exact lt_of_lt_of_le hN_q (pow_le_pow_left₀ (by positivity) hle _)
    have hlt_nat : N < ((4 * C * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * M - 1)) := by
      exact_mod_cast hlt_q
    change N < omegaUpperBoundAux (m' + 2) A (sigma A)
    dsimp only [omegaUpperBoundAux]
    simp only [hsigA_lt, ↓reduceIte]
    exact hlt_nat

/-- **Monotone Gap-Preserving Prefix-Aware Upper Bound**: for any quasiperfect `N`,
    `S ⊆ N.primeFactors`, and `m ≥ 1` with `(N.primeFactors \ S).card ≤ m`,
    `N < omegaUpperBoundAux m A (sigma A)`. -/
@[ualbf_core_theorem]
theorem qpn_prefix_upper_bound_le {N m : ℕ} (h_qpn : IsQuasiperfect N)
    (hm : 1 ≤ m) {S : Finset ℕ} (hS : S ⊆ N.primeFactors)
    (hcard : (N.primeFactors \ S).card ≤ m) :
    N < omegaUpperBoundAux m (∏ p ∈ S, p ^ N.factorization p)
      (sigma (∏ p ∈ S, p ^ N.factorization p)) := by
  set A := ∏ p ∈ S, p ^ N.factorization p
  have hA_pos : 1 ≤ A :=
    Finset.one_le_prod' fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS hp)).pos
  by_cases h0 : (N.primeFactors \ S).card = 0
  · have hdiff : N.primeFactors \ S = ∅ := Finset.card_eq_zero.mp h0
    have hSeq : S = N.primeFactors := by
      ext p
      constructor
      · exact fun hp => hS hp
      · intro hp
        by_contra hnot
        exact Finset.notMem_empty p (hdiff ▸ Finset.mem_sdiff.mpr ⟨hp, hnot⟩)
    have hAN : A = N := by
      dsimp only [A]
      rw [hSeq]
      exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
    have hlt1 : N < omegaUpperBoundAux 1 A (sigma A) := by
      rw [hAN]
      unfold omegaUpperBoundAux
      dsimp only
      have hN1 : 1 ≤ N := h_qpn.1
      have hsigN : ¬ (sigma N < 2 * N) := by have := h_qpn.2; omega
      simp only [hsigN, ↓reduceIte, Nat.div_one]
      nlinarith
    exact lt_of_lt_of_le hlt1 (omegaUpperBoundAux_mono_m (by decide) hm hA_pos)
  · have hcard1 : 1 ≤ (N.primeFactors \ S).card := by omega
    have hlt := qpn_prefix_upper_bound h_qpn (N.primeFactors \ S).card hcard1 S hS rfl
    exact lt_of_lt_of_le hlt (omegaUpperBoundAux_mono_m hcard1 hcard hA_pos)

end UALBF.QPN.UpperBoundByOmega
