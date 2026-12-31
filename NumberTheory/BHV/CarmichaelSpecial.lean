import NumberTheory.BHV.CarmichaelBounds

/-!
# Special Indices (`n ∈ {5, 7, 8, 9, 10, 11, 12}`) for Carmichael's Theorem (`D > 0`)

Unconditional pure-kernel proofs of Carmichael's primitive-divisor theorem for real
non-split Lucas sequences (`D = P² - 4Q > 0`) at small indices `5 ≤ n ≤ 12`, `n ≠ 6`:
- `carmichael_index_five`: for `D > 0` and `n = 5`, `(±1, -1)` are the ONLY defective pairs.
- `carmichael_primitive_divisor_7_to_11`: for `D > 0` and `7 ≤ n ≤ 11`, there are NO defective pairs.
- `carmichael_index_twelve`: for `D > 0` and `n = 12`, `(±1, -1)` are the ONLY defective pairs.

ZERO `IsQuasiperfect` hypotheses.
-/

namespace NumberTheory.BHV

open Polynomial

/-- Fibonacci `lucasU 1 (-1) k > 0` for all `k ≥ 1`. -/
lemma fib_lucasU_pos : ∀ k, 1 ≤ k → 0 < lucasU 1 (-1) k := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 => simp [lucasU]
    | 2 => simp [lucasU]
    | k + 3 =>
      rw [lucasU]
      have h1 := ih (k + 2) (by omega) (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      linarith

/-- Mersenne `lucasU 3 2 k > 0` for all `k ≥ 1`. -/
lemma mersenne_lucasU_pos : ∀ k, 1 ≤ k → 0 < lucasU 3 2 k := fun k hk => by
  have h := lucasU_split_eq 2 1 k
  have h1 : (1 : ℤ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  rw [one_pow] at h
  norm_num at h
  linarith

/-- Pure-kernel check: for `7 ≤ n ≤ 11`, `n < |Φ_n*(3, 2)|`. -/
private lemma mersenne_7_to_11_gt :
    ∀ n ≤ 11, 7 ≤ n → n < (lucasCyclotomicAux 3 2 n).natAbs := by
  decide

/-- For `D > 0` and `n = 5`, `(1, -1)` and `(-1, -1)` are the ONLY defective Lucas pairs. -/
@[ualbf_core_theorem]
theorem carmichael_index_five {P Q : ℤ}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : 0 < lucasDisc P Q)
    (hne : ¬ ((P = 1 ∨ P = -1) ∧ Q = -1)) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q 5 q := by
  have hrad5 : ∏ p ∈ (5 : ℕ).primeFactors, p ≤ 5 :=
    Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 5)
  have hphi5 : lucasCyclotomic 5 P Q = P ^ 4 - 3 * P ^ 2 * Q + Q ^ 2 := by
    have hprod := prod_lucasCyclotomic_eq_lucasU (ne_of_gt hD) (n := 5) (by decide)
    have hdiv : (5 : ℕ).divisors.erase 1 = {5} := by decide
    rw [hdiv, Finset.prod_singleton] at hprod
    rw [hprod]
    simp [lucasU]
    ring
  have hgt : ∏ p ∈ (5 : ℕ).primeFactors, p < (lucasCyclotomic 5 P Q).natAbs := by
    rw [hphi5]
    rcases lt_or_gt_of_ne hQ with hQ_neg | hQ_pos
    · have hP2 : 1 ≤ P ^ 2 := by rcases lt_or_gt_of_ne hP with h | h <;> nlinarith
      have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
      have hne_both : 2 ≤ P ^ 2 ∨ 2 ≤ -Q := by
        by_contra hnot; push Not at hnot
        have hP1 : P = 1 ∨ P = -1 := by
          have : P = -1 ∨ P = 0 ∨ P = 1 := by
            by_contra h'; push Not at h'
            have : P ≤ -2 ∨ 2 ≤ P := by omega
            rcases this with h | h <;> nlinarith
          rcases this with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd rfl hP
          · exact Or.inl rfl
        have hQ1 : Q = -1 := by omega
        exact hne ⟨hP1, hQ1⟩
      have hgt5 : 5 < P ^ 4 - 3 * P ^ 2 * Q + Q ^ 2 := by
        rcases hne_both with hP2' | hQ2' <;> nlinarith
      omega
    · have hD' : 4 * Q < P ^ 2 := by unfold lucasDisc at hD; linarith
      have hgt5 : 5 < P ^ 4 - 3 * P ^ 2 * Q + Q ^ 2 := by nlinarith
      omega
  exact exists_primitive_of_natAbs_lucasCyclotomic_gt_rad hcop (ne_of_gt hD) (by decide) (by decide) hgt

/-- For `D > 0` and `n ∈ {7, 8, 9, 10, 11}`, there are NO defective Lucas pairs. -/
@[ualbf_core_theorem]
theorem carmichael_primitive_divisor_7_to_11 {P Q : ℤ}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : 0 < lucasDisc P Q)
    {n : ℕ} (hn7 : 7 ≤ n) (hn11 : n ≤ 11) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  have hgt_rad : ∏ p ∈ n.primeFactors, p < (lucasCyclotomic n P Q).natAbs := by
    rcases lt_or_gt_of_ne hQ with hQ_neg | hQ_pos
    · have hfib : ∏ p ∈ n.primeFactors, p < (lucasCyclotomic n 1 (-1)).natAbs := by
        have heq := lucasCyclotomicAux_eq 1 (-1) (by unfold lucasDisc; decide)
          (fun k hk => (fib_lucasU_pos k hk).ne') n (by omega)
        rw [← heq]
        have hcases : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · have hrad : ∏ p ∈ (7 : ℕ).primeFactors, p ≤ 7 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 7)
          have hval : (lucasCyclotomicAux 1 (-1) 7).natAbs = 13 := by decide
          omega
        · have hpf : (8 : ℕ).primeFactors = {2} := by
            ext p; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hdvd, _⟩
              exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hdvd))
            · rintro rfl; exact ⟨Nat.prime_two, by decide, by decide⟩
          have hval : (lucasCyclotomicAux 1 (-1) 8).natAbs = 7 := by decide
          rw [hpf, Finset.prod_singleton, hval]; omega
        · have hrad : ∏ p ∈ (9 : ℕ).primeFactors, p ≤ 9 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 9)
          have hval : (lucasCyclotomicAux 1 (-1) 9).natAbs = 17 := by decide
          omega
        · have hrad : ∏ p ∈ (10 : ℕ).primeFactors, p ≤ 10 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 10)
          have hval : (lucasCyclotomicAux 1 (-1) 10).natAbs = 11 := by decide
          omega
        · have hrad : ∏ p ∈ (11 : ℕ).primeFactors, p ≤ 11 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 11)
          have hval : (lucasCyclotomicAux 1 (-1) 11).natAbs = 89 := by decide
          omega
      exact lt_of_lt_of_le hfib (natAbs_lucasCyclotomic_ge_fib hP hQ_neg (by omega))
    · have hmer : n < (lucasCyclotomic n 3 2).natAbs := by
        have heq := lucasCyclotomicAux_eq 3 2 (by unfold lucasDisc; decide)
          (fun k hk => (mersenne_lucasU_pos k hk).ne') n (by omega)
        rw [← heq]
        exact mersenne_7_to_11_gt n hn11 hn7
      have hrad : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
      exact lt_of_le_of_lt hrad (lt_of_lt_of_le hmer (natAbs_lucasCyclotomic_ge_mersenne hD hQ_pos (by omega)))
  exact exists_primitive_of_natAbs_lucasCyclotomic_gt_rad hcop (ne_of_gt hD) (by omega) (by omega) hgt_rad

/-- For `D > 0` and `n = 12`, `(1, -1)` and `(-1, -1)` are the ONLY defective Lucas pairs. -/
@[ualbf_core_theorem]
theorem carmichael_index_twelve {P Q : ℤ}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : 0 < lucasDisc P Q)
    (hne : ¬ ((P = 1 ∨ P = -1) ∧ Q = -1)) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q 12 q := by
  have hpf12 : (12 : ℕ).primeFactors = {2, 3} := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hle := Nat.le_of_dvd (by decide) hdvd
      have h2 := hp.two_le
      interval_cases p <;> norm_num at hp <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, by decide, by decide⟩
      · exact ⟨Nat.prime_three, by decide, by decide⟩
  have hrad12 : ∏ p ∈ (12 : ℕ).primeFactors, p = 6 := by rw [hpf12]; decide
  have hgt : ∏ p ∈ (12 : ℕ).primeFactors, p < (lucasCyclotomic 12 P Q).natAbs := by
    rw [hrad12]
    have hphi12 : lucasCyclotomic 12 P Q = P ^ 4 - 4 * P ^ 2 * Q + Q ^ 2 := by
      obtain ⟨α, β, hsum, hprod, _⟩ := exists_lucas_roots P Q
      apply Int.cast_injective (α := ℂ)
      rw [lucasCyclotomic_eq_prod_primitiveRoots (by decide : 2 ≤ 12) hsum hprod]
      have h12 : cyclotomic 12 ℂ = X ^ 4 - X ^ 2 + 1 := by
        have hmul : (X ^ 6 - 1 : ℂ[X]) * (X ^ 2 + 1) * cyclotomic 12 ℂ = (X ^ 12 - 1 : ℂ[X]) := by
          have h12p := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 12) ℂ
          have h6p := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℂ
          have hdiv12 : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
          have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
          rw [hdiv12] at h12p; rw [hdiv6] at h6p
          have h4 : cyclotomic 4 ℂ = X ^ 2 + 1 := by
            have h4p := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 4) ℂ
            have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
            rw [hdiv4] at h4p
            simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
              OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, cyclotomic_one, cyclotomic_two] at h4p
            have hne2 : ((X - 1 : ℂ[X]) * (X + 1)) ≠ 0 := by
              have h1 : (X - 1 : ℂ[X]) ≠ 0 := fun h0 => by have := congrArg (eval 0) h0; simp at this
              have h2 : (X + 1 : ℂ[X]) ≠ 0 := fun h0 => by have := congrArg (eval 0) h0; simp at this
              exact mul_ne_zero h1 h2
            apply mul_left_cancel₀ hne2
            calc (X - 1 : ℂ[X]) * (X + 1) * cyclotomic 4 ℂ = (X - 1) * ((X + 1) * cyclotomic 4 ℂ) := by ring
              _ = X ^ 4 - 1 := h4p
              _ = (X - 1) * (X + 1) * (X ^ 2 + 1) := by ring
          simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
            OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h12p h6p
          rw [← h12p, ← h6p, h4]; ring
        have hne0 : ((X ^ 6 - 1 : ℂ[X]) * (X ^ 2 + 1)) ≠ 0 := by
          have h1 : (X ^ 6 - 1 : ℂ[X]) ≠ 0 := fun h0 => by
            have := congrArg Polynomial.natDegree h0
            rw [← map_one C, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at this; omega
          have h2 : (X ^ 2 + 1 : ℂ[X]) ≠ 0 := fun h0 => by
            have := congrArg (eval 0) h0; simp at this
          exact mul_ne_zero h1 h2
        apply mul_left_cancel₀ hne0
        rw [hmul]; ring
      by_cases hβ : β = 0
      · subst hβ; simp only [mul_zero, sub_zero, Finset.prod_const]
        have hcard : (primitiveRoots 12 ℂ).card = 4 := by
          rw [(Complex.isPrimitiveRoot_exp 12 (by decide)).card_primitiveRoots]; decide
        rw [hcard]; push_cast; rw [← hsum, ← hprod]; ring
      · have hcard : (primitiveRoots 12 ℂ).card = 4 := by
          rw [(Complex.isPrimitiveRoot_exp 12 (by decide)).card_primitiveRoots]; decide
        have heval : β ^ 4 * eval (α / β) (cyclotomic 12 ℂ) = ∏ ζ ∈ primitiveRoots 12 ℂ, (α - ζ * β) := by
          rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp 12 (by decide)),
              eval_prod, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun ζ _ => ?_
          simp only [eval_sub, eval_X, eval_C]; field_simp [hβ]
        rw [← heval, h12]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one, div_pow]
        push_cast; rw [← hsum, ← hprod]; field_simp [hβ]; ring
    rw [hphi12]
    rcases lt_or_gt_of_ne hQ with hQ_neg | hQ_pos
    · have hP2 : 1 ≤ P ^ 2 := by rcases lt_or_gt_of_ne hP with h | h <;> nlinarith
      have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
      have hne_both : 2 ≤ P ^ 2 ∨ 2 ≤ -Q := by
        by_contra hnot; push Not at hnot
        have hP1 : P = 1 ∨ P = -1 := by
          have : P = -1 ∨ P = 0 ∨ P = 1 := by
            by_contra h'; push Not at h'
            have : P ≤ -2 ∨ 2 ≤ P := by omega
            rcases this with h | h <;> nlinarith
          rcases this with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd rfl hP
          · exact Or.inl rfl
        have hQ1 : Q = -1 := by omega
        exact hne ⟨hP1, hQ1⟩
      have hgt6 : 6 < P ^ 4 - 4 * P ^ 2 * Q + Q ^ 2 := by
        rcases hne_both with hP2' | hQ2' <;> nlinarith
      omega
    · have hD' : 4 * Q < P ^ 2 := by unfold lucasDisc at hD; linarith
      have hP2_ge9 : 9 ≤ P ^ 2 := by
        by_contra hlt
        have hP_bd : P ≤ -3 ∨ P = -2 ∨ P = -1 ∨ P = 0 ∨ P = 1 ∨ P = 2 ∨ 3 ≤ P := by omega
        rcases hP_bd with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith
      have hgt6 : 6 < P ^ 4 - 4 * P ^ 2 * Q + Q ^ 2 := by nlinarith
      omega
  exact exists_primitive_of_natAbs_lucasCyclotomic_gt_rad hcop (ne_of_gt hD) (by decide) (by decide) hgt

end NumberTheory.BHV
