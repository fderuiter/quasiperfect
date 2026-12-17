import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import NumberTheory.BHV.ValuationBound

/-!
# Analytic & Algebraic Lower Bounds for Carmichael's Theorem (`D > 0`)

Helper lemmas for `NumberTheory/BHV/Carmichael.lean`:
1. `le_two_mul_totient_sq`: `n ≤ 2 * n.totient ^ 2` for all `n ≥ 1`.
2. `natAbs_lucasCyclotomic_ge_fib`: `|Φ_n*(1, -1)| ≤ |Φ_n*(P, Q)|` for all `P ≠ 0, Q < 0, n ≥ 2`.
3. `natAbs_lucasCyclotomic_ge_mersenne`: `|Φ_n*(3, 2)| ≤ |Φ_n*(P, Q)|` for all `D > 0, Q > 0, n ≥ 2`.
4. `prod_one_sub_le_abs_eval_cyclotomic`: `∏_{d ∣ n} (1 - |x|^d) ≤ |Φ_n(x)|` for `|x| < 1`.
5. `natAbs_lucasCyclotomic_eq_alpha_pow_mul_eval`: `|Φ_n*(P, Q)| = α^φ(n) * |Φ_n(β / α)|`.
6. `lucasCyclotomicAux`: computable cyclotomic factor for positive-`U` sequences.
-/

namespace NumberTheory.BHV

open Polynomial
open scoped ArithmeticFunction.Moebius

/-! ### Totient Lower Bound: `n ≤ 2 * φ(n)²` -/

/-- For every odd `m ≥ 1`, `m ≤ m.totient ^ 2`. -/
private lemma odd_le_totient_sq : ∀ m : ℕ, 1 ≤ m → ¬ (2 ∣ m) → m ≤ m.totient ^ 2 := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · rw [hm1]; norm_num
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        have hne2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
        omega
      set e := m.factorization p
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set k := m / p ^ e
      have hm_eq : m = p ^ e * k := (Nat.mul_div_cancel' hpe_dvd).symm
      have hk_pos : 1 ≤ k := by nlinarith [Nat.pow_pos hp.pos (n := e)]
      have hk_lt : k < m := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hk_odd : ¬ (2 ∣ k) := fun h2k => hodd (dvd_trans h2k ⟨p ^ e, by linarith⟩)
      have hcop : Nat.Coprime (p ^ e) k := by
        refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hpk => ?_)
        have h1 : p ^ (e + 1) ∣ m := by obtain ⟨c, hc⟩ := hpk; exact ⟨c, by rw [hm_eq, hc, pow_succ]; ring⟩
        have h2 : e + 1 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      have htot_mul : m.totient = (p ^ e).totient * k.totient := by rw [hm_eq, Nat.totient_mul hcop]
      have hpe_tot : (p ^ e).totient = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
      have hpe_le : p ^ e ≤ (p ^ e).totient ^ 2 := by
        rw [hpe_tot, mul_pow]
        have h1 : p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith
        have h2 : p ^ (e - 1) ≤ (p ^ (e - 1)) ^ 2 := Nat.le_self_pow (by decide) _
        have h3 : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
        rw [h3]; exact Nat.mul_le_mul h2 h1
      have hk_le : k ≤ k.totient ^ 2 := ih k hk_lt hk_pos hk_odd
      rw [htot_mul, mul_pow, hm_eq]
      exact Nat.mul_le_mul hpe_le hk_le

/-- For every `n ≥ 1`, `n ≤ 2 * n.totient ^ 2`. -/
lemma le_two_mul_totient_sq {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 * n.totient ^ 2 := by
  set e := n.factorization 2
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  set m := n / 2 ^ e
  have hn_eq : n = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
  have hm_pos : 1 ≤ m := by nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := e)]
  have hm_odd : ¬ (2 ∣ m) := fun h2m => by
    have h1 : 2 ^ (e + 1) ∣ n := by obtain ⟨c, hc⟩ := h2m; exact ⟨c, by rw [hn_eq, hc, pow_succ]; ring⟩
    have h2 : e + 1 ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
  have hm_le : m ≤ m.totient ^ 2 := odd_le_totient_sq m hm_pos hm_odd
  by_cases he0 : e = 0
  · rw [hn_eq, he0, pow_zero, one_mul]; omega
  · have hcop : Nat.Coprime (2 ^ e) m := Nat.Coprime.pow_left e (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd)
    have htot_mul : n.totient = (2 ^ e).totient * m.totient := by rw [hn_eq, Nat.totient_mul hcop]
    have h2e_tot : (2 ^ e).totient = 2 ^ (e - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
    have h2e_le : 2 ^ e ≤ 2 * (2 ^ e).totient ^ 2 := by
      rw [h2e_tot]
      have h1 : 2 ^ (e - 1) ≤ (2 ^ (e - 1)) ^ 2 := Nat.le_self_pow (by decide) _
      have h2 : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      nlinarith
    rw [htot_mul, mul_pow, hn_eq]
    have hmul := Nat.mul_le_mul h2e_le hm_le
    nlinarith

/-! ### Monotonicity of `|Φ_n*(P, Q)|` for `D > 0` -/

private lemma normSq_real_root_sub {P Q : ℤ} {α β : ℝ} (hsum : α + β = (P : ℝ)) (hprod : α * β = (Q : ℝ))
    {ζ : ℂ} (hζ : Complex.normSq ζ = 1) :
    Complex.normSq ((α : ℂ) - ζ * (β : ℂ)) = (P : ℝ) ^ 2 + 2 * (-(Q : ℝ)) * (1 + ζ.re) ∧
    Complex.normSq ((α : ℂ) - ζ * (β : ℂ)) = ((lucasDisc P Q : ℤ) : ℝ) + 2 * (Q : ℝ) * (1 - ζ.re) := by
  have hnorm : Complex.normSq ((α : ℂ) - ζ * (β : ℂ)) = α ^ 2 + β ^ 2 - 2 * (α * β) * ζ.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_sub]
    have hζ_eq : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by simpa [Complex.normSq_apply] using hζ
    nlinarith
  have hsq : α ^ 2 + β ^ 2 = (P : ℝ) ^ 2 - 2 * (Q : ℝ) := by rw [← hsum, ← hprod]; ring
  have hD : ((lucasDisc P Q : ℤ) : ℝ) = (P : ℝ) ^ 2 - 4 * (Q : ℝ) := by unfold lucasDisc; push_cast; ring
  rw [hnorm, hsq, hprod, hD]
  constructor <;> ring

private lemma exists_real_lucas_roots {P Q : ℤ} (hD : 0 ≤ lucasDisc P Q) :
    ∃ α β : ℝ, α + β = (P : ℝ) ∧ α * β = (Q : ℝ) := by
  set s : ℝ := Real.sqrt ((lucasDisc P Q : ℤ) : ℝ)
  have hs2 : s ^ 2 = (P : ℝ) ^ 2 - 4 * (Q : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast hD)]; unfold lucasDisc; push_cast; ring
  refine ⟨((P : ℝ) + s) / 2, ((P : ℝ) - s) / 2, by ring, ?_⟩
  nlinarith

/-- For any `P ≠ 0, Q < 0` and `n ≥ 2`, `|Φ_n*(1, -1)| ≤ |Φ_n*(P, Q)|`. -/
lemma natAbs_lucasCyclotomic_ge_fib {P Q : ℤ} (hP : P ≠ 0) (hQ : Q < 0) {n : ℕ} (hn : 2 ≤ n) :
    (lucasCyclotomic n 1 (-1)).natAbs ≤ (lucasCyclotomic n P Q).natAbs := by
  have hD_pos : 0 ≤ lucasDisc P Q := by unfold lucasDisc; nlinarith
  obtain ⟨α, β, hsum, hprod⟩ := exists_real_lucas_roots hD_pos
  obtain ⟨α0, β0, hsum0, hprod0⟩ := exists_real_lucas_roots (P := 1) (Q := -1) (by unfold lucasDisc; decide)
  have hcast : ((lucasCyclotomic n P Q : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) - ζ * (β : ℂ)) :=
    lucasCyclotomic_eq_prod_primitiveRoots hn (by exact_mod_cast hsum) (by exact_mod_cast hprod)
  have hcast0 : ((lucasCyclotomic n 1 (-1) : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((α0 : ℂ) - ζ * (β0 : ℂ)) :=
    lucasCyclotomic_eq_prod_primitiveRoots hn (by exact_mod_cast hsum0) (by exact_mod_cast hprod0)
  have hsq_le : ((lucasCyclotomic n 1 (-1)).natAbs : ℝ) ^ 2 ≤ ((lucasCyclotomic n P Q).natAbs : ℝ) ^ 2 := by
    have hns : ∀ z : ℤ, Complex.normSq (z : ℂ) = (z.natAbs : ℝ) ^ 2 := fun z => by
      simp [Complex.normSq_apply, sq, Int.cast_abs]
    rw [← hns, ← hns, hcast, hcast0, map_prod, map_prod]
    refine Finset.prod_le_prod (fun ζ _ => Complex.normSq_nonneg _) fun ζ hζ => ?_
    have hprim := (mem_primitiveRoots (by omega)).mp hζ
    have hζ_norm : Complex.normSq ζ = 1 := by
      have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hprim.pow_eq_one, norm_one]
      have h2 : ‖ζ‖ = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pow_lt_one₀ (norm_nonneg ζ) hlt (by omega : n ≠ 0); linarith
        · have := one_lt_pow₀ hgt (by omega : n ≠ 0); linarith
      rw [Complex.normSq_eq_norm_sq, h2, one_pow]
    have hre_ge : -1 ≤ ζ.re := by
      have h1 : ζ.re ^ 2 ≤ 1 := by have := Complex.normSq_apply ζ; nlinarith [sq_nonneg ζ.im]
      nlinarith
    rw [(normSq_real_root_sub hsum hprod hζ_norm).1, (normSq_real_root_sub hsum0 hprod0 hζ_norm).1]
    have hP2 : (1 : ℝ) ≤ (P : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ P ^ 2 := by rcases lt_or_gt_of_ne hP with h | h <;> nlinarith
      exact_mod_cast h1
    have hQ1 : (1 : ℝ) ≤ -(Q : ℝ) := by
      have h1 : (1 : ℤ) ≤ -Q := by omega
      exact_mod_cast h1
    push_cast; nlinarith
  have hle_real : ((lucasCyclotomic n 1 (-1)).natAbs : ℝ) ≤ ((lucasCyclotomic n P Q).natAbs : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (lucasCyclotomic n 1 (-1)).natAbs,
               Nat.cast_nonneg (α := ℝ) (lucasCyclotomic n P Q).natAbs]
  exact_mod_cast hle_real

/-- For any `D > 0, Q > 0` and `n ≥ 2`, `|Φ_n*(3, 2)| ≤ |Φ_n*(P, Q)|`. -/
lemma natAbs_lucasCyclotomic_ge_mersenne {P Q : ℤ} (hD : 0 < lucasDisc P Q) (hQ : 0 < Q) {n : ℕ} (hn : 2 ≤ n) :
    (lucasCyclotomic n 3 2).natAbs ≤ (lucasCyclotomic n P Q).natAbs := by
  obtain ⟨α, β, hsum, hprod⟩ := exists_real_lucas_roots (le_of_lt hD)
  obtain ⟨α0, β0, hsum0, hprod0⟩ := exists_real_lucas_roots (P := 3) (Q := 2) (by unfold lucasDisc; decide)
  have hcast : ((lucasCyclotomic n P Q : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) - ζ * (β : ℂ)) :=
    lucasCyclotomic_eq_prod_primitiveRoots hn (by exact_mod_cast hsum) (by exact_mod_cast hprod)
  have hcast0 : ((lucasCyclotomic n 3 2 : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((α0 : ℂ) - ζ * (β0 : ℂ)) :=
    lucasCyclotomic_eq_prod_primitiveRoots hn (by exact_mod_cast hsum0) (by exact_mod_cast hprod0)
  have hsq_le : ((lucasCyclotomic n 3 2).natAbs : ℝ) ^ 2 ≤ ((lucasCyclotomic n P Q).natAbs : ℝ) ^ 2 := by
    have hns : ∀ z : ℤ, Complex.normSq (z : ℂ) = (z.natAbs : ℝ) ^ 2 := fun z => by
      simp [Complex.normSq_apply, sq, Int.cast_abs]
    rw [← hns, ← hns, hcast, hcast0, map_prod, map_prod]
    refine Finset.prod_le_prod (fun ζ _ => Complex.normSq_nonneg _) fun ζ hζ => ?_
    have hprim := (mem_primitiveRoots (by omega)).mp hζ
    have hζ_norm : Complex.normSq ζ = 1 := by
      have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hprim.pow_eq_one, norm_one]
      have h2 : ‖ζ‖ = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pow_lt_one₀ (norm_nonneg ζ) hlt (by omega : n ≠ 0); linarith
        · have := one_lt_pow₀ hgt (by omega : n ≠ 0); linarith
      rw [Complex.normSq_eq_norm_sq, h2, one_pow]
    have hre_bnd : -1 ≤ ζ.re ∧ ζ.re ≤ 1 := by
      have h1 : ζ.re ^ 2 ≤ 1 := by have := Complex.normSq_apply ζ; nlinarith [sq_nonneg ζ.im]
      constructor <;> nlinarith
    rw [(normSq_real_root_sub hsum hprod hζ_norm).2, (normSq_real_root_sub hsum0 hprod0 hζ_norm).2]
    have hD0 : lucasDisc 3 2 = 1 := by unfold lucasDisc; decide
    rw [hD0]; push_cast
    by_cases hQ2 : 2 ≤ Q
    · have hD1 : (1 : ℝ) ≤ ((lucasDisc P Q : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ lucasDisc P Q by omega)
      have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      nlinarith
    · have hQ1 : Q = 1 := by omega
      have hD5 : 5 ≤ lucasDisc P Q := by
        unfold lucasDisc at hD ⊢; rw [hQ1] at hD ⊢
        have hP_or : P ≤ -3 ∨ 3 ≤ P := by
          by_contra hnot; push Not at hnot
          have : P = -2 ∨ P = -1 ∨ P = 0 ∨ P = 1 ∨ P = 2 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
        rcases hP_or with h | h <;> nlinarith
      have hDr : (5 : ℝ) ≤ ((lucasDisc P Q : ℤ) : ℝ) := by exact_mod_cast hD5
      have hQr : (Q : ℝ) = 1 := by exact_mod_cast hQ1
      rw [hQr]; nlinarith
  have hle_real : ((lucasCyclotomic n 3 2).natAbs : ℝ) ≤ ((lucasCyclotomic n P Q).natAbs : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (lucasCyclotomic n 3 2).natAbs,
               Nat.cast_nonneg (α := ℝ) (lucasCyclotomic n P Q).natAbs]
  exact_mod_cast hle_real

/-! ### Möbius Product Bound & Computable Cyclotomic Factor -/

/-- Weierstrass product inequality: if `0 ≤ f i ≤ 1` for `i ∈ s`, then
    `1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
                   (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- For any `x : ℝ` with `|x| < 1` and `n ≥ 1`, `|eval x (cyclotomic n ℝ)| ≥ ∏ d ∈ n.divisors, (1 - |x|^d)`. -/
lemma prod_one_sub_le_abs_eval_cyclotomic {x : ℝ} (hx : |x| < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, (1 - |x| ^ d) ≤ |eval x (cyclotomic n ℝ)| := by
  have hne_g : ∀ k : ℕ, 0 < k → |x ^ k - 1| ≠ 0 := fun k hk => by
    have hlt : |x ^ k| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
    have : 1 - |x ^ k| ≤ |x ^ k - 1| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (x ^ k)
      rw [abs_one, abs_sub_comm] at this; linarith
    linarith
  have hne_f : ∀ k : ℕ, 0 < k → |eval x (cyclotomic k ℝ)| ≠ 0 := fun k hk h0 => by
    have hprod : ∏ d ∈ k.divisors, |eval x (cyclotomic d ℝ)| = |x ^ k - 1| := by
      rw [← Finset.abs_prod, ← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hk ℝ,
          eval_sub, eval_pow, eval_X, eval_one]
    have h0' : ∏ d ∈ k.divisors, |eval x (cyclotomic d ℝ)| = 0 :=
      Finset.prod_eq_zero (Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩) h0
    exact hne_g k hk (hprod.symm.trans h0')
  have hdiv_prod : ∀ k : ℕ, 0 < k → ∏ d ∈ k.divisors, |eval x (cyclotomic d ℝ)| = |x ^ k - 1| := fun k hk => by
    rw [← Finset.abs_prod, ← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hk ℝ,
        eval_sub, eval_pow, eval_X, eval_one]
  have hmoeb := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero hne_f hne_g).mp hdiv_prod n (by omega)
  rw [← hmoeb]
  have hbij : ∏ d ∈ n.divisors, (1 - |x| ^ d) = ∏ p ∈ n.divisorsAntidiagonal, (1 - |x| ^ p.2) := by
    refine Finset.prod_bij (fun d _ => (n / d, d)) ?_ ?_ ?_ ?_
    · intro d hd; rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), by omega⟩
    · intro a _ b _ h; exact congrArg Prod.snd h
    · intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp
      refine ⟨p.2, Nat.mem_divisors.mpr ⟨⟨p.1, by linarith⟩, by omega⟩, ?_⟩
      ext
      · exact Nat.div_eq_of_eq_mul_left (by nlinarith) hp.1.symm
      · rfl
    · intro _ _; rfl
  rw [hbij]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have : |x| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg x) (le_of_lt hx)
    linarith
  · have hd_pos : 0 < p.2 := by
      have := (Nat.mem_divisorsAntidiagonal.mp hp).1
      by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at this; omega
    have hpow_lt : |x| ^ p.2 < 1 := pow_lt_one₀ (abs_nonneg x) hx (by omega)
    have hpow_nn : 0 ≤ |x| ^ p.2 := pow_nonneg (abs_nonneg x) p.2
    have hmu : μ p.1 = 0 ∨ μ p.1 = 1 ∨ μ p.1 = -1 := by
      by_cases hsf : Squarefree p.1
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
        rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors p.1) with h1 | hm1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hm1)
      · exact Or.inl (by simp [ArithmeticFunction.moebius, hsf])
    rcases hmu with h0 | h1 | hm1
    · rw [h0, zpow_zero]; linarith
    · rw [h1, zpow_one]
      have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (x ^ p.2)
      rw [abs_one, abs_pow, abs_sub_comm] at htri; linarith
    · rw [hm1, zpow_neg_one]
      have hle_add : |x ^ p.2 - 1| ≤ 1 + |x| ^ p.2 := by
        have htri := abs_sub (x ^ p.2) (1 : ℝ)
        rw [abs_one, abs_pow] at htri; linarith
      have hpos_val : 0 < |x ^ p.2 - 1| := lt_of_le_of_ne (abs_nonneg _) (hne_g p.2 hd_pos).symm
      rw [le_inv_comm₀ (by linarith : 0 < 1 - |x| ^ p.2) hpos_val]
      have h1 : (1 - |x| ^ p.2) * (1 + |x| ^ p.2) ≤ 1 := by nlinarith [sq_nonneg (|x| ^ p.2)]
      have h2 : 1 + |x| ^ p.2 ≤ (1 - |x| ^ p.2)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by linarith : 0 < 1 - |x| ^ p.2)]; linarith
      linarith

/-- For `n ≥ 3` and real roots `α > 0`, `|Φ_n*(P, Q)| = α ^ φ(n) * |eval (β / α) (cyclotomic n ℝ)|`. -/
lemma natAbs_lucasCyclotomic_eq_alpha_pow_mul_eval {P Q : ℤ} {α β : ℝ}
    (hsum : α + β = (P : ℝ)) (hprod : α * β = (Q : ℝ)) (hα : 0 < α) {n : ℕ} (hn : 3 ≤ n) :
    ((lucasCyclotomic n P Q).natAbs : ℝ) = α ^ n.totient * |eval (β / α) (cyclotomic n ℝ)| := by
  have hcast : ((lucasCyclotomic n P Q : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) - ζ * (β : ℂ)) :=
    lucasCyclotomic_eq_prod_primitiveRoots (by omega) (by exact_mod_cast hsum) (by exact_mod_cast hprod)
  have hcard : (primitiveRoots n ℂ).card = n.totient :=
    (Complex.isPrimitiveRoot_exp n (by omega)).card_primitiveRoots
  have hprod_c : (α : ℂ) ^ n.totient * eval ((β / α : ℝ) : ℂ) (cyclotomic n ℂ) =
      ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) - ζ * (β : ℂ)) := by
    have h1 : cyclotomic n ℂ = ∏ ζ ∈ primitiveRoots n ℂ, (X - C ζ) :=
      cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n (by omega))
    rw [h1, eval_prod, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have hrew : ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) * eval ((β / α : ℝ) : ℂ) (X - C ζ)) =
        ∏ ζ ∈ primitiveRoots n ℂ, ((β : ℂ) - ζ * (α : ℂ)) := by
      refine Finset.prod_congr rfl fun ζ _ => ?_
      simp only [eval_sub, eval_X, eval_C, Complex.ofReal_div]; field_simp [hαc]
    rw [hrew]
    have h2 : ∏ ζ ∈ primitiveRoots n ℂ, ((β : ℂ) - ζ * (α : ℂ)) =
        (∏ ζ ∈ primitiveRoots n ℂ, (-ζ)) * ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) - ζ⁻¹ * (β : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ζ hζ => ?_
      have hζ0 : ζ ≠ 0 := ((mem_primitiveRoots (by omega)).mp hζ).ne_zero (by omega)
      field_simp [hζ0]; ring
    have h3 : ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) - ζ⁻¹ * (β : ℂ)) =
        ∏ ζ ∈ primitiveRoots n ℂ, ((α : ℂ) - ζ * (β : ℂ)) := by
      refine Finset.prod_bij (fun ζ _ => ζ⁻¹) ?_ ?_ ?_ ?_
      · intro ζ hζ; exact (mem_primitiveRoots (by omega)).mpr (((mem_primitiveRoots (by omega)).mp hζ).inv)
      · intro a _ b _ h; exact inv_injective h
      · intro ζ hζ
        exact ⟨ζ⁻¹, (mem_primitiveRoots (by omega)).mpr (((mem_primitiveRoots (by omega)).mp hζ).inv), inv_inv ζ⟩
      · intro _ _; rfl
    have h4 : ∏ ζ ∈ primitiveRoots n ℂ, (-ζ) = 1 := by
      have h0 : eval 0 (cyclotomic n ℂ) = 1 := by
        rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℂ (by omega)]
      rw [h1, eval_prod] at h0; simpa [zero_sub] using h0
    rw [h2, h3, h4, one_mul]
  have heq_c : ((lucasCyclotomic n P Q : ℤ) : ℂ) =
      ((α ^ n.totient * eval (β / α) (cyclotomic n ℝ) : ℝ) : ℂ) := by
    rw [hcast, ← hprod_c, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    rw [← Polynomial.map_cyclotomic n Complex.ofRealHom]
    exact Polynomial.eval_map_apply Complex.ofRealHom (β / α)
  have hnorm := congrArg (fun z : ℂ => ‖z‖) heq_c
  simp only [Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_pow, abs_of_pos hα] at hnorm
  simpa [Int.cast_abs] using hnorm

/-- Linear-time tail-recursive computation of `(lucasU P Q n, lucasU P Q (n + 1))`. -/
def lucasUPair (P Q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 =>
    let p := lucasUPair P Q n
    (p.2, P * p.2 - Q * p.1)

lemma lucasUPair_eq (P Q : ℤ) : ∀ n : ℕ, lucasUPair P Q n = (lucasU P Q n, lucasU P Q (n + 1))
  | 0 => rfl
  | n + 1 => by simp [lucasUPair, lucasUPair_eq P Q n, lucasU]

/-- Structurally recursive computable cyclotomic factor for positive-`U` sequences
    (linear-time `lucasUPair`, pure-kernel `decide` compatible). -/
def lucasCyclotomicFuel (P Q : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 =>
    let den := ((List.range (n + 2)).filter (fun d => decide (1 < d ∧ d ∣ n + 2))).foldl
      (fun acc d => acc * lucasCyclotomicFuel P Q fuel d) 1
    (lucasUPair P Q (n + 2)).1 / den

/-- Computable cyclotomic factor `lucasCyclotomicAux P Q n = lucasCyclotomicFuel P Q n n`. -/
def lucasCyclotomicAux (P Q : ℤ) (n : ℕ) : ℤ := lucasCyclotomicFuel P Q n n

private lemma foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc * f x) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring

lemma lucasCyclotomicFuel_eq (P Q : ℤ) (hD : lucasDisc P Q ≠ 0)
    (hpos : ∀ k, 1 ≤ k → lucasU P Q k ≠ 0) :
    ∀ fuel n, 1 ≤ n → n ≤ fuel → lucasCyclotomicFuel P Q fuel n = lucasCyclotomic n P Q := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle
    match n with
    | 0 => omega
    | 1 => simp [lucasCyclotomicFuel, lucasCyclotomic]
    | n + 2 =>
      simp only [lucasCyclotomicFuel, lucasUPair_eq, foldl_mul_eq_prod, one_mul]
      have hprod := prod_lucasCyclotomic_eq_lucasU hD (n := n + 2) (by omega)
      have hmem : n + 2 ∈ (n + 2).divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩⟩
      have herase : ((n + 2).divisors.erase 1).erase (n + 2) = (n + 2).properDivisors.erase 1 := by
        ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
        constructor
        · rintro ⟨hdn, hd1, hd_dvd, _⟩
          exact ⟨hd1, hd_dvd, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hdn⟩
        · rintro ⟨hd1, hd_dvd, hd_lt⟩
          exact ⟨ne_of_lt hd_lt, hd1, hd_dvd, by omega⟩
      rw [← Finset.mul_prod_erase _ _ hmem, herase] at hprod
      set L := (List.range (n + 2)).filter (fun d => decide (1 < d ∧ d ∣ n + 2))
      have hL_nodup : L.Nodup := List.Nodup.filter _ List.nodup_range
      have hL_toFinset : L.toFinset = (n + 2).properDivisors.erase 1 := by
        ext d; simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Finset.mem_erase, Nat.mem_properDivisors]
        constructor
        · rintro ⟨hlt, h1, hdvd⟩; exact ⟨by omega, hdvd, hlt⟩
        · rintro ⟨h1, hdvd, hlt⟩; have := Nat.pos_of_dvd_of_pos hdvd (by omega); exact ⟨hlt, by omega, hdvd⟩
      have heq_prod : (L.map (lucasCyclotomicFuel P Q fuel)).prod =
          ∏ d ∈ (n + 2).properDivisors.erase 1, lucasCyclotomic d P Q := by
        have hmap : L.map (lucasCyclotomicFuel P Q fuel) = L.map (fun d => lucasCyclotomic d P Q) := by
          refine List.map_congr_left fun d hd => ?_
          simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] at hd
          exact ih d (by omega) (by omega)
        rw [hmap, ← hL_toFinset, ← List.prod_toFinset _ hL_nodup]
      rw [heq_prod]
      have hden_ne : (∏ d ∈ (n + 2).properDivisors.erase 1, lucasCyclotomic d P Q) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hprod; exact hpos (n + 2) (by omega) hprod.symm
      rw [← hprod, Int.mul_ediv_cancel _ hden_ne]

lemma lucasCyclotomicAux_eq (P Q : ℤ) (hD : lucasDisc P Q ≠ 0)
    (hpos : ∀ k, 1 ≤ k → lucasU P Q k ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    lucasCyclotomicAux P Q n = lucasCyclotomic n P Q :=
  lucasCyclotomicFuel_eq P Q hD hpos n n hn (le_refl n)

/-- If `p ∣ n` and `p` is prime, then `p - 1 ∣ n.totient`. -/
lemma prime_sub_one_dvd_totient {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hpn : p ∣ n) :
    p - 1 ∣ n.totient := by
  set e := n.factorization p
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpn
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  set k := n / p ^ e
  have hn_eq : n = p ^ e * k := (Nat.mul_div_cancel' hpe_dvd).symm
  have hcop : Nat.Coprime (p ^ e) k := Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hpk => by
    have h1 : p ^ (e + 1) ∣ n := by obtain ⟨c, hc⟩ := hpk; exact ⟨c, by rw [hn_eq, hc, pow_succ]; ring⟩
    have h2 : e + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega)
  rw [hn_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
  exact ⟨p ^ (e - 1) * k.totient, by ring⟩

/-- If every prime factor of `n ≥ 1` is `≤ 7`, then `8 * n ≤ 35 * n.totient`. -/
lemma eight_mul_le_35_totient {n : ℕ} (_hn : 1 ≤ n)
    (hall : ∀ p ∈ n.primeFactors, p ≤ 7) : 8 * n ≤ 35 * n.totient := by
  have hprod_eq : n.totient * ∏ p ∈ n.primeFactors, p = n * ∏ p ∈ n.primeFactors, (p - 1) := by
    have h := Nat.totient_eq_mul_prod_factors n
    have hpos : (0 : ℚ) < ∏ p ∈ n.primeFactors, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hq : (n.totient : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) =
        (n : ℚ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℚ) := by
      rw [h, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [hp0]
    apply Nat.cast_injective (R := ℚ); push_cast; exact hq
  have hsub : n.primeFactors ⊆ {2, 3, 5, 7} := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hle := hall p hp
    have h2 := hpr.two_le
    interval_cases p <;> norm_num at hpr <;> simp
  have hratio : 8 * ∏ p ∈ n.primeFactors, p ≤ 35 * ∏ p ∈ n.primeFactors, (p - 1) := by
    have haux : ∀ s : Finset ℕ, s ⊆ {2, 3, 5, 7} → 8 * ∏ p ∈ s, p ≤ 35 * ∏ p ∈ s, (p - 1) := by
      intro s hs
      have hpow : s ∈ ({2, 3, 5, 7} : Finset ℕ).powerset := Finset.mem_powerset.mpr hs
      revert s hpow; decide
    exact haux n.primeFactors hsub
  have hpf_pos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  nlinarith

end NumberTheory.BHV
