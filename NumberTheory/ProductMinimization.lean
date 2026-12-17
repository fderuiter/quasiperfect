import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pure Rational Product Minimization

Standalone Layer 1 (Pure) module providing threshold and Euler-product-coupled
Lagrangian product-minimization lemmas over `ℕ` and `ℚ`. Contains ZERO
`IsQuasiperfect` or QPN-specific hypotheses.

## Main Results
- `prod_ge_of_winner_set`: natural-number finite-threshold product minimization.
- `prod_ge_of_winner_set_rat`: rational finite-threshold product minimization (`M ≥ 1`).
- `prod_ge_of_sub_one_set_rat`: unconstrained-cardinality product minimization (`M = 1`).
- `prod_weight_ge_of_euler_and_card`: Euler-product-coupled Lagrangian minimization
  with cardinality lower bound (`|W| ≤ |S|`).
- `prod_weight_ge_of_euler`: Euler-product-coupled Lagrangian minimization without
  a cardinality constraint (`M = 1`).
- `prod_weight_ge_of_euler_upper_and_card`: dual upper-Euler-product-coupled Lagrangian
  minimization for `∏ p ∈ S, p / (p - 1) ≤ U` with cardinality lower bound (`|W| ≤ |S|`).
- `sq_mul_pred_div_pow_mono`: monotonicity of `p^2 * ((p - 1) / p)^a` for `p ≥ 2`.
- `sq_mul_div_pred_pow_mono`: monotonicity of `p^2 * (p / (p - 1))^a` for `p ≥ a / 2 + 2`.
- Exact `Nat`-to-`ℚ` cross-multiplication bridge lemmas for pure-kernel `decide` checkers.
-/

namespace UALBF.Pure.ProductMinimization

open Finset

/-! ### Threshold Product-Minimization Lemmas -/

/-- Natural-number product-minimization lemma: if `W` has `W.card ≤ S.card`,
    every element of `W` has weight `f p ≤ M` (with `1 ≤ M`), and every element of
    `S \ W` has weight `f p ≥ M`, then `∏ p ∈ W, f p ≤ ∏ p ∈ S, f p`. -/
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

/-- Rational product-minimization lemma with cardinality constraint:
    if `1 ≤ M`, `W.card ≤ S.card`, `0 ≤ g p ≤ M` on `W`, `0 ≤ g p` on `S`,
    and `M ≤ g p` on `S \ W`, then `∏ p ∈ W, g p ≤ ∏ p ∈ S, g p`. -/
lemma prod_ge_of_winner_set_rat {W S : Finset ℕ} {g : ℕ → ℚ} {M : ℚ}
    (hM : 1 ≤ M)
    (hcard : W.card ≤ S.card)
    (hW_nonneg : ∀ p ∈ W, 0 ≤ g p)
    (hW_le : ∀ p ∈ W, g p ≤ M)
    (hS_ge : ∀ p ∈ S, p ∉ W → M ≤ g p) :
    ∏ p ∈ W, g p ≤ ∏ p ∈ S, g p := by
  have hW_split : ∏ p ∈ W, g p = (∏ p ∈ W ∩ S, g p) * (∏ p ∈ W \ S, g p) :=
    (Finset.prod_inter_mul_prod_diff W S g).symm
  have hS_split : ∏ p ∈ S, g p = (∏ p ∈ S ∩ W, g p) * (∏ p ∈ S \ W, g p) :=
    (Finset.prod_inter_mul_prod_diff S W g).symm
  have hcard_diff : (W \ S).card ≤ (S \ W).card := by
    have h1 := Finset.card_inter_add_card_sdiff W S
    have h2 := Finset.card_inter_add_card_sdiff S W
    rw [Finset.inter_comm] at h2
    omega
  have h_inter_nonneg : 0 ≤ ∏ p ∈ W ∩ S, g p :=
    Finset.prod_nonneg fun p hp => hW_nonneg p (Finset.mem_inter.mp hp).1
  have h_le_M : ∏ p ∈ W \ S, g p ≤ M ^ (W \ S).card := by
    calc ∏ p ∈ W \ S, g p
        ≤ ∏ _p ∈ W \ S, M :=
          Finset.prod_le_prod
            (fun p hp => hW_nonneg p (Finset.mem_sdiff.mp hp).1)
            (fun p hp => hW_le p (Finset.mem_sdiff.mp hp).1)
      _ = M ^ (W \ S).card := Finset.prod_const M
  have h_M_pow : M ^ (W \ S).card ≤ M ^ (S \ W).card :=
    pow_le_pow_right₀ hM hcard_diff
  have h_M_le : M ^ (S \ W).card ≤ ∏ p ∈ S \ W, g p := by
    calc M ^ (S \ W).card
        = ∏ _p ∈ S \ W, M := (Finset.prod_const M).symm
      _ ≤ ∏ p ∈ S \ W, g p :=
          Finset.prod_le_prod
            (fun _ _ => le_trans zero_le_one hM)
            (fun p hp => by
              have hmem := Finset.mem_sdiff.mp hp
              exact hS_ge p hmem.1 hmem.2)
  rw [hW_split, hS_split, Finset.inter_comm S W]
  exact mul_le_mul_of_nonneg_left (le_trans h_le_M (le_trans h_M_pow h_M_le)) h_inter_nonneg

/-- Rational product-minimization lemma without a cardinality constraint (`M = 1`):
    if `0 ≤ g p ≤ 1` on `W` and `1 ≤ g p` on `S \ W`, then
    `∏ p ∈ W, g p ≤ ∏ p ∈ S, g p` for every finite set `S`. -/
lemma prod_ge_of_sub_one_set_rat {W S : Finset ℕ} {g : ℕ → ℚ}
    (hW_nonneg : ∀ p ∈ W, 0 ≤ g p)
    (hW_le : ∀ p ∈ W, g p ≤ 1)
    (hS_ge : ∀ p ∈ S, p ∉ W → 1 ≤ g p) :
    ∏ p ∈ W, g p ≤ ∏ p ∈ S, g p := by
  have hW_split : ∏ p ∈ W, g p = (∏ p ∈ W ∩ S, g p) * (∏ p ∈ W \ S, g p) :=
    (Finset.prod_inter_mul_prod_diff W S g).symm
  have hS_split : ∏ p ∈ S, g p = (∏ p ∈ S ∩ W, g p) * (∏ p ∈ S \ W, g p) :=
    (Finset.prod_inter_mul_prod_diff S W g).symm
  have h_inter_nonneg : 0 ≤ ∏ p ∈ W ∩ S, g p :=
    Finset.prod_nonneg fun p hp => hW_nonneg p (Finset.mem_inter.mp hp).1
  have h_le_one : ∏ p ∈ W \ S, g p ≤ 1 := by
    calc ∏ p ∈ W \ S, g p
        ≤ ∏ _p ∈ W \ S, (1 : ℚ) :=
          Finset.prod_le_prod
            (fun p hp => hW_nonneg p (Finset.mem_sdiff.mp hp).1)
            (fun p hp => hW_le p (Finset.mem_sdiff.mp hp).1)
      _ = 1 := Finset.prod_const_one
  have h_one_le : (1 : ℚ) ≤ ∏ p ∈ S \ W, g p := by
    calc (1 : ℚ)
        = ∏ _p ∈ S \ W, (1 : ℚ) := Finset.prod_const_one.symm
      _ ≤ ∏ p ∈ S \ W, g p :=
          Finset.prod_le_prod
            (fun _ _ => zero_le_one)
            (fun p hp => by
              have hmem := Finset.mem_sdiff.mp hp
              exact hS_ge p hmem.1 hmem.2)
  rw [hW_split, hS_split, Finset.inter_comm S W]
  exact mul_le_mul_of_nonneg_left (le_trans h_le_one h_one_le) h_inter_nonneg

/-! ### Euler-Product-Coupled Lagrangian Minimization -/

/-- Exact Lagrangian identity: for any finite set `S` of integers `≥ 2`,
    `∏ p ∈ S, w p = (∏ p ∈ S, p / (p - 1)) ^ a * ∏ p ∈ S, (w p * ((p - 1) / p) ^ a)`. -/
lemma prod_weight_eq_euler_pow_mul_lagrangian {S : Finset ℕ} (w : ℕ → ℕ) (a : ℕ)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (w p : ℚ)) =
      (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a *
        ∏ p ∈ S, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p hp
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hpm1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hcancel :
      (((p : ℚ) / ((p : ℚ) - 1)) ^ a) * ((((p : ℚ) - 1) / (p : ℚ)) ^ a) = 1 := by
    rw [← mul_pow]
    have h1 : ((p : ℚ) / ((p : ℚ) - 1)) * (((p : ℚ) - 1) / (p : ℚ)) = 1 := by
      field_simp [hp_ne, hpm1_ne]
    rw [h1, one_pow]
  calc (w p : ℚ)
      = (w p : ℚ) * 1 := (mul_one _).symm
    _ = (w p : ℚ) * ((((p : ℚ) / ((p : ℚ) - 1)) ^ a) * ((((p : ℚ) - 1) / (p : ℚ)) ^ a)) := by
        rw [hcancel]
    _ = ((p : ℚ) / ((p : ℚ) - 1)) ^ a * ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) := by
        ring

/-- Nonnegativity of the Lagrangian weight `(w p : ℚ) * (((p : ℚ) - 1) / p) ^ a` for `p ≥ 2`. -/
lemma lagrangian_weight_nonneg (w : ℕ → ℕ) (a : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (0 : ℚ) ≤ (w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hfrac : (0 : ℚ) ≤ ((p : ℚ) - 1) / (p : ℚ) := div_nonneg (by linarith) (by linarith)
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hfrac a)

/-- Abundancy-coupled product minimization with cardinality lower bound:
    if `∏ p ∈ S, p / (p - 1) ≥ T ≥ 0`, `W.card ≤ S.card`, `1 ≤ M`,
    `g(p) = w(p) * ((p - 1) / p) ^ a ≤ M` on `W`, and `g(p) ≥ M` on `S \ W`, then
    `T ^ a * ∏ p ∈ W, g(p) ≤ ∏ p ∈ S, w(p)`. -/
theorem prod_weight_ge_of_euler_and_card {W S : Finset ℕ} {w : ℕ → ℕ} {a : ℕ} {T M : ℚ}
    (hT_nonneg : 0 ≤ T)
    (hM : 1 ≤ M)
    (hcard : W.card ≤ S.card)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (hEuler : T ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)))
    (hW_le : ∀ p ∈ W, (w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a ≤ M)
    (hS_ge : ∀ p ∈ S, p ∉ W → M ≤ (w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :
    T ^ a * ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
      ∏ p ∈ S, (w p : ℚ) := by
  rw [prod_weight_eq_euler_pow_mul_lagrangian w a hS_ge2]
  have hpow : T ^ a ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a :=
    pow_le_pow_left₀ hT_nonneg hEuler a
  have hprod :
      ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
        ∏ p ∈ S, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    prod_ge_of_winner_set_rat hM hcard
      (fun p hp => lagrangian_weight_nonneg w a (hW_ge2 p hp))
      hW_le hS_ge
  have hW_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    Finset.prod_nonneg fun p hp => lagrangian_weight_nonneg w a (hW_ge2 p hp)
  exact mul_le_mul hpow hprod hW_prod_nonneg (pow_nonneg (le_trans hT_nonneg hEuler) a)

/-- Abundancy-coupled product minimization without a cardinality constraint (`M = 1`):
    if `∏ p ∈ S, p / (p - 1) ≥ T ≥ 0`, `g(p) = w(p) * ((p - 1) / p) ^ a ≤ 1` on `W`,
    and `g(p) ≥ 1` on `S \ W`, then `T ^ a * ∏ p ∈ W, g(p) ≤ ∏ p ∈ S, w(p)`. -/
theorem prod_weight_ge_of_euler {W S : Finset ℕ} {w : ℕ → ℕ} {a : ℕ} {T : ℚ}
    (hT_nonneg : 0 ≤ T)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (hEuler : T ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)))
    (hW_le : ∀ p ∈ W, (w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a ≤ 1)
    (hS_ge : ∀ p ∈ S, p ∉ W → 1 ≤ (w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :
    T ^ a * ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
      ∏ p ∈ S, (w p : ℚ) := by
  rw [prod_weight_eq_euler_pow_mul_lagrangian w a hS_ge2]
  have hpow : T ^ a ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a :=
    pow_le_pow_left₀ hT_nonneg hEuler a
  have hprod :
      ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
        ∏ p ∈ S, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    prod_ge_of_sub_one_set_rat
      (fun p hp => lagrangian_weight_nonneg w a (hW_ge2 p hp))
      hW_le hS_ge
  have hW_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    Finset.prod_nonneg fun p hp => lagrangian_weight_nonneg w a (hW_ge2 p hp)
  exact mul_le_mul hpow hprod hW_prod_nonneg (pow_nonneg (le_trans hT_nonneg hEuler) a)

/-! ### Monotonicity and `Nat`-to-`ℚ` Cross-Multiplication Bridges -/

/-- `(x - 1) / x` is monotone increasing for `2 ≤ a ≤ b`. -/
lemma pred_div_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((a : ℚ) - 1) / (a : ℚ) ≤ ((b : ℚ) - 1) / (b : ℚ) := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hab_q : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ ha_pos hb_pos]
  linarith

/-- `p ^ 2 * ((p - 1) / p) ^ a` is monotone increasing for `2 ≤ p₀ ≤ p`. -/
lemma sq_mul_pred_div_pow_mono {p₀ p : ℕ} (a : ℕ) (hp₀ : 2 ≤ p₀) (hle : p₀ ≤ p) :
    ((p₀ ^ 2 : ℕ) : ℚ) * (((p₀ : ℚ) - 1) / (p₀ : ℚ)) ^ a ≤
      ((p ^ 2 : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hsq : ((p₀ ^ 2 : ℕ) : ℚ) ≤ ((p ^ 2 : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_left hle 2
  have hfrac_nonneg : (0 : ℚ) ≤ ((p₀ : ℚ) - 1) / (p₀ : ℚ) := by
    have h2 : (2 : ℚ) ≤ (p₀ : ℚ) := by exact_mod_cast hp₀
    exact div_nonneg (by linarith) (by linarith)
  have hpow : (((p₀ : ℚ) - 1) / (p₀ : ℚ)) ^ a ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
    pow_le_pow_left₀ hfrac_nonneg (pred_div_mono hp₀ hle) a
  exact mul_le_mul hsq hpow (pow_nonneg hfrac_nonneg a) (Nat.cast_nonneg _)

/-- Exact `Nat` cross-multiplication bridge for `w * ((p - 1) / p) ^ a ≤ M`. -/
lemma lagrangian_le_of_nat {w p a M : ℕ} (hp : 2 ≤ p)
    (h : w * (p - 1) ^ a ≤ M * p ^ a) :
    (w : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a ≤ (M : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hp_pow_pos : (0 : ℚ) < (p : ℚ) ^ a := pow_pos hp_pos a
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hq : (w : ℚ) * ((p : ℚ) - 1) ^ a ≤ (M : ℚ) * (p : ℚ) ^ a := by
    have h' : ((w * (p - 1) ^ a : ℕ) : ℚ) ≤ ((M * p ^ a : ℕ) : ℚ) := by exact_mod_cast h
    simpa [Nat.cast_mul, Nat.cast_pow, hcast_sub] using h'
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ hp_pow_pos]
  exact hq

/-- Exact `Nat` cross-multiplication bridge for `M ≤ w * ((p - 1) / p) ^ a`. -/
lemma lagrangian_ge_of_nat {w p a M : ℕ} (hp : 2 ≤ p)
    (h : M * p ^ a ≤ w * (p - 1) ^ a) :
    (M : ℚ) ≤ (w : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hp_pow_pos : (0 : ℚ) < (p : ℚ) ^ a := pow_pos hp_pos a
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hq : (M : ℚ) * (p : ℚ) ^ a ≤ (w : ℚ) * ((p : ℚ) - 1) ^ a := by
    have h' : ((M * p ^ a : ℕ) : ℚ) ≤ ((w * (p - 1) ^ a : ℕ) : ℚ) := by exact_mod_cast h
    simpa [Nat.cast_mul, Nat.cast_pow, hcast_sub] using h'
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hp_pow_pos]
  exact hq

/-- Exact `Nat` cross-multiplication bridge for the final lower bound:
    from `B * T_den ^ a * (∏ p ∈ W, p ^ a) ≤ c * T_num ^ a * (∏ p ∈ W, w p * (p - 1) ^ a)`
    deduces `(B : ℚ) ≤ (c : ℚ) * ((T_num : ℚ) / T_den) ^ a * ∏ p ∈ W, (w p * ((p - 1) / p) ^ a)`. -/
lemma nat_le_lagrangian_prod {W : Finset ℕ} {w : ℕ → ℕ} {B c T_num T_den a : ℕ}
    (hT_den : 0 < T_den)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (h_nat :
      B * T_den ^ a * (∏ p ∈ W, p ^ a) ≤
        c * T_num ^ a * (∏ p ∈ W, w p * (p - 1) ^ a)) :
    (B : ℚ) ≤
      (c : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
        ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := by
  have hT_den_pos : (0 : ℚ) < (T_den : ℚ) ^ a :=
    pow_pos (by exact_mod_cast hT_den) a
  have hP_pos : (0 : ℚ) < ∏ p ∈ W, (p : ℚ) ^ a := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (show 0 < p by have := hW_ge2 p hp; omega)) a
  have hprod_eq :
      ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) =
        (∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) - 1) ^ a)) / (∏ p ∈ W, (p : ℚ) ^ a) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [div_pow, mul_div_assoc]
  have hcast_num :
      ((∏ p ∈ W, w p * (p - 1) ^ a : ℕ) : ℚ) =
        ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) - 1) ^ a) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := hW_ge2 p hp; omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  have hcast_den : ((∏ p ∈ W, p ^ a : ℕ) : ℚ) = ∏ p ∈ W, (p : ℚ) ^ a := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_pow]
  have hq :
      (B : ℚ) * ((T_den : ℚ) ^ a * ∏ p ∈ W, (p : ℚ) ^ a) ≤
        (c : ℚ) * (T_num : ℚ) ^ a * ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) - 1) ^ a) := by
    have h' :
        ((B * T_den ^ a * (∏ p ∈ W, p ^ a) : ℕ) : ℚ) ≤
          ((c * T_num ^ a * (∏ p ∈ W, w p * (p - 1) ^ a) : ℕ) : ℚ) := by
      exact_mod_cast h_nat
    simp only [Nat.cast_mul, Nat.cast_pow, hcast_num, hcast_den] at h'
    linarith
  rw [hprod_eq, div_pow]
  have hden_pos : (0 : ℚ) < (T_den : ℚ) ^ a * ∏ p ∈ W, (p : ℚ) ^ a :=
    mul_pos hT_den_pos hP_pos
  have hrhs :
      (c : ℚ) * (((T_num : ℚ) ^ a / (T_den : ℚ) ^ a) *
        ((∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) - 1) ^ a)) / (∏ p ∈ W, (p : ℚ) ^ a))) =
      ((c : ℚ) * (T_num : ℚ) ^ a * ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) - 1) ^ a)) /
        ((T_den : ℚ) ^ a * ∏ p ∈ W, (p : ℚ) ^ a) := by
    ring
  rw [hrhs, le_div_iff₀ hden_pos]
  exact hq

/-! ### Dual Upper-Euler-Product-Coupled Lagrangian Minimization -/

/-- Exact dual Lagrangian identity: for any finite set `S` of integers `≥ 2`,
    `∏ p ∈ S, w p = (∏ p ∈ S, (p - 1) / p) ^ a * ∏ p ∈ S, (w p * (p / (p - 1)) ^ a)`. -/
lemma prod_weight_eq_inv_euler_pow_mul_upper_lagrangian {S : Finset ℕ} (w : ℕ → ℕ) (a : ℕ)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (w p : ℚ)) =
      (∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ))) ^ a *
        ∏ p ∈ S, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p hp
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hpm1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hcancel :
      ((((p : ℚ) - 1) / (p : ℚ)) ^ a) * (((p : ℚ) / ((p : ℚ) - 1)) ^ a) = 1 := by
    rw [← mul_pow]
    have h1 : (((p : ℚ) - 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) = 1 := by
      field_simp [hp_ne, hpm1_ne]
    rw [h1, one_pow]
  calc (w p : ℚ)
      = (w p : ℚ) * 1 := (mul_one _).symm
    _ = (w p : ℚ) * (((((p : ℚ) - 1) / (p : ℚ)) ^ a) * (((p : ℚ) / ((p : ℚ) - 1)) ^ a)) := by
        rw [hcancel]
    _ = (((p : ℚ) - 1) / (p : ℚ)) ^ a * ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) := by
        ring

/-- Nonnegativity of the dual upper-Euler Lagrangian weight
    `(w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a` for `p ≥ 2`. -/
lemma upper_lagrangian_weight_nonneg (w : ℕ → ℕ) (a : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (0 : ℚ) ≤ (w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hfrac : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hfrac a)

/-- Dual upper-Euler-product-coupled product minimization with cardinality lower bound:
    if `0 < U`, `∏ p ∈ S, p / (p - 1) ≤ U`, `W.card ≤ S.card`, `1 ≤ M`,
    `g(p) = w(p) * (p / (p - 1)) ^ a ≤ M` on `W`, and `g(p) ≥ M` on `S \ W`, then
    `(1 / U) ^ a * ∏ p ∈ W, g(p) ≤ ∏ p ∈ S, w(p)`. -/
theorem prod_weight_ge_of_euler_upper_and_card {W S : Finset ℕ} {w : ℕ → ℕ} {a : ℕ} {U M : ℚ}
    (hU_pos : 0 < U)
    (hM : 1 ≤ M)
    (hcard : W.card ≤ S.card)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (hEuler : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ U)
    (hW_le : ∀ p ∈ W, (w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤ M)
    (hS_ge : ∀ p ∈ S, p ∉ W → M ≤ (w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) :
    (1 / U) ^ a * ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) ≤
      ∏ p ∈ S, (w p : ℚ) := by
  rw [prod_weight_eq_inv_euler_pow_mul_upper_lagrangian w a hS_ge2]
  have hE_pos : (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p hp
    exact div_pos (by linarith) (by linarith)
  have hinv_eq :
      ∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ)) =
        1 / ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [inv_div]
  have hinv_le : (1 / U) ≤ ∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ)) := by
    rw [hinv_eq]
    exact one_div_le_one_div_of_le hE_pos hEuler
  have hinvU_nonneg : (0 : ℚ) ≤ 1 / U := div_nonneg zero_le_one (le_of_lt hU_pos)
  have hpow : (1 / U) ^ a ≤ (∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ))) ^ a :=
    pow_le_pow_left₀ hinvU_nonneg hinv_le a
  have hprod :
      ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) ≤
        ∏ p ∈ S, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) :=
    prod_ge_of_winner_set_rat hM hcard
      (fun p hp => upper_lagrangian_weight_nonneg w a (hW_ge2 p hp))
      hW_le hS_ge
  have hW_prod_nonneg :
      (0 : ℚ) ≤ ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) :=
    Finset.prod_nonneg fun p hp => upper_lagrangian_weight_nonneg w a (hW_ge2 p hp)
  exact mul_le_mul hpow hprod hW_prod_nonneg (pow_nonneg (le_trans hinvU_nonneg hinv_le) a)

/-- Bernoulli's inequality for `0 ≤ x ≤ 1`: `1 - n * x ≤ (1 - x) ^ n`. -/
private lemma bernoulli_sub_le_pow {x : ℚ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℚ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h_sub_nonneg : (0 : ℚ) ≤ 1 - x := by linarith
    calc 1 - ((n + 1 : ℕ) : ℚ) * x
        = (1 - (n : ℚ) * x) * (1 - x) - (n : ℚ) * x ^ 2 := by push_cast; ring
      _ ≤ (1 - (n : ℚ) * x) * (1 - x) := by
          have hterm : (0 : ℚ) ≤ (n : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
          linarith
      _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih h_sub_nonneg

/-- One-step monotonicity of `p ^ 2 * (p / (p - 1)) ^ a` for `p ≥ a / 2 + 2`. -/
private lemma sq_mul_div_pred_pow_step {p a : ℕ} (hp : a / 2 + 2 ≤ p) :
    ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤
      (((p + 1) ^ 2 : ℕ) : ℚ) * (((p + 1 : ℕ) : ℚ) / (((p + 1 : ℕ) : ℚ) - 1)) ^ a := by
  have hp2_nat : 2 ≤ p := by omega
  have ha_le : a ≤ 2 * p - 3 := by omega
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2_nat
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by linarith
  have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 := pow_pos hp_pos 2
  have hp1_sq_pos : (0 : ℚ) < ((p : ℚ) + 1) ^ 2 := pow_pos hp1_pos 2
  have ha_q : (a : ℚ) ≤ 2 * (p : ℚ) - 3 := by
    have h1 : (a : ℚ) ≤ ((2 * p - 3 : ℕ) : ℚ) := by exact_mod_cast ha_le
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * p)] at h1
    push_cast at h1
    linarith
  have h_bern : (1 : ℚ) - (a : ℚ) / (p : ℚ) ^ 2 ≤ (1 - 1 / (p : ℚ) ^ 2) ^ a := by
    have hx_le1 : (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 := by
      rw [div_le_one hp2_pos]
      nlinarith
    have hb := bernoulli_sub_le_pow hx_le1 a
    have hlhs : (1 : ℚ) - (a : ℚ) * (1 / (p : ℚ) ^ 2) = 1 - (a : ℚ) / (p : ℚ) ^ 2 := by ring
    rwa [hlhs] at hb
  have h_quad : (p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2 ≤ 1 - (a : ℚ) / (p : ℚ) ^ 2 := by
    have h_alg : (a : ℚ) * ((p : ℚ) + 1) ^ 2 ≤ (p : ℚ) ^ 2 * (2 * (p : ℚ) + 1) := by
      nlinarith
    have h_diff : (a : ℚ) / (p : ℚ) ^ 2 ≤ (2 * (p : ℚ) + 1) / ((p : ℚ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hp2_pos hp1_sq_pos]
      linarith
    have h_id : (1 : ℚ) - (p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2 =
        (2 * (p : ℚ) + 1) / ((p : ℚ) + 1) ^ 2 := by
      field_simp [ne_of_gt hp1_sq_pos]
      ring
    linarith
  have h_ratio_le : (p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2 ≤ (1 - 1 / (p : ℚ) ^ 2) ^ a :=
    le_trans h_quad h_bern
  have h_factor_id :
      ((1 : ℚ) - 1 / (p : ℚ) ^ 2) * ((p : ℚ) / ((p : ℚ) - 1)) = ((p : ℚ) + 1) / (p : ℚ) := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hpm1_pos]
    ring
  have h_pow_pos : (0 : ℚ) < ((p : ℚ) / ((p : ℚ) - 1)) ^ a :=
    pow_pos (div_pos hp_pos hpm1_pos) a
  have h_mul := mul_le_mul_of_nonneg_right h_ratio_le (mul_nonneg (le_of_lt hp1_sq_pos) (le_of_lt h_pow_pos))
  have hlhs_eq :
      ((p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2) * (((p : ℚ) + 1) ^ 2 * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) =
        ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
    push_cast
    field_simp [ne_of_gt hp1_sq_pos]
  have hrhs_eq :
      ((1 : ℚ) - 1 / (p : ℚ) ^ 2) ^ a * (((p : ℚ) + 1) ^ 2 * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) =
        (((p + 1) ^ 2 : ℕ) : ℚ) * (((p + 1 : ℕ) : ℚ) / (((p + 1 : ℕ) : ℚ) - 1)) ^ a := by
    have hsub : (((p + 1 : ℕ) : ℚ) - 1) = (p : ℚ) := by push_cast; ring
    rw [hsub]
    calc ((1 : ℚ) - 1 / (p : ℚ) ^ 2) ^ a * (((p : ℚ) + 1) ^ 2 * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)
        = ((p : ℚ) + 1) ^ 2 * (((1 : ℚ) - 1 / (p : ℚ) ^ 2) * ((p : ℚ) / ((p : ℚ) - 1))) ^ a := by
          rw [mul_pow]; ring
      _ = ((p : ℚ) + 1) ^ 2 * (((p : ℚ) + 1) / (p : ℚ)) ^ a := by rw [h_factor_id]
      _ = (((p + 1) ^ 2 : ℕ) : ℚ) * (((p + 1 : ℕ) : ℚ) / (p : ℚ)) ^ a := by push_cast; rfl
  rw [hlhs_eq, hrhs_eq] at h_mul
  exact h_mul

/-- Monotonicity of `p ^ 2 * (p / (p - 1)) ^ a` for `a / 2 + 2 ≤ p₀ ≤ p`. -/
lemma sq_mul_div_pred_pow_mono {p₀ p : ℕ} (a : ℕ) (hp₀ : a / 2 + 2 ≤ p₀) (hle : p₀ ≤ p) :
    ((p₀ ^ 2 : ℕ) : ℚ) * ((p₀ : ℚ) / ((p₀ : ℚ) - 1)) ^ a ≤
      ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    calc ((p₀ ^ 2 : ℕ) : ℚ) * ((p₀ : ℚ) / ((p₀ : ℚ) - 1)) ^ a
        ≤ (((p₀ + k) ^ 2 : ℕ) : ℚ) * (((p₀ + k : ℕ) : ℚ) / (((p₀ + k : ℕ) : ℚ) - 1)) ^ a :=
          ih (by omega)
      _ ≤ (((p₀ + k + 1) ^ 2 : ℕ) : ℚ) *
            (((p₀ + k + 1 : ℕ) : ℚ) / (((p₀ + k + 1 : ℕ) : ℚ) - 1)) ^ a :=
          sq_mul_div_pred_pow_step (by omega)

/-- Exact `Nat` cross-multiplication bridge for `w * (p / (p - 1)) ^ a ≤ M`. -/
lemma upper_lagrangian_le_of_nat {w p a M : ℕ} (hp : 2 ≤ p)
    (h : w * p ^ a ≤ M * (p - 1) ^ a) :
    (w : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤ (M : ℚ) := by
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpm1_pow_pos : (0 : ℚ) < ((p : ℚ) - 1) ^ a := pow_pos hpm1_pos a
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hq : (w : ℚ) * (p : ℚ) ^ a ≤ (M : ℚ) * ((p : ℚ) - 1) ^ a := by
    have h' : ((w * p ^ a : ℕ) : ℚ) ≤ ((M * (p - 1) ^ a : ℕ) : ℚ) := by exact_mod_cast h
    simpa [Nat.cast_mul, Nat.cast_pow, hcast_sub] using h'
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ hpm1_pow_pos]
  exact hq

/-- Exact `Nat` cross-multiplication bridge for `M ≤ w * (p / (p - 1)) ^ a`. -/
lemma upper_lagrangian_ge_of_nat {w p a M : ℕ} (hp : 2 ≤ p)
    (h : M * (p - 1) ^ a ≤ w * p ^ a) :
    (M : ℚ) ≤ (w : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpm1_pow_pos : (0 : ℚ) < ((p : ℚ) - 1) ^ a := pow_pos hpm1_pos a
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hq : (M : ℚ) * ((p : ℚ) - 1) ^ a ≤ (w : ℚ) * (p : ℚ) ^ a := by
    have h' : ((M * (p - 1) ^ a : ℕ) : ℚ) ≤ ((w * p ^ a : ℕ) : ℚ) := by exact_mod_cast h
    simpa [Nat.cast_mul, Nat.cast_pow, hcast_sub] using h'
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hpm1_pow_pos]
  exact hq

/-- Exact `Nat` cross-multiplication bridge for the dual upper-Euler final lower bound:
    from `B * U_num ^ a * (∏ p ∈ W, (p - 1) ^ a) ≤ c * U_den ^ a * (∏ p ∈ W, w p * p ^ a)`
    deduces `(B : ℚ) ≤ (c : ℚ) * ((1 / (U_num / U_den)) ^ a * ∏ p ∈ W, (w p * (p / (p - 1)) ^ a))`. -/
lemma nat_le_upper_lagrangian_prod {W : Finset ℕ} {w : ℕ → ℕ} {B c U_num U_den a : ℕ}
    (hU_num : 0 < U_num)
    (hU_den : 0 < U_den)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (h_nat :
      B * U_num ^ a * (∏ p ∈ W, (p - 1) ^ a) ≤
        c * U_den ^ a * (∏ p ∈ W, w p * p ^ a)) :
    (B : ℚ) ≤
      (c : ℚ) * ((1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
        ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)) := by
  have hU_num_pos : (0 : ℚ) < (U_num : ℚ) := by exact_mod_cast hU_num
  have hU_den_pos : (0 : ℚ) < (U_den : ℚ) := by exact_mod_cast hU_den
  have hU_num_pow_pos : (0 : ℚ) < (U_num : ℚ) ^ a := pow_pos hU_num_pos a
  have hP_pos : (0 : ℚ) < ∏ p ∈ W, ((p : ℚ) - 1) ^ a := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hW_ge2 p hp
    exact pow_pos (by linarith) a
  have hprod_eq :
      ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) =
        (∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a)) / (∏ p ∈ W, ((p : ℚ) - 1) ^ a) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [div_pow, mul_div_assoc]
  have hcast_num :
      ((∏ p ∈ W, w p * p ^ a : ℕ) : ℚ) =
        ∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_mul, Nat.cast_pow]
  have hcast_den :
      ((∏ p ∈ W, (p - 1) ^ a : ℕ) : ℚ) = ∏ p ∈ W, ((p : ℚ) - 1) ^ a := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := hW_ge2 p hp; omega
    rw [Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  have hq :
      (B : ℚ) * ((U_num : ℚ) ^ a * ∏ p ∈ W, ((p : ℚ) - 1) ^ a) ≤
        (c : ℚ) * (U_den : ℚ) ^ a * ∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a) := by
    have h' :
        ((B * U_num ^ a * (∏ p ∈ W, (p - 1) ^ a) : ℕ) : ℚ) ≤
          ((c * U_den ^ a * (∏ p ∈ W, w p * p ^ a) : ℕ) : ℚ) := by
      exact_mod_cast h_nat
    simp only [Nat.cast_mul, Nat.cast_pow, hcast_num, hcast_den] at h'
    linarith
  have hinv_u : (1 : ℚ) / ((U_num : ℚ) / (U_den : ℚ)) = (U_den : ℚ) / (U_num : ℚ) := by
    field_simp [ne_of_gt hU_num_pos, ne_of_gt hU_den_pos]
  rw [hinv_u, hprod_eq, div_pow]
  have hden_pos : (0 : ℚ) < (U_num : ℚ) ^ a * ∏ p ∈ W, ((p : ℚ) - 1) ^ a :=
    mul_pos hU_num_pow_pos hP_pos
  have hrhs :
      (c : ℚ) * (((U_den : ℚ) ^ a / (U_num : ℚ) ^ a) *
        ((∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a)) / (∏ p ∈ W, ((p : ℚ) - 1) ^ a))) =
      ((c : ℚ) * (U_den : ℚ) ^ a * ∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a)) /
        ((U_num : ℚ) ^ a * ∏ p ∈ W, ((p : ℚ) - 1) ^ a) := by
    ring
  rw [hrhs, le_div_iff₀ hden_pos]
  exact hq

/-! ### `k`-Exempt-Prime Lagrangian Minimization -/

/-- Rational product-minimization lemma with an exempt subset `E ⊆ S` and per-prime
    drop factors `d`: if `1 ≤ M`, `W.card ≤ S.card`, `0 ≤ g_hi p ≤ M` on `W`,
    `0 ≤ g_act p` on `S`, `0 ≤ d p` on `E`, and each `p ∈ S` satisfies the normal bound
    for `p ∉ E` or the `d p`-scaled bound for `p ∈ E`, then
    `∏ p ∈ W, g_hi p ≤ (∏ p ∈ E, d p) * ∏ p ∈ S, g_act p`. -/
lemma prod_ge_of_winner_set_rat_exempt {W S E : Finset ℕ} {g_hi g_act d : ℕ → ℚ} {M : ℚ}
    (hE_sub : E ⊆ S)
    (hM : 1 ≤ M)
    (hcard : W.card ≤ S.card)
    (hW_nonneg : ∀ p ∈ W, 0 ≤ g_hi p)
    (hW_le : ∀ p ∈ W, g_hi p ≤ M)
    (hS_nonneg : ∀ p ∈ S, 0 ≤ g_act p)
    (hd_nonneg : ∀ p ∈ E, 0 ≤ d p)
    (hSW_normal : ∀ p ∈ S, p ∈ W → p ∉ E → g_hi p ≤ g_act p)
    (hSW_exempt : ∀ p ∈ S, p ∈ W → p ∈ E → g_hi p ≤ d p * g_act p)
    (hS_normal : ∀ p ∈ S, p ∉ W → p ∉ E → M ≤ g_act p)
    (hS_exempt : ∀ p ∈ S, p ∉ W → p ∈ E → M ≤ d p * g_act p) :
    ∏ p ∈ W, g_hi p ≤ (∏ p ∈ E, d p) * ∏ p ∈ S, g_act p := by
  let scale : ℕ → ℚ := fun p => if p ∈ E then d p else 1
  let g' : ℕ → ℚ := fun p => scale p * g_act p
  have hW_split : ∏ p ∈ W, g_hi p = (∏ p ∈ W ∩ S, g_hi p) * (∏ p ∈ W \ S, g_hi p) :=
    (Finset.prod_inter_mul_prod_diff W S g_hi).symm
  have hS_split : ∏ p ∈ S, g' p = (∏ p ∈ S ∩ W, g' p) * (∏ p ∈ S \ W, g' p) :=
    (Finset.prod_inter_mul_prod_diff S W g').symm
  have hcard_diff : (W \ S).card ≤ (S \ W).card := by
    have h1 := Finset.card_inter_add_card_sdiff W S
    have h2 := Finset.card_inter_add_card_sdiff S W
    rw [Finset.inter_comm] at h2
    omega
  have h_inter_le : ∏ p ∈ W ∩ S, g_hi p ≤ ∏ p ∈ S ∩ W, g' p := by
    rw [Finset.inter_comm W S]
    apply Finset.prod_le_prod
    · intro p hp
      exact hW_nonneg p (Finset.mem_inter.mp hp).2
    · intro p hp
      obtain ⟨hpS, hpW⟩ := Finset.mem_inter.mp hp
      dsimp only [g', scale]
      split_ifs with hpE
      · exact hSW_exempt p hpS hpW hpE
      · simpa only [one_mul] using hSW_normal p hpS hpW hpE
  have h_le_M : ∏ p ∈ W \ S, g_hi p ≤ M ^ (W \ S).card := by
    calc ∏ p ∈ W \ S, g_hi p
        ≤ ∏ _p ∈ W \ S, M :=
          Finset.prod_le_prod
            (fun p hp => hW_nonneg p (Finset.mem_sdiff.mp hp).1)
            (fun p hp => hW_le p (Finset.mem_sdiff.mp hp).1)
      _ = M ^ (W \ S).card := Finset.prod_const M
  have h_M_pow : M ^ (W \ S).card ≤ M ^ (S \ W).card :=
    pow_le_pow_right₀ hM hcard_diff
  have h_M_le : M ^ (S \ W).card ≤ ∏ p ∈ S \ W, g' p := by
    calc M ^ (S \ W).card
        = ∏ _p ∈ S \ W, M := (Finset.prod_const M).symm
      _ ≤ ∏ p ∈ S \ W, g' p :=
          Finset.prod_le_prod
            (fun _ _ => le_trans zero_le_one hM)
            (fun p hp => by
              obtain ⟨hpS, hpW⟩ := Finset.mem_sdiff.mp hp
              dsimp only [g', scale]
              split_ifs with hpE
              · exact hS_exempt p hpS hpW hpE
              · simpa only [one_mul] using hS_normal p hpS hpW hpE)
  have h_prod_g' : ∏ p ∈ S, g' p = (∏ p ∈ E, d p) * ∏ p ∈ S, g_act p := by
    dsimp only [g', scale]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hE_sub]
  have h_diff_nonneg : 0 ≤ ∏ p ∈ W \ S, g_hi p :=
    Finset.prod_nonneg fun p hp => hW_nonneg p (Finset.mem_sdiff.mp hp).1
  have h_inter_g'_nonneg : 0 ≤ ∏ p ∈ S ∩ W, g' p := by
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_inter.mp hp).1
    dsimp only [g', scale]
    split_ifs with hpE
    · exact mul_nonneg (hd_nonneg p hpE) (hS_nonneg p hpS)
    · exact mul_nonneg zero_le_one (hS_nonneg p hpS)
  rw [hW_split, ← h_prod_g', hS_split]
  exact mul_le_mul h_inter_le (le_trans h_le_M (le_trans h_M_pow h_M_le))
    h_diff_nonneg h_inter_g'_nonneg

/-- Unconstrained-cardinality (`M = 1`) rational product-minimization lemma with an
    exempt subset `E ⊆ S` and per-prime drop factors `d`. -/
lemma prod_ge_of_sub_one_set_rat_exempt {W S E : Finset ℕ} {g_hi g_act d : ℕ → ℚ}
    (hE_sub : E ⊆ S)
    (hW_nonneg : ∀ p ∈ W, 0 ≤ g_hi p)
    (hW_le : ∀ p ∈ W, g_hi p ≤ 1)
    (hS_nonneg : ∀ p ∈ S, 0 ≤ g_act p)
    (hd_nonneg : ∀ p ∈ E, 0 ≤ d p)
    (hSW_normal : ∀ p ∈ S, p ∈ W → p ∉ E → g_hi p ≤ g_act p)
    (hSW_exempt : ∀ p ∈ S, p ∈ W → p ∈ E → g_hi p ≤ d p * g_act p)
    (hS_normal : ∀ p ∈ S, p ∉ W → p ∉ E → 1 ≤ g_act p)
    (hS_exempt : ∀ p ∈ S, p ∉ W → p ∈ E → 1 ≤ d p * g_act p) :
    ∏ p ∈ W, g_hi p ≤ (∏ p ∈ E, d p) * ∏ p ∈ S, g_act p := by
  let scale : ℕ → ℚ := fun p => if p ∈ E then d p else 1
  let g' : ℕ → ℚ := fun p => scale p * g_act p
  have hW_split : ∏ p ∈ W, g_hi p = (∏ p ∈ W ∩ S, g_hi p) * (∏ p ∈ W \ S, g_hi p) :=
    (Finset.prod_inter_mul_prod_diff W S g_hi).symm
  have hS_split : ∏ p ∈ S, g' p = (∏ p ∈ S ∩ W, g' p) * (∏ p ∈ S \ W, g' p) :=
    (Finset.prod_inter_mul_prod_diff S W g').symm
  have h_inter_le : ∏ p ∈ W ∩ S, g_hi p ≤ ∏ p ∈ S ∩ W, g' p := by
    rw [Finset.inter_comm W S]
    apply Finset.prod_le_prod
    · intro p hp
      exact hW_nonneg p (Finset.mem_inter.mp hp).2
    · intro p hp
      obtain ⟨hpS, hpW⟩ := Finset.mem_inter.mp hp
      dsimp only [g', scale]
      split_ifs with hpE
      · exact hSW_exempt p hpS hpW hpE
      · simpa only [one_mul] using hSW_normal p hpS hpW hpE
  have h_le_one : ∏ p ∈ W \ S, g_hi p ≤ 1 := by
    calc ∏ p ∈ W \ S, g_hi p
        ≤ ∏ _p ∈ W \ S, (1 : ℚ) :=
          Finset.prod_le_prod
            (fun p hp => hW_nonneg p (Finset.mem_sdiff.mp hp).1)
            (fun p hp => hW_le p (Finset.mem_sdiff.mp hp).1)
      _ = 1 := Finset.prod_const_one
  have h_one_le : (1 : ℚ) ≤ ∏ p ∈ S \ W, g' p := by
    calc (1 : ℚ)
        = ∏ _p ∈ S \ W, (1 : ℚ) := Finset.prod_const_one.symm
      _ ≤ ∏ p ∈ S \ W, g' p :=
          Finset.prod_le_prod
            (fun _ _ => zero_le_one)
            (fun p hp => by
              obtain ⟨hpS, hpW⟩ := Finset.mem_sdiff.mp hp
              dsimp only [g', scale]
              split_ifs with hpE
              · exact hS_exempt p hpS hpW hpE
              · simpa only [one_mul] using hS_normal p hpS hpW hpE)
  have h_prod_g' : ∏ p ∈ S, g' p = (∏ p ∈ E, d p) * ∏ p ∈ S, g_act p := by
    dsimp only [g', scale]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hE_sub]
  have h_diff_nonneg : 0 ≤ ∏ p ∈ W \ S, g_hi p :=
    Finset.prod_nonneg fun p hp => hW_nonneg p (Finset.mem_sdiff.mp hp).1
  have h_inter_g'_nonneg : 0 ≤ ∏ p ∈ S ∩ W, g' p := by
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_inter.mp hp).1
    dsimp only [g', scale]
    split_ifs with hpE
    · exact mul_nonneg (hd_nonneg p hpE) (hS_nonneg p hpS)
    · exact mul_nonneg zero_le_one (hS_nonneg p hpS)
  rw [hW_split, ← h_prod_g', hS_split]
  exact mul_le_mul h_inter_le (le_trans h_le_one h_one_le) h_diff_nonneg h_inter_g'_nonneg

/-- Euler-product-coupled `k`-exempt Lagrangian minimization with cardinality constraint
    (`1 ≤ M`, `W.card ≤ S.card`): allows an exempt subset `E ⊆ S` to fall back from
    `w_hi` to `w_act` with total drop product bounded by `D`. -/
theorem prod_weight_ge_of_euler_and_card_exempt {W S E : Finset ℕ}
    {w_hi w_act : ℕ → ℕ} {d : ℕ → ℚ} {a : ℕ} {T M D : ℚ}
    (hE_sub : E ⊆ S)
    (hT_nonneg : 0 ≤ T)
    (hM : 1 ≤ M)
    (hcard : W.card ≤ S.card)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (hEuler : T ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)))
    (hW_le : ∀ p ∈ W, (w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a ≤ M)
    (hd_nonneg : ∀ p ∈ E, 0 ≤ d p)
    (hD_cap : ∏ p ∈ E, d p ≤ D)
    (hSW_normal : ∀ p ∈ S, p ∈ W → p ∉ E → w_hi p ≤ w_act p)
    (hSW_exempt : ∀ p ∈ S, p ∈ W → p ∈ E → (w_hi p : ℚ) ≤ d p * (w_act p : ℚ))
    (hS_normal : ∀ p ∈ S, p ∉ W → p ∉ E →
      M ≤ (w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)
    (hS_exempt : ∀ p ∈ S, p ∉ W → p ∈ E →
      M ≤ d p * ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) :
    T ^ a * ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
      D * ∏ p ∈ S, (w_act p : ℚ) := by
  have hS_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ S, (w_act p : ℚ) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _)
  have hE_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ E, d p := Finset.prod_nonneg hd_nonneg
  have hfrac_nonneg : ∀ p ∈ S, (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p hp
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
  have hprod :
      ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
        (∏ p ∈ E, d p) * ∏ p ∈ S, ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    prod_ge_of_winner_set_rat_exempt hE_sub hM hcard
      (fun p hp => lagrangian_weight_nonneg w_hi a (hW_ge2 p hp))
      hW_le
      (fun p hp => lagrangian_weight_nonneg w_act a (hS_ge2 p hp))
      hd_nonneg
      (fun p hpS _ hpE =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSW_normal p hpS ‹_› hpE) (hfrac_nonneg p hpS))
      (fun p hpS hpW hpE => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hSW_exempt p hpS hpW hpE) (hfrac_nonneg p hpS))
      hS_normal hS_exempt
  have hpow : T ^ a ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a :=
    pow_le_pow_left₀ hT_nonneg hEuler a
  have hW_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    Finset.prod_nonneg fun p hp => lagrangian_weight_nonneg w_hi a (hW_ge2 p hp)
  have hstep :=
    mul_le_mul hpow hprod hW_prod_nonneg (pow_nonneg (le_trans hT_nonneg hEuler) a)
  calc T ^ a * ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)
      ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a *
          ((∏ p ∈ E, d p) * ∏ p ∈ S, ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := hstep
    _ = (∏ p ∈ E, d p) *
          ((∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a *
            ∏ p ∈ S, ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := by ring
    _ = (∏ p ∈ E, d p) * ∏ p ∈ S, (w_act p : ℚ) := by
          rw [← prod_weight_eq_euler_pow_mul_lagrangian w_act a hS_ge2]
    _ ≤ D * ∏ p ∈ S, (w_act p : ℚ) :=
          mul_le_mul_of_nonneg_right hD_cap hS_prod_nonneg

/-- Euler-product-coupled `k`-exempt Lagrangian minimization without a cardinality
    constraint (`M = 1`): allows an exempt subset `E ⊆ S` to fall back from `w_hi` to
    `w_act` with total drop product bounded by `D`. -/
theorem prod_weight_ge_of_euler_exempt {W S E : Finset ℕ}
    {w_hi w_act : ℕ → ℕ} {d : ℕ → ℚ} {a : ℕ} {T D : ℚ}
    (hE_sub : E ⊆ S)
    (hT_nonneg : 0 ≤ T)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (hEuler : T ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)))
    (hW_le : ∀ p ∈ W, (w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a ≤ 1)
    (hd_nonneg : ∀ p ∈ E, 0 ≤ d p)
    (hD_cap : ∏ p ∈ E, d p ≤ D)
    (hSW_normal : ∀ p ∈ S, p ∈ W → p ∉ E → w_hi p ≤ w_act p)
    (hSW_exempt : ∀ p ∈ S, p ∈ W → p ∈ E → (w_hi p : ℚ) ≤ d p * (w_act p : ℚ))
    (hS_normal : ∀ p ∈ S, p ∉ W → p ∉ E →
      1 ≤ (w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)
    (hS_exempt : ∀ p ∈ S, p ∉ W → p ∈ E →
      1 ≤ d p * ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) :
    T ^ a * ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
      D * ∏ p ∈ S, (w_act p : ℚ) := by
  have hS_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ S, (w_act p : ℚ) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _)
  have hfrac_nonneg : ∀ p ∈ S, (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p hp
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
  have hprod :
      ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
        (∏ p ∈ E, d p) * ∏ p ∈ S, ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    prod_ge_of_sub_one_set_rat_exempt hE_sub
      (fun p hp => lagrangian_weight_nonneg w_hi a (hW_ge2 p hp))
      hW_le
      (fun p hp => lagrangian_weight_nonneg w_act a (hS_ge2 p hp))
      hd_nonneg
      (fun p hpS _ hpE =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSW_normal p hpS ‹_› hpE) (hfrac_nonneg p hpS))
      (fun p hpS hpW hpE => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hSW_exempt p hpS hpW hpE) (hfrac_nonneg p hpS))
      hS_normal hS_exempt
  have hpow : T ^ a ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a :=
    pow_le_pow_left₀ hT_nonneg hEuler a
  have hW_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
    Finset.prod_nonneg fun p hp => lagrangian_weight_nonneg w_hi a (hW_ge2 p hp)
  have hstep :=
    mul_le_mul hpow hprod hW_prod_nonneg (pow_nonneg (le_trans hT_nonneg hEuler) a)
  calc T ^ a * ∏ p ∈ W, ((w_hi p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)
      ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a *
          ((∏ p ∈ E, d p) * ∏ p ∈ S, ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := hstep
    _ = (∏ p ∈ E, d p) *
          ((∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ a *
            ∏ p ∈ S, ((w_act p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := by ring
    _ = (∏ p ∈ E, d p) * ∏ p ∈ S, (w_act p : ℚ) := by
          rw [← prod_weight_eq_euler_pow_mul_lagrangian w_act a hS_ge2]
    _ ≤ D * ∏ p ∈ S, (w_act p : ℚ) :=
          mul_le_mul_of_nonneg_right hD_cap hS_prod_nonneg

/-- Drop-product cap when `E.card ≤ 1` and every `p ∈ E` has `0 ≤ d p ≤ D₁` (`1 ≤ D₁`). -/
lemma prod_le_of_card_le_one {E : Finset ℕ} {d : ℕ → ℚ} {D₁ : ℚ}
    (hD₁ : 1 ≤ D₁) (hcard : E.card ≤ 1)
    (hd_nonneg : ∀ p ∈ E, 0 ≤ d p) (hd_le : ∀ p ∈ E, d p ≤ D₁) :
    ∏ p ∈ E, d p ≤ D₁ := by
  calc ∏ p ∈ E, d p
      ≤ ∏ _p ∈ E, D₁ := Finset.prod_le_prod hd_nonneg hd_le
    _ = D₁ ^ E.card := Finset.prod_const D₁
    _ ≤ D₁ ^ 1 := pow_le_pow_right₀ hD₁ hcard
    _ = D₁ := pow_one D₁

/-- Drop-product cap when `E.card ≤ 2`, at most one distinguished element `p₁` reaches
    `D₁`, and every `p ∈ E` with `p ≠ p₁` satisfies `d p ≤ D₂` (with `1 ≤ D₂ ≤ D₁`). -/
lemma prod_le_of_card_le_two_except {E : Finset ℕ} {d : ℕ → ℚ} {p₁ : ℕ} {D₁ D₂ : ℚ}
    (hD₂ : 1 ≤ D₂) (hD_le : D₂ ≤ D₁) (hcard : E.card ≤ 2)
    (hd_nonneg : ∀ p ∈ E, 0 ≤ d p)
    (hd_le1 : ∀ p ∈ E, d p ≤ D₁)
    (hd_le2 : ∀ p ∈ E, p ≠ p₁ → d p ≤ D₂) :
    ∏ p ∈ E, d p ≤ D₁ * D₂ := by
  by_cases hp₁ : p₁ ∈ E
  · have hsplit : ∏ p ∈ E, d p = d p₁ * ∏ p ∈ E.erase p₁, d p :=
      (Finset.mul_prod_erase E d hp₁).symm
    have hcard' : (E.erase p₁).card ≤ 1 := by
      have := Finset.card_erase_of_mem hp₁
      omega
    have hrest : ∏ p ∈ E.erase p₁, d p ≤ D₂ :=
      prod_le_of_card_le_one hD₂ hcard'
        (fun p hp => hd_nonneg p (Finset.mem_erase.mp hp).2)
        (fun p hp => hd_le2 p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
    have hrest_nonneg : 0 ≤ ∏ p ∈ E.erase p₁, d p :=
      Finset.prod_nonneg (fun p hp => hd_nonneg p (Finset.mem_erase.mp hp).2)
    rw [hsplit]
    exact mul_le_mul (hd_le1 p₁ hp₁) hrest hrest_nonneg (le_trans zero_le_one (le_trans hD₂ hD_le))
  · calc ∏ p ∈ E, d p
        ≤ ∏ _p ∈ E, D₂ :=
          Finset.prod_le_prod hd_nonneg (fun p hp => hd_le2 p hp (fun h => hp₁ (h ▸ hp)))
      _ = D₂ ^ E.card := Finset.prod_const D₂
      _ ≤ D₂ ^ 2 := pow_le_pow_right₀ hD₂ hcard
      _ = D₂ * D₂ := sq D₂
      _ ≤ D₁ * D₂ := mul_le_mul_of_nonneg_right hD_le (le_trans zero_le_one hD₂)

/-- Exact `Nat` cross-multiplication bridge for `k`-exempt Lagrangian bounds with
    rational drop factor `D_num / D_den`:
    from `B * D_num * T_den ^ a * (∏ p ∈ W, p ^ a) ≤ c * D_den * T_num ^ a * (∏ p ∈ W, w p * (p - 1) ^ a)`
    deduces `(B : ℚ) * (D_num / D_den) ≤ c * ((T_num / T_den) ^ a * ∏ p ∈ W, w p * ((p - 1) / p) ^ a)`. -/
lemma nat_le_lagrangian_prod_exempt {W : Finset ℕ} {w : ℕ → ℕ}
    {B c D_num D_den T_num T_den a : ℕ}
    (hD_den : 0 < D_den)
    (hT_den : 0 < T_den)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (h_nat :
      B * D_num * T_den ^ a * (∏ p ∈ W, p ^ a) ≤
        c * D_den * T_num ^ a * (∏ p ∈ W, w p * (p - 1) ^ a)) :
    (B : ℚ) * ((D_num : ℚ) / (D_den : ℚ)) ≤
      (c : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
        ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := by
  have hD_den_pos : (0 : ℚ) < (D_den : ℚ) := by exact_mod_cast hD_den
  have h_base := nat_le_lagrangian_prod (W := W) (w := w)
    (B := B * D_num) (c := c * D_den) (T_num := T_num) (T_den := T_den) (a := a)
    hT_den hW_ge2 h_nat
  have h_mul :
      (B : ℚ) * (D_num : ℚ) ≤
        (D_den : ℚ) * ((c : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
          ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a))) := by
    have h' : ((B * D_num : ℕ) : ℚ) ≤
        ((c * D_den : ℕ) : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
          ∏ p ∈ W, ((w p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := h_base
    push_cast at h'
    linarith
  have h_div : (B : ℚ) * ((D_num : ℚ) / (D_den : ℚ)) = ((B : ℚ) * (D_num : ℚ)) / (D_den : ℚ) := by
    ring
  rw [h_div, div_le_iff₀ hD_den_pos]
  linarith

end UALBF.Pure.ProductMinimization
