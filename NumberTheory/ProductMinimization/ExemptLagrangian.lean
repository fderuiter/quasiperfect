import NumberTheory.ProductMinimization.LowerEuler

/-!
# `k`-Exempt-Prime Lagrangian Minimization

Standalone Layer 1 (Pure) submodule providing `k`-exempt-prime Lagrangian
product-minimization lemmas over `ℕ` and `ℚ` with per-prime drop factors `d`.
Contains ZERO `IsQuasiperfect` or QPN-specific hypotheses.
-/

namespace NumberTheory.ProductMinimization

open Finset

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

end NumberTheory.ProductMinimization
