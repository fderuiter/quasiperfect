import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import UALBF.Basic
import UALBF.QPN.BasicProperties
import UALBF.QPN.Obstruction
import UALBF.QPN.Valuation
import UALBF.Engine.SearchMonad
import UALBF.Engine.SieveSoundness
import UALBF.Engine.TouchardBridge
import UALBF.Engine.Bipartition
import UALBF.Certificate.Schema
import UALBF.Certificate.Checker
import UALBF.Certificate.Soundness.Context

/-!
# Certificate Soundness: Modular, Sieve, Valuation, and Direct Leaf Rules

Dedicated per-rule soundness lemmas for modular, sieve, valuation, congruence,
coprimality, target-bound, and direct-check certificate leaves.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.Valuation
open UALBF.Engine UALBF.Engine.SieveSoundness UALBF.Engine.TouchardBridge UALBF.Engine.Bipartition

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

private lemma zmod_mul_ne_neg_one_of_mod_ne_zero {a b m : Nat}
    (_hm : 0 < m) (h : (a * b + 1) % m ≠ 0) :
    (a : ZMod m) * (b : ZMod m) ≠ -1 := by
  intro heq
  have h0 : ((a * b + 1 : Nat) : ZMod m) = 0 := by
    push_cast
    rw [heq]
    ring
  have hdvd : m ∣ (a * b + 1) := (ZMod.natCast_eq_zero_iff (a * b + 1) m).mp h0
  exact h (Nat.mod_eq_zero_of_dvd hdvd)


/-- Soundness of the `targetBound` leaf rule. -/
theorem checkLeaf_targetBound_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .targetBound ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_blt_eq_decide, decide_eq_true_eq] at hleaf
  let s : SearchState :=
    { n_l := ctx.forcedDiv, s_l := 0, last_idx := 0, factors := #[],
      sigma_factors := #[], sigma_factors_u64 := #[], active_mask := #[],
      sigma_mod24 := 0, sigma_mod72 := 0, sigma_mod5 := 0, special_factor_parity := 0 }
  have hgt : bound < N := ruleA_safe s bound N hleaf (forcedDiv_dvd hctx) h_qpn.1
  omega


/-- Soundness of the `sieveMod8` leaf rule. -/
theorem checkLeaf_sieveMod8_sound {p e q : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.sieveMod8 p e q) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨hhas, hq_prime_b⟩, hq_ne2⟩, hq_mod⟩, hdiv_mod⟩
  unfold BranchCtx.hasExactVal at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
  simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
  rcases hpe with ⟨rfl, rfl⟩
  rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
  have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
  have hq_dvd : q ∣ sigma (p' ^ (2 * e')) := by
    rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
    exact Nat.dvd_of_mod_eq_zero hdiv_mod
  exact rust_sieve_soundness h_qpn hp_prime hq_prime hq_ne2 hq_mod hq_dvd hexact


/-- Soundness of the `sieveMod3` leaf rule. -/
theorem checkLeaf_sieveMod3_sound {p e : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.sieveMod3 p e) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true, beq_iff_eq] at hleaf
  rcases hleaf with ⟨⟨hhas, hdiv3⟩, hmod3⟩
  unfold BranchCtx.hasExactVal at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
  simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
  rcases hpe with ⟨rfl, rfl⟩
  rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
  have h3_dvd_N : 3 ∣ N := by
    unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv3
    simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv3
    rcases hdiv3 with ⟨⟨p3, e3⟩, hm3, rfl⟩ | ⟨⟨p3, k3⟩, hm3, rfl⟩
    · rcases hctx.exact_valid 3 e3 hm3 with ⟨_, _, he3, hex3⟩
      exact dvd_trans (dvd_pow_self 3 (by omega)) hex3.1
    · rcases hctx.higher_valid 3 k3 hm3 with ⟨_, hk3, hd3, _⟩
      exact dvd_trans (dvd_pow_self 3 (by omega)) hd3
  have hN_mod3 : N % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd_N
  have hbad : sigma (p' ^ (2 * e')) % 3 = 0 := by
    rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
    exact hmod3
  exact rust_sieve_soundness_mod_3 h_qpn hN_mod3 hp_prime hbad hexact


/-- Soundness of the `sieveMod5` leaf rule. -/
theorem checkLeaf_sieveMod5_sound {p e : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.sieveMod5 p e) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true, beq_iff_eq] at hleaf
  rcases hleaf with ⟨hhas, hmod5⟩
  unfold BranchCtx.hasExactVal at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
  simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
  rcases hpe with ⟨rfl, rfl⟩
  rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
  have hbad : sigma (p' ^ (2 * e')) % 5 = 0 := by
    rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
    exact hmod5
  exact rust_sieve_soundness_mod_5 h_qpn hp_prime hbad hexact


/-- Soundness of the `touchardMod24` leaf rule. -/
theorem checkLeaf_touchardMod24_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .touchardMod24 ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hreach := reachability_soundness h_qpn
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hleaf
    simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
      Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
    let r := sigma (N / ctx.prefixProd) % 24
    have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
    have hbad := hleaf r hr_lt
    have hmod_eq : sigma N % 24 = (ctx.sigmaPrefix * r) % 24 := by
      rw [hsigma_mul, Nat.mul_mod]
      simp [r]
    rw [hmod_eq] at hreach
    rcases hreach with h3 | h19
    · exact hbad.1 h3
    · exact hbad.2 h19
  | some z =>
    rw [hfs] at hleaf
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq] at hleaf
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    have hdiv_eq : N / ctx.prefixProd = z * z := by
      rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
    rw [hdiv_eq] at hsigma_mul
    by_cases hz1 : z = 1
    · subst hz1
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hleaf
      have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
      rw [hs1, Nat.mul_one] at hsigma_mul
      rw [hsigma_mul] at hreach
      rcases hreach with h3 | h19
      · exact hleaf.1 h3
      · exact hleaf.2 h19
    · have hz_beq : (z == 1) = false := by simp [hz1]
      simp only [hz_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hleaf
      have hz_pos : 0 < z * z := by
        by_contra h0
        have : z * z = 0 := by omega
        rw [this, Nat.mul_zero] at hNz
        have := h_qpn.1
        omega
      rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
      rcases hreach with h3 | h19
      · exact hleaf.1 h3
      · exact hleaf.2 h19


/-- Soundness of the `touchardMod72` leaf rule. -/
theorem checkLeaf_touchardMod72_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .touchardMod72 ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hreach := reachability_soundness h_qpn
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  dsimp only [checkLeaf] at hleaf
  rw [cond_eq_ite] at hleaf
  split at hleaf
  · rename_i hdiv3
    have h3_dvd : 3 ∣ N := by
      unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv3
      simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv3
      rcases hdiv3 with ⟨⟨p3, e3⟩, hm3, rfl⟩ | ⟨⟨p3, k3⟩, hm3, rfl⟩
      · rcases hctx.exact_valid 3 e3 hm3 with ⟨_, _, he3, hex3⟩
        exact dvd_trans (dvd_pow_self 3 (by omega)) hex3.1
      · rcases hctx.higher_valid 3 k3 hm3 with ⟨_, hk3, hd3, _⟩
        exact dvd_trans (dvd_pow_self 3 (by omega)) hd3
    have h9_dvd : 9 ∣ N := by
      have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
      have h3m : 3 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (by rw [← hm_sq]; exact h3_dvd)
      rcases h3m with ⟨k, rfl⟩
      rw [hm_sq]
      exact ⟨k ^ 2, by ring⟩
    have hmod9 : sigma N % 9 = 1 := UALBF.QPN.Obstruction.qpn_mod_9_eq_1 h_qpn h9_dvd
    have hmod72 : sigma N % 72 = 19 := by omega
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
        Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
      let r := sigma (N / ctx.prefixProd) % 72
      have hr_lt : r < 72 := Nat.mod_lt _ (by decide)
      have hbad := hleaf r hr_lt
      have hmod_eq : sigma N % 72 = (ctx.sigmaPrefix * r) % 72 := by
        rw [hsigma_mul, Nat.mul_mod]
        simp [r]
      rw [hmod_eq] at hmod72
      exact hbad hmod72
    | some z =>
      rw [hfs] at hleaf
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      rw [hdiv_eq] at hsigma_mul
      by_cases hz1 : z = 1
      · subst hz1
        simp only [beq_self_eq_true, ↓reduceIte] at hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [← hsigma_mul] at hleaf
        exact hleaf hmod72
      · have hz_beq : (z == 1) = false := by simp [hz1]
        simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
        exact hleaf hmod72
  · rw [cond_eq_ite] at hleaf
    split at hleaf
    · rename_i hex3
      have hnot3 : ¬ (3 ∣ N) := by
        simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at hex3
        rcases hex3 with ⟨p, hpmem, rfl⟩
        exact hctx.excluded_not_dvd 3 hpmem
      have hmod24_3 : sigma N % 24 = 3 := by
        have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
        have hnot3m : ¬ (3 ∣ m) := by
          intro h3m
          apply hnot3
          rw [hm_sq]
          exact dvd_pow h3m (by decide)
        have hm_mod3 : m % 3 = 1 ∨ m % 3 = 2 := by
          have : m % 3 ≠ 0 := fun h0 => hnot3m (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hsigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
        have hm2 : (m ^ 2) % 3 = 1 := by
          rw [sq, Nat.mul_mod]
          rcases hm_mod3 with h1 | h2
          · simp [h1]
          · simp [h2]
        have hmod3 : sigma N % 3 = 0 := by omega
        omega
      cases hfs : ctx.fixedSuffix with
      | none =>
        rw [hfs] at hleaf
        simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
          Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        let r := sigma (N / ctx.prefixProd) % 24
        have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
        have hbad := hleaf r hr_lt
        have hmod_eq : sigma N % 24 = (ctx.sigmaPrefix * r) % 24 := by
          rw [hsigma_mul, Nat.mul_mod]
          simp [r]
        rw [hmod_eq] at hmod24_3
        exact hbad hmod24_3
      | some z =>
        rw [hfs] at hleaf
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hleaf
        have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
        have hdiv_eq : N / ctx.prefixProd = z * z := by
          rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [hdiv_eq] at hsigma_mul
        by_cases hz1 : z = 1
        · subst hz1
          simp only [beq_self_eq_true, ↓reduceIte] at hleaf
          have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
          rw [hs1, Nat.mul_one] at hsigma_mul
          rw [← hsigma_mul] at hleaf
          exact hleaf hmod24_3
        · have hz_beq : (z == 1) = false := by simp [hz1]
          simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
          have hz_pos : 0 < z * z := by
            by_contra h0
            have : z * z = 0 := by omega
            rw [this, Nat.mul_zero] at hNz
            have := h_qpn.1
            omega
          rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
          exact hleaf hmod24_3
    · cases hfs : ctx.fixedSuffix with
      | none =>
        rw [hfs] at hleaf
        simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
          Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        let r := sigma (N / ctx.prefixProd) % 24
        have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
        have hbad := hleaf r hr_lt
        have hmod_eq : sigma N % 24 = (ctx.sigmaPrefix * r) % 24 := by
          rw [hsigma_mul, Nat.mul_mod]
          simp [r]
        rw [hmod_eq] at hreach
        rcases hreach with h3 | h19
        · exact hbad.1 h3
        · exact hbad.2 h19
      | some z =>
        rw [hfs] at hleaf
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
          Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
        have hdiv_eq : N / ctx.prefixProd = z * z := by
          rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [hdiv_eq] at hsigma_mul
        by_cases hz1 : z = 1
        · subst hz1
          simp only [beq_self_eq_true, ↓reduceIte] at hleaf
          have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
          rw [hs1, Nat.mul_one] at hsigma_mul
          rw [← hsigma_mul] at hleaf
          rcases hreach with h3 | h19
          · exact hleaf.1 h3
          · exact hleaf.2 h19
        · have hz_beq : (z == 1) = false := by simp [hz1]
          simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
          have hz_pos : 0 < z * z := by
            by_contra h0
            have : z * z = 0 := by omega
            rw [this, Nat.mul_zero] at hNz
            have := h_qpn.1
            omega
          rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
          rcases hreach with h3 | h19
          · exact hleaf.1 h3
          · exact hleaf.2 h19


/-- Soundness of the `mod5Reachability` leaf rule. -/
theorem checkLeaf_mod5Reachability_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .mod5Reachability ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  have htarget : isTargetMod5 (ctx.primeDivides 5) (sigma N % 5) = true := by
    unfold isTargetMod5
    rw [cond_eq_ite]
    split
    · rename_i hdiv5
      have h5_dvd : 5 ∣ N := by
        unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv5
        simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv5
        rcases hdiv5 with ⟨⟨p5, e5⟩, hm5, rfl⟩ | ⟨⟨p5, k5⟩, hm5, rfl⟩
        · rcases hctx.exact_valid 5 e5 hm5 with ⟨_, _, he5, hex5⟩
          exact dvd_trans (dvd_pow_self 5 (by omega)) hex5.1
        · rcases hctx.higher_valid 5 k5 hm5 with ⟨_, hk5, hd5, _⟩
          exact dvd_trans (dvd_pow_self 5 (by omega)) hd5
      have hmod5 : sigma N % 5 = 1 := UALBF.QPN.Obstruction.qpn_mod_5_eq_1 h_qpn h5_dvd
      simp [hmod5]
    · have ⟨hne0, hne2⟩ := UALBF.QPN.Obstruction.qpn_mod_5_neq h_qpn
      have hlt : sigma N % 5 < 5 := Nat.mod_lt _ (by decide)
      simp only [nat_beq_eq_beq, Bool.or_eq_true, beq_iff_eq]
      omega
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hleaf
    simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq,
      Bool.not_eq_true'] at hleaf
    let r := sigma (N / ctx.prefixProd) % 5
    have hr_lt : r < 5 := Nat.mod_lt _ (by decide)
    have hbad := hleaf r hr_lt
    have hmod_eq : sigma N % 5 = (ctx.sigmaPrefix * r) % 5 := by
      rw [hsigma_mul, Nat.mul_mod]
      simp [r]
    rw [hmod_eq] at htarget
    rw [hbad] at htarget
    exact Bool.false_ne_true htarget
  | some z =>
    rw [hfs] at hleaf
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true'] at hleaf
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    have hdiv_eq : N / ctx.prefixProd = z * z := by
      rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
    rw [hdiv_eq] at hsigma_mul
    by_cases hz1 : z = 1
    · subst hz1
      simp only [beq_self_eq_true, ↓reduceIte] at hleaf
      have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
      rw [hs1, Nat.mul_one] at hsigma_mul
      rw [← hsigma_mul] at hleaf
      rw [hleaf] at htarget
      exact Bool.false_ne_true htarget
    · have hz_beq : (z == 1) = false := by simp [hz1]
      simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
      have hz_pos : 0 < z * z := by
        by_contra h0
        have : z * z = 0 := by omega
        rw [this, Nat.mul_zero] at hNz
        have := h_qpn.1
        omega
      rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
      rw [hleaf] at htarget
      exact Bool.false_ne_true htarget


/-- Soundness of the `specialFactorParity` leaf rule. -/
theorem checkLeaf_specialFactorParity_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .specialFactorParity ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hodd_special : Odd (UALBF.QPN.PrasadSunitha.specialFactors N).card :=
    UALBF.QPN.PrasadSunitha.qpn_odd_special_factors h_qpn
  have hcount_eq_filter :
      countSpecialExact ctx.exactVals =
        (ctx.exactVals.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)).length := by
    have hfold : ∀ (xs : List (Nat × Nat)) (init : Nat),
        xs.foldl
          (fun acc pe =>
            cond (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1)
              (Nat.add acc 1) acc)
          init =
        init + (xs.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)).length := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons pe rest ih =>
        intro init
        rw [List.foldl_cons, List.filter_cons]
        have hcond :
            (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1) =
              (pe.1 % 4 == 1 && pe.2 % 2 == 1) := by
          simp [nat_beq_eq_beq, nat_mod_eq]
        rw [hcond]
        cases hpe : (pe.1 % 4 == 1 && pe.2 % 2 == 1)
        · simpa [cond_eq_ite] using ih init
        · rw [cond_eq_ite, if_pos rfl, if_pos rfl, nat_add_eq, ih (init + 1), List.length_cons]
          omega
    unfold countSpecialExact
    simpa using hfold ctx.exactVals 0
  have hcard_of_sub :
      (∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd) →
      (UALBF.QPN.PrasadSunitha.specialFactors N).card = countSpecialExact ctx.exactVals := by
    intro hsub
    let filt := ctx.exactVals.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)
    let ps := filt.map Prod.fst
    have hps_nodup : ps.Nodup :=
      hctx.exact_nodup.sublist ((List.filter_sublist).map Prod.fst)
    have hset_eq : UALBF.QPN.PrasadSunitha.specialFactors N = ps.toFinset := by
      ext q
      simp only [UALBF.QPN.PrasadSunitha.specialFactors, Finset.mem_filter,
        Nat.mem_primeFactors, List.mem_toFinset, ps, filt, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hq_prime, hq_dvd, hN_ne⟩, hq4, hfac⟩
        have hq_pref : q ∣ ctx.prefixProd := hsub q (by
          simp only [UALBF.QPN.PrasadSunitha.specialFactors, Finset.mem_filter,
            Nat.mem_primeFactors]
          exact ⟨⟨hq_prime, hq_dvd, hN_ne⟩, hq4, hfac⟩)
        rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he_mem⟩
        rcases hctx.exact_valid q e he_mem with ⟨_, _, _, hex⟩
        have hfac_eq : N.factorization q = 2 * e := by
          have hle : 2 * e ≤ N.factorization q :=
            (hq_prime.pow_dvd_iff_le_factorization hN_ne).mp hex.1
          have hlt : ¬ (2 * e + 1 ≤ N.factorization q) := fun h =>
            hex.2 ((hq_prime.pow_dvd_iff_le_factorization hN_ne).mpr h)
          omega
        refine ⟨(q, e), ⟨he_mem, hq4, by omega⟩, rfl⟩
      · rintro ⟨⟨p, e⟩, ⟨hmem, hp4, he2⟩, rfl⟩
        dsimp only at hp4 he2 ⊢
        rcases hctx.exact_valid p e hmem with ⟨hp_prime, _, he1, hex⟩
        have hN_ne : N ≠ 0 := by have := h_qpn.1; omega
        have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hex.1
        have hfac_eq : N.factorization p = 2 * e := by
          have hle : 2 * e ≤ N.factorization p :=
            (hp_prime.pow_dvd_iff_le_factorization hN_ne).mp hex.1
          have hlt : ¬ (2 * e + 1 ≤ N.factorization p) := fun h =>
            hex.2 ((hp_prime.pow_dvd_iff_le_factorization hN_ne).mpr h)
          omega
        exact ⟨⟨hp_prime, hp_dvd, hN_ne⟩, hp4, by omega⟩
    rw [hset_eq, List.toFinset_card_of_nodup hps_nodup, List.length_map, hcount_eq_filter]
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | some z =>
    rw [hfs] at hleaf
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq] at hleaf
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    by_cases hz1 : z = 1
    · subst hz1
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hleaf
      have hN_pref : N = ctx.prefixProd := by simpa using hNz
      have hsub : ∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd := by
        intro q hq
        rw [← hN_pref]
        exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
      have hcard := hcard_of_sub hsub
      rw [← hcard] at hleaf
      rcases hodd_special with ⟨k, hk⟩
      omega
    · have hz_beq : (z == 1) = false := by simp [hz1]
      simp only [hz_beq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hleaf
      have hz_pos : 0 < z * z := by
        by_contra h0
        have : z * z = 0 := by omega
        rw [this, Nat.mul_zero] at hNz
        have := h_qpn.1
        omega
      have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
        (Nat.mul_div_cancel' hctx.prefix_dvd).symm
      have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
        have hdiv_eq : N / ctx.prefixProd = z * z := by
          rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [hctx.prefix_sigma, ← hdiv_eq]
        conv_lhs => rw [hN_eq]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
      rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
      have hmod4 : sigma N % 4 = 3 := UALBF.QPN.Obstruction.qpn_mod_4_eq_3 h_qpn
      exact hleaf hmod4
  | none =>
    rw [hfs] at hleaf
    simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨hhi_no1, hno_fits⟩, heven⟩
    have hsub : ∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd := by
      intro q hq
      by_contra hnot_pref
      have hq_pf := (Finset.mem_filter.mp hq).1
      have hq4 : q % 4 = 1 := (Finset.mem_filter.mp hq).2.1
      have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_pf).1
      have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq_pf).2.1
      have hnot_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
        intro k hmem
        rw [List.all_eq_true] at hhi_no1
        have hbad := hhi_no1 (q, k) hmem
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hbad
        exact hbad hq4
      have hq_min : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd hnot_pref hnot_hi
      have hq_ge5 : 5 ≤ q := by
        have := hq_prime.two_le
        omega
      have hq1_spec : ∀ m, nextMod4Eq1 m % 4 = 1 ∧ ∀ x, m ≤ x → x % 4 = 1 → nextMod4Eq1 m ≤ x := by
        intro m
        unfold nextMod4Eq1
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, beq_iff_eq]
        split
        · exact ⟨by omega, fun x _ _ => by omega⟩
        · split
          · exact ⟨by omega, fun x _ _ => by omega⟩
          · split
            · exact ⟨by omega, fun x _ _ => by omega⟩
            · exact ⟨by omega, fun x _ _ => by omega⟩
      have hq1_le : nextMod4Eq1 (max 5 ctx.minPrime) ≤ q :=
        (hq1_spec (max 5 ctx.minPrime)).2 q (Nat.max_le.mpr ⟨hq_ge5, hq_min⟩) hq4
      have hq1_mod4 : nextMod4Eq1 (max 5 ctx.minPrime) % 4 = 1 :=
        (hq1_spec (max 5 ctx.minPrime)).1
      have hforced_q2 : ctx.forcedDiv * (q * q) ≤ N := by
        have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
        have hqm : q ∣ m := Nat.Prime.dvd_of_dvd_pow hq_prime (by rw [← hm_sq]; exact hq_dvd)
        have hq2_dvd : q * q ∣ N := by
          rcases hqm with ⟨k, rfl⟩
          rw [hm_sq]
          exact ⟨k * k, by ring⟩
        have hcop_pref : ctx.prefixProd.Coprime (q * q) := by
          have h1 : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hnot_pref).symm
          exact h1.mul_right h1
        have hcop_hi : (higherDivProd ctx.higherDivs).Coprime (q * q) := by
          have hq_not_map : q ∉ ctx.higherDivs.map Prod.fst := by
            intro hm
            rw [List.mem_map] at hm
            rcases hm with ⟨⟨p', k'⟩, hpk, rfl⟩
            exact hnot_hi k' hpk
          have h1 : q.Coprime (higherDivProd ctx.higherDivs) :=
            higherDivProd_coprime_prime hq_prime ctx.higherDivs
              (fun p k hm => (hctx.higher_valid p k hm).1) hq_not_map
          exact h1.symm.mul_right h1.symm
        have hcop_forced : ctx.forcedDiv.Coprime (q * q) := by
          unfold BranchCtx.forcedDiv
          exact hcop_pref.mul_left hcop_hi
        have hmul_dvd : ctx.forcedDiv * (q * q) ∣ N :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_forced (forcedDiv_dvd hctx) hq2_dvd
        exact Nat.le_of_dvd h_qpn.1 hmul_dvd
      have haux_contra : ∀ (fuel q0 : Nat),
          noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv q0 fuel = true →
          q0 % 4 = 1 → q0 ≤ q → False := by
        intro fuel
        induction fuel with
        | zero =>
          intro q0 h0 _ hq0_le
          unfold noMod4Eq1PrimeFitsAux at h0
          simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at h0
          have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le hq0_le)
          omega
        | succ fuel' ih =>
          intro q0 hs hq0_4 hq0_le
          unfold noMod4Eq1PrimeFitsAux at hs
          rw [cond_eq_ite] at hs
          split at hs
          · rename_i hlt
            simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at hlt
            have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le hq0_le)
            omega
          · rw [cond_eq_ite] at hs
            split at hs
            · exact Bool.false_ne_true hs
            · rename_i hnot_cand
              have hne : q0 ≠ q := by
                intro heq
                subst heq
                apply hnot_cand
                have hp_b : isPrimeBool q0 = true := isPrimeBool_complete hq_prime
                have hnot_ex : ctx.hasExactPrime q0 = false := by
                  cases h : ctx.hasExactPrime q0
                  · rfl
                  · exfalso
                    unfold BranchCtx.hasExactPrime at h
                    simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                    rcases h with ⟨⟨p', e'⟩, hmem, rfl⟩
                    exact hnot_pref ((hctx.prefix_prime_dvd p' hq_prime).mpr ⟨e', hmem⟩)
                have hnot_excl : ctx.excluded.any (fun r => Nat.beq r q0) = false := by
                  cases h : ctx.excluded.any (fun r => Nat.beq r q0)
                  · rfl
                  · exfalso
                    simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                    rcases h with ⟨r, hrmem, rfl⟩
                    exact hctx.excluded_not_dvd r hrmem hq_dvd
                rw [hp_b, hnot_ex, hnot_excl]
                rfl
              exact ih (q0 + 4) hs (by omega) (by omega)
      exact haux_contra 64 (nextMod4Eq1 (max 5 ctx.minPrime)) hno_fits hq1_mod4 hq1_le
    have hcard := hcard_of_sub hsub
    rw [← hcard] at heven
    rcases hodd_special with ⟨k, hk⟩
    omega


/-- Soundness of the `mod8ExpBound` leaf rule. -/
theorem checkLeaf_mod8ExpBound_sound {p e : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.mod8ExpBound p e) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hleaf
  rcases hleaf with ⟨hhas, hcond⟩
  unfold BranchCtx.hasExactVal at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
  simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
  rcases hpe with ⟨rfl, rfl⟩
  rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, he1, hexact⟩
  have hp_dvd : p' ∣ N := dvd_trans (dvd_pow_self p' (by omega)) hexact.1
  have hp_pf : p' ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, Nat.ne_of_gt h_qpn.1⟩
  have hfac_eq : N.factorization p' = 2 * e' := by
    have hge : 2 * e' ≤ N.factorization p' :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hexact.1
    have hlt : ¬ (2 * e' + 1 ≤ N.factorization p') := by
      intro hle
      exact hexact.2 ((hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
    omega
  rcases hcond with (⟨hmod3, hne4⟩ | ⟨⟨hmod5, hne0⟩, hne6⟩) | ⟨⟨hmod1, hne0⟩, hne2⟩
  · have h4 := qpn_exp_mod8_3 h_qpn hp_pf hmod3
    rw [hfac_eq] at h4
    exact hne4 h4
  · have h8 := qpn_exp_mod8_5 h_qpn hp_pf hmod5
    rw [hfac_eq] at h8
    rcases h8 with h0 | h6
    · exact hne0 h0
    · exact hne6 h6
  · have h8 := qpn_exp_mod8_1 h_qpn hp_pf hmod1
    rw [hfac_eq] at h8
    rcases h8 with h0 | h2
    · exact hne0 h0
    · exact hne2 h2


/-- Soundness of the `suffixCongruence` leaf rule. -/
theorem checkLeaf_suffixCongruence_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .suffixCongruence ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hleaf
    simp at hleaf
  | some z =>
    rw [hfs] at hleaf
    simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, nat_mul_eq,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
    rcases hleaf with ⟨hsp_pos, hmod_ne⟩
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    have hz_pos : 0 < z * z := by
      by_contra h0
      have : z * z = 0 := by omega
      rw [this, Nat.mul_zero] at hNz
      have := h_qpn.1
      omega
    have hdiv_eq : N / ctx.prefixProd = z * z := by
      rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
    have hcop : ctx.prefixProd.Coprime (z * z) := by
      rw [← hdiv_eq]
      exact hctx.prefix_coprime
    let b : UALBF.Bipartition :=
      { N := N, N_L := ctx.prefixProd, N_R := z * z,
        h_mul := hNz, h_pos := ⟨hctx.prefix_pos, hz_pos⟩, h_coprime := hcop }
    have hne : (b.N_R : ZMod (sigma b.N_L)) * (2 * b.N_L : ZMod (sigma b.N_L)) ≠ -1 := by
      have hsp_eq : sigma b.N_L = ctx.sigmaPrefix := hctx.prefix_sigma.symm
      rw [hsp_eq]
      have hcast : (2 * b.N_L : ZMod ctx.sigmaPrefix) = ((2 * ctx.prefixProd : Nat) : ZMod ctx.sigmaPrefix) := by
        push_cast
        rfl
      rw [hcast]
      exact zmod_mul_ne_neg_one_of_mod_ne_zero hsp_pos hmod_ne
    exact no_solution_no_qpn b hne h_qpn


/-- Soundness of the `directCheck` leaf rule. -/
theorem checkLeaf_directCheck_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .directCheck ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hleaf
    simp at hleaf
  | some z =>
    rw [hfs] at hleaf
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    have hdiv_eq : N / ctx.prefixProd = z * z := by
      rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
    have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
      rw [hctx.prefix_sigma, ← hdiv_eq]
      have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
        (Nat.mul_div_cancel' hctx.prefix_dvd).symm
      conv_lhs => rw [hN_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
    by_cases hz1 : z = 1
    · subst hz1
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mul_eq, nat_add_eq, beq_self_eq_true,
        ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
      have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
      rw [hs1, Nat.mul_one] at hsigma_mul
      rw [← hsigma_mul, ← hNz] at hleaf
      exact hleaf h_qpn.2
    · have hz_beq : (z == 1) = false := by simp [hz1]
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mul_eq, nat_add_eq, hz_beq,
        Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
      have hz_pos : 0 < z * z := by
        by_contra h0
        have : z * z = 0 := by omega
        rw [this, Nat.mul_zero] at hNz
        have := h_qpn.1
        omega
      rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul, ← hNz] at hleaf
      exact hleaf h_qpn.2


/-- Soundness of the `prefixSigmaCoprime` leaf rule. -/
theorem checkLeaf_prefixSigmaCoprime_sound {d : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.prefixSigmaCoprime d) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hleaf
  rcases hleaf with ⟨⟨hd_gt1, hd_pref⟩, hd_sig⟩
  have hd_dvd_pref : d ∣ ctx.prefixProd := Nat.dvd_of_mod_eq_zero hd_pref
  have hd_dvd_sig : d ∣ ctx.sigmaPrefix := Nat.dvd_of_mod_eq_zero hd_sig
  have hd_dvd_N : d ∣ N := dvd_trans hd_dvd_pref hctx.prefix_dvd
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  have hd_dvd_sigmaN : d ∣ sigma N := by
    rw [hsigma_mul]
    exact dvd_mul_of_dvd_left hd_dvd_sig _
  have hd_dvd_2N : d ∣ 2 * N := dvd_mul_of_dvd_right hd_dvd_N 2
  have hd_dvd_2N1 : d ∣ 2 * N + 1 := by rw [← h_qpn.2]; exact hd_dvd_sigmaN
  have hd_dvd_1 : d ∣ 1 := (Nat.dvd_add_right hd_dvd_2N).mp hd_dvd_2N1
  have hd_le_1 : d ≤ 1 := Nat.le_of_dvd (by decide) hd_dvd_1
  omega


end UALBF.Certificate.Soundness
