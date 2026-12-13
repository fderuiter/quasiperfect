import Mathlib.Data.ZMod.Basic
import UALBF.QPN.Obstruction
import UALBF.QPN.PrasadSunitha
import UALBF.QPN.Valuation
import UALBF.Engine.SearchMonad
import UALBF.Engine.SieveSoundness
import UALBF.Engine.TouchardBridge
import UALBF.Engine.Bipartition
import UALBF.Certificate.WitnessSoundness
import UALBF.Certificate.Soundness.Context

/-!
# Certificate Soundness: Modular & Local Leaf Refutation Rules

Individual soundness lemmas for `targetBound`, `sieveMod8`, `sieveMod3`,
`sieveMod5`, `touchardMod24`, `touchardMod72`, `mod5Reachability`,
`specialFactorParity`, `mod16Conservation`, `mod8ExpBound`,
`suffixCongruence`, `directCheck`, and `prefixSigmaCoprime`.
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
      sigma_mod24 := 0, sigma_mod72 := 0, sigma_mod5 := 0, sigma_chi16 := 0 }
  have hgt : bound < N := ruleA_safe s bound N hleaf (forcedDiv_dvd hctx) h_qpn.1
  omega


/-- Soundness of the `sieveMod8` leaf rule. -/
theorem checkLeaf_sieveMod8_sound {p e q : Nat} {qCert : Option PrimalityCert} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.sieveMod8 p e q qCert) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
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
  have hq_prime : q.Prime := WitnessSoundness.isPrimeWithWitness_sound q qCert hq_prime_b
  have hq_dvd : q ∣ sigma (p' ^ (2 * e')) := by
    rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
    exact Nat.dvd_of_mod_eq_zero hdiv_mod
  exact rust_sieve_soundness h_qpn hp_prime hq_prime hq_ne2 hq_mod hq_dvd hexact


/-- Soundness of the `sieveMod3` leaf rule. -/
theorem checkLeaf_sieveMod3_sound {p e : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.sieveMod3 p e) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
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
    (_hN_le : N ≤ bound)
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
theorem checkLeaf_touchardMod24_sound {zWitness : Option FactorizationWitness} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.touchardMod24 zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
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
  have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
    cases k with
    | zero => rfl
    | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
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
    dsimp only at hleaf
    cases hsig : sigmaSquareWithWitness z zWitness with
    | none =>
      rw [hsig] at hleaf
      simp at hleaf
    | some sigZ2 =>
      rw [hsig] at hleaf
      simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      rw [hdiv_eq] at hsigma_mul
      have hsig_eq : sigZ2 = sigma (z * z) :=
        WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
      rw [hsig_eq, ← hsigma_mul] at hleaf
      rcases hreach with h3 | h19
      · exact hleaf.1 h3
      · exact hleaf.2 h19


/-- Soundness of the `touchardMod72` leaf rule. -/
theorem checkLeaf_touchardMod72_sound {zWitness : Option FactorizationWitness} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.touchardMod72 zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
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
  have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
    cases k with
    | zero => rfl
    | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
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
      dsimp only at hleaf
      cases hsig : sigmaSquareWithWitness z zWitness with
      | none =>
        rw [hsig] at hleaf
        simp at hleaf
      | some sigZ2 =>
        rw [hsig] at hleaf
        simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hleaf
        have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
        have hdiv_eq : N / ctx.prefixProd = z * z := by
          rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [hdiv_eq] at hsigma_mul
        have hsig_eq : sigZ2 = sigma (z * z) :=
          WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
        rw [hsig_eq, ← hsigma_mul] at hleaf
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
        dsimp only at hleaf
        cases hsig : sigmaSquareWithWitness z zWitness with
        | none =>
          rw [hsig] at hleaf
          simp at hleaf
        | some sigZ2 =>
          rw [hsig] at hleaf
          simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hleaf
          have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hdiv_eq] at hsigma_mul
          have hsig_eq : sigZ2 = sigma (z * z) :=
            WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
          rw [hsig_eq, ← hsigma_mul] at hleaf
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
        dsimp only at hleaf
        cases hsig : sigmaSquareWithWitness z zWitness with
        | none =>
          rw [hsig] at hleaf
          simp at hleaf
        | some sigZ2 =>
          rw [hsig] at hleaf
          simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
            Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
          have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hdiv_eq] at hsigma_mul
          have hsig_eq : sigZ2 = sigma (z * z) :=
            WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
          rw [hsig_eq, ← hsigma_mul] at hleaf
          rcases hreach with h3 | h19
          · exact hleaf.1 h3
          · exact hleaf.2 h19


/-- Soundness of the `mod5Reachability` leaf rule. -/
theorem checkLeaf_mod5Reachability_sound {zWitness : Option FactorizationWitness} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.mod5Reachability zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
    cases k with
    | zero => rfl
    | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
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
    dsimp only at hleaf
    cases hsig : sigmaSquareWithWitness z zWitness with
    | none =>
      rw [hsig] at hleaf
      simp at hleaf
    | some sigZ2 =>
      rw [hsig] at hleaf
      simp only [nat_mod_eq, nat_mul_eq, Bool.not_eq_true'] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      rw [hdiv_eq] at hsigma_mul
      have hsig_eq : sigZ2 = sigma (z * z) :=
        WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
      rw [hsig_eq, ← hsigma_mul] at hleaf
      rw [hleaf] at htarget
      exact Bool.false_ne_true htarget


/-- Soundness of the `specialFactorParity` leaf rule. -/
theorem checkLeaf_specialFactorParity_sound {zWitness : Option FactorizationWitness} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.specialFactorParity zWitness) ctx bound = true)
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
      simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
      cases hsig : sigmaSquareWithWitness z zWitness with
      | none =>
        rw [hsig] at hleaf
        simp at hleaf
      | some sigZ2 =>
        rw [hsig] at hleaf
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
          cases k with
          | zero => rfl
          | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hctx.prefix_sigma, ← hdiv_eq]
          conv_lhs => rw [hN_eq]
          unfold sigma
          exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
        have hsig_eq : sigZ2 = sigma (z * z) :=
          WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
        rw [hsig_eq, ← hsigma_mul] at hleaf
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


/-- Soundness of the `mod16Conservation` leaf rule. -/
theorem checkLeaf_mod16Conservation_sound {zWitness : Option FactorizationWitness} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.mod16Conservation zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have h16 : sigma N % 16 = 3 := UALBF.QPN.Obstruction.qpn_mod_16_eq_3 h_qpn
  have hcons :
      (∑ p ∈ N.primeFactors,
        UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 4 = 1 :=
    UALBF.QPN.PrasadSunitha.qpn_mod16_conservation h_qpn
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | some z =>
    rw [hfs] at hleaf
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq] at hleaf
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    by_cases hz1 : z = 1
    · subst hz1
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
      have hN_pref : N = ctx.prefixProd := by simpa using hNz
      have hsig_eq : sigma N = ctx.sigmaPrefix := by rw [hN_pref, ← hctx.prefix_sigma]
      rw [← hsig_eq] at hleaf
      exact hleaf h16
    · have hz_beq : (z == 1) = false := by simp [hz1]
      simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
      cases hsig : sigmaSquareWithWitness z zWitness with
      | none =>
        rw [hsig] at hleaf
        simp at hleaf
      | some sigZ2 =>
        rw [hsig] at hleaf
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
          cases k with
          | zero => rfl
          | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hctx.prefix_sigma, ← hdiv_eq]
          conv_lhs => rw [hN_eq]
          unfold sigma
          exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
        have hsig_eq : sigZ2 = sigma (z * z) :=
          WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
        rw [hsig_eq, ← hsigma_mul] at hleaf
        exact hleaf h16
  | none =>
    rw [hfs] at hleaf
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨hpref_ne3, ⟨hhi_empty, hno_odd⟩ | ⟨⟨hpref_mod4, hhi_no1⟩, hno_fits⟩⟩
    · have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
      have hN_eq_pref : N = ctx.prefixProd := by
        have hN_div : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hquot_pos : 0 < N / ctx.prefixProd :=
          Nat.div_pos (Nat.le_of_dvd h_qpn.1 hctx.prefix_dvd) hctx.prefix_pos
        by_contra hne
        have hquot_ne1 : N / ctx.prefixProd ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hN_div
          exact hne hN_div
        obtain ⟨q, hq_prime, hq_dvd_quot⟩ := Nat.exists_prime_and_dvd hquot_ne1
        have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd hctx.prefix_dvd)
        have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
          intro hq_pref
          have hq_dvd_gcd : q ∣ ctx.prefixProd.gcd (N / ctx.prefixProd) :=
            Nat.dvd_gcd hq_pref hq_dvd_quot
          rw [hctx.prefix_coprime.gcd_eq_one] at hq_dvd_gcd
          have := Nat.le_of_dvd (by decide) hq_dvd_gcd
          have := hq_prime.two_le
          omega
        have hnot_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by rw [hhi_nil]; intro k; simp
        have hq_min : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd_N hq_not_pref hnot_hi
        have hq_odd : q % 2 = 1 := by
          have ⟨hodd, _⟩ := qpn_is_odd_square h_qpn
          have hq_ne2 : q ≠ 2 := by
            intro h2; subst h2
            rcases hodd with ⟨k, hk⟩; rcases hq_dvd_N with ⟨j, hj⟩; omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
        have hnext_spec : ∀ m, nextOdd m % 2 = 1 ∧ ∀ x, m ≤ x → x % 2 = 1 → nextOdd m ≤ x := by
          intro m
          unfold nextOdd
          simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, beq_iff_eq]
          split <;> exact ⟨by omega, fun x _ _ => by omega⟩
        have hq0_le : nextOdd (max 3 ctx.minPrime) ≤ q :=
          (hnext_spec (max 3 ctx.minPrime)).2 q (Nat.max_le.mpr ⟨hq_ge3, hq_min⟩) hq_odd
        have hq0_odd : nextOdd (max 3 ctx.minPrime) % 2 = 1 :=
          (hnext_spec (max 3 ctx.minPrime)).1
        have hforced_q2 : ctx.forcedDiv * (q * q) ≤ N := by
          have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
          have hqm : q ∣ m := Nat.Prime.dvd_of_dvd_pow hq_prime (by rw [← hm_sq]; exact hq_dvd_N)
          have hq2_dvd : q * q ∣ N := by
            rcases hqm with ⟨k, rfl⟩
            rw [hm_sq]
            exact ⟨k * k, by ring⟩
          have hcop_pref : ctx.prefixProd.Coprime (q * q) := by
            have h1 : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_not_pref).symm
            exact h1.mul_right h1
          have hcop_forced : ctx.forcedDiv.Coprime (q * q) := by
            unfold BranchCtx.forcedDiv
            rw [hhi_nil]
            simpa [higherDivProd] using hcop_pref
          have hmul_dvd : ctx.forcedDiv * (q * q) ∣ N :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_forced (forcedDiv_dvd hctx) hq2_dvd
          exact Nat.le_of_dvd h_qpn.1 hmul_dvd
        have haux_contra : ∀ (fuel q0 : Nat),
            noOddPrimeFitsAux ctx bound ctx.forcedDiv q0 fuel = true →
            q0 % 2 = 1 → q0 ≤ q → False := by
          intro fuel
          induction fuel with
          | zero =>
            intro q0 h0 _ hq0_le'
            unfold noOddPrimeFitsAux at h0
            simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at h0
            have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le' hq0_le')
            omega
          | succ fuel' ih =>
            intro q0 hs hq0_2 hq0_le'
            unfold noOddPrimeFitsAux at hs
            rw [cond_eq_ite] at hs
            split at hs
            · rename_i hlt
              simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at hlt
              have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le' hq0_le')
              omega
            · rw [cond_eq_ite] at hs
              split at hs
              · exact Bool.false_ne_true hs
              · rename_i hnot_cand
                have hne' : q0 ≠ q := by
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
                      exact hq_not_pref ((hctx.prefix_prime_dvd p' hq_prime).mpr ⟨e', hmem⟩)
                  have hnot_excl : ctx.excluded.any (fun r => Nat.beq r q0) = false := by
                    cases h : ctx.excluded.any (fun r => Nat.beq r q0)
                    · rfl
                    · exfalso
                      simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                      rcases h with ⟨r, hrmem, rfl⟩
                      exact hctx.excluded_not_dvd r hrmem hq_dvd_N
                  rw [hp_b, hnot_ex, hnot_excl]
                  rfl
                exact ih (q0 + 2) hs (by omega) (by omega)
        exact haux_contra 64 (nextOdd (max 3 ctx.minPrime)) hno_odd hq0_odd hq0_le
      have hsig_eq : sigma N = ctx.sigmaPrefix := by rw [hN_eq_pref, ← hctx.prefix_sigma]
      rw [← hsig_eq] at hpref_ne3
      exact hpref_ne3 h16
    · have hno_mod4_1_suffix : ∀ q ∈ (N / ctx.prefixProd).primeFactors, q % 4 ≠ 1 := by
        intro q hq hq4
        have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq).1
        have hq_dvd_quot : q ∣ N / ctx.prefixProd := (Nat.mem_primeFactors.mp hq).2.1
        have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd hctx.prefix_dvd)
        have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
          intro hq_pref
          have hq_dvd_gcd : q ∣ ctx.prefixProd.gcd (N / ctx.prefixProd) :=
            Nat.dvd_gcd hq_pref hq_dvd_quot
          rw [hctx.prefix_coprime.gcd_eq_one] at hq_dvd_gcd
          have := Nat.le_of_dvd (by decide) hq_dvd_gcd
          have := hq_prime.two_le
          omega
        have hnot_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
          intro k hmem
          rw [List.all_eq_true] at hhi_no1
          have hbad := hhi_no1 (q, k) hmem
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hbad
          exact hbad hq4
        have hq_min : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd_N hq_not_pref hnot_hi
        have hq_ge5 : 5 ≤ q := by have := hq_prime.two_le; omega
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
          have hqm : q ∣ m := Nat.Prime.dvd_of_dvd_pow hq_prime (by rw [← hm_sq]; exact hq_dvd_N)
          have hq2_dvd : q * q ∣ N := by
            rcases hqm with ⟨k, rfl⟩
            rw [hm_sq]
            exact ⟨k * k, by ring⟩
          have hcop_pref : ctx.prefixProd.Coprime (q * q) := by
            have h1 : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_not_pref).symm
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
                      exact hq_not_pref ((hctx.prefix_prime_dvd p' hq_prime).mpr ⟨e', hmem⟩)
                  have hnot_excl : ctx.excluded.any (fun r => Nat.beq r q0) = false := by
                    cases h : ctx.excluded.any (fun r => Nat.beq r q0)
                    · rfl
                    · exfalso
                      simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                      rcases h with ⟨r, hrmem, rfl⟩
                      exact hctx.excluded_not_dvd r hrmem hq_dvd_N
                  rw [hp_b, hnot_ex, hnot_excl]
                  rfl
                exact ih (q0 + 4) hs (by omega) (by omega)
        exact haux_contra 64 (nextMod4Eq1 (max 5 ctx.minPrime)) hno_fits hq1_mod4 hq1_le
      have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
        (Nat.mul_div_cancel' hctx.prefix_dvd).symm
      have hquot_ne0 : N / ctx.prefixProd ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd h_qpn.1 hctx.prefix_dvd) hctx.prefix_pos
        omega
      have hpf_union :
          N.primeFactors = ctx.prefixProd.primeFactors ∪ (N / ctx.prefixProd).primeFactors := by
        conv_lhs => rw [hN_eq]
        exact Nat.primeFactors_mul hctx.prefix_pos.ne' hquot_ne0
      have hpf_disj : Disjoint ctx.prefixProd.primeFactors (N / ctx.prefixProd).primeFactors :=
        hctx.prefix_coprime.disjoint_primeFactors
      have hsum_split :
          ∑ p ∈ N.primeFactors,
            UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p))) =
          (∑ p ∈ ctx.prefixProd.primeFactors,
            UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) +
          (∑ p ∈ (N / ctx.prefixProd).primeFactors,
            UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) := by
        rw [hpf_union, Finset.sum_union hpf_disj]
      have hpref_sub : ctx.prefixProd.primeFactors ⊆ N.primeFactors := by
        rw [hpf_union]; exact Finset.subset_union_left
      have hsuff_sub : (N / ctx.prefixProd).primeFactors ⊆ N.primeFactors := by
        rw [hpf_union]; exact Finset.subset_union_right
      have hpref_sigma_prod :
          ctx.sigmaPrefix =
            ∏ p ∈ ctx.prefixProd.primeFactors, sigma (p ^ (N.factorization p)) := by
        have hfac_eq : ∀ p ∈ ctx.prefixProd.primeFactors,
            N.factorization p = ctx.prefixProd.factorization p := by
          intro p hp
          have hnot_q : p ∉ (N / ctx.prefixProd).primeFactors :=
            Finset.disjoint_left.mp hpf_disj hp
          have hq0 : (N / ctx.prefixProd).factorization p = 0 :=
            Finsupp.notMem_support_iff.mp hnot_q
          conv_lhs => rw [hN_eq]
          rw [Nat.factorization_mul hctx.prefix_pos.ne' hquot_ne0, Finsupp.add_apply, hq0, add_zero]
        rw [hctx.prefix_sigma]
        have hprod := UALBF.QPN.HagisCohen.sigma_prodPow
          (N := ctx.prefixProd) (T := ctx.prefixProd.primeFactors) Finset.Subset.rfl
        rw [UALBF.QPN.HagisCohen.prodPow_full hctx.prefix_pos.ne'] at hprod
        rw [hprod]
        exact Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      have hpref_chi_eq :
          UALBF.Pure.Arithmetic.chi16 ctx.sigmaPrefix =
            (∑ p ∈ ctx.prefixProd.primeFactors,
              UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 4 := by
        rw [hpref_sigma_prod]
        exact UALBF.Pure.Arithmetic.prod_mod_16_of_mod_8 ctx.prefixProd.primeFactors
          (fun p => sigma (p ^ (N.factorization p)))
          (fun p hp => UALBF.QPN.Valuation.qpn_sigma_pp_mod_8 h_qpn (hpref_sub hp))
      have hpref_chi_even :
          (∑ p ∈ ctx.prefixProd.primeFactors,
            UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 2 = 0 := by
        have hmod16 : ctx.sigmaPrefix % 16 = 1 ∨ ctx.sigmaPrefix % 16 = 5 ∨
            ctx.sigmaPrefix % 16 = 9 ∨ ctx.sigmaPrefix % 16 = 13 := by omega
        have hchi_even : UALBF.Pure.Arithmetic.chi16 ctx.sigmaPrefix % 2 = 0 := by
          unfold UALBF.Pure.Arithmetic.chi16
          rcases hmod16 with h | h | h | h <;> simp [h]
        omega
      have hsuff_chi_even :
          (∑ p ∈ (N / ctx.prefixProd).primeFactors,
            UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p)))) % 2 = 0 := by
        have hterm : ∀ p ∈ (N / ctx.prefixProd).primeFactors,
            UALBF.Pure.Arithmetic.chi16 (sigma (p ^ (N.factorization p))) % 2 = 0 := by
          intro p hp
          have hpN : p ∈ N.primeFactors := hsuff_sub hp
          have hprime := Nat.prime_of_mem_primeFactors hpN
          have hodd := UALBF.QPN.Valuation.qpn_prime_odd h_qpn hpN
          have hp4_ne1 := hno_mod4_1_suffix p hp
          have hp4_eq3 : p % 4 = 3 := by omega
          obtain ⟨k, hk⟩ := UALBF.QPN.BasicProperties.qpn_factorization_even h_qpn p
          have h8 := UALBF.QPN.Valuation.sigma_pp_even_mod_8 (k := k) hprime hodd
          have hmod4 : sigma (p ^ (N.factorization p)) % 4 = 1 := by
            rw [hk]
            have hmul : (k * (p + 1)) % 4 = 0 := by
              rw [Nat.mul_mod]
              have : (p + 1) % 4 = 0 := by omega
              simp [this]
            omega
          have hmod16 : sigma (p ^ (N.factorization p)) % 16 = 1 ∨
              sigma (p ^ (N.factorization p)) % 16 = 5 ∨
              sigma (p ^ (N.factorization p)) % 16 = 9 ∨
              sigma (p ^ (N.factorization p)) % 16 = 13 := by omega
          unfold UALBF.Pure.Arithmetic.chi16
          rcases hmod16 with h | h | h | h <;> simp [h]
        have hsum_even : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
            (∀ x ∈ S, f x % 2 = 0) → (∑ x ∈ S, f x) % 2 = 0 := by
          intro S f hf
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have hfa := hf a (Finset.mem_insert_self a s)
            have hfs := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
            omega
        exact hsum_even _ _ hterm
      rw [hsum_split] at hcons
      omega


/-- Soundness of the `mod8ExpBound` leaf rule. -/
theorem checkLeaf_mod8ExpBound_sound {p e : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.mod8ExpBound p e) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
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
    (_hN_le : N ≤ bound)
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
theorem checkLeaf_directCheck_sound {zWitness : Option FactorizationWitness} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.directCheck zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hleaf
    simp at hleaf
  | some z =>
    rw [hfs] at hleaf
    dsimp only at hleaf
    cases hsig : sigmaSquareWithWitness z zWitness with
    | none =>
      rw [hsig] at hleaf
      simp at hleaf
    | some sigZ2 =>
      rw [hsig] at hleaf
      simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hleaf
      have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
        cases k with
        | zero => rfl
        | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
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
      have hsig_eq : sigZ2 = sigma (z * z) :=
        WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
      rw [hsig_eq, ← hsigma_mul, ← hNz] at hleaf
      exact hleaf h_qpn.2


/-- Soundness of the `prefixSigmaCoprime` leaf rule. -/
theorem checkLeaf_prefixSigmaCoprime_sound {d : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.prefixSigmaCoprime d) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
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
