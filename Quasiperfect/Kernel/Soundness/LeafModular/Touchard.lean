import Mathlib.Data.ZMod.Basic
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
import Quasiperfect.SieveSoundness
import Quasiperfect.TouchardQPN
import Quasiperfect.Bipartition
import Quasiperfect.Kernel.WitnessSoundness
import Quasiperfect.Kernel.Soundness.Context
/-!
# Certificate Soundness: Modular & Local Leaf Refutation Rules

Individual soundness lemmas for `targetBound`, `sieveMod8`, `sieveMod3`,
`sieveMod5`, `touchardMod24`, `touchardMod72`, `mod5Reachability`,
`specialFactorParity`, `mod16Conservation`, `mod8ExpBound`,
`suffixCongruence`, `directCheck`, and `prefixSigmaCoprime`.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness UALBF.QPN.Bipartition

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

lemma zmod_mul_ne_neg_one_of_mod_ne_zero {a b m : Nat}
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
  have hgt : bound < N := Nat.lt_of_lt_of_le hleaf (Nat.le_of_dvd h_qpn.1 (forcedDiv_dvd hctx))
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
theorem checkLeaf_touchardMod24_sound {zWitness : Option FactorCert} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.touchardMod24 zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hreach := UALBF.QPN.TouchardQPN.qpn_sigma_mod_24 h_qpn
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
theorem checkLeaf_touchardMod72_sound {zWitness : Option FactorCert} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.touchardMod72 zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hreach := UALBF.QPN.TouchardQPN.qpn_sigma_mod_24 h_qpn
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
theorem checkLeaf_mod5Reachability_sound {zWitness : Option FactorCert} {ctx : BranchCtx} {bound N : Nat}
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



end UALBF.Certificate.Soundness
