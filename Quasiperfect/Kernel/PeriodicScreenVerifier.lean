import Quasiperfect.PeriodicValuation
import Quasiperfect.Kernel.PeriodicScreenCore
import Quasiperfect.Kernel.TouchardCRTVerifier
import Quasiperfect.Kernel.ReflectiveCertSoundness.ExpWitness
import Quasiperfect.Kernel.Soundness.Leaves
/-!
# Pure-Kernel Soundness for `d ≤ 31` Periodic Valuation & Relational Floor Screens

Proves pure-kernel soundness for:
1. `checkPeriodicCongruenceInvalid_sound`: every odd prime `p ≤ 43` ruled out
   by `checkPeriodicCongruenceInvalid p k = true` satisfies `N.factorization p ≠ k`.
2. `checkRelationalFloorInvalid_sound`: all 5 relational valuation floors
   (`33 ∣ N`, `133 ∣ N`, `5219 ∣ N`, `93 ∣ N`, `10261 ∣ N`).
3. `checkPeriodicExpWitness_sound`: additive soundness extending `ExpWitness`.
4. `checkPeriodicScreenLeaf_sound` and `checkCombinedScreenLeaf_sound`, plus
   monolithic and sharded `RefutationTree` soundness compositions.
-/

namespace UALBF.Kernel.PeriodicScreen

open UALBF
open UALBF.Certificate
open UALBF.Certificate.Soundness
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.PeriodicValuation
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.ReflectiveCertSoundness
open UALBF.Kernel
open UALBF.Kernel.TouchardCRT

private lemma checkMod8Invalid_sound {N p k : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hinv : checkMod8Invalid p k = true) :
    N.factorization p ≠ k := by
  intro heq
  subst heq
  unfold checkMod8Invalid allowedMod8 at hinv
  have hodd : p % 2 = 1 := qpn_prime_odd h_qpn hp
  have hm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hm with h1 | h3 | h5 | h7
  · have hmod := qpn_exp_mod8_1 h_qpn hp h1
    simp only [nat_mod_eq, nat_beq_eq_beq, Bool.cond_eq_ite, h1, beq_self_eq_true, ↓reduceIte,
      Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hinv
    rcases hmod with h | h
    · exact hinv.1 h
    · exact hinv.2 h
  · have hmod := qpn_exp_mod8_3 h_qpn hp h3
    simp only [nat_mod_eq, nat_beq_eq_beq, Bool.cond_eq_ite, h3, Bool.not_eq_true'] at hinv
    norm_num at hinv
    exact hinv hmod
  · have hmod := qpn_exp_mod8_5 h_qpn hp h5
    simp only [nat_mod_eq, nat_beq_eq_beq, Bool.cond_eq_ite, h5, Bool.not_eq_true'] at hinv
    norm_num at hinv
    rcases hmod with h | h
    · exact hinv.1 h
    · exact hinv.2 h
  · simp only [nat_mod_eq, nat_beq_eq_beq, Bool.cond_eq_ite, h7] at hinv
    norm_num at hinv

private lemma excluded_order_contra {N p k : ℕ} {ds : List ℕ}
    (hall : ∀ d ∈ ds, (N.factorization p + 1) % d ≠ 0)
    (hany : ds.any (fun d => Nat.beq (Nat.mod (Nat.add k 1) d) 0) = true) :
    N.factorization p ≠ k := by
  intro heq
  rw [List.any_eq_true] at hany
  rcases hany with ⟨d, hd_mem, hd_eq⟩
  simp only [nat_beq_eq_beq, nat_mod_eq, nat_add_eq, beq_iff_eq] at hd_eq
  rw [← heq] at hd_eq
  exact hall d hd_mem hd_eq

/-- Pure-kernel soundness for `checkPeriodicCongruenceInvalid`: covers all 13
    odd primes `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}` through `d ≤ 31`. -/
@[ualbf_core_theorem]
theorem checkPeriodicCongruenceInvalid_sound {N p k : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hcheck : checkPeriodicCongruenceInvalid p k = true) :
    N.factorization p ≠ k := by
  unfold checkPeriodicCongruenceInvalid at hcheck
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hcheck
  rcases hcheck with ⟨_, hmod8 | hany⟩
  · exact checkMod8Invalid_sound h_qpn hp hmod8
  · unfold periodicExcludedOrders at hany
    split at hany
    · exact excluded_order_contra (val_3_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_5_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_7_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_11_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_13_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_17_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_19_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_23_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_29_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_31_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_37_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_41_d31 h_qpn hp).2 hany
    · exact excluded_order_contra (val_43_d31 h_qpn hp).2 hany
    · simp at hany

/-- Pure-kernel soundness for all 5 relational valuation floor rules
    (`33 ∣ N`, `133 ∣ N`, `5219 ∣ N`, `93 ∣ N`, `10261 ∣ N`). -/
@[ualbf_core_theorem]
theorem checkRelationalFloorInvalid_sound {N p k : ℕ} {hasP : Nat → Bool}
    {rule : RelationalFloorRule}
    (h_qpn : IsQuasiperfect N)
    (hhasP : ∀ q, hasP q = true → q ∣ N)
    (hcheck : checkRelationalFloorInvalid hasP rule p k = true) :
    N.factorization p ≠ k := by
  unfold checkRelationalFloorInvalid at hcheck
  cases rule with
  | div33Val3 =>
    simp only [relationalFloorSpec, nat_beq_eq_beq, nat_blt_eq_decide, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨rfl, hp3⟩, hq11⟩, hlt⟩
    have h33 : 33 ∣ N :=
      (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd (hhasP 3 hp3) (hhasP 11 hq11)
    have hge := val_3_ge_12_of_div_33 h_qpn h33
    omega
  | div133Val7 =>
    simp only [relationalFloorSpec, nat_beq_eq_beq, nat_blt_eq_decide, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨rfl, hp7⟩, hq19⟩, hlt⟩
    have h133 : 133 ∣ N :=
      (by decide : Nat.Coprime 7 19).mul_dvd_of_dvd_of_dvd (hhasP 7 hp7) (hhasP 19 hq19)
    have hge := val_7_ge_4_of_div_133 h_qpn h133
    omega
  | div5219Val17 =>
    simp only [relationalFloorSpec, nat_beq_eq_beq, nat_blt_eq_decide, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨rfl, hp17⟩, hq307⟩, hlt⟩
    have h5219 : 5219 ∣ N :=
      (by decide : Nat.Coprime 17 307).mul_dvd_of_dvd_of_dvd (hhasP 17 hp17) (hhasP 307 hq307)
    have hge := val_17_ge_8_of_div_5219 h_qpn h5219
    omega
  | div93Val31 =>
    simp only [relationalFloorSpec, nat_beq_eq_beq, nat_blt_eq_decide, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨rfl, hp31⟩, hq3⟩, hlt⟩
    have h93 : 93 ∣ N :=
      (by decide : Nat.Coprime 3 31).mul_dvd_of_dvd_of_dvd (hhasP 3 hq3) (hhasP 31 hp31)
    have hge := val_31_ge_6_of_div_93 h_qpn h93
    omega
  | div10261Val31 =>
    simp only [relationalFloorSpec, nat_beq_eq_beq, nat_blt_eq_decide, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨rfl, hp31⟩, hq331⟩, hlt⟩
    have h10261 : 10261 ∣ N :=
      (by decide : Nat.Coprime 31 331).mul_dvd_of_dvd_of_dvd (hhasP 31 hp31) (hhasP 331 hq331)
    have hge := val_31_ge_6_of_div_10261 h_qpn h10261
    omega

/-- Pure-kernel soundness for `PeriodicExpWitness`, combining `ExpWitness` with
    `d ≤ 31` periodic congruences and all 5 relational valuation floors. -/
@[ualbf_core_theorem]
theorem checkPeriodicExpWitness_sound {N p k : ℕ} {has3 : Bool} {hasP : Nat → Bool}
    {w : PeriodicExpWitness}
    (h_qpn : IsQuasiperfect N)
    (hhas3 : has3 = true → 3 ∣ N)
    (hhasP : ∀ q, hasP q = true → q ∈ N.primeFactors)
    (hp : p ∈ N.primeFactors) (hk_even : 2 ∣ k)
    (hcheck : checkPeriodicExpWitness has3 hasP p k w = true) :
    N.factorization p ≠ k := by
  cases w with
  | base w0 =>
    exact checkExpWitness_sound h_qpn hhas3 hhasP hp hk_even hcheck
  | periodicD31 =>
    exact checkPeriodicCongruenceInvalid_sound h_qpn hp hcheck
  | relationalFloor rule =>
    exact checkRelationalFloorInvalid_sound h_qpn
      (fun q hq => Nat.dvd_of_mem_primeFactors (hhasP q hq)) hcheck

private lemma exactVal_factorization_eq {ctx : BranchCtx} {N p e : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (hhas : ctx.hasExactVal p e = true) :
    p ∈ N.primeFactors ∧ N.factorization p = 2 * e := by
  unfold BranchCtx.hasExactVal at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
  simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
  rcases hpe with ⟨rfl, rfl⟩
  rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, he_pos, hexact⟩
  have hp_dvd : p' ∣ N := dvd_trans (dvd_pow_self p' (by omega)) hexact.1
  have hp_pf : p' ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, h_qpn.1.ne'⟩
  have hge : 2 * e' ≤ N.factorization p' :=
    (hp_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mp hexact.1
  have hlt : ¬ (2 * e' + 1 ≤ N.factorization p') := by
    intro hle
    exact hexact.2 ((hp_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr hle)
  exact ⟨hp_pf, by omega⟩

private lemma ctx_primeDivides_dvd' {ctx : BranchCtx} {N p : ℕ}
    (hctx : CtxHolds ctx N) (hdiv : ctx.primeDivides p = true) : p ∣ N := by
  unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv
  simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv
  rcases hdiv with ⟨⟨p', e'⟩, hm, rfl⟩ | ⟨⟨p', k'⟩, hm, rfl⟩
  · rcases hctx.exact_valid p' e' hm with ⟨_, _, he', hex'⟩
    exact dvd_trans (dvd_pow_self p' (by omega)) hex'.1
  · rcases hctx.higher_valid p' k' hm with ⟨_, hk', hd', _⟩
    exact dvd_trans (dvd_pow_self p' (by omega)) hd'

/-- Pure-kernel soundness for `PeriodicScreenLeaf` in a `BranchCtx`. -/
@[ualbf_core_theorem]
theorem checkPeriodicScreenLeaf_sound (leaf : PeriodicScreenLeaf) (ctx : BranchCtx) (bound N : ℕ)
    (hleaf : checkPeriodicScreenLeaf leaf ctx bound = true)
    (hctx : CtxHolds ctx N) (_hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N) :
    False := by
  cases leaf with
  | periodicExp p e =>
    unfold checkPeriodicScreenLeaf at hleaf
    rw [Bool.and_eq_true] at hleaf
    have ⟨hp_pf, hfac⟩ := exactVal_factorization_eq h_qpn hctx hleaf.1
    have hne := checkPeriodicCongruenceInvalid_sound h_qpn hp_pf hleaf.2
    rw [nat_mul_eq] at hne
    exact hne hfac
  | relationalFloor rule e =>
    unfold checkPeriodicScreenLeaf at hleaf
    cases rule with
    | div33Val3 =>
      simp only [relationalFloorSpec, nat_blt_eq_decide, nat_mul_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hleaf
      have ⟨hp_pf, hfac⟩ := exactVal_factorization_eq h_qpn hctx hleaf.1.1
      have h3 : 3 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
      have h11 : 11 ∣ N := ctx_primeDivides_dvd' hctx hleaf.1.2
      have h33 : 33 ∣ N := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3 h11
      have hge := val_3_ge_12_of_div_33 h_qpn h33
      omega
    | div133Val7 =>
      simp only [relationalFloorSpec, nat_blt_eq_decide, nat_mul_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hleaf
      have ⟨hp_pf, hfac⟩ := exactVal_factorization_eq h_qpn hctx hleaf.1.1
      have h7 : 7 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
      have h19 : 19 ∣ N := ctx_primeDivides_dvd' hctx hleaf.1.2
      have h133 : 133 ∣ N := (by decide : Nat.Coprime 7 19).mul_dvd_of_dvd_of_dvd h7 h19
      have hge := val_7_ge_4_of_div_133 h_qpn h133
      omega
    | div5219Val17 =>
      simp only [relationalFloorSpec, nat_blt_eq_decide, nat_mul_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hleaf
      have ⟨hp_pf, hfac⟩ := exactVal_factorization_eq h_qpn hctx hleaf.1.1
      have h17 : 17 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
      have h307 : 307 ∣ N := ctx_primeDivides_dvd' hctx hleaf.1.2
      have h5219 : 5219 ∣ N := (by decide : Nat.Coprime 17 307).mul_dvd_of_dvd_of_dvd h17 h307
      have hge := val_17_ge_8_of_div_5219 h_qpn h5219
      omega
    | div93Val31 =>
      simp only [relationalFloorSpec, nat_blt_eq_decide, nat_mul_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hleaf
      have ⟨hp_pf, hfac⟩ := exactVal_factorization_eq h_qpn hctx hleaf.1.1
      have h31 : 31 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
      have h3 : 3 ∣ N := ctx_primeDivides_dvd' hctx hleaf.1.2
      have h93 : 93 ∣ N := (by decide : Nat.Coprime 3 31).mul_dvd_of_dvd_of_dvd h3 h31
      have hge := val_31_ge_6_of_div_93 h_qpn h93
      omega
    | div10261Val31 =>
      simp only [relationalFloorSpec, nat_blt_eq_decide, nat_mul_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hleaf
      have ⟨hp_pf, hfac⟩ := exactVal_factorization_eq h_qpn hctx hleaf.1.1
      have h31 : 31 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
      have h331 : 331 ∣ N := ctx_primeDivides_dvd' hctx hleaf.1.2
      have h10261 : 10261 ∣ N := (by decide : Nat.Coprime 31 331).mul_dvd_of_dvd_of_dvd h31 h331
      have hge := val_31_ge_6_of_div_10261 h_qpn h10261
      omega

/-- Unified monolithic `RefutationTree` soundness for `PeriodicScreenLeaf`. -/
@[ualbf_core_theorem]
theorem checkRefutationTree_periodicScreen_sound
    (tree : RefutationTree PeriodicScreenLeaf) (bound : ℕ)
    (h : checkRefutationTree checkPeriodicScreenLeaf tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound checkPeriodicScreenLeaf checkPeriodicScreenLeaf_sound tree bound h

/-- Unified sharded `RefutationTree` soundness for `PeriodicScreenLeaf`. -/
@[ualbf_core_theorem]
theorem checkShardedRefutationTree_periodicScreen_sound
    (root : RefutationTree PeriodicScreenLeaf) (bound : ℕ)
    (specs : List ShardSpec) (shards : String → Option (RefutationTree PeriodicScreenLeaf))
    (h : checkShardedRefutationTree checkPeriodicScreenLeaf root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound checkPeriodicScreenLeaf checkPeriodicScreenLeaf_sound
    root bound specs shards h

/-- Parameterized pure-kernel soundness for `CombinedScreenLeaf`, combining legacy `LeafReason`,
    all 10 lifted `TouchardCRTLeaf` rules, and `PeriodicScreenLeaf` rules.
    Instantiated unconditionally in `QuasiperfectCerts/PrasadSunithaCert.lean`. -/
theorem checkCombinedScreenLeaf_sound_of_cert
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (leaf : CombinedScreenLeaf) (ctx : BranchCtx) (bound N : ℕ)
    (hleaf : checkCombinedScreenLeaf leaf ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N) :
    False := by
  cases leaf with
  | legacy reason =>
    exact checkLeaf_sound h_omega hleaf hctx hN_le h_qpn
  | touchardCRT t =>
    exact checkTouchardCRTLeaf_sound t ctx bound N hleaf hctx hN_le h_qpn
  | periodicScreen s =>
    exact checkPeriodicScreenLeaf_sound s ctx bound N hleaf hctx hN_le h_qpn

/-- Parameterized unified monolithic `RefutationTree` soundness for `CombinedScreenLeaf`. -/
theorem checkRefutationTree_combinedScreen_sound_of_cert
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (tree : RefutationTree CombinedScreenLeaf) (bound : ℕ)
    (h : checkRefutationTree checkCombinedScreenLeaf tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound checkCombinedScreenLeaf
    (checkCombinedScreenLeaf_sound_of_cert h_omega) tree bound h

/-- Parameterized unified sharded `RefutationTree` soundness for `CombinedScreenLeaf`. -/
theorem checkShardedRefutationTree_combinedScreen_sound_of_cert
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (root : RefutationTree CombinedScreenLeaf) (bound : ℕ)
    (specs : List ShardSpec) (shards : String → Option (RefutationTree CombinedScreenLeaf))
    (h : checkShardedRefutationTree checkCombinedScreenLeaf root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound checkCombinedScreenLeaf
    (checkCombinedScreenLeaf_sound_of_cert h_omega) root bound specs shards h

end UALBF.Kernel.PeriodicScreen
