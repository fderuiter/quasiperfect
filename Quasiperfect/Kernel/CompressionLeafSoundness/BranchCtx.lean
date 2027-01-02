import NumberTheory.Attributes
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.Kernel.Core.CompressionLeaves
import Quasiperfect.Kernel.CompressionLeafSoundness.Common
import Quasiperfect.Kernel.FarkasLP
import Quasiperfect.Kernel.LRATBridge
import Quasiperfect.Kernel.EllipticTailVerifier.ShardedSoundness
import Quasiperfect.Kernel.Soundness.ForcedDivBound

/-!
# Soundness Bridge from `BranchCtx` to `CompressionLeaf`

Proves `checkCtxQPNRow_sound`, `checkCtxAssumptions_sound`,
`checkCtxEllipticTailBundle_sound`, and `checkCtxCompressionLeaf_sound` for
active `BranchCtx` states satisfying `CtxHolds ctx N` and `N ≤ bound`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.CompressionLeafSoundness

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.Certificate
open UALBF.Certificate.FarkasLP
open UALBF.Certificate.LRATBridge
open UALBF.Certificate.EllipticTailCert
open UALBF.Certificate.Soundness (CtxHolds ctx_cofactor_card_le_of_forcedDiv_bound
  ctx_omega_le_of_forcedDiv_bound)
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.ValuationOrder

private lemma ctxHasCyclotomicExcl_sound {ctx : BranchCtx} {N pa pb : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N) (hpb : pb.Prime)
    (h : ctxHasCyclotomicExcl ctx pa pb = true) : ¬ (pa ∣ N ∧ pb ∣ N) := by
  unfold ctxHasCyclotomicExcl at h
  rcases List.any_eq_true.mp h with ⟨⟨p, e⟩, hmem, hc⟩
  simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_blt_eq_decide, nat_mod_eq, nat_mul_eq,
    beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨rfl, _⟩, hmod⟩
  obtain ⟨hp, _, _, hexact⟩ := hctx.exact_valid p e hmem
  have hsig_dvd : pb ∣ sigma (p ^ (2 * e)) := by
    rw [← sigmaPP_eq_sigma hp]
    exact Nat.dvd_of_mod_eq_zero hmod
  rintro ⟨_, hpb_dvd⟩
  exact qpn_exact_val_sigma_not_dvd h_qpn hp hpb hexact hsig_dvd hpb_dvd

private lemma ctxPrimeExcluded_sound {ctx : BranchCtx} {N p : ℕ}
    (hctx : CtxHolds ctx N) (h : ctxPrimeExcluded ctx p = true) : ¬ (p ∣ N) := by
  unfold ctxPrimeExcluded at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    nat_blt_eq_decide, decide_eq_true_eq] at h
  rcases h with hexcl | ⟨⟨⟨hp_s, hlt⟩, hno_ex⟩, hno_hi⟩
  · exact hctx.excluded_not_dvd p (memNat_iff.mp hexcl)
  · have hp := isPrimeSmall_sound p hp_s
    intro hdvd
    have hnot_pfx : ¬ (p ∣ ctx.prefixProd) := by
      intro hdp
      rcases (hctx.prefix_prime_dvd p hp).mp hdp with ⟨e, he⟩
      have hhas : ctx.hasExactPrime p = true := by
        unfold BranchCtx.hasExactPrime
        exact List.any_eq_true.mpr ⟨(p, e), he, by simp⟩
      rw [hhas] at hno_ex; exact Bool.noConfusion hno_ex
    have hnot_hi : ∀ k, (p, k) ∉ ctx.higherDivs := by
      intro k hk
      have hhas : ctx.hasAnyHigherPrime p = true := by
        unfold BranchCtx.hasAnyHigherPrime
        exact List.any_eq_true.mpr ⟨(p, k), hk, by simp⟩
      rw [hhas] at hno_hi; exact Bool.noConfusion hno_hi
    have hge := hctx.min_prime_le p hp hdvd hnot_pfx hnot_hi
    omega

theorem checkCtxQPNRow_sound {ctx : BranchCtx} {bound N : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N) (hN_le : N ≤ bound)
    (basis : List ℕ) (r : QPNLinearRow)
    (h : checkCtxQPNRow ctx bound basis r = true) :
    QPNRowJustified N basis r := by
  cases r with
  | abundancy tailPrime =>
    unfold checkCtxQPNRow at h
    simp only [Bool.and_eq_true, nat_ble_eq_decide, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hnodup, hge2⟩, ht2⟩, hex_in⟩, hhi_in⟩, htail_le⟩
    refine ⟨nodupNat_sound hnodup, fun p hp => hge2 p hp, ht2, ?_⟩
    intro p hp hnotb
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp).2.1
    have hnot_pfx : ¬ (p ∣ ctx.prefixProd) := by
      intro hdp
      rcases (hctx.prefix_prime_dvd p hp_prime).mp hdp with ⟨e, he⟩
      exact hnotb (memNat_iff.mp (hex_in (p, e) he))
    have hnot_hi : ∀ k, (p, k) ∉ ctx.higherDivs := fun k hk =>
      hnotb (memNat_iff.mp (hhi_in (p, k) hk))
    exact le_trans htail_le (hctx.min_prime_le p hp_prime hp_dvd hnot_pfx hnot_hi)
  | cardinality k =>
    unfold checkCtxQPNRow at h
    dsimp only at h
    simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide,
      nat_add_eq, nat_sub_eq, nat_mul_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hnodup, hass_le⟩, hbnd⟩
    exact ⟨nodupNat_sound hnodup, ctx_omega_le_of_forcedDiv_bound h_qpn hctx hN_le hass_le hbnd⟩
  | unitBound j =>
    unfold checkCtxQPNRow at h
    simpa [QPNRowJustified, nat_blt_eq_decide] using h
  | pairExclusion a b =>
    unfold checkCtxQPNRow at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, beq_eq_false_iff_ne] at h
    rcases h with ⟨hab, hmatch⟩
    cases ha : basis[a]? with
    | none => rw [ha] at hmatch; simp at hmatch
    | some pa =>
      cases hb : basis[b]? with
      | none => rw [ha, hb] at hmatch; simp at hmatch
      | some pb =>
        rw [ha, hb] at hmatch
        refine ⟨hab, pa, pb, ha, hb, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hmatch
        rcases hmatch with (hexA | hexB) | ⟨⟨hpa_s, hpb_s⟩, hcyc⟩
        · rintro ⟨hda, _⟩; exact ctxPrimeExcluded_sound hctx hexA hda
        · rintro ⟨_, hdb⟩; exact ctxPrimeExcluded_sound hctx hexB hdb
        · have hpa := isPrimeSmall_sound pa hpa_s
          have hpb := isPrimeSmall_sound pb hpb_s
          rcases hcyc with h1 | h2
          · exact ctxHasCyclotomicExcl_sound h_qpn hctx hpb h1
          · exact fun ⟨hda, hdb⟩ => ctxHasCyclotomicExcl_sound h_qpn hctx hpa h2 ⟨hdb, hda⟩
  | dischargingCut coeffs rhs =>
    simpa [QPNRowJustified, checkCtxQPNRow] using h

private lemma checkCtxLit_sound {ctx : BranchCtx} {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (atoms : List QPNAtom) (l : Lit)
    (h : checkCtxLit ctx atoms l = true) :
    l.eval (qpnVal N atoms) = true := by
  unfold checkCtxLit at h
  cases hatom : atoms[l.var]? with
  | none => rw [hatom] at h; simp at h
  | some atom =>
    rw [hatom] at h
    unfold Lit.eval
    cases hpos : l.pos
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h
      simp only [cond, Bool.not_eq_true']
      rw [qpnVal_eq_false_iff N atoms hatom]
      cases atom with
      | primeDiv p =>
        exact ctxPrimeExcluded_sound hctx h
      | exactVal p k =>
        simp only [Bool.or_eq_true, List.any_eq_true] at h
        rcases h with ⟨⟨q, e⟩, hmem, hc⟩ | ⟨⟨q, m⟩, hmem, hc⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq,
            beq_iff_eq, beq_eq_false_iff_ne] at hc
          rcases hc with ⟨rfl, hne⟩
          obtain ⟨hp, _, _, hexact⟩ := hctx.exact_valid q e hmem
          intro hex
          have h1 := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hexact.1
          have h2 : ¬ (2 * e + 1 ≤ N.factorization q) := fun hle =>
            hexact.2 ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
          have h3 := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hex.1
          have h4 : ¬ (2 * k + 1 ≤ N.factorization q) := fun hle =>
            hex.2 ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
          omega
        · simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_blt_eq_decide, nat_mul_eq,
            beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨rfl, hlt⟩
          obtain ⟨hp, _, hdvd, _⟩ := hctx.higher_valid q m hmem
          have hm := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hdvd
          intro hex
          exact hex.2 ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega))
      | valGe p k =>
        rcases List.any_eq_true.mp h with ⟨⟨q, e⟩, hmem, hc⟩
        simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_blt_eq_decide, nat_mul_eq,
          beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨rfl, hlt⟩
        obtain ⟨hp, _, _, hexact⟩ := hctx.exact_valid q e hmem
        have h2 : ¬ (2 * e + 1 ≤ N.factorization q) := fun hle =>
          hexact.2 ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
        change ¬ (k ≤ N.factorization q); omega
      | sigmaMod _ _ => simp at h
      | nMod _ _ => simp at h
    · simp only [hpos, ↓reduceIte] at h
      simp only [cond]
      rw [qpnVal_eq_true_iff N atoms hatom]
      cases atom with
      | primeDiv p =>
        simp only [Bool.or_eq_true] at h
        rcases h with hex | hhi
        · unfold BranchCtx.hasExactPrime at hex
          rcases List.any_eq_true.mp hex with ⟨⟨q, e⟩, hmem, hq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at hq
          subst hq
          obtain ⟨_, _, he1, hexact⟩ := hctx.exact_valid q e hmem
          exact dvd_trans (dvd_pow_self q (by omega)) hexact.1
        · unfold BranchCtx.hasAnyHigherPrime at hhi
          rcases List.any_eq_true.mp hhi with ⟨⟨q, m⟩, hmem, hq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at hq
          subst hq
          obtain ⟨_, hm1, hdvd, _⟩ := hctx.higher_valid q m hmem
          exact dvd_trans (dvd_pow_self q (by omega)) hdvd
      | exactVal p k =>
        rcases List.any_eq_true.mp h with ⟨⟨q, e⟩, hmem, hc⟩
        simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at hc
        rcases hc with ⟨rfl, rfl⟩
        exact (hctx.exact_valid q e hmem).2.2.2
      | valGe p k =>
        simp only [Bool.or_eq_true, List.any_eq_true] at h
        rcases h with ⟨⟨q, e⟩, hmem, hc⟩ | ⟨⟨q, m⟩, hmem, hc⟩
        · simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_ble_eq_decide, nat_mul_eq,
            beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨rfl, hle⟩
          obtain ⟨hp, _, _, hexact⟩ := hctx.exact_valid q e hmem
          have h1 := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hexact.1
          change k ≤ N.factorization q; omega
        · simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_ble_eq_decide,
            beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨rfl, hle⟩
          obtain ⟨hp, _, hdvd, _⟩ := hctx.higher_valid q m hmem
          have h1 := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hdvd
          change k ≤ N.factorization q; omega
      | sigmaMod _ _ => simp at h
      | nMod _ _ => simp at h

theorem checkCtxAssumptions_sound {ctx : BranchCtx} {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (atoms : List QPNAtom) (assumptions : List Clause)
    (h : checkCtxAssumptions ctx atoms assumptions = true) :
    ∀ cl ∈ assumptions, ClauseHolds N atoms cl := by
  intro cl hcl
  unfold checkCtxAssumptions at h
  have hcl_ok := (List.all_eq_true.mp h) cl hcl
  rcases List.any_eq_true.mp hcl_ok with ⟨l, hl_mem, hl_ok⟩
  exact clause_eval_true_of_mem hl_mem (checkCtxLit_sound h_qpn hctx atoms l hl_ok)

/-- Soundness of sharded `EllipticTailBundle` under `BranchCtx` with arbitrary
    (empty or non-empty) `ctx.higherDivs`. -/
@[ualbf_core_theorem]
theorem checkCtxEllipticTailBundle_sound {useTable : Bool} {ctx : BranchCtx} {bound N : ℕ}
    {b : EllipticTailBundle}
    (h_floor : useTable = true → checkFloorTable improvedPrimeFloorTable = true)
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N) (hN_le : N ≤ bound)
    (h : checkCtxEllipticTailBundle useTable ctx bound b = true) :
    False := by
  unfold checkCtxEllipticTailBundle at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hpref_not_false
    have hpref : (Nat.beq ctx.prefixProd (Nat.mul b.m0 b.m0) &&
        Nat.beq ctx.sigmaPrefix b.D &&
        checkPrefixSigmaSq b.m0 b.D b.m0Cert &&
        !(Nat.beq b.D (Nat.add (Nat.mul 2 (Nat.mul b.m0 b.m0)) 1))) = true := by
      cases hb : (Nat.beq ctx.prefixProd (Nat.mul b.m0 b.m0) &&
          Nat.beq ctx.sigmaPrefix b.D &&
          checkPrefixSigmaSq b.m0 b.D b.m0Cert &&
          !(Nat.beq b.D (Nat.add (Nat.mul 2 (Nat.mul b.m0 b.m0)) 1)))
      · exact False.elim (hpref_not_false (by rw [hb]; rfl))
      · rfl
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, nat_mul_eq, nat_add_eq,
      beq_iff_eq, beq_eq_false_iff_ne] at hpref
    rcases hpref with ⟨⟨⟨hpfx_eq, _⟩, hpfx_ok⟩, hD_ne⟩
    obtain ⟨hm0_pos, hD⟩ := checkPrefixSigmaSq_sound hpfx_ok
    have hm0sq : b.m0 * b.m0 = b.m0 ^ 2 := (pow_two b.m0).symm
    rw [hm0sq] at hpfx_eq hD_ne
    have hdvd : b.m0 ^ 2 ∣ N := hpfx_eq ▸ hctx.prefix_dvd
    have hcop : (b.m0 ^ 2).Coprime (N / b.m0 ^ 2) := hpfx_eq ▸ hctx.prefix_coprime
    have hN_ne_m0sq : N ≠ b.m0 ^ 2 := by
      intro hEq; subst hEq
      have hq := h_qpn.2; rw [hD] at hq; exact hD_ne hq
    obtain ⟨h0, h1, h2⟩ := odd_square_cofactor_decomp h_qpn hm0_pos hdvd hcop
    split at h
    · cases hone : b.onePrimeCerts with
      | nil =>
        rw [hone] at h
        simp [checkShardedOnePrimeClosure] at h
      | cons c cs =>
        rw [hone] at h
        cases c with
        | onePrimeOverflow m0' D' _ =>
          cases cs with
          | nil =>
            simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
            rcases h with ⟨⟨rfl, rfl⟩, hcert⟩
            dsimp only [checkEllipticTailCert] at hcert
            rw [hpfx_ok] at hcert
            simp only [cond, nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq, hm0sq] at hcert
            set R := N / b.m0 ^ 2
            have hN_eq : b.m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
            have hR_pos : 0 < R := by
              by_contra h0'; have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0'
              rw [hR0, mul_zero] at hN_eq; have := h_qpn.1; omega
            have hR_gt1 : 1 < R := by
              by_contra hle1
              have hR1 : R = 1 := by omega
              rw [hR1, mul_one] at hN_eq; exact hN_ne_m0sq hN_eq.symm
            have hlt := qpn_proper_unitary_sigma_lt_two_mul h_qpn (Nat.pow_pos hm0_pos) hR_gt1
              hN_eq.symm hcop
            rw [hD] at hlt; omega
          | cons _ _ =>
            simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide,
              nat_mul_eq, nat_sub_eq, decide_eq_true_eq] at h
            have hcard := ctx_cofactor_card_le_of_forcedDiv_bound (k := 1)
              h_qpn hctx hN_le hpfx_eq h.1.1 h.1.2
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
            · exact hN_ne_m0sq (h0 hc0)
            · obtain ⟨p, a, hp, ha, hcop_p, hN_eq⟩ := h1 hc1
              exact checkShardedOnePrimeClosure_sound hD h.2 p a hp ha hcop_p (hN_eq ▸ h_qpn)
        | _ =>
          simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide,
            nat_mul_eq, nat_sub_eq, decide_eq_true_eq] at h
          have hcard := ctx_cofactor_card_le_of_forcedDiv_bound (k := 1)
            h_qpn hctx hN_le hpfx_eq h.1.1 h.1.2
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
          · exact hN_ne_m0sq (h0 hc0)
          · obtain ⟨p, a, hp, ha, hcop_p, hN_eq⟩ := h1 hc1
            exact checkShardedOnePrimeClosure_sound hD h.2 p a hp ha hcop_p (hN_eq ▸ h_qpn)
    · simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide,
        nat_mul_eq, nat_sub_eq, decide_eq_true_eq] at h
      have hcard := ctx_cofactor_card_le_of_forcedDiv_bound (k := 2)
        h_qpn hctx hN_le hpfx_eq h.1.1.1 h.1.1.2
      rcases (by omega : (N / b.m0 ^ 2).primeFactors.card = 0 ∨
          (N / b.m0 ^ 2).primeFactors.card = 1 ∨
          (N / b.m0 ^ 2).primeFactors.card = 2) with hc0 | hc1 | hc2
      · exact hN_ne_m0sq (h0 hc0)
      · obtain ⟨p, a, hp, ha, hcop_p, hN_eq⟩ := h1 hc1
        exact checkShardedOnePrimeClosure_sound hD h.1.2 p a hp ha hcop_p (hN_eq ▸ h_qpn)
      · obtain ⟨p, a, q, bb, hp, hq, hpq, ha, hbb, hcop_p, hcop_q, hN_eq⟩ := h2 hc2
        exact checkShardedTwoPrimeClosure_sound h_floor hm0_pos hD h.2
          p a q bb hp hq hpq ha hbb hcop_p hcop_q (hN_eq ▸ h_qpn)

/-- **Active-`BranchCtx` Compression Leaf Soundness** (for `LeafReason.compression`). -/
@[ualbf_core_theorem]
theorem checkCtxCompressionLeaf_sound {ctx : BranchCtx} {bound N : ℕ}
    {leaf : CompressionLeaf}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N) (hN_le : N ≤ bound)
    (h : checkCtxCompressionLeaf ctx bound leaf = true) :
    False := by
  cases leaf with
  | farkas fc =>
    unfold checkCtxCompressionLeaf at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact qpn_general_farkas_sound h_qpn fc.basis fc.rows fc.multipliers h.1
      (fun r hr => checkCtxQPNRow_sound h_qpn hctx hN_le fc.basis r (h.2 r hr))
  | lrat lc =>
    unfold checkCtxCompressionLeaf at h
    simp only [Bool.and_eq_true] at h
    exact lrat_qpn_reflective_sound lc.atoms lc.assumptions lc.cnf lc.rules lc.proof
      h.1.1 h.1.2 (checkCtxAssumptions_sound h_qpn hctx lc.atoms lc.assumptions h.2) h_qpn
  | ellipticTail b =>
    exact checkCtxEllipticTailBundle_sound (by intro hf; cases hf) h_qpn hctx hN_le h

end UALBF.Certificate.CompressionLeafSoundness
