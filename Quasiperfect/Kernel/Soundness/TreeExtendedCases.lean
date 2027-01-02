import Quasiperfect.Kernel.Soundness.TreeExtended

/-!
# Certificate Soundness: Extended `RefutationTree` Case Lemmas

Per-constructor soundness lemmas for the 7 extended `RefutationTree` constructors
(`splitExp`, `splitExpGap`, `liftExp`, `branchNext`, `sweepRange`, `pInterval`,
`p2Interval`), invoked by `checkRefutationTreeWith_sound_of` in `TreeInduction.lean`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.ReflectiveCertSoundness

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

lemma sound_splitExp {α : Type}
    {checkPlugin : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {idx eNext bound N : Nat} {wits : List (Nat × ExpWitness)}
    {cEq cGe : UALBF.Kernel.RefutationTree α} {ctx : BranchCtx}
    (hcheck : checkRefutationTreeWith checkPlugin onShard
      (.splitExp idx eNext wits cEq cGe) ctx bound = true)
    (hctx : CtxHolds ctx N) (h_qpn : IsQuasiperfect N)
    (hrecEq : ∀ ctx', checkRefutationTreeWith checkPlugin onShard cEq ctx' bound = true →
      CtxHolds ctx' N → False)
    (hrecGe : ∀ ctx', checkRefutationTreeWith checkPlugin onShard cGe ctx' bound = true →
      CtxHolds ctx' N → False) : False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  unfold checkRefutationTreeWith at hcheck
  cases hget : ctx.higherDivs[idx]? with
  | none => rw [hget] at hcheck; simp at hcheck
  | some pk =>
    rcases pk with ⟨p, k⟩
    rw [hget] at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, nat_ble_eq_decide,
      nat_blt_eq_decide, nat_mod_eq, nat_sub_eq, nat_div_eq, nat_add_eq,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨hk_ev, hk2⟩, he_ev⟩, hk_lt⟩, hno_ex⟩, hp_odd⟩, hrange⟩, hEq⟩, hGe⟩
    have hmem : (p, k) ∈ ctx.higherDivs := List.mem_of_getElem? hget
    obtain ⟨hp_prime, _, hpk_dvd, _⟩ := hctx.higher_valid p k hmem
    have hp_pf : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p (by omega)) hpk_dvd,
        Nat.ne_of_gt h_qpn.1⟩
    have hk_le : k ≤ N.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hpk_dvd
    by_cases hveq : N.factorization p = k
    · have hex : ExactValuation p (2 * (k / 2)) N := by
        refine ⟨(hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega), ?_⟩
        intro hd; have := (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hd; omega
      exact hrecEq _ hEq (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by omega) hno_ex hex)
    · have hge : eNext ≤ N.factorization p := by
        by_contra hlt_e
        have hv_ev := qpn_factorization_even h_qpn p
        exact checkEvenRange_sound h_qpn
          (ctxHasPrime3_sound h_qpn hctx) (fun q hq => ctxHasPrime_sound h_qpn hctx hq) hp_pf
          ((eNext - k) / 2 - 1) (k + 2) (by omega) hrange
          (N.factorization p) (by obtain ⟨a, ha⟩ := hv_ev; omega) (by omega) hv_ev rfl
      have hpow : p ^ (2 * (eNext / 2 - 1) + 2) ∣ N :=
        (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
      exact hrecGe _ hGe (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hno_ex hpow)

lemma sound_splitExpGap {α : Type}
    {checkPlugin : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {idx nextE bound N : Nat} {gapWits : List ExpWitness}
    {loFixed hiGe : UALBF.Kernel.RefutationTree α} {ctx : BranchCtx}
    (hcheck : checkRefutationTreeWith checkPlugin onShard
      (.splitExpGap idx nextE gapWits loFixed hiGe) ctx bound = true)
    (hctx : CtxHolds ctx N) (h_qpn : IsQuasiperfect N)
    (hrecEq : ∀ ctx', checkRefutationTreeWith checkPlugin onShard loFixed ctx' bound = true →
      CtxHolds ctx' N → False)
    (hrecGe : ∀ ctx', checkRefutationTreeWith checkPlugin onShard hiGe ctx' bound = true →
      CtxHolds ctx' N → False) : False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  unfold checkRefutationTreeWith at hcheck
  cases hget : ctx.higherDivs[idx]? with
  | none => rw [hget] at hcheck; simp at hcheck
  | some pk =>
    rcases pk with ⟨p, k⟩
    rw [hget] at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, nat_ble_eq_decide,
      nat_blt_eq_decide, nat_mod_eq, nat_sub_eq, nat_div_eq, nat_add_eq,
      beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨hk_ev, hk2⟩, he_ev⟩, hk_lt⟩, hno_ex⟩, hp_odd⟩, hgap⟩, hEq⟩, hGe⟩
    have hmem : (p, k) ∈ ctx.higherDivs := List.mem_of_getElem? hget
    obtain ⟨hp_prime, _, hpk_dvd, _⟩ := hctx.higher_valid p k hmem
    have hp_pf : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p (by omega)) hpk_dvd,
        Nat.ne_of_gt h_qpn.1⟩
    have hk_le : k ≤ N.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hpk_dvd
    by_cases hveq : N.factorization p = k
    · have hex : ExactValuation p (2 * (k / 2)) N := by
        refine ⟨(hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega), ?_⟩
        intro hd; have := (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hd; omega
      exact hrecEq _ hEq (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by omega) hno_ex hex)
    · have hv_ev := qpn_factorization_even h_qpn p
      have hge : nextE ≤ N.factorization p :=
        checkExpGap_sound h_qpn
          (ctxHasPrime3_sound h_qpn hctx) (fun q hq => ctxHasPrime_sound h_qpn hctx hq) hp_pf
          (k + 2) nextE gapWits (by omega) (by obtain ⟨a, ha⟩ := hv_ev; omega) hgap
      have hpow : p ^ (2 * (nextE / 2 - 1) + 2) ∣ N :=
        (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
      exact hrecGe _ hGe (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hno_ex hpow)

lemma sound_liftExp {α : Type}
    {checkPlugin : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {idx eNext bound N : Nat} {wits : List (Nat × ExpWitness)}
    {c : UALBF.Kernel.RefutationTree α} {ctx : BranchCtx}
    (hcheck : checkRefutationTreeWith checkPlugin onShard
      (.liftExp idx eNext wits c) ctx bound = true)
    (hctx : CtxHolds ctx N) (h_qpn : IsQuasiperfect N)
    (hrec : ∀ ctx', checkRefutationTreeWith checkPlugin onShard c ctx' bound = true →
      CtxHolds ctx' N → False) : False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  unfold checkRefutationTreeWith at hcheck
  cases hget : ctx.higherDivs[idx]? with
  | none => rw [hget] at hcheck; simp at hcheck
  | some pk =>
    rcases pk with ⟨p, k⟩
    rw [hget] at hcheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, nat_ble_eq_decide,
      nat_mod_eq, nat_sub_eq, nat_div_eq, beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hk_ev, hk2⟩, he_ev⟩, hk_le_e⟩, hno_ex⟩, hp_odd⟩, hrange⟩, hc⟩
    have hmem : (p, k) ∈ ctx.higherDivs := List.mem_of_getElem? hget
    obtain ⟨hp_prime, _, hpk_dvd, _⟩ := hctx.higher_valid p k hmem
    have hp_pf : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p (by omega)) hpk_dvd,
        Nat.ne_of_gt h_qpn.1⟩
    have hk_le : k ≤ N.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hpk_dvd
    have hge : eNext ≤ N.factorization p := by
      by_contra hlt_e
      have hv_ev := qpn_factorization_even h_qpn p
      exact checkEvenRange_sound h_qpn
        (ctxHasPrime3_sound h_qpn hctx) (fun q hq => ctxHasPrime_sound h_qpn hctx hq) hp_pf
        ((eNext - k) / 2) k (by omega) hrange
        (N.factorization p) hk_le (by omega) hv_ev rfl
    have hpow : p ^ (2 * (eNext / 2 - 1) + 2) ∣ N :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
    exact hrec _ hc (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hno_ex hpow)

lemma sound_branchNext {α : Type}
    {checkPlugin : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {ps : List (Nat × Nat × List (Nat × ExpWitness) × UALBF.Kernel.RefutationTree α)}
    {T bound N : Nat} {cTail : UALBF.Kernel.RefutationTree α} {ctx : BranchCtx}
    (hcheck : checkRefutationTreeWith checkPlugin onShard
      (.branchNext ps T cTail) ctx bound = true)
    (hctx : CtxHolds ctx N) (h_qpn : IsQuasiperfect N)
    (hrecChild : ∀ child ctx', sizeOf child < sizeOf ps →
      checkRefutationTreeWith checkPlugin onShard child ctx' bound = true →
      CtxHolds ctx' N → False)
    (hrecTail : ∀ ctx', checkRefutationTreeWith checkPlugin onShard cTail ctx' bound = true →
      CtxHolds ctx' N → False) : False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  unfold checkRefutationTreeWith at hcheck
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_add_eq, nat_mul_eq,
    nat_beq_eq_beq] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i hpre_neg
    have hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
        !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1)) = true := by
      cases h : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
          decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
          !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1))
      · exact False.elim (hpre_neg (by rw [h]; rfl))
      · rfl
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_eq_false_iff_ne] at hpre
    rcases hpre with ⟨⟨⟨⟨hhi_empty, _⟩, _⟩, hm3⟩, hsig_ne⟩
    have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
    simp only [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨hall_pres, hch_ok⟩, h_tail⟩
    obtain ⟨hp_prime, _, hp_dvd_N, hp_odd, _, hp_ge_m, _,
      hp_not_ex, hp_not_excl, hctx_p⟩ := ctx_min_unassigned_prime h_qpn hctx hhi_nil hsig_ne
    set p := (N / ctx.prefixProd).minFac
    by_cases hp_le : p ≤ T
    · have hnot_lt : ¬ (T < nextOdd ctx.minPrime) := by omega
      unfold allUnassignedPrimesPresent at hall_pres
      simp only [cond_eq_ite, nat_blt_eq_decide, nat_add_eq, nat_div_eq, nat_sub_eq,
        hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hall_pres
      have hp_in := allUnassignedPrimesPresentLoop_at hall_pres hp_ge_m hp_le
        (by have := nextOdd_odd ctx.minPrime; omega) (by omega)
        (isPrimeBool_complete hp_prime) hp_odd hp_not_ex hp_not_excl
      rcases checkBranchNextChildren_mem hch_ok hp_in with
        ⟨eInit, wits, child, hsz, he_ev, he2, hrange, hchild_ok⟩
      have hp_pf : p ∈ N.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, Nat.ne_of_gt h_qpn.1⟩
      have hge : eInit ≤ N.factorization p := by
        by_contra hlt_e
        have hv_ev := qpn_factorization_even h_qpn p
        have hge2 := qpn_factorization_ge_two h_qpn hp_pf
        exact checkEvenRange_sound h_qpn
          (ctxHasPrime3_sound h_qpn hctx_p) (fun q hq => ctxHasPrime_sound h_qpn hctx_p hq)
          hp_pf ((eInit - 2) / 2) 2 (by decide) hrange
          (N.factorization p) hge2 (by omega) hv_ev rfl
      have hpow : p ^ (2 * (eInit / 2 - 1) + 2) ∣ N :=
        (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
      exact hrecChild child _ hsz hchild_ok
        (ctxHolds_withHigher hctx_p hodd_N hp_prime hp_odd hp_not_ex hpow)
    · have hctx_tail : CtxHolds (ctx.withMinPrime (T + 1)) N :=
        { hctx with
          min_prime_le := by
            intro q hq hqdvd hqnotpref hqnothi
            have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
              (Nat.mul_div_cancel' hctx.prefix_dvd).symm
            have hq_dvd_R : q ∣ N / ctx.prefixProd :=
              (hq.coprime_iff_not_dvd.mpr hqnotpref).dvd_of_dvd_mul_left (hN_eq ▸ hqdvd)
            have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_R
            have hq_min := hctx.min_prime_le q hq hqdvd hqnotpref hqnothi
            simp only [BranchCtx.withMinPrime, Nat.max_le]
            exact ⟨hq_min, by omega⟩ }
      exact hrecTail _ h_tail hctx_tail

lemma sound_sweepRange {α : Type}
    {checkPlugin : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {ln ld un ud lo hi depth bound N : Nat}
    {exceptions : BTree (Nat × List (Nat × ExpWitness) × UALBF.Kernel.RefutationTree α)}
    {ctx : BranchCtx}
    (hcheck : checkRefutationTreeWith checkPlugin onShard
      (.sweepRange ln ld un ud lo hi depth exceptions) ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N)
    (hrec : ∀ child ctx', sizeOf child < sizeOf exceptions →
      checkRefutationTreeWith checkPlugin onShard child ctx' bound = true →
      CtxHolds ctx' N → False) : False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  unfold checkRefutationTreeWith at hcheck
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_add_eq, nat_mul_eq,
    nat_beq_eq_beq, nat_sub_eq, nat_div_eq] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i hpre_neg
    have hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
        !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1) && decide (lo ≤ nextOdd ctx.minPrime) &&
        decide (bound < ctx.prefixProd * ((hi + 1) * (hi + 1)))) = true := by
      cases h : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
          decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
          !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1) && decide (lo ≤ nextOdd ctx.minPrime) &&
          decide (bound < ctx.prefixProd * ((hi + 1) * (hi + 1))))
      · exact False.elim (hpre_neg (by rw [h]; rfl))
      · rfl
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_eq_false_iff_ne] at hpre
    rcases hpre with ⟨⟨⟨⟨⟨⟨hhi_empty, _⟩, _⟩, _⟩, hsig_ne⟩, _⟩, hbnd⟩
    have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
    simp only [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hsweep, hex_ok⟩
    obtain ⟨hp_prime, _, hp_dvd_N, hp_odd, _, hp_ge_m, hmul_le,
      hp_not_ex, hp_not_excl, hctx_p⟩ := ctx_min_unassigned_prime h_qpn hctx hhi_nil hsig_ne
    set p := (N / ctx.prefixProd).minFac
    have hp_le_hi : p ≤ hi := by
      by_contra hgt
      have h1 : (hi + 1) * (hi + 1) ≤ p ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 := Nat.mul_le_mul_left ctx.prefixProd h1
      omega
    have hnot_lt : ¬ (hi < nextOdd ctx.minPrime) := by omega
    simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hsweep
    have hlook_some := allSweepPrimesInBTree_at hsweep hp_ge_m (by omega)
      (nextOdd_odd ctx.minPrime) hp_odd (isPrimeBool_complete hp_prime) hp_not_ex
      (by simpa [nat_beq_eq_beq] using hp_not_excl)
    rcases Option.isSome_iff_exists.mp hlook_some with ⟨v, hlook⟩
    rcases checkSweepExceptions_lookup hex_ok hlook with ⟨hsz, he_ev, he2, hrange, hchild_ok⟩
    have hp_pf : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, Nat.ne_of_gt h_qpn.1⟩
    have hge : v.1 ≤ N.factorization p := by
      by_contra hlt_e
      have hv_ev := qpn_factorization_even h_qpn p
      have hge2 := qpn_factorization_ge_two h_qpn hp_pf
      exact checkEvenRange_sound h_qpn
        (ctxHasPrime3_sound h_qpn hctx_p) (fun q hq => ctxHasPrime_sound h_qpn hctx_p hq)
        hp_pf ((v.1 - 2) / 2) 2 (by decide) hrange
        (N.factorization p) hge2 (by omega) hv_ev rfl
    have hpow : p ^ (2 * (v.1 / 2 - 1) + 2) ∣ N :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
    exact hrec v.2.2 _ hsz hchild_ok
      (ctxHolds_withHigher hctx_p hodd_N hp_prime hp_odd hp_not_ex hpow)

lemma sound_pInterval {α : Type}
    {checkPlugin : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {pCands : List (UALBF.Kernel.PCandidateNode (UALBF.Kernel.RefutationTree α))}
    {bound N : Nat} {ctx : BranchCtx}
    (hcheck : checkRefutationTreeWith checkPlugin onShard (.pInterval pCands) ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N)
    (hrec : ∀ child ctx', sizeOf child < sizeOf pCands →
      checkRefutationTreeWith checkPlugin onShard child ctx' bound = true →
      CtxHolds ctx' N → False) : False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  unfold checkRefutationTreeWith at hcheck
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_add_eq, nat_mul_eq,
    nat_beq_eq_beq] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i hpre_neg
    have hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
        !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1) &&
        decide (bound < ctx.prefixProd *
          ((nextOdd ctx.minPrime + 2 * pCands.length) *
            (nextOdd ctx.minPrime + 2 * pCands.length)))) = true := by
      cases h : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
          decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
          !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1) &&
          decide (bound < ctx.prefixProd *
            ((nextOdd ctx.minPrime + 2 * pCands.length) *
              (nextOdd ctx.minPrime + 2 * pCands.length))))
      · exact False.elim (hpre_neg (by rw [h]; rfl))
      · rfl
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_eq_false_iff_ne] at hpre
    rcases hpre with ⟨⟨⟨⟨⟨hhi_empty, _⟩, _⟩, _⟩, hsig_ne⟩, hbnd⟩
    have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
    obtain ⟨hp_prime, _, hp_dvd_N, hp_odd, _, hp_ge_m, hmul_le,
      hp_not_ex, _, hctx_p⟩ := ctx_min_unassigned_prime h_qpn hctx hhi_nil hsig_ne
    set p := (N / ctx.prefixProd).minFac
    have hp_lt_hi : p < nextOdd ctx.minPrime + 2 * pCands.length := by
      by_contra hge
      have h1 : (nextOdd ctx.minPrime + 2 * pCands.length) *
          (nextOdd ctx.minPrime + 2 * pCands.length) ≤ p ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 := Nat.mul_le_mul_left ctx.prefixProd h1
      omega
    rcases checkPCands_at hp_prime (nextOdd_odd ctx.minPrime) hp_odd hp_ge_m hp_lt_hi hcheck with
      ⟨eP, wits, child, hsz, he_ev, he2, hgap, hchild_ok⟩
    have hp_pf : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, Nat.ne_of_gt h_qpn.1⟩
    have hge : eP ≤ N.factorization p :=
      checkExpGap_sound h_qpn
        (ctxHasPrime3_sound h_qpn hctx_p) (fun q hq => ctxHasPrime_sound h_qpn hctx_p hq)
        hp_pf 2 eP wits (by decide) (qpn_factorization_ge_two h_qpn hp_pf) hgap
    have hpow : p ^ (2 * (eP / 2 - 1) + 2) ∣ N :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
    exact hrec child _ hsz hchild_ok
      (ctxHolds_withHigher hctx_p hodd_N hp_prime hp_odd hp_not_ex hpow)

lemma sound_p2Interval {α : Type}
    {checkPlugin : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {p2Hi bound N : Nat}
    {p2Cands : List (UALBF.Kernel.PCandidateNode (UALBF.Kernel.RefutationTree α))}
    {ctx : BranchCtx}
    (hcheck : checkRefutationTreeWith checkPlugin onShard (.p2Interval p2Hi p2Cands) ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N)
    (hrec : ∀ child ctx', sizeOf child < sizeOf p2Cands →
      checkRefutationTreeWith checkPlugin onShard child ctx' bound = true →
      CtxHolds ctx' N → False) : False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  unfold checkRefutationTreeWith at hcheck
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_add_eq, nat_mul_eq,
    nat_beq_eq_beq] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i hpre_neg
    have hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
        !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1) &&
        decide (p2Hi < nextOdd ctx.minPrime + 2 * p2Cands.length) &&
        decide (bound < ctx.prefixProd * ((p2Hi + 1) * (p2Hi + 1)))) = true := by
      cases h : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
          decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime) &&
          !(ctx.sigmaPrefix == 2 * ctx.prefixProd + 1) &&
          decide (p2Hi < nextOdd ctx.minPrime + 2 * p2Cands.length) &&
          decide (bound < ctx.prefixProd * ((p2Hi + 1) * (p2Hi + 1))))
      · exact False.elim (hpre_neg (by rw [h]; rfl))
      · rfl
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_eq_false_iff_ne] at hpre
    rcases hpre with ⟨⟨⟨⟨⟨⟨hhi_empty, _⟩, _⟩, _⟩, hsig_ne⟩, hp2_lt⟩, hbnd⟩
    have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
    obtain ⟨hp_prime, _, hp_dvd_N, hp_odd, _, hp_ge_m, hmul_le,
      hp_not_ex, _, hctx_p⟩ := ctx_min_unassigned_prime h_qpn hctx hhi_nil hsig_ne
    set p := (N / ctx.prefixProd).minFac
    have hp_le_hi : p ≤ p2Hi := by
      by_contra hgt
      have h1 : (p2Hi + 1) * (p2Hi + 1) ≤ p ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 := Nat.mul_le_mul_left ctx.prefixProd h1
      omega
    rcases checkPCands_at hp_prime (nextOdd_odd ctx.minPrime) hp_odd hp_ge_m (by omega) hcheck with
      ⟨eP, wits, child, hsz, he_ev, he2, hgap, hchild_ok⟩
    have hp_pf : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, Nat.ne_of_gt h_qpn.1⟩
    have hge : eP ≤ N.factorization p :=
      checkExpGap_sound h_qpn
        (ctxHasPrime3_sound h_qpn hctx_p) (fun q hq => ctxHasPrime_sound h_qpn hctx_p hq)
        hp_pf 2 eP wits (by decide) (qpn_factorization_ge_two h_qpn hp_pf) hgap
    have hpow : p ^ (2 * (eP / 2 - 1) + 2) ∣ N :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
    exact hrec child _ hsz hchild_ok
      (ctxHolds_withHigher hctx_p hodd_N hp_prime hp_odd hp_not_ex hpow)

end UALBF.Certificate.Soundness
