import Quasiperfect.Kernel.Soundness.TreeShard
import Quasiperfect.Kernel.ReflectiveCertSoundness.ExpWitness

/-!
# Certificate Soundness: Extended `RefutationTree` Constructor Helpers

Helper lemmas for the 7 extended `RefutationTree` constructors
(`splitExp`, `splitExpGap`, `liftExp`, `branchNext`, `sweepRange`,
`pInterval`, `p2Interval`) in `checkRefutationTreeWith_sound_of`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.ReflectiveCertSoundness

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

lemma ctxHasPrime_sound {ctx : BranchCtx} {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (h : ctxHasPrime ctx q = true) : q ∈ N.primeFactors := by
  unfold ctxHasPrime at h
  simp only [Bool.or_eq_true] at h
  rcases h with hex | hhi
  · unfold BranchCtx.hasExactPrime at hex
    rcases List.any_eq_true.mp hex with ⟨⟨p, e⟩, hmem, heq⟩
    simp only [nat_beq_eq_beq, beq_iff_eq] at heq
    subst heq
    obtain ⟨hp, _, he1, hexact⟩ := hctx.exact_valid p e hmem
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by omega)) hexact.1,
      Nat.ne_of_gt h_qpn.1⟩
  · unfold BranchCtx.hasAnyHigherPrime at hhi
    rcases List.any_eq_true.mp hhi with ⟨⟨p, k⟩, hmem, heq⟩
    simp only [nat_beq_eq_beq, beq_iff_eq] at heq
    subst heq
    obtain ⟨hp, hk1, hdvd, _⟩ := hctx.higher_valid p k hmem
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by omega)) hdvd,
      Nat.ne_of_gt h_qpn.1⟩

lemma ctxHasPrime3_sound {ctx : BranchCtx} {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (h : ctxHasPrime ctx 3 = true) : 3 ∣ N :=
  Nat.dvd_of_mem_primeFactors (ctxHasPrime_sound h_qpn hctx h)

lemma ctx_min_unassigned_prime {ctx : BranchCtx} {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (hhi_nil : ctx.higherDivs = [])
    (hneq : ctx.sigmaPrefix ≠ 2 * ctx.prefixProd + 1) :
    let R := N / ctx.prefixProd
    let p := R.minFac
    p.Prime ∧ p ∣ R ∧ p ∣ N ∧ p % 2 = 1 ∧ ¬ (p ∣ ctx.prefixProd) ∧
    nextOdd ctx.minPrime ≤ p ∧ ctx.prefixProd * p ^ 2 ≤ N ∧
    ctx.hasExactPrime p = false ∧ ctx.excluded.any (fun r => r == p) = false ∧
    CtxHolds (ctx.withMinPrimeChoice p) N := by
  intro R p
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hR_ne1 : R ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hN_eq
    have hs := hctx.prefix_sigma
    rw [← hN_eq, h_qpn.2] at hs
    exact hneq (by rw [hs, hN_eq])
  have hR_pos : 0 < R := by
    by_contra h0; have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [hR0, mul_zero] at hN_eq; have := h_qpn.1; omega
  have hR_gt1 : 1 < R := by omega
  have hp_prime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hR_gt1)
  have hp_dvd_R : p ∣ R := Nat.minFac_dvd R
  have hp_dvd_N : p ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hp_dvd_R _
  have hp_odd : p % 2 = 1 := odd_prime_of_dvd_odd hodd_N hp_prime hp_dvd_N
  have hp_not_pref : ¬ (p ∣ ctx.prefixProd) := by
    intro hd
    have hgcd : p ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hp_dvd_R
    rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
    exact hp_prime.not_dvd_one hgcd
  have hp_ge_m : nextOdd ctx.minPrime ≤ p :=
    nextOdd_le_of_odd hp_odd (hctx.min_prime_le p hp_prime hp_dvd_N hp_not_pref (by simp [hhi_nil]))
  rcases qpn_is_odd_square h_qpn with ⟨_, rootN, hrootN⟩
  have hp2_dvd_N : p ^ 2 ∣ N := by
    have hp_root : p ∣ rootN := hp_prime.dvd_of_dvd_pow (by rw [← hrootN]; exact hp_dvd_N)
    rcases hp_root with ⟨u, hu⟩
    exact ⟨u ^ 2, by rw [hrootN, hu]; ring⟩
  have hp2_cop : ctx.prefixProd.Coprime (p ^ 2) :=
    (hp_prime.coprime_iff_not_dvd.mpr hp_not_pref).symm.pow_right 2
  have hmul_le : ctx.prefixProd * p ^ 2 ≤ N :=
    Nat.le_of_dvd h_qpn.1 (hp2_cop.mul_dvd_of_dvd_of_dvd hctx.prefix_dvd hp2_dvd_N)
  have hp_not_exact : ctx.hasExactPrime p = false := by
    cases h : ctx.hasExactPrime p
    · rfl
    · exfalso
      unfold BranchCtx.hasExactPrime at h
      rcases List.any_eq_true.mp h with ⟨⟨p', e'⟩, hm, heq⟩
      simp only [nat_beq_eq_beq, beq_iff_eq] at heq
      rw [heq] at hm
      exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
  have hp_not_excl : ctx.excluded.any (fun r => r == p) = false := by
    cases h : ctx.excluded.any (fun r => r == p)
    · rfl
    · exfalso
      rcases List.any_eq_true.mp h with ⟨r, hm, heq⟩
      simp only [beq_iff_eq] at heq
      rw [heq] at hm
      exact hctx.excluded_not_dvd p hm hp_dvd_N
  have hctx_p : CtxHolds (ctx.withMinPrimeChoice p) N :=
    { exact_valid := hctx.exact_valid
      exact_nodup := hctx.exact_nodup
      prefix_pos := hctx.prefix_pos
      prefix_sq := hctx.prefix_sq
      prefix_dvd := hctx.prefix_dvd
      prefix_coprime := hctx.prefix_coprime
      prefix_sigma := hctx.prefix_sigma
      prefix_prime_dvd := hctx.prefix_prime_dvd
      excluded_not_dvd := hctx.excluded_not_dvd
      higher_valid := by
        intro q k hmem
        simp only [BranchCtx.withMinPrimeChoice, setHigherDiv, hhi_nil, removeHigherPrime,
          List.filter_nil, List.mem_singleton] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact ⟨hp_prime, by decide, hp2_dvd_N, hp_not_pref⟩
      higher_nodup := by
        simp [BranchCtx.withMinPrimeChoice, setHigherDiv, hhi_nil, removeHigherPrime]
      min_prime_le := by
        intro q hq hqdvd hqnotpref hqnothi
        have hq_ne_p : q ≠ p := fun heq => by
          subst heq; exact hqnothi 2 (by simp [BranchCtx.withMinPrimeChoice, setHigherDiv])
        have hq_dvd_R : q ∣ R := by
          have hcop_q : q.Coprime ctx.prefixProd := hq.coprime_iff_not_dvd.mpr hqnotpref
          rw [hN_eq] at hqdvd
          exact hcop_q.dvd_of_dvd_mul_left hqdvd
        have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_R
        have hq_odd := odd_prime_of_dvd_odd hodd_N hq hqdvd
        have hq_min := hctx.min_prime_le q hq hqdvd hqnotpref (by simp [hhi_nil])
        simp only [BranchCtx.withMinPrimeChoice, nat_add_eq, Nat.max_le]
        exact ⟨hq_min, by omega⟩
      fixed_suffix := hctx.fixed_suffix }
  exact ⟨hp_prime, hp_dvd_R, hp_dvd_N, hp_odd, hp_not_pref, hp_ge_m, hmul_le,
    hp_not_exact, hp_not_excl, hctx_p⟩

lemma allSweepPrimesInBTree_at {β : Type} {exceptions : BTree β} {ctx : BranchCtx} :
    ∀ {steps cur p : ℕ},
      allSweepPrimesInBTree exceptions ctx steps cur = true →
      cur ≤ p → p < cur + 2 * steps → cur % 2 = 1 → p % 2 = 1 →
      isPrimeBool p = true → ctx.hasExactPrime p = false →
      ctx.excluded.any (fun q => Nat.beq q p) = false →
      (lookupBTree p exceptions).isSome = true
  | 0, _, _, _, h1, h2, _, _, _, _, _ => by omega
  | steps + 1, cur, p, h, hle, hlt, hcur_odd, hp_odd, hp_b, hno_ex, hno_excl => by
    unfold allSweepPrimesInBTree at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : p = cur
    · subst heq
      rcases h with ⟨hcov, _⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', hp_b, hno_ex, hno_excl] at hcov
      rcases hcov with ((h1 | h2) | h3) | h4
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h2
      · exact Bool.noConfusion h3
      · exact h4
    · simp only [nat_add_eq] at h
      exact allSweepPrimesInBTree_at h.2 (by omega) (by omega) (by omega) hp_odd hp_b hno_ex hno_excl

lemma checkBranchNextChildren_mem {α : Type}
    {checkLeaf : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {ps : List (Nat × Nat × List (Nat × ExpWitness) × UALBF.Kernel.RefutationTree α)}
    {ctx : BranchCtx} {bound m T p : ℕ}
    (hch : checkRefutationTreeWith.checkBranchNextChildren checkLeaf onShard ps ctx bound m T = true)
    (hp : p ∈ ps.map Prod.fst) :
    ∃ eInit wits child,
      sizeOf child < sizeOf ps ∧
      eInit % 2 = 0 ∧ 2 ≤ eInit ∧
      checkEvenRange (ctxHasPrime (ctx.withMinPrimeChoice p) 3)
        (ctxHasPrime (ctx.withMinPrimeChoice p)) p wits ((eInit - 2) / 2) 2 = true ∧
      checkRefutationTreeWith checkLeaf onShard child
        ((ctx.withMinPrimeChoice p).withHigher p (eInit / 2 - 1)) bound = true := by
  induction ps with
  | nil => simp at hp
  | cons hd rest ih =>
    rcases hd with ⟨p', eInit, wits, child⟩
    unfold checkRefutationTreeWith.checkBranchNextChildren at hch
    simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_sub_eq,
      nat_div_eq, beq_iff_eq, decide_eq_true_eq] at hch
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · refine ⟨eInit, wits, child, ?_, hch.1.1.1.1.2, hch.1.1.1.2, hch.1.1.2, hch.1.2⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨eI, ws, ch, hsz, h1, h2, h3, h4⟩
      refine ⟨eI, ws, ch, ?_, h1, h2, h3, h4⟩
      simp only [List.cons.sizeOf_spec]; omega

lemma checkSweepExceptions_lookup {α : Type}
    {checkLeaf : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {t : BTree (Nat × List (Nat × ExpWitness) × UALBF.Kernel.RefutationTree α)}
    {ctx : BranchCtx} {bound p : ℕ}
    {v : Nat × List (Nat × ExpWitness) × UALBF.Kernel.RefutationTree α}
    (hch : checkRefutationTreeWith.checkSweepExceptions checkLeaf onShard t ctx bound = true)
    (hlook : lookupBTree p t = some v) :
    sizeOf v.2.2 < sizeOf t ∧
    v.1 % 2 = 0 ∧ 2 ≤ v.1 ∧
    checkEvenRange (ctxHasPrime (ctx.withMinPrimeChoice p) 3)
      (ctxHasPrime (ctx.withMinPrimeChoice p)) p v.2.1 ((v.1 - 2) / 2) 2 = true ∧
    checkRefutationTreeWith checkLeaf onShard v.2.2
      ((ctx.withMinPrimeChoice p).withHigher p (v.1 / 2 - 1)) bound = true := by
  induction t with
  | empty => simp [lookupBTree] at hlook
  | node k val l r ihl ihr =>
    rcases val with ⟨eInit, wits, child⟩
    unfold checkRefutationTreeWith.checkSweepExceptions at hch
    simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_sub_eq,
      nat_div_eq, beq_iff_eq, decide_eq_true_eq] at hch
    unfold lookupBTree at hlook
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_beq_eq_beq, nat_blt_eq_decide,
      beq_iff_eq, decide_eq_true_eq] at hlook
    split_ifs at hlook with heq hlt
    · subst heq
      injection hlook with hv; subst hv
      refine ⟨?_, hch.1.1.1.1.1.2, hch.1.1.1.1.2, hch.1.1.1.2, hch.1.1.2⟩
      simp +arith
    · rcases ihl hch.1.2 hlook with ⟨hsz, h1, h2, h3, h4⟩
      exact ⟨by simp +arith; omega, h1, h2, h3, h4⟩
    · rcases ihr hch.2 hlook with ⟨hsz, h1, h2, h3, h4⟩
      exact ⟨by simp +arith; omega, h1, h2, h3, h4⟩

lemma checkPCands_at {α : Type}
    {checkLeaf : α → BranchCtx → Nat → Bool} {onShard : String → BranchCtx → Bool}
    {cands : List (UALBF.Kernel.PCandidateNode (UALBF.Kernel.RefutationTree α))}
    {ctx : BranchCtx} {bound cur p : ℕ}
    (hp : p.Prime) (hcur_odd : cur % 2 = 1) (hp_odd : p % 2 = 1)
    (hle : cur ≤ p) (hlt : p < cur + 2 * cands.length)
    (hch : checkRefutationTreeWith.checkPCands checkLeaf onShard cands ctx bound cur = true) :
    ∃ eP wits child,
      sizeOf child < sizeOf cands ∧
      eP % 2 = 0 ∧ 2 ≤ eP ∧
      checkExpGap (ctxHasPrime (ctx.withMinPrimeChoice p) 3)
        (ctxHasPrime (ctx.withMinPrimeChoice p)) p 2 eP wits = true ∧
      checkRefutationTreeWith checkLeaf onShard child
        ((ctx.withMinPrimeChoice p).withHigher p (eP / 2 - 1)) bound = true := by
  induction cands generalizing cur with
  | nil => simp at hlt; omega
  | cons c rest ih =>
    cases c with
    | composite d =>
      unfold checkRefutationTreeWith.checkPCands at hch
      simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_beq,
        nat_mod_eq, nat_add_eq, decide_eq_true_eq, beq_iff_eq] at hch
      by_cases heq : p = cur
      · subst heq
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hch.1.2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
      · rcases ih (by omega) (by omega) (by simp at hlt; omega) hch.2 with ⟨eP, ws, ch, hsz, h1, h2, h3, h4⟩
        exact ⟨eP, ws, ch, by simp only [List.cons.sizeOf_spec]; omega, h1, h2, h3, h4⟩
    | primeRefute eP wits child =>
      unfold checkRefutationTreeWith.checkPCands at hch
      simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq,
        nat_sub_eq, nat_div_eq, decide_eq_true_eq, beq_iff_eq] at hch
      by_cases heq : p = cur
      · subst heq
        refine ⟨eP, wits, child, ?_, hch.1.1.1.1.2, hch.1.1.1.2, hch.1.1.2, hch.1.2⟩
        simp +arith
      · rcases ih (by omega) (by omega) (by simp at hlt; omega) hch.2 with ⟨eP', ws, ch, hsz, h1, h2, h3, h4⟩
        exact ⟨eP', ws, ch, by simp only [List.cons.sizeOf_spec]; omega, h1, h2, h3, h4⟩

end UALBF.Certificate.Soundness
