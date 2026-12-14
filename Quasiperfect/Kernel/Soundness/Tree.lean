import Quasiperfect.Kernel.StreamChecker
import Quasiperfect.Kernel.WitnessSoundness
import Quasiperfect.Kernel.Soundness.Leaves
/-!
# Certificate Soundness: Unified Tree-Traversal & Sharded Compositional Soundness

Unifies the structural tree-induction soundness proofs for `checkNode`,
`checkSkeletonNodeSorted`, `checkSkeletonNode`, and `checkShardTreeWithSpecs`
behind a single parameterized checker `checkTreeWith` and one induction theorem
`checkTreeWith_sound_of`, deriving `checkSkeletonNode_sound_of`,
`checkNode_sound`, `checkSkeletonNode_sound`, `Tree.checkCert_sound`,
`Tree.checkShardedCert_sound`, and `Tree.checkShardedStreamCert_sound` as
short corollaries.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

/-! ## Case-Split Exhaustiveness Lemmas -/

/-- For any odd perfect square `N` and prime `p`, either `¬ (p ∣ N)`,
    `ExactValuation p 2 N`, or `p^4 ∣ N`. -/
private lemma qpn_prime_power_trichotomy {N p : Nat}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) :
    ¬ (p ∣ N) ∨ ExactValuation p 2 N ∨ p ^ 4 ∣ N := by
  rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    simp at hm
    exact hN_ne hm
  set k := m.factorization p
  have hval : N.factorization p = 2 * k := by
    rw [hm, Nat.factorization_pow]
    simp [k]
  by_cases hk0 : k = 0
  · left
    intro hdvd
    have h1 : 1 ≤ N.factorization p := by
      have hp1 : p ^ 1 ∣ N := by simpa using hdvd
      exact (hp.pow_dvd_iff_le_factorization hN_ne).mp hp1
    omega
  · by_cases hk1 : k = 1
    · right; left
      constructor
      · exact (hp.pow_dvd_iff_le_factorization hN_ne).mpr (by omega)
      · intro h3
        have := (hp.pow_dvd_iff_le_factorization hN_ne).mp h3
        omega
    · right; right
      exact (hp.pow_dvd_iff_le_factorization hN_ne).mpr (by omega)

/-- For any odd perfect square `N`, prime `p`, and `e ≥ 1` with `p^(2e) ∣ N`,
    either `ExactValuation p (2e) N` or `p^(2e+2) ∣ N`. -/
private lemma qpn_prime_power_step {N p e : Nat}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (hdvd : p ^ (2 * e) ∣ N) :
    ExactValuation p (2 * e) N ∨ p ^ (2 * e + 2) ∣ N := by
  rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set k := m.factorization p
  have hval : N.factorization p = 2 * k := by
    rw [hm, Nat.factorization_pow]
    simp [k]
  have hle : 2 * e ≤ 2 * k := by
    have := (hp.pow_dvd_iff_le_factorization hN_ne).mp hdvd
    omega
  by_cases hke : k = e
  · left
    constructor
    · exact hdvd
    · intro hnext
      have := (hp.pow_dvd_iff_le_factorization hN_ne).mp hnext
      omega
  · right
    exact (hp.pow_dvd_iff_le_factorization hN_ne).mpr (by omega)

/-! ## Sorted Shard Specification Membership Lemmas -/

private lemma branchCtx_beq_eq {a b : BranchCtx} (h : (a == b) = true) : a = b := by
  rcases a with ⟨ev1, pp1, sp1, ex1, hd1, mp1, fs1⟩
  rcases b with ⟨ev2, pp2, sp2, ex2, hd2, mp2, fs2⟩
  dsimp only [BEq.beq, instBEqBranchCtx.beq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have h1' : ev1 = ev2 := eq_of_beq (show (ev1 == ev2) = true from h1)
  have h4' : ex1 = ex2 := eq_of_beq (show (ex1 == ex2) = true from h4)
  have h5' : hd1 = hd2 := eq_of_beq (show (hd1 == hd2) = true from h5)
  have h7' : fs1 = fs2 := eq_of_beq (show (fs1 == fs2) = true from h7)
  subst h1' h2 h3 h4' h5' h6 h7'
  rfl

/-- Every `ShardSpec` returned by `findShardSpecSortedAux` belongs to `specs.toList`
    and has matching `shardId`. -/
private lemma findShardSpecSortedAux_mem {specs : Array ShardSpec} {shardId : String}
    {lo hi fuel : Nat} {spec : ShardSpec}
    (h : findShardSpecSortedAux specs shardId lo hi fuel = some spec) :
    spec ∈ specs.toList ∧ spec.shardId = shardId := by
  induction fuel generalizing lo hi with
  | zero => simp [findShardSpecSortedAux] at h
  | succ fuel ih =>
    unfold findShardSpecSortedAux at h
    split at h
    · dsimp only at h
      split at h
      · rename_i hmid
        split at h
        · rename_i heq
          cases h
          exact ⟨Array.getElem_mem_toList hmid, beq_iff_eq.mp heq⟩
        · split at h
          · exact ih h
          · exact ih h
      · simp at h
    · simp at h

/-- Every `ShardSpec` returned by `findShardSpecSorted` belongs to `specs.toList`
    and has matching `shardId`. -/
theorem findShardSpecSorted_mem {specs : Array ShardSpec} {shardId : String} {spec : ShardSpec}
    (h : findShardSpecSorted specs shardId = some spec) :
    spec ∈ specs.toList ∧ spec.shardId = shardId :=
  findShardSpecSortedAux_mem h

private lemma mergeShardSpecs_mem {fuel : Nat} {xs ys : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ mergeShardSpecs fuel xs ys) :
    spec ∈ xs ∨ spec ∈ ys := by
  induction fuel generalizing xs ys with
  | zero =>
    unfold mergeShardSpecs at h
    exact List.mem_append.mp h
  | succ fuel ih =>
    cases xs with
    | nil =>
      unfold mergeShardSpecs at h
      exact Or.inr h
    | cons x xs' =>
      cases ys with
      | nil =>
        unfold mergeShardSpecs at h
        exact Or.inl h
      | cons y ys' =>
        unfold mergeShardSpecs at h
        split at h
        · rcases List.mem_cons.mp h with rfl | hrest
          · exact Or.inr (List.mem_cons_self ..)
          · rcases ih hrest with hx | hy
            · exact Or.inl hx
            · exact Or.inr (List.mem_cons_of_mem _ hy)
        · rcases List.mem_cons.mp h with rfl | hrest
          · exact Or.inl (List.mem_cons_self ..)
          · rcases ih hrest with hx | hy
            · exact Or.inl (List.mem_cons_of_mem _ hx)
            · exact Or.inr hy

private lemma splitShardSpecs_mem {xs l r : List ShardSpec}
    (hsplit : splitShardSpecs xs = (l, r)) :
    (∀ s ∈ l, s ∈ xs) ∧ (∀ s ∈ r, s ∈ xs) := by
  match xs with
  | [] =>
    simp [splitShardSpecs] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    simp
  | [x] =>
    simp [splitShardSpecs] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    simp
  | x :: y :: rest =>
    unfold splitShardSpecs at hsplit
    rcases hrec : splitShardSpecs rest with ⟨l', r'⟩
    rw [hrec] at hsplit
    dsimp only at hsplit
    injection hsplit with hl hr
    subst hl hr
    have ⟨ihl, ihr⟩ := splitShardSpecs_mem hrec
    constructor
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ihl s hs'))
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ihr s hs'))

private lemma mergeSortShardSpecsAux_mem {fuel : Nat} {xs : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ mergeSortShardSpecsAux fuel xs) :
    spec ∈ xs := by
  induction fuel generalizing xs with
  | zero => exact h
  | succ fuel ih =>
    match xs with
    | [] => exact h
    | [x] => exact h
    | x :: y :: rest =>
      unfold mergeSortShardSpecsAux at h
      rcases hsplit : splitShardSpecs (x :: y :: rest) with ⟨l, r⟩
      rw [hsplit] at h
      dsimp only at h
      have ⟨hl, hr⟩ := splitShardSpecs_mem hsplit
      rcases mergeShardSpecs_mem h with hmem | hmem
      · exact hl spec (ih hmem)
      · exact hr spec (ih hmem)

private lemma sortShardSpecs_mem {specs : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ (sortShardSpecs specs).toList) :
    spec ∈ specs := by
  unfold sortShardSpecs at h
  rw [List.toList_toArray] at h
  exact mergeSortShardSpecsAux_mem h

/-! ## Unified Parameterized Tree Checker & Induction Theorem -/

/-- Specification helper unifying `checkNode`, `checkSkeletonNodeSorted`, and
    `checkShardTreeWithSpecs` via a single `.shardRef` callback `onShard`. -/
private def checkTreeWith (onShard : String → BranchCtx → Bool)
    (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .shardRef shardId => onShard shardId ctx
  | .splitPrimePower p e notDiv exact higher pCert =>
    cond (!(isPrimeWithWitness p pCert && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)))) false
      (cond (ctx.hasHigherDiv p (Nat.mul 2 e))
        (checkTreeWith onShard exact (ctx.withExact p e) bound &&
         checkTreeWith onShard higher (ctx.withHigher p e) bound)
        (cond (Nat.beq e 1)
          (cond (ctx.hasAnyHigherPrime p) false
            (checkTreeWith onShard notDiv (ctx.withExcluded p) bound &&
             checkTreeWith onShard exact (ctx.withExact p 1) bound &&
             checkTreeWith onShard higher (ctx.withHigher p 1) bound))
          false))
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkTreeWith onShard noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren onShard children ctx bound m pMax &&
       checkTreeWith onShard tail (ctx.withMinPrime (Nat.add pMax 1)) bound)
  | .splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (let zm1 := Nat.add zMax 1
       Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul zm1 zm1) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren onShard children ctx bound)
where
  checkMinPrimeChildren (onShard : String → BranchCtx → Bool) :
      List (Nat × CertTree) → BranchCtx → Nat → Nat → Nat → Bool
    | [], _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, m, pMax =>
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => Nat.beq q p)) &&
      checkTreeWith onShard child (ctx.withMinPrimeChoice p) bound &&
      checkMinPrimeChildren onShard rest ctx bound m pMax
  checkChildren (onShard : String → BranchCtx → Bool) :
      List (Nat × CertTree) → BranchCtx → Nat → Bool
    | [], _, _ => true
    | (z, child) :: rest, ctx, bound =>
      checkTreeWith onShard child (ctx.withFixedSuffix z) bound &&
      checkChildren onShard rest ctx bound

private lemma checkTreeWith_checkChildren_mem {onShard : String → BranchCtx → Bool}
    {children : List (Nat × CertTree)} {ctx : BranchCtx} {bound z : Nat}
    (hch : checkTreeWith.checkChildren onShard children ctx bound = true)
    (hz : z ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkTreeWith onShard child (ctx.withFixedSuffix z) bound = true := by
  induction children with
  | nil => simp at hz
  | cons p rest ih =>
    rcases p with ⟨z', t⟩
    simp only [checkTreeWith.checkChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · refine ⟨t, ?_, hch.1⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

private lemma checkTreeWith_checkMinPrimeChildren_mem {onShard : String → BranchCtx → Bool}
    {children : List (Nat × CertTree)} {ctx : BranchCtx} {bound m pMax p : Nat}
    (hch : checkTreeWith.checkMinPrimeChildren onShard children ctx bound m pMax = true)
    (hp : p ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkTreeWith onShard child (ctx.withMinPrimeChoice p) bound = true := by
  induction children with
  | nil => simp at hp
  | cons pair rest ih =>
    rcases pair with ⟨p', t⟩
    simp only [checkTreeWith.checkMinPrimeChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · refine ⟨t, ?_, hch.1.2⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

/-- Unified structural soundness induction for `checkTreeWith`: given a refutation
    oracle `href` for every `.shardRef` accepted by `onShard`, any accepted tree
    refutes `N`. -/
private theorem checkTreeWith_sound_of (onShard : String → BranchCtx → Bool)
    (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (hcheck : checkTreeWith onShard tree ctx bound = true)
    (href : ∀ shardId ctx', onShard shardId ctx' = true → CtxHolds ctx' N → False)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound hcheck hctx hN_le h_qpn
  | .shardRef shardId =>
    exact href shardId ctx hcheck hctx
  | .splitPrimePower p e notDiv exact higher pCert =>
    unfold checkTreeWith at hcheck
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_mul_eq] at hcheck
    split at hcheck
    · simp at hcheck
    · rename_i hcond
      simp only [Bool.not_eq_true'] at hcond
      have hpre : isPrimeWithWitness p pCert = true ∧ p % 2 = 1 ∧ 1 ≤ e ∧
          ctx.hasExactPrime p = false ∧ ctx.excluded.any (fun q => q == p) = false := by
        by_contra hneg
        have hfalse : (isPrimeWithWitness p pCert && (p % 2 == 1) && decide (1 ≤ e) &&
            !ctx.hasExactPrime p && !ctx.excluded.any (fun q => q == p)) = false := by
          cases h1 : isPrimeWithWitness p pCert <;> cases h2 : (p % 2 == 1) <;>
            cases h3 : decide (1 ≤ e) <;> cases h4 : ctx.hasExactPrime p <;>
            cases h5 : ctx.excluded.any (fun q => q == p) <;> simp_all
        simp [hfalse] at hcond
      rcases hpre with ⟨hp_prime_b, hp_odd, he1, hp_not_exact, _⟩
      have hp_prime : p.Prime := WitnessSoundness.isPrimeWithWitness_sound p pCert hp_prime_b
      split at hcheck
      · rename_i hhas_hi_true
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨h_ex, h_hi⟩
        have hp2e_dvd : p ^ (2 * e) ∣ N := by
          unfold BranchCtx.hasHigherDiv at hhas_hi_true
          rw [List.any_eq_true] at hhas_hi_true
          rcases hhas_hi_true with ⟨⟨p', k'⟩, hmem, hpk⟩
          simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpk
          rcases hpk with ⟨hp_eq, hk_eq⟩
          rw [← hp_eq, ← hk_eq]
          exact (hctx.higher_valid p' k' hmem).2.2.1
        rcases qpn_prime_power_step h_qpn hp_prime hp2e_dvd with h_exact | h_higher
        · exact checkTreeWith_sound_of onShard exact (ctx.withExact p e) bound N h_ex href
            (ctxHolds_withExact hctx hodd_N hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
        · exact checkTreeWith_sound_of onShard higher (ctx.withHigher p e) bound N h_hi href
            (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h_higher) hN_le h_qpn
      · split at hcheck
        · rename_i heq1
          simp only [beq_iff_eq] at heq1
          subst heq1
          split at hcheck
          · simp at hcheck
          · simp only [Bool.and_eq_true] at hcheck
            rcases hcheck with ⟨⟨h_nd, h_ex⟩, h_hi⟩
            rcases qpn_prime_power_trichotomy h_qpn hp_prime with h1 | h2 | h3
            · exact checkTreeWith_sound_of onShard notDiv (ctx.withExcluded p) bound N h_nd href
                (ctxHolds_withExcluded hctx hodd_N hp_odd h1) hN_le h_qpn
            · exact checkTreeWith_sound_of onShard exact (ctx.withExact p 1) bound N h_ex href
                (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact h2) hN_le h_qpn
            · exact checkTreeWith_sound_of onShard higher (ctx.withHigher p 1) bound N h_hi href
                (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h3) hN_le h_qpn
        · simp at hcheck
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    unfold checkTreeWith at hcheck
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_add_eq] at hcheck
    split at hcheck
    · simp at hcheck
    · rename_i hpre_neg
      have hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
          decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime)) = true := by
        cases h : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
            decide (0 < ctx.prefixProd) && decide (3 ≤ nextOdd ctx.minPrime))
        · simp [h] at hpre_neg
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
      rcases hpre with ⟨⟨⟨hhi_empty, _⟩, _⟩, hm3⟩
      have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
      simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨⟨⟨h_nomore, hall_pres⟩, hch_ok⟩, h_tail⟩
      set m := nextOdd ctx.minPrime
      have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
      set R := N / ctx.prefixProd
      have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
      by_cases hR1 : R = 1
      · have hNz1 : N = ctx.prefixProd * (1 * 1) := by rw [hN_eq, hR1, Nat.mul_one]
        have hctx1 : CtxHolds (ctx.withFixedSuffix 1) N :=
          { hctx with
            fixed_suffix := by
              intro z0 hz0
              simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
              subst hz0
              exact hNz1 }
        exact checkTreeWith_sound_of onShard noMore (ctx.withFixedSuffix 1) bound N
          h_nomore href hctx1 hN_le h_qpn
      · have hR_pos : 0 < R := by
          by_contra h0
          have h0' : R = 0 := Nat.eq_zero_of_not_pos h0
          rw [h0', Nat.mul_zero] at hN_eq
          have := h_qpn.1
          omega
        have hR_gt1 : 1 < R := by omega
        set p := R.minFac
        have hp_prime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hR_gt1)
        have hp_dvd_R : p ∣ R := Nat.minFac_dvd R
        have hp_dvd_N : p ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hp_dvd_R _
        have hp_odd : p % 2 = 1 := odd_prime_of_dvd_odd hodd_N hp_prime hp_dvd_N
        have hp_not_pref : ¬ (p ∣ ctx.prefixProd) := by
          intro hd
          have hgcd : p ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hp_dvd_R
          rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
          exact hp_prime.not_dvd_one hgcd
        have hp_ge_m : m ≤ p := by
          have hp_min := hctx.min_prime_le p hp_prime hp_dvd_N hp_not_pref (by simp [hhi_nil])
          exact nextOdd_le_of_odd hp_odd hp_min
        by_cases hp_le : p ≤ pMax
        · have hnot_lt : ¬ (pMax < m) := by omega
          unfold allUnassignedPrimesPresent at hall_pres
          simp only [cond_eq_ite, nat_blt_eq_decide, nat_add_eq, nat_div_eq, nat_sub_eq,
            hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hall_pres
          have hp_not_exact : ctx.hasExactPrime p = false := by
            cases h : ctx.hasExactPrime p
            · rfl
            · exfalso
              unfold BranchCtx.hasExactPrime at h
              rw [List.any_eq_true] at h
              rcases h with ⟨⟨p', e'⟩, hm, heq⟩
              simp only [nat_beq_eq_beq, beq_iff_eq] at heq
              rw [heq] at hm
              exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
          have hp_not_excl : ctx.excluded.any (fun r => r == p) = false := by
            cases h : ctx.excluded.any (fun r => r == p)
            · rfl
            · exfalso
              rw [List.any_eq_true] at h
              rcases h with ⟨r, hm, heq⟩
              simp only [beq_iff_eq] at heq
              rw [heq] at hm
              exact hctx.excluded_not_dvd p hm hp_dvd_N
          have hp_in := allUnassignedPrimesPresentLoop_at hall_pres hp_ge_m hp_le
            (by omega) (by omega) (isPrimeBool_complete hp_prime) hp_odd hp_not_exact hp_not_excl
          rcases checkTreeWith_checkMinPrimeChildren_mem hch_ok hp_in with ⟨child, hsz, hchild_ok⟩
          rcases qpn_is_odd_square h_qpn with ⟨_, rootN, hrootN⟩
          have hp2_dvd_N : p ^ 2 ∣ N := by
            have hp_root : p ∣ rootN := hp_prime.dvd_of_dvd_pow (by rw [← hrootN]; exact hp_dvd_N)
            rcases hp_root with ⟨u, hu⟩
            exact ⟨u ^ 2, by rw [hrootN, hu]; ring⟩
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
                have hq_ne_p : q ≠ p := by
                  intro h
                  subst h
                  exact hqnothi 2 (by simp [BranchCtx.withMinPrimeChoice, setHigherDiv])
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
          exact checkTreeWith_sound_of onShard child (ctx.withMinPrimeChoice p) bound N
            hchild_ok href hctx_p hN_le h_qpn
        · have hctx_tail : CtxHolds (ctx.withMinPrime (pMax + 1)) N :=
            { hctx with
              min_prime_le := by
                intro q hq hqdvd hqnotpref hqnothi
                have hq_dvd_R : q ∣ R := by
                  have hcop_q : q.Coprime ctx.prefixProd := hq.coprime_iff_not_dvd.mpr hqnotpref
                  rw [hN_eq] at hqdvd
                  exact hcop_q.dvd_of_dvd_mul_left hqdvd
                have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_R
                have hq_min := hctx.min_prime_le q hq hqdvd hqnotpref hqnothi
                simp only [BranchCtx.withMinPrime, Nat.max_le]
                exact ⟨hq_min, by omega⟩ }
          exact checkTreeWith_sound_of onShard tail (ctx.withMinPrime (pMax + 1)) bound N
            h_tail href hctx_tail hN_le h_qpn
  | .splitBipartition zMax children =>
    unfold checkTreeWith at hcheck
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_add_eq, nat_blt_eq_decide, nat_div_eq,
      nat_mul_eq] at hcheck
    split at hcheck
    · simp at hcheck
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨hzmax_ok, hall_adm⟩, hch_ok⟩
      rcases qpn_is_odd_square h_qpn with ⟨hodd_N, m, hm⟩
      rcases hctx.prefix_sq with ⟨a, ha⟩
      have ha2_dvd_m2 : a ^ 2 ∣ m ^ 2 := by
        rw [← ha, ← hm]
        exact hctx.prefix_dvd
      have ha_dvd_m : a ∣ m := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ha2_dvd_m2
      rcases ha_dvd_m with ⟨z, hz⟩
      have hNz : N = ctx.prefixProd * (z * z) := by
        rw [hm, hz, ha]
        ring
      have hz_pos : 1 ≤ z := by
        by_contra h0
        have : z = 0 := by omega
        rw [this] at hNz
        simp at hNz
        have := h_qpn.1
        omega
      have hz_odd : z % 2 = 1 := by
        rcases hodd_N with ⟨k, hk⟩
        by_contra hne
        have hev : 2 ∣ z := by omega
        rcases hev with ⟨r, hr⟩
        have h2N : 2 ∣ N := ⟨ctx.prefixProd * (r * (2 * r)), by rw [hNz, hr]; ring⟩
        rcases h2N with ⟨j, hj⟩
        omega
      have hz_exact : ctx.exactVals.all (fun pe => !(z % pe.1 == 0)) = true := by
        rw [List.all_eq_true]
        intro ⟨p, e⟩ hmem
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hmod0
        have hp_dvd_z : p ∣ z := Nat.dvd_of_mod_eq_zero hmod0
        have hp_prime : p.Prime := (hctx.exact_valid p e hmem).1
        have hp_dvd_pref : p ∣ ctx.prefixProd := (hctx.prefix_prime_dvd p hp_prime).mpr ⟨e, hmem⟩
        have hdiv_eq : N / ctx.prefixProd = z * z := by
          rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        have hp_dvd_NR : p ∣ N / ctx.prefixProd := by
          rw [hdiv_eq]
          exact dvd_mul_of_dvd_left hp_dvd_z z
        have hgcd : p ∣ Nat.gcd ctx.prefixProd (N / ctx.prefixProd) :=
          Nat.dvd_gcd hp_dvd_pref hp_dvd_NR
        rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
        exact hp_prime.not_dvd_one hgcd
      have hz_excl : ctx.excluded.all (fun p => !(z % p == 0)) = true := by
        rw [List.all_eq_true]
        intro p hmem
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hmod0
        have hp_dvd_z : p ∣ z := Nat.dvd_of_mod_eq_zero hmod0
        have hp_dvd_N : p ∣ N := by
          rw [hNz]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp_dvd_z z) _
        exact hctx.excluded_not_dvd p hmem hp_dvd_N
      have hz_adm : isAdmissibleSuffixRoot ctx z = true := by
        unfold isAdmissibleSuffixRoot
        simp only [nat_ble_eq_decide, nat_beq_eq_beq, nat_mod_eq, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨⟨hz_pos, hz_odd⟩, hz_exact⟩, hz_excl⟩
      have hz_le : z ≤ zMax := by
        have h1 : ctx.prefixProd * (z * z) ≤ bound := by rw [← hNz]; exact hN_le
        have h2 : z * z ≤ bound / ctx.prefixProd :=
          (Nat.le_div_iff_mul_le hctx.prefix_pos).mpr (by rw [Nat.mul_comm]; exact h1)
        by_contra hgt
        have h3 : zMax + 1 ≤ z := by omega
        have h4 : (zMax + 1) * (zMax + 1) ≤ z * z := Nat.mul_le_mul h3 h3
        omega
      unfold allAdmissiblePresent at hall_adm
      rw [List.all_eq_true] at hall_adm
      have hz_in := hall_adm z (List.mem_range.mpr (by rw [nat_add_eq]; omega))
      simp only [cond_eq_ite, nat_beq_eq_beq, hz_adm, ↓reduceIte, List.any_eq_true,
        beq_iff_eq] at hz_in
      rcases hz_in with ⟨z', hz'mem, rfl⟩
      rcases checkTreeWith_checkChildren_mem hch_ok hz'mem with ⟨child, hsz, hchild_ok⟩
      have hctx_z : CtxHolds (ctx.withFixedSuffix z') N :=
        { hctx with
          fixed_suffix := by
            intro z0 hz0
            simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
            subst hz0
            exact hNz }
      exact checkTreeWith_sound_of onShard child (ctx.withFixedSuffix z') bound N
        hchild_ok href hctx_z hN_le h_qpn
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega

/-! ## Equivalence of Core Checkers to `checkTreeWith` -/

private lemma checkTreeWith_congr {f g : String → BranchCtx → Bool}
    (hfg : ∀ s c, f s c = g s c) (tree : CertTree) (ctx : BranchCtx) (bound : Nat) :
    checkTreeWith f tree ctx bound = checkTreeWith g tree ctx bound := by
  have hfun : f = g := funext fun s => funext fun c => hfg s c
  rw [hfun]

private lemma checkTreeWith_mono {f g : String → BranchCtx → Bool}
    (hfg : ∀ s c, f s c = true → g s c = true)
    (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (h : checkTreeWith f tree ctx bound = true) :
    checkTreeWith g tree ctx bound = true := by
  match tree with
  | .leaf reason =>
    simpa [checkTreeWith] using h
  | .shardRef shardId =>
    exact hfg shardId ctx h
  | .splitPrimePower p e notDiv exact higher pCert =>
    simp only [checkTreeWith, cond_eq_ite] at h ⊢
    split at h
    · exact False.elim (Bool.false_ne_true h)
    · rename_i h1
      rw [if_neg h1]
      split at h
      · rename_i h2
        rw [if_pos h2]
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨checkTreeWith_mono hfg exact _ bound h.1,
               checkTreeWith_mono hfg higher _ bound h.2⟩
      · rename_i h2
        rw [if_neg h2]
        split at h
        · rename_i h3
          rw [if_pos h3]
          split at h
          · exact False.elim (Bool.false_ne_true h)
          · rename_i h4
            rw [if_neg h4]
            simp only [Bool.and_eq_true] at h ⊢
            rcases h with ⟨⟨hnd, hex⟩, hhi⟩
            exact ⟨⟨checkTreeWith_mono hfg notDiv _ bound hnd,
                    checkTreeWith_mono hfg exact _ bound hex⟩,
                   checkTreeWith_mono hfg higher _ bound hhi⟩
        · exact False.elim (Bool.false_ne_true h)
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    simp only [checkTreeWith, cond_eq_ite] at h ⊢
    split at h
    · exact False.elim (Bool.false_ne_true h)
    · rename_i h1
      rw [if_neg h1]
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨⟨hnm, hall⟩, hch⟩, htl⟩
      refine ⟨⟨⟨checkTreeWith_mono hfg noMore _ bound hnm, hall⟩, ?_⟩,
              checkTreeWith_mono hfg tail _ bound htl⟩
      have hloop : ∀ cs, (∀ pc ∈ cs, sizeOf pc.2 < sizeOf children) →
          checkTreeWith.checkMinPrimeChildren f cs ctx bound (nextOdd ctx.minPrime) pMax = true →
          checkTreeWith.checkMinPrimeChildren g cs ctx bound (nextOdd ctx.minPrime) pMax = true := by
        intro cs hsz hcs
        induction cs with
        | nil => rfl
        | cons pc rest ih =>
          rcases pc with ⟨p, child⟩
          simp only [checkTreeWith.checkMinPrimeChildren, Bool.and_eq_true] at hcs ⊢
          rcases hcs with ⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩, hchild⟩, hrest⟩
          have hlt : sizeOf child < sizeOf children := hsz (p, child) (List.mem_cons_self ..)
          exact ⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩,
            checkTreeWith_mono hfg child _ bound hchild⟩,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) hrest⟩
      refine hloop children (fun pc hmem => ?_) hch
      have h1' : sizeOf pc.2 < sizeOf pc := by cases pc; simp
      have h2' : sizeOf pc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega
  | .splitBipartition zMax children =>
    simp only [checkTreeWith, cond_eq_ite] at h ⊢
    split at h
    · exact False.elim (Bool.false_ne_true h)
    · rename_i h1
      rw [if_neg h1]
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨hb, hall⟩, hch⟩
      refine ⟨⟨hb, hall⟩, ?_⟩
      have hloop : ∀ cs, (∀ zc ∈ cs, sizeOf zc.2 < sizeOf children) →
          checkTreeWith.checkChildren f cs ctx bound = true →
          checkTreeWith.checkChildren g cs ctx bound = true := by
        intro cs hsz hcs
        induction cs with
        | nil => rfl
        | cons zc rest ih =>
          rcases zc with ⟨z, child⟩
          simp only [checkTreeWith.checkChildren, Bool.and_eq_true] at hcs ⊢
          have hlt : sizeOf child < sizeOf children := hsz (z, child) (List.mem_cons_self ..)
          exact ⟨checkTreeWith_mono hfg child _ bound hcs.1,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) hcs.2⟩
      refine hloop children (fun zc hmem => ?_) hch
      have h1' : sizeOf zc.2 < sizeOf zc := by cases zc; simp
      have h2' : sizeOf zc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega
termination_by sizeOf tree
decreasing_by
  all_goals
    simp_wf
    try omega

private lemma checkNode_eq_checkTreeWith (tree : CertTree) (ctx : BranchCtx) (bound : Nat) :
    checkNode tree ctx bound = checkTreeWith (fun _ _ => false) tree ctx bound := by
  match tree with
  | .leaf _ => rfl
  | .shardRef _ => rfl
  | .splitPrimePower p e notDiv exact higher pCert =>
    unfold checkNode checkTreeWith
    rw [checkNode_eq_checkTreeWith exact, checkNode_eq_checkTreeWith higher,
        checkNode_eq_checkTreeWith notDiv, checkNode_eq_checkTreeWith exact,
        checkNode_eq_checkTreeWith higher]
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    unfold checkNode checkTreeWith
    have hloop : ∀ cs, (∀ pc ∈ cs, sizeOf pc.2 < sizeOf children) →
        checkNode.checkMinPrimeChildren cs ctx bound (nextOdd ctx.minPrime) pMax =
        checkTreeWith.checkMinPrimeChildren (fun _ _ => false) cs ctx bound (nextOdd ctx.minPrime) pMax := by
      intro cs hsz
      induction cs with
      | nil => rfl
      | cons pc rest ih =>
        rcases pc with ⟨p, child⟩
        unfold checkNode.checkMinPrimeChildren checkTreeWith.checkMinPrimeChildren
        have hlt : sizeOf child < sizeOf children := hsz (p, child) (List.mem_cons_self ..)
        rw [checkNode_eq_checkTreeWith child, ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    have hch := hloop children (fun pc hmem => by
      have h1' : sizeOf pc.2 < sizeOf pc := by cases pc; simp
      have h2' : sizeOf pc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega)
    simp only [checkNode_eq_checkTreeWith noMore, checkNode_eq_checkTreeWith tail, hch]
  | .splitBipartition zMax children =>
    unfold checkNode checkTreeWith
    have hloop : ∀ cs, (∀ zc ∈ cs, sizeOf zc.2 < sizeOf children) →
        checkNode.checkChildren cs ctx bound =
        checkTreeWith.checkChildren (fun _ _ => false) cs ctx bound := by
      intro cs hsz
      induction cs with
      | nil => rfl
      | cons zc rest ih =>
        rcases zc with ⟨z, child⟩
        unfold checkNode.checkChildren checkTreeWith.checkChildren
        have hlt : sizeOf child < sizeOf children := hsz (z, child) (List.mem_cons_self ..)
        rw [checkNode_eq_checkTreeWith child, ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    rw [hloop children (fun zc hmem => by
      have h1' : sizeOf zc.2 < sizeOf zc := by cases zc; simp
      have h2' : sizeOf zc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega)]
termination_by sizeOf tree
decreasing_by
  all_goals
    simp_wf
    try omega

private def skeletonShardFn (specs : Array ShardSpec) (shardId : String) (ctx : BranchCtx) : Bool :=
  match findShardSpecSorted specs shardId with
  | some spec => spec.expectedCtx == ctx
  | none => false

private def shardWithSpecsFn (specs : Array ShardSpec) (level : Nat)
    (shardId : String) (ctx : BranchCtx) : Bool :=
  cond (Nat.beq level 0) false
    (match findShardSpecSorted specs shardId with
     | some spec => spec.expectedCtx == ctx && Nat.blt spec.level level
     | none => false)

private lemma checkSkeletonNodeSorted_eq_checkTreeWith (tree : CertTree) (ctx : BranchCtx)
    (bound : Nat) (specs : Array ShardSpec) :
    checkSkeletonNodeSorted tree ctx bound specs =
      checkTreeWith (skeletonShardFn specs) tree ctx bound := by
  match tree with
  | .leaf _ => rfl
  | .shardRef _ => rfl
  | .splitPrimePower p e notDiv exact higher pCert =>
    unfold checkSkeletonNodeSorted checkTreeWith
    rw [checkSkeletonNodeSorted_eq_checkTreeWith exact,
        checkSkeletonNodeSorted_eq_checkTreeWith higher,
        checkSkeletonNodeSorted_eq_checkTreeWith notDiv,
        checkSkeletonNodeSorted_eq_checkTreeWith exact,
        checkSkeletonNodeSorted_eq_checkTreeWith higher]
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    unfold checkSkeletonNodeSorted checkTreeWith
    have hloop : ∀ cs, (∀ pc ∈ cs, sizeOf pc.2 < sizeOf children) →
        checkSkeletonNodeSorted.checkMinPrimeChildren cs ctx bound specs (nextOdd ctx.minPrime) pMax =
        checkTreeWith.checkMinPrimeChildren (skeletonShardFn specs) cs ctx bound (nextOdd ctx.minPrime) pMax := by
      intro cs hsz
      induction cs with
      | nil => rfl
      | cons pc rest ih =>
        rcases pc with ⟨p, child⟩
        unfold checkSkeletonNodeSorted.checkMinPrimeChildren checkTreeWith.checkMinPrimeChildren
        have hlt : sizeOf child < sizeOf children := hsz (p, child) (List.mem_cons_self ..)
        rw [checkSkeletonNodeSorted_eq_checkTreeWith child,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    have hch := hloop children (fun pc hmem => by
      have h1' : sizeOf pc.2 < sizeOf pc := by cases pc; simp
      have h2' : sizeOf pc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega)
    simp only [checkSkeletonNodeSorted_eq_checkTreeWith noMore,
      checkSkeletonNodeSorted_eq_checkTreeWith tail, hch]
  | .splitBipartition zMax children =>
    unfold checkSkeletonNodeSorted checkTreeWith
    have hloop : ∀ cs, (∀ zc ∈ cs, sizeOf zc.2 < sizeOf children) →
        checkSkeletonNodeSorted.checkChildren cs ctx bound specs =
        checkTreeWith.checkChildren (skeletonShardFn specs) cs ctx bound := by
      intro cs hsz
      induction cs with
      | nil => rfl
      | cons zc rest ih =>
        rcases zc with ⟨z, child⟩
        unfold checkSkeletonNodeSorted.checkChildren checkTreeWith.checkChildren
        have hlt : sizeOf child < sizeOf children := hsz (z, child) (List.mem_cons_self ..)
        rw [checkSkeletonNodeSorted_eq_checkTreeWith child,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    rw [hloop children (fun zc hmem => by
      have h1' : sizeOf zc.2 < sizeOf zc := by cases zc; simp
      have h2' : sizeOf zc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega)]
termination_by sizeOf tree
decreasing_by
  all_goals
    simp_wf
    try omega

private lemma checkShardTreeWithSpecs_eq_checkTreeWith (tree : CertTree) (ctx : BranchCtx)
    (bound : Nat) (specs : Array ShardSpec) (level : Nat) :
    checkShardTreeWithSpecs tree ctx bound specs level =
      checkTreeWith (shardWithSpecsFn specs level) tree ctx bound := by
  match tree with
  | .leaf _ => rfl
  | .shardRef _ => rfl
  | .splitPrimePower p e notDiv exact higher pCert =>
    unfold checkShardTreeWithSpecs checkTreeWith
    rw [checkShardTreeWithSpecs_eq_checkTreeWith exact,
        checkShardTreeWithSpecs_eq_checkTreeWith higher,
        checkShardTreeWithSpecs_eq_checkTreeWith notDiv,
        checkShardTreeWithSpecs_eq_checkTreeWith exact,
        checkShardTreeWithSpecs_eq_checkTreeWith higher]
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    unfold checkShardTreeWithSpecs checkTreeWith
    have hloop : ∀ cs, (∀ pc ∈ cs, sizeOf pc.2 < sizeOf children) →
        checkShardTreeWithSpecs.checkMinPrimeChildren cs ctx bound specs level (nextOdd ctx.minPrime) pMax =
        checkTreeWith.checkMinPrimeChildren (shardWithSpecsFn specs level) cs ctx bound (nextOdd ctx.minPrime) pMax := by
      intro cs hsz
      induction cs with
      | nil => rfl
      | cons pc rest ih =>
        rcases pc with ⟨p, child⟩
        unfold checkShardTreeWithSpecs.checkMinPrimeChildren checkTreeWith.checkMinPrimeChildren
        have hlt : sizeOf child < sizeOf children := hsz (p, child) (List.mem_cons_self ..)
        rw [checkShardTreeWithSpecs_eq_checkTreeWith child,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    have hch := hloop children (fun pc hmem => by
      have h1' : sizeOf pc.2 < sizeOf pc := by cases pc; simp
      have h2' : sizeOf pc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega)
    simp only [checkShardTreeWithSpecs_eq_checkTreeWith noMore,
      checkShardTreeWithSpecs_eq_checkTreeWith tail, hch]
  | .splitBipartition zMax children =>
    unfold checkShardTreeWithSpecs checkTreeWith
    have hloop : ∀ cs, (∀ zc ∈ cs, sizeOf zc.2 < sizeOf children) →
        checkShardTreeWithSpecs.checkChildren cs ctx bound specs level =
        checkTreeWith.checkChildren (shardWithSpecsFn specs level) cs ctx bound := by
      intro cs hsz
      induction cs with
      | nil => rfl
      | cons zc rest ih =>
        rcases zc with ⟨z, child⟩
        unfold checkShardTreeWithSpecs.checkChildren checkTreeWith.checkChildren
        have hlt : sizeOf child < sizeOf children := hsz (z, child) (List.mem_cons_self ..)
        rw [checkShardTreeWithSpecs_eq_checkTreeWith child,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))]
    rw [hloop children (fun zc hmem => by
      have h1' : sizeOf zc.2 < sizeOf zc := by cases zc; simp
      have h2' : sizeOf zc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega)]
termination_by sizeOf tree
decreasing_by
  all_goals
    simp_wf
    try omega

/-- Monolithic `checkNode` coincides with `checkSkeletonNode` on an empty shard list. -/
theorem checkNode_eq_checkSkeletonNode_nil (tree : CertTree) (ctx : BranchCtx) (bound : Nat) :
    checkNode tree ctx bound = checkSkeletonNode tree ctx bound [] := by
  unfold checkSkeletonNode
  rw [checkNode_eq_checkTreeWith, checkSkeletonNodeSorted_eq_checkTreeWith]
  apply checkTreeWith_congr
  intro shardId ctx'
  simp [skeletonShardFn, sortShardSpecs, mergeSortShardSpecsAux, findShardSpecSorted,
    findShardSpecSortedAux]

/-! ## Unified Skeleton, Monolithic, and Multi-Level Sharded Soundness Corollaries -/

/-- Generalized skeleton soundness theorem parameterized by a shard-refutation oracle `href`. -/
theorem checkSkeletonNode_sound_of (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : List ShardSpec)
    (hskel : checkSkeletonNode tree ctx bound specs = true)
    (href : ∀ spec ∈ specs, CtxHolds spec.expectedCtx N → False)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkSkeletonNode at hskel
  rw [checkSkeletonNodeSorted_eq_checkTreeWith] at hskel
  refine checkTreeWith_sound_of (skeletonShardFn (sortShardSpecs specs)) tree ctx bound N
    hskel ?_ hctx hN_le h_qpn
  intro shardId ctx' hon hctx'
  unfold skeletonShardFn at hon
  cases hfind : findShardSpecSorted (sortShardSpecs specs) shardId with
  | none =>
    rw [hfind] at hon
    simp at hon
  | some spec =>
    rw [hfind] at hon
    have hctx_eq : spec.expectedCtx = ctx' := branchCtx_beq_eq hon
    have hmem : spec ∈ specs := sortShardSpecs_mem (findShardSpecSorted_mem hfind).1
    exact href spec hmem (by rw [hctx_eq]; exact hctx')

/-- Structural soundness of `checkNode` for any valid `BranchCtx`. -/
theorem checkNode_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (hcheck : checkNode tree ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  rw [checkNode_eq_checkSkeletonNode_nil] at hcheck
  exact checkSkeletonNode_sound_of tree ctx bound N [] hcheck (by simp) hctx hN_le h_qpn

/-- Structural step for `checkShardTreeWithSpecs`: given a refutation oracle `href` for all
    strictly lower-level shards in `specs`, any accepted shard tree at `level` refutes `N`. -/
private theorem checkShardTreeWithSpecs_step (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec) (level : Nat)
    (hcheck : checkShardTreeWithSpecs tree ctx bound specs level = true)
    (href : ∀ spec ∈ specs.toList, spec.level < level → CtxHolds spec.expectedCtx N → False)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  rw [checkShardTreeWithSpecs_eq_checkTreeWith] at hcheck
  refine checkTreeWith_sound_of (shardWithSpecsFn specs level) tree ctx bound N
    hcheck ?_ hctx hN_le h_qpn
  intro shardId ctx' hon hctx'
  unfold shardWithSpecsFn at hon
  rw [cond_eq_ite, nat_beq_eq_beq] at hon
  split at hon
  · simp at hon
  · cases hfind : findShardSpecSorted specs shardId with
    | none =>
      rw [hfind] at hon
      simp at hon
    | some spec =>
      rw [hfind] at hon
      simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at hon
      have hctx_eq : spec.expectedCtx = ctx' := branchCtx_beq_eq hon.1
      have hmem : spec ∈ specs.toList := (findShardSpecSorted_mem hfind).1
      exact href spec hmem hon.2 (by rw [hctx_eq]; exact hctx')

/-- Multi-level adaptive sharded soundness by strong induction on hierarchy `level`:
    every shard in `specs` verified at `spec.level` refutes any QPN `N ≤ bound`
    satisfying `spec.expectedCtx`. -/
theorem checkShardTreeWithSpecs_sound (maxLevel : Nat) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option CertTree)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound specs spec.level = true)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    ∀ spec ∈ specs.toList, spec.level ≤ maxLevel → CtxHolds spec.expectedCtx N → False := by
  induction maxLevel with
  | zero =>
    intro spec hmem hle hctx
    rcases hshards spec hmem with ⟨shardTree, _, hok⟩
    exact checkShardTreeWithSpecs_step shardTree spec.expectedCtx bound N specs spec.level hok
      (fun _ _ hlt _ => by omega) hctx hN_le h_qpn
  | succ k ih =>
    intro spec hmem hle hctx
    rcases hshards spec hmem with ⟨shardTree, _, hok⟩
    exact checkShardTreeWithSpecs_step shardTree spec.expectedCtx bound N specs spec.level hok
      (fun childSpec hcmem hclt hcctx => ih childSpec hcmem (by omega) hcctx)
      hctx hN_le h_qpn

/-- Structural compositional soundness of `checkSkeletonNodeSorted` given valid shards
    (at any adaptive hierarchy level) for every `ShardSpec` in `specs`. -/
theorem checkSkeletonNodeSorted_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNodeSorted tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound specs spec.level = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  rw [checkSkeletonNodeSorted_eq_checkTreeWith] at hskel
  refine checkTreeWith_sound_of (skeletonShardFn specs) tree ctx bound N
    hskel ?_ hctx hN_le h_qpn
  intro shardId ctx' hon hctx'
  unfold skeletonShardFn at hon
  cases hfind : findShardSpecSorted specs shardId with
  | none =>
    rw [hfind] at hon
    simp at hon
  | some spec =>
    rw [hfind] at hon
    have hctx_eq : spec.expectedCtx = ctx' := branchCtx_beq_eq hon
    have hmem : spec ∈ specs.toList := (findShardSpecSorted_mem hfind).1
    exact checkShardTreeWithSpecs_sound spec.level bound N specs shards hshards hN_le h_qpn
      spec hmem (le_refl _) (by rw [hctx_eq]; exact hctx')

/-- Structural compositional soundness of `checkSkeletonNode` given valid shards
    for every `ShardSpec` in `specs`. -/
theorem checkSkeletonNode_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNode tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound (sortShardSpecs specs) spec.level = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkSkeletonNode at hskel
  exact checkSkeletonNodeSorted_sound tree ctx bound N (sortShardSpecs specs) shards hskel
    (fun spec hmem => hshards spec (sortShardSpecs_mem hmem)) hctx hN_le h_qpn

private lemma checkShardTree_imp_withSpecs (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (level : Nat)
    (h : checkShardTree tree ctx bound = true) :
    checkShardTreeWithSpecs tree ctx bound specs level = true := by
  unfold checkShardTree at h
  rw [checkNode_eq_checkTreeWith] at h
  rw [checkShardTreeWithSpecs_eq_checkTreeWith]
  exact checkTreeWith_mono (fun _ _ hfalse => Bool.false_ne_true hfalse |>.elim) tree ctx bound h

namespace Tree

/-- Global soundness corollary for monolithic `checkCert`. -/
theorem checkCert_sound (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  intro N hN_le h_qpn
  exact checkNode_sound tree BranchCtx.root bound N h
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

/-- Global compositional soundness corollary for sharded `checkShardedCert`. -/
theorem checkShardedCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  unfold checkShardedCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound (sortShardSpecs specs) spec.level = true := by
    intro spec hmem
    have hsp := hspecs spec hmem
    cases hlookup : shards spec.shardId with
    | none =>
      rw [hlookup] at hsp
      simp at hsp
    | some st =>
      rw [hlookup] at hsp
      dsimp only at hsp
      rw [cond_eq_ite] at hsp
      split at hsp
      · exact ⟨st, rfl, checkShardTree_imp_withSpecs st spec.expectedCtx bound (sortShardSpecs specs) spec.level hsp⟩
      · exact ⟨st, rfl, hsp⟩
  intro N hN_le h_qpn
  exact checkSkeletonNode_sound root BranchCtx.root bound N specs shards hskel hshards
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

/-- Global compositional soundness corollary for streaming sharded `runStreamCheck`. -/
theorem checkShardedStreamCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shardEvents : String → Option (List StreamChecker.ShardEvent))
    (hskel : checkSkeletonNode root BranchCtx.root bound specs = true)
    (hstreams : ∀ spec ∈ specs,
      ∃ evs, shardEvents spec.shardId = some evs ∧
        StreamChecker.runStreamCheck spec.expectedCtx bound (sortShardSpecs specs) spec.level evs = .ok ()) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  let shards : String → Option CertTree := fun id =>
    (shardEvents id).bind StreamChecker.parseTreeEvents
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound (sortShardSpecs specs) spec.level = true := by
    intro spec hmem
    rcases hstreams spec hmem with ⟨evs, hevs, hok⟩
    rcases StreamChecker.runStream_sound spec.expectedCtx bound (sortShardSpecs specs) spec.level evs hok with
      ⟨tree, hparse, hcheck⟩
    refine ⟨tree, ?_, hcheck⟩
    simp [shards, hevs, hparse]
  intro N hN_le h_qpn
  exact checkSkeletonNode_sound root BranchCtx.root bound N specs shards hskel hshards
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

end Tree

end UALBF.Certificate.Soundness
