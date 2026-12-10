import UALBF.Certificate.Soundness.Context
import UALBF.Certificate.Soundness.LeafAbundancy
import UALBF.Certificate.Soundness.Leaves

/-!
# Certificate Soundness: Unified Tree-Induction Proof

Establishes case-split exhaustiveness, proves `checkNode` equals
`checkSkeletonNodeSorted` with `specs = #[]`, and derives monolithic and sharded
certificate soundness from a single unified induction theorem
`checkSkeletonNodeSorted_sound_of`.
-/

namespace UALBF.Certificate.Soundness.Tree

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.Certificate.Soundness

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



/-! ## Equivalence Between Monolithic and Empty-Spec Skeleton Checkers -/

/-- `checkNode` is identical to `checkSkeletonNodeSorted` with an empty shard-spec array. -/
theorem checkNode_eq_checkSkeletonNodeSorted_empty (tree : CertTree) (ctx : BranchCtx) (bound : Nat) :
    checkNode tree ctx bound = checkSkeletonNodeSorted tree ctx bound #[] := by
  match tree with
  | .leaf _ => rfl
  | .shardRef _ =>
    simp [checkNode, checkSkeletonNodeSorted, findShardSpecSorted, findShardSpecSortedAux]
  | .splitPrimePower p e notDiv exact higher =>
    unfold checkNode checkSkeletonNodeSorted
    have hnd := checkNode_eq_checkSkeletonNodeSorted_empty notDiv (ctx.withExcluded p) bound
    have hex1 := checkNode_eq_checkSkeletonNodeSorted_empty exact (ctx.withExact p e) bound
    have hhi1 := checkNode_eq_checkSkeletonNodeSorted_empty higher (ctx.withHigher p e) bound
    have hex2 := checkNode_eq_checkSkeletonNodeSorted_empty exact (ctx.withExact p 1) bound
    have hhi2 := checkNode_eq_checkSkeletonNodeSorted_empty higher (ctx.withHigher p 1) bound
    rw [hnd, hex1, hhi1, hex2, hhi2]
  | .splitMinPrime pMax noMore children tail =>
    unfold checkNode checkSkeletonNodeSorted
    have hnm := checkNode_eq_checkSkeletonNodeSorted_empty noMore (ctx.withFixedSuffix 1) bound
    have htl := checkNode_eq_checkSkeletonNodeSorted_empty tail (ctx.withMinPrime (Nat.add pMax 1)) bound
    have hch :
        ∀ (cs : List (Nat × CertTree)),
          sizeOf cs ≤ sizeOf children →
          checkNode.checkMinPrimeChildren cs ctx bound (nextOdd ctx.minPrime) pMax =
            checkSkeletonNodeSorted.checkMinPrimeChildren cs ctx bound #[] (nextOdd ctx.minPrime) pMax := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons pair rest ih =>
        intro hsz
        rcases pair with ⟨p, child⟩
        simp only [checkNode.checkMinPrimeChildren, checkSkeletonNodeSorted.checkMinPrimeChildren]
        have hchild_sz : sizeOf child < sizeOf (CertTree.splitMinPrime pMax noMore children tail) := by
          simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec, CertTree.splitMinPrime.sizeOf_spec] at hsz ⊢
          omega
        have hrest_sz : sizeOf rest ≤ sizeOf children := by
          simp only [List.cons.sizeOf_spec] at hsz
          omega
        rw [checkNode_eq_checkSkeletonNodeSorted_empty child (ctx.withMinPrimeChoice p) bound, ih hrest_sz]
    dsimp only
    rw [hnm, htl, hch children (le_refl _)]
  | .branchNextPrime pMax noMore children tail =>
    unfold checkNode checkSkeletonNodeSorted
    have hnm := checkNode_eq_checkSkeletonNodeSorted_empty noMore (ctx.withFixedSuffix 1) bound
    have htl := checkNode_eq_checkSkeletonNodeSorted_empty tail (ctx.withMinPrime (Nat.add pMax 1)) bound
    have hch :
        ∀ (cs : List (Nat × CertTree)),
          sizeOf cs ≤ sizeOf children →
          checkNode.checkMinPrimeChildren cs ctx bound (nextOdd ctx.minPrime) pMax =
            checkSkeletonNodeSorted.checkMinPrimeChildren cs ctx bound #[] (nextOdd ctx.minPrime) pMax := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons pair rest ih =>
        intro hsz
        rcases pair with ⟨p, child⟩
        simp only [checkNode.checkMinPrimeChildren, checkSkeletonNodeSorted.checkMinPrimeChildren]
        have hchild_sz : sizeOf child < sizeOf (CertTree.branchNextPrime pMax noMore children tail) := by
          simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec, CertTree.branchNextPrime.sizeOf_spec] at hsz ⊢
          omega
        have hrest_sz : sizeOf rest ≤ sizeOf children := by
          simp only [List.cons.sizeOf_spec] at hsz
          omega
        rw [checkNode_eq_checkSkeletonNodeSorted_empty child (ctx.withMinPrimeChoice p) bound, ih hrest_sz]
    dsimp only
    rw [hnm, htl, hch children (le_refl _)]
  | .splitBipartition zMax children =>
    unfold checkNode checkSkeletonNodeSorted
    have hch :
        ∀ (cs : List (Nat × CertTree)),
          sizeOf cs ≤ sizeOf children →
          checkNode.checkChildren cs ctx bound =
            checkSkeletonNodeSorted.checkChildren cs ctx bound #[] := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons pair rest ih =>
        intro hsz
        rcases pair with ⟨z, child⟩
        simp only [checkNode.checkChildren, checkSkeletonNodeSorted.checkChildren]
        have hchild_sz : sizeOf child < sizeOf (CertTree.splitBipartition zMax children) := by
          simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec, CertTree.splitBipartition.sizeOf_spec] at hsz ⊢
          omega
        have hrest_sz : sizeOf rest ≤ sizeOf children := by
          simp only [List.cons.sizeOf_spec] at hsz
          omega
        rw [checkNode_eq_checkSkeletonNodeSorted_empty child (ctx.withFixedSuffix z) bound, ih hrest_sz]
    rw [hch children (le_refl _)]
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try simp only [CertTree.splitMinPrime.sizeOf_spec, CertTree.branchNextPrime.sizeOf_spec,
    CertTree.splitBipartition.sizeOf_spec] at *
  all_goals try omega

/-- `checkNode` is identical to `checkSkeletonNode` with an empty shard-spec list. -/
theorem checkNode_eq_checkSkeletonNode_nil (tree : CertTree) (ctx : BranchCtx) (bound : Nat) :
    checkNode tree ctx bound = checkSkeletonNode tree ctx bound [] := by
  unfold checkSkeletonNode
  have hsort : sortShardSpecs [] = #[] := rfl
  rw [hsort]
  exact checkNode_eq_checkSkeletonNodeSorted_empty tree ctx bound

/-! ## Unified Tree Soundness Theorem -/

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

/-- Pure membership lemma for `findShardSpecSorted`: any returned `ShardSpec` belongs to `specs`
    and carries the requested `shardId`. -/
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
    match xs, ys with
    | [], ys =>
      unfold mergeShardSpecs at h
      exact Or.inr h
    | x :: xs, [] =>
      unfold mergeShardSpecs at h
      exact Or.inl h
    | x :: xs, y :: ys =>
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
    ∀ spec, (spec ∈ l → spec ∈ xs) ∧ (spec ∈ r → spec ∈ xs) := by
  match xs with
  | [] =>
    simp only [splitShardSpecs, Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    intro spec
    exact ⟨fun h => h, fun h => h⟩
  | [x] =>
    simp only [splitShardSpecs, Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    intro spec
    exact ⟨fun h => h, fun h => by simp at h⟩
  | x :: y :: rest =>
    unfold splitShardSpecs at hsplit
    rcases hrec : splitShardSpecs rest with ⟨l', r'⟩
    rw [hrec] at hsplit
    simp only [Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    have ih := splitShardSpecs_mem hrec
    intro spec
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((ih spec).1 hrest))
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((ih spec).2 hrest))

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
      rcases mergeShardSpecs_mem h with hl | hr
      · exact (splitShardSpecs_mem hsplit spec).1 (ih hl)
      · exact (splitShardSpecs_mem hsplit spec).2 (ih hr)

private lemma sortShardSpecs_mem {specs : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ (sortShardSpecs specs).toList) :
    spec ∈ specs := by
  unfold sortShardSpecs at h
  rw [List.toList_toArray] at h
  exact mergeSortShardSpecsAux_mem h

private lemma checkSkeletonChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx}
    {bound z : Nat} {specs : Array ShardSpec}
    (hch : checkSkeletonNodeSorted.checkChildren children ctx bound specs = true)
    (hz : z ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkSkeletonNodeSorted child (ctx.withFixedSuffix z) bound specs = true := by
  induction children with
  | nil => simp at hz
  | cons p rest ih =>
    rcases p with ⟨z', t⟩
    simp only [checkSkeletonNodeSorted.checkChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · refine ⟨t, ?_, hch.1⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

private lemma checkSkeletonMinPrimeChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx}
    {bound m pMax p : Nat} {specs : Array ShardSpec}
    (hch : checkSkeletonNodeSorted.checkMinPrimeChildren children ctx bound specs m pMax = true)
    (hp : p ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkSkeletonNodeSorted child (ctx.withMinPrimeChoice p) bound specs = true := by
  induction children with
  | nil => simp at hp
  | cons pair rest ih =>
    rcases pair with ⟨p', t⟩
    simp only [checkSkeletonNodeSorted.checkMinPrimeChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · refine ⟨t, ?_, hch.1.2⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega



/-- Unified structural soundness of `checkSkeletonNodeSorted` parameterized by a
    shard-refutation hypothesis `hshardRef`. Both `checkNode_sound` (with
    `specs = #[]`) and `checkSkeletonNodeSorted_sound` derive directly from this theorem. -/
theorem checkSkeletonNodeSorted_sound_of (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec)
    (hshardRef : ∀ shardId ctx',
      checkSkeletonNodeSorted (.shardRef shardId) ctx' bound specs = true →
      CtxHolds ctx' N → N ≤ bound → IsQuasiperfect N → False)
    (hskel : checkSkeletonNodeSorted tree ctx bound specs = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound hskel hctx hN_le h_qpn
  | .shardRef shardId =>
    exact hshardRef shardId ctx hskel hctx hN_le h_qpn
  | .splitPrimePower p e notDiv exact higher =>
    unfold checkSkeletonNodeSorted at hskel
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_mul_eq] at hskel
    split at hskel
    · simp at hskel
    · rename_i hcond
      simp only [Bool.not_eq_true'] at hcond
      have hpre : isPrimeBool p = true ∧ p % 2 = 1 ∧ 1 ≤ e ∧
          ctx.hasExactPrime p = false ∧ ctx.excluded.any (fun q => q == p) = false := by
        by_contra hneg
        have hfalse : (isPrimeBool p && (p % 2 == 1) && decide (1 ≤ e) &&
            !ctx.hasExactPrime p && !ctx.excluded.any (fun q => q == p)) = false := by
          cases h1 : isPrimeBool p <;> cases h2 : (p % 2 == 1) <;>
            cases h3 : decide (1 ≤ e) <;> cases h4 : ctx.hasExactPrime p <;>
            cases h5 : ctx.excluded.any (fun q => q == p) <;> simp_all
        simp [hfalse] at hcond
      rcases hpre with ⟨hp_prime_b, hp_odd, he1, hp_not_exact, _⟩
      have hp_prime : p.Prime := isPrimeBool_sound hp_prime_b
      split at hskel
      · rename_i hhas_hi_true
        simp only [Bool.and_eq_true] at hskel
        rcases hskel with ⟨h_ex, h_hi⟩
        have hp2e_dvd : p ^ (2 * e) ∣ N := by
          unfold BranchCtx.hasHigherDiv at hhas_hi_true
          rw [List.any_eq_true] at hhas_hi_true
          rcases hhas_hi_true with ⟨⟨p', k'⟩, hmem, hpk⟩
          simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpk
          rcases hpk with ⟨hp_eq, hk_eq⟩
          rw [← hp_eq, ← hk_eq]
          exact (hctx.higher_valid p' k' hmem).2.2.1
        rcases qpn_prime_power_step h_qpn hp_prime hp2e_dvd with h_exact | h_higher
        · exact checkSkeletonNodeSorted_sound_of exact (ctx.withExact p e) bound N specs hshardRef h_ex
            (ctxHolds_withExact hctx hodd_N hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
        · exact checkSkeletonNodeSorted_sound_of higher (ctx.withHigher p e) bound N specs hshardRef h_hi
            (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h_higher) hN_le h_qpn
      · split at hskel
        · rename_i heq1
          simp only [beq_iff_eq] at heq1
          subst heq1
          split at hskel
          · simp at hskel
          · simp only [Bool.and_eq_true] at hskel
            rcases hskel with ⟨⟨h_nd, h_ex⟩, h_hi⟩
            rcases qpn_prime_power_trichotomy h_qpn hp_prime with h1 | h2 | h3
            · exact checkSkeletonNodeSorted_sound_of notDiv (ctx.withExcluded p) bound N specs hshardRef h_nd
                (ctxHolds_withExcluded hctx hodd_N hp_odd h1) hN_le h_qpn
            · exact checkSkeletonNodeSorted_sound_of exact (ctx.withExact p 1) bound N specs hshardRef h_ex
                (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact h2)
                hN_le h_qpn
            · exact checkSkeletonNodeSorted_sound_of higher (ctx.withHigher p 1) bound N specs hshardRef h_hi
                (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h3) hN_le h_qpn
        · simp at hskel
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    unfold checkSkeletonNodeSorted at hskel
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_add_eq] at hskel
    split at hskel
    · simp at hskel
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
      simp only [Bool.and_eq_true] at hskel
      rcases hskel with ⟨⟨⟨h_nomore, hall_pres⟩, hch_ok⟩, h_tail⟩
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
        exact checkSkeletonNodeSorted_sound_of noMore (ctx.withFixedSuffix 1) bound N specs hshardRef h_nomore
          hctx1 hN_le h_qpn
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
          rcases checkSkeletonMinPrimeChildren_mem hch_ok hp_in with ⟨child, hsz, hchild_ok⟩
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
          exact checkSkeletonNodeSorted_sound_of child (ctx.withMinPrimeChoice p) bound N specs hshardRef
            hchild_ok hctx_p hN_le h_qpn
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
          exact checkSkeletonNodeSorted_sound_of tail (ctx.withMinPrime (pMax + 1)) bound N specs hshardRef
            h_tail hctx_tail hN_le h_qpn
  | .splitBipartition zMax children =>
    unfold checkSkeletonNodeSorted at hskel
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_add_eq, nat_blt_eq_decide, nat_div_eq,
      nat_mul_eq] at hskel
    split at hskel
    · simp at hskel
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hskel
      rcases hskel with ⟨⟨hzmax_ok, hall_adm⟩, hch_ok⟩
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
      rcases checkSkeletonChildren_mem hch_ok hz'mem with ⟨child, hsz, hchild_ok⟩
      have hctx_z : CtxHolds (ctx.withFixedSuffix z') N :=
        { hctx with
          fixed_suffix := by
            intro z0 hz0
            simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
            subst hz0
            exact hNz }
      exact checkSkeletonNodeSorted_sound_of child (ctx.withFixedSuffix z') bound N specs hshardRef hchild_ok
        hctx_z hN_le h_qpn
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega



/-! ## Monolithic and Sharded Certificate Soundness Corollaries -/

/-- Structural soundness of `checkNode` for any valid `BranchCtx`. -/
theorem checkNode_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (hcheck : checkNode tree ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  rw [checkNode_eq_checkSkeletonNodeSorted_empty] at hcheck
  exact checkSkeletonNodeSorted_sound_of tree ctx bound N #[]
    (fun shardId ctx' h _ _ _ => by
      simp [checkSkeletonNodeSorted, findShardSpecSorted, findShardSpecSortedAux] at h)
    hcheck hctx hN_le h_qpn

/--
  Global Soundness Theorem for the UALBF Proof-Tree Certificate Checker.
  If `checkCert tree bound = true`, then no quasiperfect number `N ≤ bound` exists.
-/
theorem checkCert_sound (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  intro N hN_le h_qpn
  exact checkNode_sound tree BranchCtx.root bound N h
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

/-- Structural compositional soundness of `checkSkeletonNodeSorted` given valid shards
    for every `ShardSpec` in `specs`. -/
theorem checkSkeletonNodeSorted_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNodeSorted tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedCtx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  refine checkSkeletonNodeSorted_sound_of tree ctx bound N specs ?_ hskel hctx hN_le h_qpn
  intro shardId ctx' href hctx' hN_le' h_qpn'
  unfold checkSkeletonNodeSorted at href
  cases hfind : findShardSpecSorted specs shardId with
  | none =>
    rw [hfind] at href
    simp at href
  | some spec =>
    rw [hfind] at href
    have hctx_eq : spec.expectedCtx = ctx' := branchCtx_beq_eq href
    have hmem : spec ∈ specs.toList := (findShardSpecSorted_mem hfind).1
    rcases hshards spec hmem with ⟨shardTree, _, hshard_ok⟩
    rw [hctx_eq] at hshard_ok
    exact checkNode_sound shardTree ctx' bound N hshard_ok hctx' hN_le' h_qpn'

/-- Structural compositional soundness of `checkSkeletonNode` given valid shards
    for every `ShardSpec` in `specs`. -/
theorem checkSkeletonNode_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNode tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedCtx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkSkeletonNode at hskel
  exact checkSkeletonNodeSorted_sound tree ctx bound N (sortShardSpecs specs) shards hskel
    (fun spec hmem => hshards spec (sortShardSpecs_mem hmem)) hctx hN_le h_qpn

/--
  Global Compositional Soundness Theorem for Sharded Proof-Tree Certificate Bundles.
  If `checkShardedCert root bound specs shards = true`, then no quasiperfect
  number `N ≤ bound` exists.
-/
theorem checkShardedCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  unfold checkShardedCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedCtx bound = true := by
    intro spec hmem
    have hsp := hspecs spec hmem
    cases hlookup : shards spec.shardId with
    | none =>
      rw [hlookup] at hsp
      simp at hsp
    | some st =>
      rw [hlookup] at hsp
      exact ⟨st, rfl, hsp⟩
  intro N hN_le h_qpn
  exact checkSkeletonNode_sound root BranchCtx.root bound N specs shards hskel hshards
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

end UALBF.Certificate.Soundness.Tree
