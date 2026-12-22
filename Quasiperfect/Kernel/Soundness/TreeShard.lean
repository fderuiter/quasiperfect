import Quasiperfect.Kernel.WitnessSoundness
import Quasiperfect.Kernel.Soundness.Leaves
/-!
# Certificate Soundness: Shard-Lookup & Monotonicity Helpers

Case-split exhaustiveness lemmas, sorted shard-specification membership lemmas,
and monotonicity/congruence lemmas for `checkRefutationTreeWith`.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

/-! ## Case-Split Exhaustiveness Lemmas -/

/-- For any odd perfect square `N` and prime `p`, either `¬ (p ∣ N)`,
    `ExactValuation p 2 N`, or `p^4 ∣ N`. -/
lemma qpn_prime_power_trichotomy {N p : Nat}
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
lemma qpn_prime_power_step {N p e : Nat}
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

lemma branchCtx_beq_eq {a b : BranchCtx} (h : (a == b) = true) : a = b := by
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

lemma sortShardSpecs_mem {specs : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ (sortShardSpecs specs).toList) :
    spec ∈ specs := by
  unfold sortShardSpecs at h
  rw [List.toList_toArray] at h
  exact mergeSortShardSpecsAux_mem h

/-! ## Helper Lemmas for `checkRefutationTreeWith` -/

lemma checkRefutationTreeWith_checkChildren_mem
    {checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool}
    {onShard : String → BranchCtx → Bool}
    {children : List (Nat × UALBF.Kernel.RefutationTree)} {ctx : BranchCtx} {bound z : Nat}
    (hch : checkRefutationTreeWith.checkChildren checkPlugin onShard children ctx bound = true)
    (hz : z ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkRefutationTreeWith checkPlugin onShard child (ctx.withFixedSuffix z) bound = true := by
  induction children with
  | nil => simp at hz
  | cons p rest ih =>
    rcases p with ⟨z', t⟩
    simp only [checkRefutationTreeWith.checkChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · refine ⟨t, ?_, hch.1⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

lemma checkRefutationTreeWith_checkMinPrimeChildren_mem
    {checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool}
    {onShard : String → BranchCtx → Bool}
    {children : List (Nat × UALBF.Kernel.RefutationTree)} {ctx : BranchCtx} {bound m pMax p : Nat}
    (hch : checkRefutationTreeWith.checkMinPrimeChildren checkPlugin onShard children ctx bound m pMax = true)
    (hp : p ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkRefutationTreeWith checkPlugin onShard child (ctx.withMinPrimeChoice p) bound = true := by
  induction children with
  | nil => simp at hp
  | cons pair rest ih =>
    rcases pair with ⟨p', t⟩
    simp only [checkRefutationTreeWith.checkMinPrimeChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · refine ⟨t, ?_, hch.1.2⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

lemma checkRefutationTreeWith_congr
    {checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool}
    {f g : String → BranchCtx → Bool}
    (hfg : ∀ s c, f s c = g s c) (tree : UALBF.Kernel.RefutationTree) (ctx : BranchCtx) (bound : Nat) :
    checkRefutationTreeWith checkPlugin f tree ctx bound =
      checkRefutationTreeWith checkPlugin g tree ctx bound := by
  have hfun : f = g := funext fun s => funext fun c => hfg s c
  rw [hfun]

lemma checkRefutationTreeWith_mono
    {checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool}
    {f g : String → BranchCtx → Bool}
    (hfg : ∀ s c, f s c = true → g s c = true)
    (tree : UALBF.Kernel.RefutationTree) (ctx : BranchCtx) (bound : Nat)
    (h : checkRefutationTreeWith checkPlugin f tree ctx bound = true) :
    checkRefutationTreeWith checkPlugin g tree ctx bound = true := by
  match tree with
  | UALBF.Kernel.RefutationTree.leaf plugin =>
    simpa [checkRefutationTreeWith] using h
  | UALBF.Kernel.RefutationTree.shardRef shardId =>
    exact hfg shardId ctx h
  | UALBF.Kernel.RefutationTree.splitPrimePower p e notDiv exact higher pCert =>
    simp only [checkRefutationTreeWith, cond_eq_ite] at h ⊢
    split at h
    · exact False.elim (Bool.false_ne_true h)
    · rename_i h1
      rw [if_neg h1]
      split at h
      · rename_i h2
        rw [if_pos h2]
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨checkRefutationTreeWith_mono hfg exact _ bound h.1,
               checkRefutationTreeWith_mono hfg higher _ bound h.2⟩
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
            exact ⟨⟨checkRefutationTreeWith_mono hfg notDiv _ bound hnd,
                    checkRefutationTreeWith_mono hfg exact _ bound hex⟩,
                   checkRefutationTreeWith_mono hfg higher _ bound hhi⟩
        · exact False.elim (Bool.false_ne_true h)
  | UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore children tail
  | UALBF.Kernel.RefutationTree.branchNextPrime pMax noMore children tail =>
    simp only [checkRefutationTreeWith, cond_eq_ite] at h ⊢
    split at h
    · exact False.elim (Bool.false_ne_true h)
    · rename_i h1
      rw [if_neg h1]
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨⟨hnm, hall⟩, hch⟩, htl⟩
      refine ⟨⟨⟨checkRefutationTreeWith_mono hfg noMore _ bound hnm, hall⟩, ?_⟩,
              checkRefutationTreeWith_mono hfg tail _ bound htl⟩
      have hloop : ∀ cs, (∀ pc ∈ cs, sizeOf pc.2 < sizeOf children) →
          checkRefutationTreeWith.checkMinPrimeChildren checkPlugin f cs ctx bound (nextOdd ctx.minPrime) pMax = true →
          checkRefutationTreeWith.checkMinPrimeChildren checkPlugin g cs ctx bound (nextOdd ctx.minPrime) pMax = true := by
        intro cs hsz hcs
        induction cs with
        | nil => rfl
        | cons pc rest ih =>
          rcases pc with ⟨p, child⟩
          simp only [checkRefutationTreeWith.checkMinPrimeChildren, Bool.and_eq_true] at hcs ⊢
          rcases hcs with ⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩, hchild⟩, hrest⟩
          have hlt : sizeOf child < sizeOf children := hsz (p, child) (List.mem_cons_self ..)
          exact ⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩,
            checkRefutationTreeWith_mono hfg child _ bound hchild⟩,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) hrest⟩
      refine hloop children (fun pc hmem => ?_) hch
      have h1' : sizeOf pc.2 < sizeOf pc := by cases pc; simp
      have h2' : sizeOf pc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega
  | UALBF.Kernel.RefutationTree.splitBipartition zMax children =>
    simp only [checkRefutationTreeWith, cond_eq_ite] at h ⊢
    split at h
    · exact False.elim (Bool.false_ne_true h)
    · rename_i h1
      rw [if_neg h1]
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨hb, hall⟩, hch⟩
      refine ⟨⟨hb, hall⟩, ?_⟩
      have hloop : ∀ cs, (∀ zc ∈ cs, sizeOf zc.2 < sizeOf children) →
          checkRefutationTreeWith.checkChildren checkPlugin f cs ctx bound = true →
          checkRefutationTreeWith.checkChildren checkPlugin g cs ctx bound = true := by
        intro cs hsz hcs
        induction cs with
        | nil => rfl
        | cons zc rest ih =>
          rcases zc with ⟨z, child⟩
          simp only [checkRefutationTreeWith.checkChildren, Bool.and_eq_true] at hcs ⊢
          have hlt : sizeOf child < sizeOf children := hsz (z, child) (List.mem_cons_self ..)
          exact ⟨checkRefutationTreeWith_mono hfg child _ bound hcs.1,
            ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) hcs.2⟩
      refine hloop children (fun zc hmem => ?_) hch
      have h1' : sizeOf zc.2 < sizeOf zc := by cases zc; simp
      have h2' : sizeOf zc < sizeOf children := List.sizeOf_lt_of_mem hmem
      omega
  | UALBF.Kernel.RefutationTree.splitExp ..
  | UALBF.Kernel.RefutationTree.branchNext ..
  | UALBF.Kernel.RefutationTree.liftExp ..
  | UALBF.Kernel.RefutationTree.pInterval ..
  | UALBF.Kernel.RefutationTree.p2Interval .. =>
    simp [checkRefutationTreeWith] at h
termination_by sizeOf tree
decreasing_by
  all_goals
    simp_wf
    try omega

end UALBF.Certificate.Soundness
