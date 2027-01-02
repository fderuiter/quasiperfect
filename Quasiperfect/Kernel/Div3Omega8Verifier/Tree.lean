import Quasiperfect.Kernel.Div3Omega8Verifier.Leaves
import Quasiperfect.Kernel.CompressionLeafSoundness.Entries

namespace UALBF.QPN.Div3Omega8

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.TouchardQPN
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.HagisCohen
open UALBF.QPN.SmoothnessBound
open UALBF.QPN.AbundancyBound
open UALBF.QPN.SieveSoundness

private lemma checkBranchesFuel_sound {N T : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (checkChild : Div3Cert → PartitionState → Bool)
    (ps : List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert))
    (st : PartitionState)
    (hrec : ∀ child st', checkChild child st' = true → ValidState N st' → False)
    (hbl : checkBranchesFuel checkChild ps st T = true)
    (hs : ValidState N st)
    (p : ℕ) (hp_mem : p ∈ N.primeFactors) (hp_gt : st.lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset, p ≤ q)
    (hmem : p ∈ ps.map (fun t => t.1)) :
    False := by
  induction ps with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨p', eInit, wits, child⟩
    unfold checkBranchesFuel at hbl
    simp only [nat_sub_eq, nat_div_eq, nat_mod_eq,
      Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hbl
    obtain ⟨⟨⟨⟨⟨⟨hlt1, hlt2⟩, he2⟩, hge_min⟩, hrange⟩, hchild⟩, hrest⟩ := hbl
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_rest
    · have ⟨h2min, hmin_le⟩ := minExpForDiv3_sound h_qpn h3 hp_mem
      have hv_even := qpn_factorization_even h_qpn p
      have he_le : eInit ≤ N.factorization p := by
        by_contra hlt_e
        have hhi : N.factorization p <
            minExpForDiv3 p + 2 * ((eInit - minExpForDiv3 p) / 2) := by
          obtain ⟨a, ha⟩ := h2min
          obtain ⟨b, hb⟩ := hv_even
          omega
        exact checkEvenRange_sound h_qpn h3 hs.entries_valid hp_mem
          ((eInit - minExpForDiv3 p) / 2) (minExpForDiv3 p) h2min hrange
          (N.factorization p) hmin_le hhi hv_even rfl
      have hs' := add_prime_valid hs hp_mem hp_gt hp_min he_le
      exact hrec child _ hchild hs'
    · exact ih hrest hmem_rest

private lemma checkSweepExceptionsFuel_sound {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (checkChild : Div3Cert → PartitionState → Bool)
    (t : BTree (Nat × List (Nat × ExpWitness) × Div3Cert))
    (st : PartitionState)
    (hrec : ∀ child st', checkChild child st' = true → ValidState N st' → False)
    (hex : checkSweepExceptionsFuel checkChild t st = true)
    (hs : ValidState N st)
    (p5 : ℕ) (hp5_mem : p5 ∈ N.primeFactors) (hp5_gt : st.lastP < p5)
    (hp5_min : ∀ q ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset, p5 ≤ q)
    (hm : memBTree p5 t = true) :
    False := by
  induction t with
  | empty => simp [memBTree] at hm
  | node k v l r ihl ihr =>
    rcases v with ⟨eInit, wits, child⟩
    unfold checkSweepExceptionsFuel at hex
    simp only [nat_sub_eq, nat_div_eq, nat_mod_eq,
      Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hex
    obtain ⟨⟨⟨⟨⟨⟨hlt_k, he2⟩, hge_min⟩, hrange⟩, hchild⟩, hl⟩, hr⟩ := hex
    unfold memBTree at hm
    simp only [cond_eq_ite, Nat.beq_eq, Nat.blt_eq] at hm
    split_ifs at hm with heq hlt
    · subst heq
      have ⟨h2min, hmin_le⟩ := minExpForDiv3_sound h_qpn h3 hp5_mem
      have hv_even := qpn_factorization_even h_qpn p5
      have he_le : eInit ≤ N.factorization p5 := by
        by_contra hlt_e
        have hhi : N.factorization p5 <
            minExpForDiv3 p5 + 2 * ((eInit - minExpForDiv3 p5) / 2) := by
          obtain ⟨a, ha⟩ := h2min
          obtain ⟨b, hb⟩ := hv_even
          omega
        exact checkEvenRange_sound h_qpn h3 hs.entries_valid hp5_mem
          ((eInit - minExpForDiv3 p5) / 2) (minExpForDiv3 p5) h2min hrange
          (N.factorization p5) hmin_le hhi hv_even rfl
      have hs' := add_prime_valid hs hp5_mem hp5_gt hp5_min he_le
      exact hrec child _ hchild hs'
    · exact ihl hl hm
    · exact ihr hr hm

/-- Unified structural soundness induction for `checkTreeFuel` covering all four
    modes: monolithic/sharded × unconditional/conditional. -/
theorem checkTreeFuel_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (allowFermat : Bool) (specsOpt : Option (List ShardSpec))
    (hfermat : allowFermat = true → ¬ FermatStemHighExp N)
    (hshard : ∀ specs, specsOpt = some specs →
      ∀ spec ∈ specs, ValidState N spec.expectedState → False)
    (fuel : ℕ) (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkTreeFuel allowFermat specsOpt fuel tree st = true)
    (hs : ValidState N st) :
    False := by
  induction fuel generalizing tree st with
  | zero => simp [checkTreeFuel] at hcheck
  | succ fuel ih =>
    cases tree with
    | leaf plugin =>
      cases plugin with
      | div3Leaf reason =>
        exact checkLeaf_sound h_qpn h3 hs hcheck
      | assumeNotFermatHighExp =>
        simp only [checkTreeFuel] at hcheck
        cases allowFermat with
        | false => simp at hcheck
        | true =>
          simp only [cond_true] at hcheck
          exact hfermat rfl (checkFermatHighExpState_sound hs hcheck)
      | lastPrimeRange lo hi wits =>
        exact checkLastPrimeRange_sound h_qpn h3 hs hcheck
      | multilinearResolve lifts =>
        simp only [checkTreeFuel] at hcheck
        cases hml : applyMultilinearLifts lifts st.entries with
        | none => rw [hml] at hcheck; cases hcheck
        | some es' =>
          rw [hml] at hcheck
          simp only at hcheck
          have hs' := applyMultilinearLifts_valid h_qpn h3 lifts hml hs
          obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
          have hsub := validEntries_subset hs'.entries_valid
          have hlo := (validEntries_bounds hs'.entries_valid).2.2.2.1
          have hpMin := validEntries_lDen_le_N h_qpn hs'.entries_valid
          exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
      | compression _ =>
        refine UALBF.Certificate.CompressionLeafSoundness.checkEntriesCompressionLeaf_sound
          (by intro hf; cases hf) h_qpn
          ⟨hs.entries_valid, ?_, ?_⟩ hcheck
        · intro p hp hnot
          have hp_sdiff : p ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset :=
            Finset.mem_sdiff.mpr ⟨hp, by simpa [List.mem_toFinset] using hnot⟩
          have hgt := validState_tail_gt hs hp_sdiff
          rw [nat_add_eq]; omega
        · intro r hr
          cases hr
          exact le_of_eq hs.rem_eq
    | shardRef shardId =>
      simp only [checkTreeFuel] at hcheck
      cases hopt : specsOpt with
      | none => rw [hopt] at hcheck; cases hcheck
      | some specs =>
        rw [hopt] at hcheck
        dsimp only at hcheck
        cases hfind : findShardSpec specs shardId with
        | none => rw [hfind] at hcheck; cases hcheck
        | some spec =>
          rw [hfind] at hcheck
          have hmem : spec ∈ specs := List.mem_of_find?_eq_some hfind
          have hst_eq : spec.expectedState = st := beqState_eq hcheck
          exact hshard specs hopt spec hmem (hst_eq ▸ hs)
    | splitExp idx eNext wits cEq cGe =>
      simp only [checkTreeFuel, nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
      cases hget : st.entries[idx]? with
      | none => rw [hget] at hcheck; cases hcheck
      | some x =>
        rw [hget] at hcheck
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcheck
        obtain ⟨⟨⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩, hEq⟩, hGe⟩ := hcheck
        have hx_mem : x ∈ st.entries := List.mem_of_getElem? hget
        have hx_v := hs.entries_valid.2 x hx_mem
        have hv_even := qpn_factorization_even h_qpn x.p
        by_cases hveq : N.factorization x.p = x.e
        · obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget hx_v.2.1 (fun _ => hveq)
          have hs' : ValidState N { st with entries := updateEntry idx x.e true st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cEq _ hEq hs'
        · have hge_next : eNext ≤ N.factorization x.p := by
            by_contra hlt_next
            have hlo : x.e + 2 ≤ N.factorization x.p := by
              obtain ⟨a, ha⟩ := hv_even
              omega
            have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
            exact checkEvenRange_sound h_qpn h3 hs.entries_valid hx_v.1
              ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
              (N.factorization x.p) hlo hhi hv_even rfl
          obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false st.entries x
            hs.entries_valid hget hge_next (fun h => by cases h)
          have hs' : ValidState N { st with entries := updateEntry idx eNext false st.entries } :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_eq⟩
          exact ih cGe _ hGe hs'
    | branchNext ps T cTail =>
      simp only [checkTreeFuel, nat_add_eq, nat_sub_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (st.entries.map (·.p)).toFinset
      set Stail := N.primeFactors \ Tpref
      have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_eq]; omega)
      set pMin := Stail.min' hne
      have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
      have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
      have hpMin_gt : st.lastP < pMin := validState_tail_gt hs hpMin_in
      have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
      by_cases hpT : pMin < T
      · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
        have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
          checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
        exact checkBranchesFuel_sound h_qpn h3 (checkTreeFuel allowFermat specsOpt fuel) ps st ih
          hbl hs pMin hpMin_mem hpMin_gt hpMin_min hmem_map
      · have hs' : ValidState N { st with lastP := T - 1 } :=
          ⟨hs.entries_valid,
           fun x hx => by dsimp only; have := hs.entries_le_last x hx; omega,
           fun q hq => by
             rcases hs.all_covered q hq with hm | _
             · left; exact hm
             · by_cases hqm : q ∈ Tpref
               · left; exact hqm
               · right
                 dsimp only
                 have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                 omega,
           hs.rem_eq⟩
        exact ih cTail _ htail hs'
    | sweepRange ln ld un ud lo hi depth exceptions =>
      simp only [checkTreeFuel, Bool.and_eq_true] at hcheck
      obtain ⟨hhdr, hexcs⟩ := hcheck
      obtain ⟨p5, hp5_mem, hp5_gt, hp5_min, hmem_bt⟩ :=
        checkTwoPrimeSweepHeader_sound h_qpn h3 hs hhdr
      exact checkSweepExceptionsFuel_sound h_qpn h3 (checkTreeFuel allowFermat specsOpt fuel)
        exceptions st ih hexcs hs p5 hp5_mem hp5_gt hp5_min hmem_bt
    | _ => simp [checkTreeFuel] at hcheck

/-- Structural soundness of the monolithic checker `checkNode` for any valid `PartitionState`. -/
theorem checkNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkNode tree st = true) (hs : ValidState N st) :
    False :=
  checkTreeFuel_sound h_qpn h3 false none (fun h => by cases h) (fun _ h => by cases h)
    64 tree st hcheck hs

/-- Structural soundness of the skeleton checker `checkSkeletonNode`. -/
theorem checkSkeletonNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) (shards : String → Option Div3Cert)
    (hcheck : checkSkeletonNode tree st specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedState = true)
    (hs : ValidState N st) :
    False :=
  checkTreeFuel_sound h_qpn h3 false (some specs) (fun h => by cases h)
    (fun _ hopt spec hmem hs' => by
      injection hopt with hsp; subst hsp
      obtain ⟨shardTree, _, hok⟩ := hshards spec hmem
      exact checkNode_sound h_qpn h3 shardTree spec.expectedState hok hs')
    64 tree st hcheck hs

/-- Every quasiperfect number `N` with `3 ∣ N` and `ω(N) = 7` satisfies `ValidState N PartitionState.root`
    (with `3^4 ∣ N` by `val_3_ge_4` and `6` remaining prime factors strictly greater than `3`). -/
lemma root_validState {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hcard7 : N.primeFactors.card = 7) :
    ValidState N PartitionState.root := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h3_ge4 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  refine ⟨⟨by simp [PartitionState.root], ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [PartitionState.root, List.mem_singleton] at hx
    subst hx
    exact ⟨h3_mem, h3_ge4, fun h => by cases h⟩
  · intro x hx
    simp only [PartitionState.root, List.mem_singleton] at hx
    subst hx; exact le_rfl
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd := qpn_prime_odd h_qpn hp
    by_cases hp3 : p = 3
    · left; simp [PartitionState.root, hp3]
    · right; dsimp only [PartitionState.root]; have := hp_prime.two_le; omega
  · have hset : (PartitionState.root.entries.map (·.p)).toFinset = {3} := by
      simp [PartitionState.root]
    rw [hset, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h3_mem, hcard7]
    rfl

/-- Top-level soundness theorem for sharded 7-prime refutation trees:
    if `checkDiv3Omega8 root specs shards = true`, then no quasiperfect number `N`
    with `3 ∣ N` and `N.primeFactors.card = 7` exists. -/
@[ualbf_core_theorem]
theorem checkDiv3Omega8_sound (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert)
    (hcheck : checkDiv3Omega8 root specs shards = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → N.primeFactors.card ≠ 7 := by
  unfold checkDiv3Omega8 at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true] at hcheck
  rcases hcheck with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedState = true := by
    intro spec hmem
    have hsp := hspecs spec hmem
    cases hlookup : shards spec.shardId with
    | none => rw [hlookup] at hsp; simp at hsp
    | some st => rw [hlookup] at hsp; exact ⟨st, rfl, hsp⟩
  intro N h_qpn h3 hcard7
  exact checkSkeletonNode_sound h_qpn h3 root PartitionState.root specs shards hskel hshards
    (root_validState h_qpn h3 hcard7)

/-- Monolithic soundness corollary: if `checkNode root PartitionState.root = true`,
    then no quasiperfect number `N` with `3 ∣ N` and `N.primeFactors.card = 7` exists. -/
theorem checkNode_root_sound (root : Div3Cert)
    (hcheck : checkNode root PartitionState.root = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → N.primeFactors.card ≠ 7 := by
  intro N h_qpn h3 hcard7
  exact checkNode_sound h_qpn h3 root PartitionState.root hcheck
    (root_validState h_qpn h3 hcard7)

/-- Structural soundness of the conditional monolithic checker `checkConditionalNode`. -/
theorem checkConditionalNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h_not_fermat : ¬ FermatStemHighExp N)
    (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkConditionalNode tree st = true) (hs : ValidState N st) :
    False :=
  checkTreeFuel_sound h_qpn h3 true none (fun _ => h_not_fermat) (fun _ h => by cases h)
    64 tree st hcheck hs

/-- Structural soundness of the conditional skeleton checker `checkConditionalSkeletonNode`. -/
theorem checkConditionalSkeletonNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h_not_fermat : ¬ FermatStemHighExp N)
    (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) (shards : String → Option Div3Cert)
    (hcheck : checkConditionalSkeletonNode tree st specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkConditionalShardTree shardTree spec.expectedState = true)
    (hs : ValidState N st) :
    False :=
  checkTreeFuel_sound h_qpn h3 true (some specs) (fun _ => h_not_fermat)
    (fun _ hopt spec hmem hs' => by
      injection hopt with hsp; subst hsp
      obtain ⟨shardTree, _, hok⟩ := hshards spec hmem
      exact checkConditionalNode_sound h_qpn h3 h_not_fermat shardTree spec.expectedState hok hs')
    64 tree st hcheck hs

/-- Top-level conditional soundness theorem for sharded 7-prime refutation trees
    allowing `.assumeNotFermatHighExp` leaves. -/
theorem checkDiv3Omega8_conditional_sound (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert)
    (hcheck : checkDiv3Omega8Conditional root specs shards = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → ¬ FermatStemHighExp N → N.primeFactors.card ≠ 7 := by
  unfold checkDiv3Omega8Conditional at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true] at hcheck
  rcases hcheck with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkConditionalShardTree shardTree spec.expectedState = true := by
    intro spec hmem
    have hsp := hspecs spec hmem
    cases hlookup : shards spec.shardId with
    | none => rw [hlookup] at hsp; simp at hsp
    | some st => rw [hlookup] at hsp; exact ⟨st, rfl, hsp⟩
  intro N h_qpn h3 h_not_fermat hcard7
  exact checkConditionalSkeletonNode_sound h_qpn h3 h_not_fermat root PartitionState.root
    specs shards hskel hshards (root_validState h_qpn h3 hcard7)

end UALBF.QPN.Div3Omega8
