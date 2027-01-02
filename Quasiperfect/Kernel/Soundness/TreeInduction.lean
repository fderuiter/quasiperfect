import Quasiperfect.Kernel.Soundness.TreeExtendedCases
/-!
# Certificate Soundness: Unified RefutationTree Structural Induction

Proves `checkRefutationTreeWith_sound_of`, a single structural soundness
induction over `UALBF.Kernel.RefutationTree α` parameterized by any sound
leaf checker `checkLeaf : α → BranchCtx → Nat → Bool` and shard-reference oracle.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

/-- Unified structural soundness induction for `checkRefutationTreeWith`: given
    a sound leaf oracle `hplugin` and a refutation oracle `href` for every
    `.shardRef` accepted by `onShard`, any accepted `RefutationTree α` refutes `N`. -/
theorem checkRefutationTreeWith_sound_of {α : Type}
    (checkPlugin : α → BranchCtx → Nat → Bool)
    (onShard : String → BranchCtx → Bool)
    (tree : UALBF.Kernel.RefutationTree α) (ctx : BranchCtx) (bound N : Nat)
    (hcheck : checkRefutationTreeWith checkPlugin onShard tree ctx bound = true)
    (hplugin : ∀ plugin ctx', checkPlugin plugin ctx' bound = true →
      CtxHolds ctx' N → N ≤ bound → IsQuasiperfect N → False)
    (href : ∀ shardId ctx', onShard shardId ctx' = true → CtxHolds ctx' N → False)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  match tree with
  | UALBF.Kernel.RefutationTree.leaf plugin =>
    exact hplugin plugin ctx hcheck hctx hN_le h_qpn
  | UALBF.Kernel.RefutationTree.shardRef shardId =>
    exact href shardId ctx hcheck hctx
  | UALBF.Kernel.RefutationTree.splitPrimePower p e notDiv exact higher pCert =>
    unfold checkRefutationTreeWith at hcheck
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
        · exact checkRefutationTreeWith_sound_of checkPlugin onShard exact (ctx.withExact p e)
            bound N h_ex hplugin href
            (ctxHolds_withExact hctx hodd_N hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
        · exact checkRefutationTreeWith_sound_of checkPlugin onShard higher (ctx.withHigher p e)
            bound N h_hi hplugin href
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
            · exact checkRefutationTreeWith_sound_of checkPlugin onShard notDiv (ctx.withExcluded p)
                bound N h_nd hplugin href
                (ctxHolds_withExcluded hctx hodd_N hp_odd h1) hN_le h_qpn
            · exact checkRefutationTreeWith_sound_of checkPlugin onShard exact (ctx.withExact p 1)
                bound N h_ex hplugin href
                (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact h2) hN_le h_qpn
            · exact checkRefutationTreeWith_sound_of checkPlugin onShard higher (ctx.withHigher p 1)
                bound N h_hi hplugin href
                (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h3) hN_le h_qpn
        · simp at hcheck
  | UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore children tail
  | UALBF.Kernel.RefutationTree.branchNextPrime pMax noMore children tail =>
    unfold checkRefutationTreeWith at hcheck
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
        exact checkRefutationTreeWith_sound_of checkPlugin onShard noMore (ctx.withFixedSuffix 1)
          bound N h_nomore hplugin href hctx1 hN_le h_qpn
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
          rcases checkRefutationTreeWith_checkMinPrimeChildren_mem hch_ok hp_in with
            ⟨child, hsz, hchild_ok⟩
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
          exact checkRefutationTreeWith_sound_of checkPlugin onShard child
            (ctx.withMinPrimeChoice p) bound N hchild_ok hplugin href hctx_p hN_le h_qpn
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
          exact checkRefutationTreeWith_sound_of checkPlugin onShard tail
            (ctx.withMinPrime (pMax + 1)) bound N h_tail hplugin href hctx_tail hN_le h_qpn
  | UALBF.Kernel.RefutationTree.splitBipartition zMax children =>
    unfold checkRefutationTreeWith at hcheck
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
      rcases checkRefutationTreeWith_checkChildren_mem hch_ok hz'mem with ⟨child, hsz, hchild_ok⟩
      have hctx_z : CtxHolds (ctx.withFixedSuffix z') N :=
        { hctx with
          fixed_suffix := by
            intro z0 hz0
            simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
            subst hz0
            exact hNz }
      exact checkRefutationTreeWith_sound_of checkPlugin onShard child (ctx.withFixedSuffix z')
        bound N hchild_ok hplugin href hctx_z hN_le h_qpn
  | UALBF.Kernel.RefutationTree.splitExp idx eNext wits cEq cGe =>
    exact sound_splitExp hcheck hctx h_qpn
      (fun ctx' hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard cEq ctx' bound N hc hplugin href hctx' hN_le h_qpn)
      (fun ctx' hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard cGe ctx' bound N hc hplugin href hctx' hN_le h_qpn)
  | UALBF.Kernel.RefutationTree.splitExpGap idx nextE gapWits loFixed hiGe =>
    exact sound_splitExpGap hcheck hctx h_qpn
      (fun ctx' hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard loFixed ctx' bound N hc hplugin href hctx' hN_le h_qpn)
      (fun ctx' hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard hiGe ctx' bound N hc hplugin href hctx' hN_le h_qpn)
  | UALBF.Kernel.RefutationTree.liftExp idx eNext wits c =>
    exact sound_liftExp hcheck hctx h_qpn
      (fun ctx' hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard c ctx' bound N hc hplugin href hctx' hN_le h_qpn)
  | UALBF.Kernel.RefutationTree.branchNext ps T cTail =>
    exact sound_branchNext hcheck hctx h_qpn
      (fun child ctx' hsz hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard child ctx' bound N hc hplugin href hctx' hN_le h_qpn)
      (fun ctx' hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard cTail ctx' bound N hc hplugin href hctx' hN_le h_qpn)
  | UALBF.Kernel.RefutationTree.sweepRange _ _ _ _ _ _ _ exceptions =>
    exact sound_sweepRange hcheck hctx hN_le h_qpn
      (fun child ctx' hsz hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard child ctx' bound N hc hplugin href hctx' hN_le h_qpn)
  | UALBF.Kernel.RefutationTree.pInterval pCands =>
    exact sound_pInterval hcheck hctx hN_le h_qpn
      (fun child ctx' hsz hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard child ctx' bound N hc hplugin href hctx' hN_le h_qpn)
  | UALBF.Kernel.RefutationTree.p2Interval p2Hi p2Cands =>
    exact sound_p2Interval hcheck hctx hN_le h_qpn
      (fun child ctx' hsz hc hctx' => checkRefutationTreeWith_sound_of checkPlugin onShard child ctx' bound N hc hplugin href hctx' hN_le h_qpn)
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega

end UALBF.Certificate.Soundness
