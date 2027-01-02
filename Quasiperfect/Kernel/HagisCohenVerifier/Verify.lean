import Quasiperfect.Kernel.HagisCohenVerifier.Sweep
import Quasiperfect.Kernel.CompressionLeafSoundness.Entries

namespace UALBF.QPN.HagisCohen

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness

lemma verifyCertWithCeiling_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (ceilNum ceilDen : ℕ)
    (h_ceil : 0 < ceilDen → (N : ℚ) / (N.totient : ℚ) < (ceilNum : ℚ) / (ceilDen : ℚ)) :
    ∀ fuel c es lastP rem,
      verifyCertWithCeiling ceilNum ceilDen fuel c es lastP rem = true →
      ValidState N es lastP rem → False := by
  intro fuel
  induction fuel with
  | zero => intro c es lastP rem h _; simp [verifyCertWithCeiling] at h
  | succ fuel ih =>
    intro c es lastP rem hcheck hs
    match c with
    | .leaf .abundant =>
      unfold verifyCertWithCeiling at hcheck
      obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
      have hsub := validEntries_subset hs.entries_valid
      have hlo := (validEntries_bounds hs.entries_valid).2.2.2.1
      have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
      exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
    | .leaf (.deficient qs T) =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
      obtain ⟨⟨⟨⟨hlen, hlt⟩, hrange⟩, hcomp⟩, hbound⟩ := hcheck
      set Tpref := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      have hqs_range := allInRange_sound hrange
      have hqs_ge2 : ∀ q ∈ qs, 2 ≤ q ∧ q < T := by
        intro q hq
        have hr := hqs_range q hq
        by_cases hq2 : 2 ≤ q
        · exact ⟨hq2, hr.2⟩
        · have hq1 : q = 1 := by omega
          have hpred0 : prodPredList qs = 0 := by
            clear hlen hcomp hbound hqs_range hrange
            induction qs with
            | nil => simp at hq
            | cons a as iha =>
              rcases List.mem_cons.mp hq with rfl | hq'
              · simp [NumberTheory.ReflectivePrimitives.prodPredList, hq1]
              · simp [NumberTheory.ReflectivePrimitives.prodPredList, iha hq']
          rw [hpred0] at hbound
          have hu_pos : 0 < uNumOf es := by
            by_contra h0
            have hu0 : uNumOf es = 0 := by omega
            have hhi : prodSigma N Tpref * uDenOf es ≤ prodPow N Tpref * uNumOf es := hb.2.2.2.2
            rw [hu0, mul_zero] at hhi
            have hS_pos : 0 < prodSigma N Tpref := by
              rw [← sigma_prodPow hsub]
              exact lt_of_lt_of_le (prodPow_pos Tpref hsub) (sigma_ge_self (prodPow_pos Tpref hsub))
            have := Nat.mul_pos hS_pos hb.2.1
            omega
          have hpl_pos : 0 < prodList qs := by
            clear hlen hcomp hbound hq hq2 hq1 hpred0 hrange
            induction qs with
            | nil => simp [NumberTheory.ReflectivePrimitives.prodList]
            | cons a as iha =>
              have ha := hqs_range a (List.mem_cons_self ..)
              exact Nat.mul_pos (by omega) (iha (fun x hx => hqs_range x (List.mem_cons_of_mem _ hx)))
          have := Nat.mul_pos hu_pos hpl_pos
          omega
      have hT2 : 2 ≤ T := by
        by_cases hT : 2 ≤ T
        · exact hT
        · have hqs_nil : qs = [] := by
            cases qs with
            | nil => rfl
            | cons a as => have := hqs_range a (List.mem_cons_self ..); omega
          subst hqs_nil
          simp [NumberTheory.ReflectivePrimitives.prodList, NumberTheory.ReflectivePrimitives.prodPredList] at hlen hbound
          have hrem0 : Stail.card = 0 := by
            have hrem_st : Stail.card ≤ rem := hs.rem_bound
            omega
          have hemp : Stail = ∅ := Finset.card_eq_zero.mp hrem0
          have htail : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
            rw [hemp]; simp [prodSigma, prodPow]
          exact absurd (qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos htail (by omega)) False.elim
      have hS2 : ∀ p ∈ Stail, 2 ≤ p := fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).two_le
      have hhead : ∀ p ∈ Stail, p < T → p ∈ qs := by
        intro p hp hpT
        have hgt := validState_tail_gt hs hp
        have hprime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        exact checkCompOutside_sound (T - lastP - 1) (lastP + 1) hcomp p (by omega) (by omega) hprime
      have hcard : Stail.card ≤ qs.length := by rw [hlen]; exact hs.rem_bound
      have h_eb := nat_euler_head_tail_bound Stail qs T hT2 hS2 hhead hqs_ge2 hcard
      have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
        qpn_tail_prod_euler
      have h_pred_S_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
        Finset.prod_pos fun p hp => by have := hS2 p hp; omega
      have htail : prodSigma N Stail * prodPredList qs ≤ prodPow N Stail * prodList qs := by
        have h1 : prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1)) ≤
            prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by
          calc prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1))
              = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * prodPredList qs := by ring
            _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * prodPredList qs :=
                Nat.mul_le_mul_right _ h_eul
            _ = prodPow N Stail * ((∏ p ∈ Stail, p) * prodPredList qs) := by ring
            _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * prodList qs) :=
                Nat.mul_le_mul_left _ h_eb
            _ = prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by ring
        exact Nat.le_of_mul_le_mul_right h1 h_pred_S_pos
      have hqDen_pos : 0 < prodPredList qs := prodPredList_pos (fun q hq => (hqs_ge2 q hq).1)
      exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 hqDen_pos htail hbound
    | .splitExp idx eNext wits cEq cGe =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
      cases hget : es[idx]? with
      | none => rw [hget] at hcheck; cases hcheck
      | some x =>
        rw [hget] at hcheck
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcheck
        obtain ⟨⟨⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩, hEq⟩, hGe⟩ := hcheck
        have hx_mem : x ∈ es := List.mem_of_getElem? hget
        have hx_v := hs.entries_valid.2 x hx_mem
        have hv_even := qpn_factorization_even h_qpn x.p
        by_cases hveq : N.factorization x.p = x.e
        · obtain ⟨hv', hmap', hmem'⟩ := updateEntry_valid hs.entries_valid hget hx_v.2.1 (fun _ => hveq)
          have hs' : ValidState N (updateEntry idx x.e true es) lastP rem :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_bound⟩
          exact ih cEq _ _ _ hEq hs'
        · have hge_next : eNext ≤ N.factorization x.p := by
            by_contra hlt_next
            have hlo : x.e + 2 ≤ N.factorization x.p := by
              obtain ⟨a, ha⟩ := hv_even
              omega
            have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
            exact checkEvenRange_sound h_qpn hs.entries_valid hx_v.1
              ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
              (N.factorization x.p) hlo hhi hv_even rfl
          obtain ⟨hv', hmap', hmem'⟩ := @updateEntry_valid N idx eNext false es x
            hs.entries_valid hget hge_next (fun h => by cases h)
          have hs' : ValidState N (updateEntry idx eNext false es) lastP rem :=
            ⟨hv', fun y hy => by obtain ⟨z, hz, hzp⟩ := hmem' y hy; rw [hzp]; exact hs.entries_le_last z hz,
             by rw [hmap']; exact hs.all_covered, by rw [hmap']; exact hs.rem_bound⟩
          exact ih cGe _ _ _ hGe hs'
    | .branchNext ps T cTail =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨hrem1, hu2⟩, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
      set Tpref := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      by_cases hemp : Stail = ∅
      · have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)
      · have hne : Stail.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        set pMin := Stail.min' hne
        have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
        have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
        have hpMin_gt : lastP < pMin := validState_tail_gt hs hpMin_in
        have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
        by_cases hpT : pMin < T
        · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
          have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
            checkCompOutside_sound (T - lastP - 1) (lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
          exact verifyBranchList_sound h_qpn ih ps es lastP T rem hbl hs pMin hpMin_mem hpMin_gt hpMin_min hmem_map
        · have hs' : ValidState N es (T - 1) rem :=
            ⟨hs.entries_valid,
             fun x hx => by have := hs.entries_le_last x hx; omega,
             fun q hq => by
               rcases hs.all_covered q hq with hm | _
               · left; exact hm
               · by_cases hqm : q ∈ Tpref
                 · left; exact hqm
                 · right
                   have hqle := hpMin_min q (Finset.mem_sdiff.mpr ⟨hq, hqm⟩)
                   omega,
             hs.rem_bound⟩
          exact ih cTail es (T - 1) rem htail hs'
    | .leaf (.lastPrimeRange lo hi wits) =>
      unfold verifyCertWithCeiling at hcheck
      simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨hrem1, hu2⟩, hlt_lo⟩, hhi_def⟩, hbody⟩ := hcheck
      set Tpref := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ Tpref
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
      by_cases hemp : Stail = ∅
      · have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)
      · obtain ⟨p6, hp6⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hdiff : Stail = {p6} := by
          have hc1 : Stail.card = 1 := by
            have hpos := Finset.card_pos.mpr ⟨p6, hp6⟩
            have hrem_st : Stail.card ≤ rem := hs.rem_bound
            omega
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
          rw [hq] at hp6 ⊢
          have : p6 = q := Finset.mem_singleton.mp hp6
          subst this; rfl
        have hp6_mem : p6 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp6).1
        have hp6_not : p6 ∉ Tpref := (Finset.mem_sdiff.mp hp6).2
        have hp6_gt : lastP < p6 := validState_tail_gt hs hp6
        have hp6_prime := Nat.prime_of_mem_primeFactors hp6_mem
        by_cases hgt_hi : hi < p6
        · have hhi_pos : 0 < hi := by
            by_contra h0
            have hhi0 : hi = 0 := by omega
            rw [hhi0, mul_zero] at hhi_def
            have hu_pos : 0 < uNumOf es := by
              by_contra hu0
              have : uNumOf es = 0 := by omega
              have hhi' : prodSigma N Tpref * uDenOf es ≤ prodPow N Tpref * uNumOf es := hb.2.2.2.2
              rw [this, mul_zero] at hhi'
              have hS_pos : 0 < prodSigma N Tpref := by
                rw [← sigma_prodPow hsub]
                exact lt_of_lt_of_le (prodPow_pos Tpref hsub) (sigma_ge_self (prodPow_pos Tpref hsub))
              have := Nat.mul_pos hS_pos hb.2.1; omega
            omega
          have hbound : uNumOf es * p6 ≤ 2 * uDenOf es * (p6 - 1) := by
            have hp6_ge : hi + 1 ≤ p6 := by omega
            have hstep : p6 * hi ≤ (p6 - 1) * (hi + 1) := by
              zify [show 1 ≤ p6 by have := hp6_prime.two_le; omega]; nlinarith
            have h1 : uNumOf es * p6 * hi ≤ 2 * uDenOf es * (p6 - 1) * hi := by
              calc uNumOf es * p6 * hi
                  = uNumOf es * (p6 * hi) := by ring
                _ ≤ uNumOf es * ((p6 - 1) * (hi + 1)) := Nat.mul_le_mul_left _ hstep
                _ = (uNumOf es * (hi + 1)) * (p6 - 1) := by ring
                _ ≤ (2 * uDenOf es * hi) * (p6 - 1) := Nat.mul_le_mul_right _ hhi_def
                _ = 2 * uDenOf es * (p6 - 1) * hi := by ring
            exact Nat.le_of_mul_le_mul_right h1 hhi_pos
          have htail : prodSigma N Stail * (p6 - 1) ≤ prodPow N Stail * p6 := by
            rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
            exact le_of_lt (sigma_pp_lt_euler hp6_prime)
          exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2
            (by have := hp6_prime.two_le; omega) htail hbound
        · by_cases hhi_lt_lo : hi < lo
          · simp only [hhi_lt_lo, ↓reduceIte, Bool.or_eq_true, Nat.ble_eq] at hbody
            rcases hbody with hle_last | hab
            · omega
            · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp6_mem hp6_not (by omega) hab
          · simp only [hhi_lt_lo, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hbody
            obtain ⟨hlm, hrange⟩ := hbody
            by_cases hp6_lt_lo : p6 < lo
            · rcases hlm with hle_last | hab
              · omega
              · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp6_mem hp6_not (by omega) hab
            · exact checkP6Range_sound h_qpn hs.entries_valid hb.2.2.2.1 hb.2.2.2.2 hb.2.1 hpMin
                hp6_mem hp6_not hdiff (hi - lo + 1) lo (by omega) (by omega) hrange
    | .sweepRange ln ld un ud lo hi depth exceptions =>
      unfold verifyCertWithCeiling at hcheck
      simp only [cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq,
        Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrem2, h7lo⟩, hld_pos⟩, hud_pos⟩, hln_le⟩, hun_ge⟩, hu2⟩, hlt_lo⟩, hlo_hi⟩, hlm⟩, hhi_def⟩, hdepth⟩, hsweep⟩ := hcheck
      set T4 := (es.map (·.p)).toFinset
      set Stail := N.primeFactors \ T4
      have hsub := validEntries_subset hs.entries_valid
      have hb := validEntries_bounds hs.entries_valid
      have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
      have hlo4 : ln * prodPow N T4 ≤ ld * prodSigma N T4 := by
        have h1 : ln * prodPow N T4 * lDenOf es ≤ ld * prodSigma N T4 * lDenOf es := by
          calc ln * prodPow N T4 * lDenOf es
              = (ln * lDenOf es) * prodPow N T4 := by ring
            _ ≤ (lNumOf es * ld) * prodPow N T4 := Nat.mul_le_mul_right _ hln_le
            _ = ld * (lNumOf es * prodPow N T4) := by ring
            _ ≤ ld * (lDenOf es * prodSigma N T4) := Nat.mul_le_mul_left _ hb.2.2.2.1
            _ = ld * prodSigma N T4 * lDenOf es := by ring
        exact Nat.le_of_mul_le_mul_right h1 hb.1
      have hhi4 : prodSigma N T4 * ud ≤ prodPow N T4 * un := by
        have h1 : prodSigma N T4 * ud * uDenOf es ≤ prodPow N T4 * un * uDenOf es := by
          calc prodSigma N T4 * ud * uDenOf es
              = (prodSigma N T4 * uDenOf es) * ud := by ring
            _ ≤ (prodPow N T4 * uNumOf es) * ud := Nat.mul_le_mul_right _ hb.2.2.2.2
            _ = prodPow N T4 * (uNumOf es * ud) := by ring
            _ ≤ prodPow N T4 * (un * uDenOf es) := Nat.mul_le_mul_left _ hun_ge
            _ = prodPow N T4 * un * uDenOf es := by ring
        exact Nat.le_of_mul_le_mul_right h1 hb.2.1
      by_cases hemp : Stail = ∅
      · have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)
      · have hne : Stail.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        set p5 := Stail.min' hne
        have hp5_in : p5 ∈ Stail := Finset.min'_mem Stail hne
        have hp5_mem : p5 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp5_in).1
        have hp5_not : p5 ∉ T4 := (Finset.mem_sdiff.mp hp5_in).2
        have hp5_gt : lastP < p5 := validState_tail_gt hs hp5_in
        have hp5_min : ∀ q ∈ Stail, p5 ≤ q := fun q hq => Finset.min'_le Stail q hq
        have hp5_odd : p5 % 2 = 1 := qpn_prime_odd h_qpn hp5_mem
        by_cases hp5_lt_lo : p5 < lo
        · rcases hlm with hle_last | hab
          · omega
          · exact abundant_at_upper_bound h_qpn hsub hlo4 hpMin hp5_mem hp5_not (by omega) hab
        · by_cases hp5_gt_hi : hi < p5
          · have hhi_ge1 : 1 ≤ hi := by omega
            have hge_all : ∀ q ∈ Stail, hi + 1 ≤ q := fun q hq => by have := hp5_min q hq; omega
            have hcard2 : Stail.card ≤ 2 := le_trans hs.rem_bound hrem2
            have h_eb := nat_tail_bound_le2 Stail hi hhi_ge1 hcard2 hge_all
            have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
              qpn_tail_prod_euler
            have hS_pred_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
              Finset.prod_pos fun q hq => by have := hge_all q hq; omega
            have htail : prodSigma N Stail * (hi * hi) ≤ prodPow N Stail * ((hi + 1) * (hi + 1)) := by
              have h1 : prodSigma N Stail * (hi * hi) * (∏ p ∈ Stail, (p - 1)) ≤
                  prodPow N Stail * ((hi + 1) * (hi + 1)) * (∏ p ∈ Stail, (p - 1)) := by
                calc prodSigma N Stail * (hi * hi) * (∏ p ∈ Stail, (p - 1))
                    = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * (hi * hi) := by ring
                  _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * (hi * hi) := Nat.mul_le_mul_right _ h_eul
                  _ = prodPow N Stail * ((∏ p ∈ Stail, p) * (hi * hi)) := by ring
                  _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * ((hi + 1) * (hi + 1))) :=
                      Nat.mul_le_mul_left _ h_eb
                  _ = prodPow N Stail * ((hi + 1) * (hi + 1)) * (∏ p ∈ Stail, (p - 1)) := by ring
              exact Nat.le_of_mul_le_mul_right h1 hS_pred_pos
            have hbound : un * ((hi + 1) * (hi + 1)) ≤ 2 * ud * (hi * hi) := by
              have h1 : un * ((hi + 1) * (hi + 1)) = un * (hi + 1) * (hi + 1) := by ring
              have h2 : 2 * ud * (hi * hi) = 2 * ud * hi * hi := by ring
              omega
            exact qpn_deficient_contra h_qpn hsub hud_pos hhi4 (Nat.mul_pos (by omega) (by omega)) htail hbound
          · set base0 := 30 * (lo / 30)
            have hbase0_mod : base0 % 30 = 0 := by dsimp only [base0]; omega
            have hbase0_le : base0 ≤ p5 := by dsimp only [base0]; omega
            have hp5_ge7 : 7 ≤ p5 := by omega
            have hcard_rem : (N.primeFactors \ insert p5 T4).card ≤ 1 := by
              have hdiff_eq : N.primeFactors \ insert p5 T4 = Stail.erase p5 := by
                ext q; simp [Stail, and_left_comm]
              rw [hdiff_eq, Finset.card_erase_of_mem hp5_in]
              have hrem_st : Stail.card ≤ rem := hs.rem_bound
              omega
            have hgt_rem : ∀ q ∈ N.primeFactors \ insert p5 T4, p5 < q := by
              intro q hq
              rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hq
              have hq_in : q ∈ Stail := Finset.mem_sdiff.mpr ⟨hq.1, hq.2.2⟩
              have hle := hp5_min q hq_in
              omega
            have h1_le_N : 1 ≤ N := by have := h_qpn.1; omega
            have hdiv3 : hasPrime 3 es = true → 3 ∣ N := fun h3' =>
              Nat.dvd_of_mem_primeFactors (hasPrime_sound hs.entries_valid h3')
            split_ifs at hsweep with hbig1 hbig2 hbig3
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 1000000000000000000 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos (by omega) p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 1000000000000 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos (by omega) p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 2000000 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos (by omega) p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
            · exact sweepWheel_sound h_qpn ih (hasPrime 3 es) hdiv3 ln ld un ud 1 es lastP rem exceptions
                hs hlo4 hhi4 hud_pos h1_le_N p5 hp5_mem hp5_not hp5_gt hp5_min hp5_ge7 hcard_rem hgt_rem
                lo hi (by omega) (by omega) depth base0 hsweep hbase0_mod hbase0_le (by omega)
    | .leaf (.multilinearResolve lifts) =>
      simp only [verifyCertWithCeiling] at hcheck
      cases hml : applyMultilinearLifts lifts es with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn lifts hml hs
        obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
        have hsub := validEntries_subset hs'.entries_valid
        have hlo := (validEntries_bounds hs'.entries_valid).2.2.2.1
        have hpMin := validEntries_lDen_le_N h_qpn hs'.entries_valid
        exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
    | .leaf (.eulerCeiling cn cd) =>
      unfold verifyCertWithCeiling at hcheck
      simp only [nat_mul_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
      obtain ⟨⟨⟨_, _⟩, hden_pos⟩, hbound⟩ := hcheck
      have hsub := validEntries_subset hs.entries_valid
      rw [eNumOf_eq_prod hs.entries_valid, eDenOf_eq_prod hs.entries_valid] at hbound
      exact eulerCeiling_contra h_qpn hsub hden_pos (h_ceil hden_pos) hbound
    | .liftExp idx eNext wits c =>
      simp only [verifyCertWithCeiling] at hcheck
      cases hml : applyMultilinearLifts [(idx, eNext, wits)] es with
      | none => rw [hml] at hcheck; cases hcheck
      | some es' =>
        rw [hml] at hcheck
        simp only at hcheck
        have hs' := applyMultilinearLifts_valid h_qpn [(idx, eNext, wits)] hml hs
        exact ih c es' lastP rem hcheck hs'
    | .leaf .omegaCeiling =>
      exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
        h_qpn hs.entries_valid hs.rem_bound hcheck
    | .leaf (.cofactorPowDvd idx) =>
      exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
        h_qpn hs.entries_valid hs.rem_bound hcheck
    | .leaf (.compression _) =>
      refine UALBF.Certificate.CompressionLeafSoundness.checkEntriesCompressionLeaf_sound
        (by intro hf; cases hf) h_qpn
        ⟨hs.entries_valid, ?_, ?_⟩ hcheck
      · intro p hp hnot
        have hp_sdiff : p ∈ N.primeFactors \ (es.map (·.p)).toFinset :=
          Finset.mem_sdiff.mpr ⟨hp, by simpa [List.mem_toFinset] using hnot⟩
        have hgt := validState_tail_gt hs hp_sdiff
        rw [nat_add_eq]; omega
      · intro r hr
        cases hr
        exact hs.rem_bound


lemma verifyCert_sound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ fuel c es lastP rem,
      verifyCert fuel c es lastP rem = true →
      ValidState N es lastP rem → False := by
  intro fuel c es lastP rem hcheck hs
  exact verifyCertWithCeiling_sound h_qpn 0 0 (fun h => by omega) fuel c es lastP rem hcheck hs


end UALBF.QPN.HagisCohen
