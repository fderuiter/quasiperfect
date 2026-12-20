import Quasiperfect.Kernel.Div3Omega8Verifier.LastPrime
import Quasiperfect.UpperBoundByOmega
import Quasiperfect.CofactorIdentity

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

/-! ### Part 6: Leaf, Monolithic, Skeleton, and Sharded Soundness Theorems -/

lemma checkLeaf_sound {N : ℕ} {reason : LeafReason} {st : PartitionState}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hs : ValidState N st)
    (hcheck : checkLeaf reason st = true) :
    False := by
  cases reason with
  | abundant =>
    unfold checkLeaf at hcheck
    obtain ⟨hgt, hgap⟩ := isAbundantNat_sound hcheck
    have hsub := validEntries_subset hs.entries_valid
    have hlo := (validEntries_bounds hs.entries_valid).2.2.2.1
    have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
    exact qpn_abundant_contra h_qpn hsub hlo hpMin hgt hgap
  | abundancyStarvation qs T =>
    unfold checkLeaf at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq,
      Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
    obtain ⟨⟨⟨⟨hlen, hltT⟩, hrange⟩, hcomp⟩, hbound⟩ := hcheck
    set Tpref := (st.entries.map (·.p)).toFinset
    set Stail := N.primeFactors \ Tpref
    have hsub := validEntries_subset hs.entries_valid
    have hb := validEntries_bounds hs.entries_valid
    have hS2 : ∀ p ∈ Stail, 2 ≤ p := fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).two_le
    have hT2 : 2 ≤ T := by
      by_cases hlt2 : T < 2
      · have hlp0 : st.lastP = 0 := by omega
        have hT1 : T = 1 := by omega
        have hqs_nil : qs = [] := by
          cases qs with
          | nil => rfl
          | cons q _ =>
            have hq := allInRange_sound hrange q (List.mem_cons_self ..)
            omega
        subst hqs_nil
        simp [NumberTheory.ReflectivePrimitives.prodList, NumberTheory.ReflectivePrimitives.prodPredList] at hbound
        have hcard0 : Stail.card = 0 := by rw [hs.rem_eq, ← hlen]; rfl
        have hemp : Stail = ∅ := Finset.card_eq_zero.mp hcard0
        have ht : prodSigma N Stail * 1 ≤ prodPow N Stail * 1 := by
          rw [hemp]; simp [prodSigma, prodPow]
        exact absurd (qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 Nat.one_pos ht (by omega)) id
      · omega
    have hqs_ge2 : ∀ q ∈ qs, 2 ≤ q ∧ q < T := by
      intro q hq
      have hr := allInRange_sound hrange q hq
      refine ⟨?_, hr.2⟩
      by_cases hq1 : q < 2
      · have : q = 1 := by omega
        have hlp0 : st.lastP = 0 := by omega
        have hsub0 : ∀ x ∈ st.entries, x.p = 0 := fun x hx => by have := hs.entries_le_last x hx; omega
        cases hes : st.entries with
        | nil =>
          subst this
          have hq_pos : 0 < uNumOf [] * prodList qs := by
            have : ∀ r ∈ qs, 0 < r := fun r hr => by have := allInRange_sound hrange r hr; omega
            have hpl : 0 < prodList qs := by
              clear hbound hcomp hlen hrange hq
              induction qs with
              | nil => simp [NumberTheory.ReflectivePrimitives.prodList]
              | cons a as ih =>
                simp only [NumberTheory.ReflectivePrimitives.prodList, nat_mul_eq]
                exact Nat.mul_pos (this a (List.mem_cons_self ..)) (ih fun r hr => this r (List.mem_cons_of_mem _ hr))
            simpa [ReflectiveCertCore.uNumOf] using hpl
          have hpd0 : prodPredList qs = 0 := by
            clear hbound hcomp hlen hrange hq_pos
            induction qs with
            | nil => simp at hq
            | cons a as ih =>
              rcases List.mem_cons.mp hq with rfl | hq'
              · simp [NumberTheory.ReflectivePrimitives.prodPredList]
              · simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_mul_eq, ih hq', mul_zero]
          rw [hes, hpd0, mul_zero] at hbound
          omega
        | cons x _ =>
          have hx0 := hsub0 x (by rw [hes]; exact List.mem_cons_self ..)
          have hxp := Nat.prime_of_mem_primeFactors (hs.entries_valid.2 x (by rw [hes]; exact List.mem_cons_self ..)).1
          have := hxp.two_le; omega
      · omega
    have h_head : ∀ p ∈ Stail, p < T → p ∈ qs := by
      intro p hp hpT
      have hgt := validState_tail_gt hs hp
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
      exact checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp p (by omega) (by omega) hp_prime
    have hcard_le : Stail.card ≤ qs.length := by rw [hs.rem_eq, hlen]
    have h_eb := nat_euler_head_tail_bound Stail qs T hT2 hS2 h_head hqs_ge2 hcard_le
    have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
      qpn_tail_prod_euler
    have h_pred_S_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
      Finset.prod_pos fun p hp => by have := hS2 p hp; omega
    have htail : prodSigma N Stail * prodPredList qs ≤ prodPow N Stail * prodList qs := by
      have h1 : prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1)) ≤
          prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by
        calc prodSigma N Stail * prodPredList qs * (∏ p ∈ Stail, (p - 1))
            = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * prodPredList qs := by ring
          _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * prodPredList qs := Nat.mul_le_mul_right _ h_eul
          _ = prodPow N Stail * ((∏ p ∈ Stail, p) * prodPredList qs) := by ring
          _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * prodList qs) := Nat.mul_le_mul_left _ h_eb
          _ = prodPow N Stail * prodList qs * (∏ p ∈ Stail, (p - 1)) := by ring
      exact Nat.le_of_mul_le_mul_right h1 h_pred_S_pos
    have hqDen_pos : 0 < prodPredList qs := prodPredList_pos (fun q hq => (hqs_ge2 q hq).1)
    exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 hqDen_pos htail hbound
  | tailStarvation =>
    unfold checkLeaf at hcheck
    simp only [nat_add_eq, nat_mul_eq, nat_pow_eq, Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hlast1, hbound⟩ := hcheck
    set Tpref := (st.entries.map (·.p)).toFinset
    set Stail := N.primeFactors \ Tpref
    have hsub := validEntries_subset hs.entries_valid
    have hb := validEntries_bounds hs.entries_valid
    have hS_ge : ∀ p ∈ Stail, st.lastP + 1 ≤ p := fun p hp => validState_tail_gt hs hp
    have h_unif := nat_uniform_tail_bound Stail st.lastP hlast1 hS_ge
    rw [hs.rem_eq] at h_unif
    have h_eul : prodSigma N Stail * (∏ p ∈ Stail, (p - 1)) ≤ prodPow N Stail * (∏ p ∈ Stail, p) :=
      qpn_tail_prod_euler
    have h_pred_S_pos : 0 < ∏ p ∈ Stail, (p - 1) :=
      Finset.prod_pos fun p hp => by have := hS_ge p hp; omega
    have htail : prodSigma N Stail * st.lastP ^ st.rem ≤
        prodPow N Stail * (st.lastP + 1) ^ st.rem := by
      have h1 : prodSigma N Stail * st.lastP ^ st.rem * (∏ p ∈ Stail, (p - 1)) ≤
          prodPow N Stail * (st.lastP + 1) ^ st.rem * (∏ p ∈ Stail, (p - 1)) := by
        calc prodSigma N Stail * st.lastP ^ st.rem * (∏ p ∈ Stail, (p - 1))
            = (prodSigma N Stail * (∏ p ∈ Stail, (p - 1))) * st.lastP ^ st.rem := by ring
          _ ≤ (prodPow N Stail * (∏ p ∈ Stail, p)) * st.lastP ^ st.rem := Nat.mul_le_mul_right _ h_eul
          _ = prodPow N Stail * ((∏ p ∈ Stail, p) * st.lastP ^ st.rem) := by ring
          _ ≤ prodPow N Stail * ((∏ p ∈ Stail, (p - 1)) * (st.lastP + 1) ^ st.rem) :=
              Nat.mul_le_mul_left _ h_unif
          _ = prodPow N Stail * (st.lastP + 1) ^ st.rem * (∏ p ∈ Stail, (p - 1)) := by ring
      exact Nat.le_of_mul_le_mul_right h1 h_pred_S_pos
    have hpow_pos : 0 < st.lastP ^ st.rem := Nat.pow_pos (by omega)
    exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2 hpow_pos htail hbound
  | mod8Exp idx =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [Bool.and_eq_true] at hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      exact checkMod8Invalid_sound h_qpn hx_v.1 hcheck.2 (hx_v.2.2 hcheck.1)
  | mod3Exp idx =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_add_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hcheck.1
      have hprime := Nat.prime_of_mem_primeFactors hx_v.1
      rcases hcheck.2 with ⟨hp3, he3⟩ | hsig3
      · exact qpn_exp_mod3_rule h_qpn h3 hx_v.1 hp3 (by rw [hfeq]; exact he3)
      · obtain ⟨j, hj⟩ := qpn_factorization_even h_qpn x.p
        have hexact : ExactValuation x.p (2 * j) N := by
          rw [← hj]; exact qpn_exact_val h_qpn hx_v.1
        have hbad : sigma (x.p ^ (2 * j)) % 3 = 0 := by
          rw [← hj, hfeq, ← sigmaPP_eq_sigma hprime]; exact hsig3
        exact rust_sieve_soundness_mod_3 h_qpn (Nat.mod_eq_zero_of_dvd h3) hprime hbad hexact
  | minExpMod idx =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hcheck
      obtain ⟨⟨hfix, hlt4⟩, hcond⟩ := hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hfix
      have hge4 : 4 ≤ N.factorization x.p :=
        qpn_exp_ge_four_of_mod h_qpn h3 hx_v.1 (by rcases hcond with (h | h) | h <;> tauto)
      omega
  | cattaneoPrime idx q =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcheck
      obtain ⟨⟨⟨⟨hfix, hqp⟩, hq2⟩, hqmod⟩, hdvd⟩ := hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hfix
      have hprime := Nat.prime_of_mem_primeFactors hx_v.1
      have hq_prime := prime_of_isPrimeBool hqp
      have hq_odd : q ≠ 2 := by intro h; simp [h] at hq2
      have hk_even : 2 ∣ x.e := by rw [← hfeq]; exact qpn_factorization_even h_qpn x.p
      have h_sig_dvd : q ∣ sigma (x.p ^ x.e) := by
        rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hdvd
      exact qpn_exp_ne_of_cattaneo h_qpn hx_v.1 hk_even hq_prime hq_odd hqmod h_sig_dvd hfeq
  | coprime idx q =>
    unfold checkLeaf at hcheck
    dsimp only at hcheck
    cases hget : st.entries[idx]? with
    | none => rw [hget] at hcheck; cases hcheck
    | some x =>
      rw [hget] at hcheck
      simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
      obtain ⟨⟨hfix, hhasq⟩, hdvd⟩ := hcheck
      have hx_v := hs.entries_valid.2 x (List.mem_of_getElem? hget)
      have hfeq := hx_v.2.2 hfix
      have hprime := Nat.prime_of_mem_primeFactors hx_v.1
      have hq_mem := hasPrime_sound hs.entries_valid hhasq
      have hk_even : 2 ∣ x.e := by rw [← hfeq]; exact qpn_factorization_even h_qpn x.p
      have h_sig_dvd : q ∣ sigma (x.p ^ x.e) := by
        rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hdvd
      exact qpn_exp_ne_of_coprime h_qpn hx_v.1 hq_mem hk_even h_sig_dvd hfeq
  | touchardMod24 =>
    unfold checkLeaf at hcheck
    simp only [cond_eq_ite] at hcheck
    have ht24 := qpn_sigma_mod_24 h_qpn
    by_cases hfull : (Nat.beq st.rem 0 && allFixed st.entries) = true
    · simp only [hfull, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff] at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq] at hfull
      obtain ⟨hrem0, hfix⟩ := hfull
      have hsub := validEntries_subset hs.entries_valid
      have hdiff_emp : N.primeFactors \ (st.entries.map (·.p)).toFinset = ∅ :=
        Finset.card_eq_zero.mp (by rw [hs.rem_eq, hrem0])
      have hsig_eq : sigma N = prodSigma N (st.entries.map (·.p)).toFinset := by
        have hs' := sigma_split h_qpn.1.ne' hsub
        rw [hdiff_emp] at hs'
        simpa [prodSigma] using hs'
      have hmod_eq : sigma N % 24 = sigmaModList 24 st.entries := by
        rw [hsig_eq]; exact sigmaModList_sound hs.entries_valid hfix
      rw [hmod_eq] at ht24
      rcases ht24 with h3' | h19'
      · exact hcheck.1 h3'
      · exact hcheck.2 h19'
    · simp only [hfull] at hcheck
      have hFsub := fixedPrimeSet_subset hs.entries_valid
      have hsig_sp := sigma_split h_qpn.1.ne' hFsub
      have hFmod := fixedSigmaMod_sound (m := 24) hs.entries_valid
      set r := prodSigma N (N.primeFactors \ fixedPrimeSet st.entries) % 24
      have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
      have hbad := checkTouchardResidues_sound 24 hcheck r hr_lt
      have hsig_mod : sigma N % 24 = (fixedSigmaMod 24 st.entries * r) % 24 := by
        rw [hsig_sp, Nat.mul_mod, hFmod]
      rw [hsig_mod] at ht24
      rcases ht24 with h3' | h19'
      · exact hbad.1 h3'
      · exact hbad.2 h19'
  | oddSpecialFactors =>
    unfold checkLeaf at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨⟨hrem0, hfix4⟩, heven⟩ := hcheck
    have hsub := validEntries_subset hs.entries_valid
    have hdiff_emp : N.primeFactors \ (st.entries.map (·.p)).toFinset = ∅ :=
      Finset.card_eq_zero.mp (by rw [hs.rem_eq, hrem0])
    have hpf_eq : N.primeFactors = (st.entries.map (·.p)).toFinset := by
      ext q
      constructor
      · intro hq
        by_contra hnot
        have : q ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset := Finset.mem_sdiff.mpr ⟨hq, hnot⟩
        rw [hdiff_emp] at this; exact Finset.notMem_empty q this
      · intro hq; exact hsub hq
    have hcount := specialFactorCount_sound hs.entries_valid hfix4
    have hodd := qpn_odd_special_factors h_qpn
    unfold specialFactors at hodd
    rw [hpf_eq, hcount] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  | eulerCeiling =>
    unfold checkLeaf at hcheck
    have hsub := validEntries_subset hs.entries_valid
    obtain ⟨heN, heD⟩ := eNumOf_eDenOf_eq hs.entries_valid
    rw [heN, heD] at hcheck
    exact isEulerCeilingExceeded_contra h_qpn h3 hsub hcheck
  | omegaCeiling =>
    unfold checkLeaf at hcheck
    simp only [nat_add_eq, Nat.ble_eq] at hcheck
    have hsub := validEntries_subset hs.entries_valid
    have hleN := validEntries_lDen_le_N h_qpn hs.entries_valid
    have hT_le : (st.entries.map (·.p)).toFinset.card ≤ st.entries.length := by
      have h1 := List.toFinset_card_le (st.entries.map (·.p))
      simpa using h1
    have hcard : N.primeFactors.card ≤ st.entries.length + st.rem := by
      have hsplit := Finset.card_sdiff_add_card_eq_card hsub
      have hrem : (N.primeFactors \ (st.entries.map (·.p)).toFinset).card = st.rem := hs.rem_eq
      omega
    exact UALBF.QPN.UpperBoundByOmega.qpn_omega_branch_close h_qpn hcard hleN hcheck
  | cofactorPowDvd idx =>
    unfold checkLeaf at hcheck
    rw [Bool.and_eq_true, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨hrem0, hfix⟩, hmatch⟩
    simp only [Nat.beq_eq] at hrem0
    cases hx : st.entries[idx]? with
    | none =>
      rw [hx] at hmatch
      simp at hmatch
    | some x =>
      rw [hx] at hmatch
      simp only [nat_pow_eq, nat_mod_eq, nat_div_eq, nat_add_eq, nat_sub_eq,
        Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq] at hmatch
      rcases hmatch with ⟨⟨hsigP_pos, _hsigP_dvd⟩, hnot_dvd⟩
      have hx_mem_list : x ∈ st.entries := List.mem_of_getElem? hx
      have hx_valid := hs.entries_valid.2 x hx_mem_list
      have hx_mem : x.p ∈ N.primeFactors := hx_valid.1
      have hx_prime : x.p.Prime := Nat.prime_of_mem_primeFactors hx_mem
      have hx_fixed : x.fixed = true := by
        have hall : ∀ (es : List Entry), ReflectiveCertCore.allFixed es = true →
            ∀ y ∈ es, y.fixed = true := by
          intro es
          induction es with
          | nil => intro _ y hy; cases hy
          | cons a as ih =>
            intro h y hy
            simp only [ReflectiveCertCore.allFixed, Bool.and_eq_true] at h
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact h.1
            · exact ih h.2 y hy'
        exact hall st.entries hfix x hx_mem_list
      have hx_val : N.factorization x.p = x.e := hx_valid.2.2 hx_fixed
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x.p
      have h2a_eq : 2 * (N.factorization x.p / 2) = x.e := by omega
      have hdvd := UALBF.QPN.CofactorIdentity.qpn_cofactor_pow_dvd h_qpn hx_mem
      dsimp only at hdvd
      rw [h2a_eq] at hdvd
      set T := (st.entries.map (·.p)).toFinset
      have hsub := validEntries_subset hs.entries_valid
      have hdiff_emp : N.primeFactors \ T = ∅ :=
        Finset.card_eq_zero.mp (by rw [hs.rem_eq, hrem0])
      have hsigN_eq : sigma N = lNumOf st.entries := by
        have h1 : prodSigma N (st.entries.map (·.p)).toFinset = lNumOf st.entries := by
          have haux : ∀ (es : List Entry), ValidEntries N es →
              ReflectiveCertCore.allFixed es = true →
              prodSigma N (es.map (·.p)).toFinset = lNumOf es := by
            intro es
            induction es with
            | nil => intro _ _; simp [prodSigma, ReflectiveCertCore.lNumOf]
            | cons a as ih =>
              intro hv hf
              simp only [ReflectiveCertCore.allFixed, Bool.and_eq_true] at hf
              have hnodup := List.nodup_cons.mp hv.1
              have has : ValidEntries N as :=
                ⟨hnodup.2, fun z hz => hv.2 z (List.mem_cons_of_mem _ hz)⟩
              have ha_not : a.p ∉ (as.map (·.p)).toFinset := by
                simpa [List.mem_toFinset] using hnodup.1
              have hset : ((a :: as).map (·.p)).toFinset = insert a.p (as.map (·.p)).toFinset := by
                simp [List.toFinset_cons]
              rw [hset, prodSigma, Finset.prod_insert ha_not]
              change sigma (a.p ^ (N.factorization a.p)) * prodSigma N (as.map (·.p)).toFinset =
                sigmaPP a.p a.e * lNumOf as
              rw [(hv.2 a (List.mem_cons_self ..)).2.2 hf.1,
                sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors (hv.2 a (List.mem_cons_self ..)).1),
                ih has hf.2]
          exact haux st.entries hs.entries_valid hfix
        have h2 := sigma_split h_qpn.1.ne' hsub
        rw [hdiff_emp] at h2
        simp only [prodSigma, Finset.prod_empty, mul_one] at h2
        exact h2.trans h1
      have hpow_dvd_N : x.p ^ x.e ∣ N :=
        (hx_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
      have hN_eq : N = x.p ^ x.e * (N / x.p ^ x.e) := (Nat.mul_div_cancel' hpow_dvd_N).symm
      have hp_not_dvd_r : ¬ (x.p ∣ N / x.p ^ x.e) := by
        intro hd
        rcases hd with ⟨m, hm⟩
        have hnext : x.p ^ (x.e + 1) ∣ N := by
          rw [hN_eq, hm, pow_succ]
          exact ⟨m, by ring⟩
        have hle := (hx_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mp hnext
        omega
      have hcop : (x.p ^ x.e).Coprime (N / x.p ^ x.e) :=
        Nat.Coprime.pow_left x.e (hx_prime.coprime_iff_not_dvd.mpr hp_not_dvd_r)
      have hsig_mul : lNumOf st.entries = sigmaPP x.p x.e * sigma (N / x.p ^ x.e) := by
        rw [← hsigN_eq, sigmaPP_eq_sigma hx_prime]
        conv_lhs => rw [hN_eq]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop
      have hsig_r : lNumOf st.entries / sigmaPP x.p x.e = sigma (N / x.p ^ x.e) := by
        rw [hsig_mul, Nat.mul_div_cancel_left _ hsigP_pos]
      rw [← hsig_r] at hdvd
      have hmod0 : (lNumOf st.entries / sigmaPP x.p x.e + x.p - 1) % x.p ^ x.e = 0 :=
        Nat.mod_eq_zero_of_dvd hdvd
      rw [hmod0] at hnot_dvd
      exact Bool.noConfusion hnot_dvd

/-! ### Part 6b: Isolated Conditional Fermat-Stem High-Exponent Wrapper -/

/-- Exact residual high-exponent Fermat-stem predicate for `3 ∣ N ∧ ω(N) = 7`:
    captures the unclosed high-exponent `{3, 5}` near-2 Euler-gap tail:
    - `N.primeFactors.card = 7`, `3 ∈ N.primeFactors`, `5 ∈ N.primeFactors`,
      `12 ≤ N.factorization 3`, `16 ≤ N.factorization 5`, and either:
      1. Canonical 5-prime Fermat stem `{3, 5, 17, 257, 65537} ⊆ N.primeFactors` with
         `8 ≤ N.factorization 17`, `16 ≤ N.factorization 257`, `10 ≤ N.factorization 65537`,
         and sixth prime factor `p₆` satisfying `65537 < p₆ < 2 ^ 33` (which tightens to
         `2 ^ 32 < p₆ < 2 ^ 33` above the abundancy floor), or
      2. Canonical 4-prime Fermat stem `{3, 5, 17, 257} ⊆ N.primeFactors` with
         `8 ≤ N.factorization 17`, `16 ≤ N.factorization 257`, or
      3. A 5-prime `{3, 5}` prefix `T ⊆ N.primeFactors` (`T.card = 5`, `3 ∈ T`, `5 ∈ T`)
         with near-2 Euler product `0 < 2 - ∏ p ∈ T, p / (p - 1) ≤ 4 / 50000`. -/
@[conditional_hypothesis]
def FermatStemHighExp (N : ℕ) : Prop :=
  N.primeFactors.card = 7 ∧
  3 ∈ N.primeFactors ∧ 5 ∈ N.primeFactors ∧
  ((12 ≤ N.factorization 3 ∧ 16 ≤ N.factorization 5 ∧
      17 ∈ N.primeFactors ∧ 257 ∈ N.primeFactors ∧ 65537 ∈ N.primeFactors ∧
      8 ≤ N.factorization 17 ∧ 16 ≤ N.factorization 257 ∧ 10 ≤ N.factorization 65537) ∨
   (∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.card = 4 ∧ 3 ∈ T ∧ 5 ∈ T ∧
      ((prodSigma N T : ℚ) / (prodPow N T : ℚ)) < 2 ∧
      (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 100 ≤ 1) ∨
   (∃ T : Finset ℕ, T ⊆ N.primeFactors ∧ T.card = 5 ∧ 3 ∈ T ∧ 5 ∈ T ∧
      ((prodSigma N T : ℚ) / (prodPow N T : ℚ)) < 2 ∧
      (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 50000 ≤ 4))

lemma checkFermatHighExpState_sound {N : ℕ}
    {st : PartitionState} (hs : ValidState N st)
    (hcheck : checkFermatHighExpState st = true) :
    FermatStemHighExp N := by
  unfold checkFermatHighExpState at hcheck
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq,
    Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hcheck
  obtain ⟨hcard7_eq, hcases⟩ := hcheck
  set T := (st.entries.map (·.p)).toFinset
  have hsub := validEntries_subset hs.entries_valid
  have hTcard : T.card = st.entries.length := by
    rw [List.toFinset_card_of_nodup hs.entries_valid.1, List.length_map]
  have hNcard : N.primeFactors.card = 7 := by
    have hsplit : (N.primeFactors \ T).card + T.card = N.primeFactors.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hrem : (N.primeFactors \ T).card = st.rem := hs.rem_eq
    omega
  have hmem_of_hp : ∀ q, hasPrime q st.entries = true → q ∈ T := by
    intro q hq
    suffices ∀ es : List Entry, hasPrime q es = true → q ∈ (es.map (·.p)).toFinset from this st.entries hq
    intro es
    induction es with
    | nil => simp [ReflectiveCertCore.hasPrime]
    | cons a as ih =>
      simp only [ReflectiveCertCore.hasPrime, cond_eq_ite, Nat.beq_eq]
      split_ifs with ha
      · intro _; subst ha; simp [List.toFinset_cons]
      · intro h; simp [List.toFinset_cons, ih h]
  rcases hcases with (⟨⟨⟨⟨⟨_hrem2, _hlast⟩, ⟨h3e, h5e⟩⟩, h17e⟩, h257e⟩, h65537e⟩ |
    ⟨⟨⟨⟨⟨hrem3, h3p⟩, h5p⟩, huN_lt⟩, hlN_lt⟩, hgap⟩) |
    ⟨⟨⟨⟨⟨hrem2, h3p⟩, h5p⟩, huN_lt⟩, hlN_lt⟩, hgap⟩
  · obtain ⟨h3m, _, h3v⟩ := hasEntryGe_sound hs.entries_valid h3e
    obtain ⟨h5m, _, h5v⟩ := hasEntryGe_sound hs.entries_valid h5e
    obtain ⟨h17m, _, h17v⟩ := hasEntryGe_sound hs.entries_valid h17e
    obtain ⟨h257m, _, h257v⟩ := hasEntryGe_sound hs.entries_valid h257e
    obtain ⟨h65537m, _, h65537v⟩ := hasEntryGe_sound hs.entries_valid h65537e
    exact ⟨hNcard, h3m, h5m, Or.inl ⟨h3v, h5v, h17m, h257m, h65537m, h17v, h257v, h65537v⟩⟩
  · have h3T : 3 ∈ T := hmem_of_hp 3 h3p
    have h5T : 5 ∈ T := hmem_of_hp 5 h5p
    have h3m : 3 ∈ N.primeFactors := hsub h3T
    have h5m : 5 ∈ N.primeFactors := hsub h5T
    obtain ⟨hlD_pos, huD_pos, hP_le, hlo, hhi⟩ := validEntries_bounds hs.entries_valid
    have hlD_q : (0 : ℚ) < (lDenOf st.entries : ℚ) := Nat.cast_pos.mpr hlD_pos
    have huD_q : (0 : ℚ) < (uDenOf st.entries : ℚ) := Nat.cast_pos.mpr huD_pos
    have hP_q : (0 : ℚ) < (prodPow N T : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlD_pos hP_le)
    have hlt2 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) < 2 := by
      have h1 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) ≤ (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) := by
        rw [div_le_div_iff₀ hP_q huD_q]
        have hhi' : prodSigma N T * uDenOf st.entries ≤ uNumOf st.entries * prodPow N T := by
          rw [mul_comm (uNumOf st.entries)]; exact hhi
        exact_mod_cast hhi'
      have h2 : (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) < 2 := by
        rw [div_lt_iff₀ huD_q]
        have hq : ((uNumOf st.entries : ℕ) : ℚ) < ((2 * uDenOf st.entries : ℕ) : ℚ) :=
          Nat.cast_lt.mpr huN_lt
        rw [Nat.cast_mul, Nat.cast_ofNat] at hq
        linarith
      linarith
    have hlo_q : (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ) ≤
        (prodSigma N T : ℚ) / (prodPow N T : ℚ) := by
      rw [div_le_div_iff₀ hlD_q hP_q]
      have hlo' : lNumOf st.entries * prodPow N T ≤ prodSigma N T * lDenOf st.entries := by
        rw [mul_comm (prodSigma N T)]; exact hlo
      exact_mod_cast hlo'
    have hgap_l : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 100 ≤ 1 := by
      have h1 : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 100 =
          ((2 * (lDenOf st.entries : ℚ) - (lNumOf st.entries : ℚ)) * 100) /
            (lDenOf st.entries : ℚ) := by
        field_simp [ne_of_gt hlD_q]
      rw [h1, div_le_iff₀ hlD_q]
      have hq : (((2 * lDenOf st.entries - lNumOf st.entries) * 100 : ℕ) : ℚ) ≤
          (lDenOf st.entries : ℚ) := Nat.cast_le.mpr hgap
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlN_lt), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_ofNat] at hq
      linarith
    have hgap_q : (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 100 ≤ 1 := by linarith
    have hTcard4 : T.card = 4 := by omega
    exact ⟨hNcard, h3m, h5m, Or.inr (Or.inl ⟨T, hsub, hTcard4, h3T, h5T, hlt2, hgap_q⟩)⟩
  · have h3T : 3 ∈ T := hmem_of_hp 3 h3p
    have h5T : 5 ∈ T := hmem_of_hp 5 h5p
    have h3m : 3 ∈ N.primeFactors := hsub h3T
    have h5m : 5 ∈ N.primeFactors := hsub h5T
    obtain ⟨hlD_pos, huD_pos, hP_le, hlo, hhi⟩ := validEntries_bounds hs.entries_valid
    have hlD_q : (0 : ℚ) < (lDenOf st.entries : ℚ) := Nat.cast_pos.mpr hlD_pos
    have huD_q : (0 : ℚ) < (uDenOf st.entries : ℚ) := Nat.cast_pos.mpr huD_pos
    have hP_q : (0 : ℚ) < (prodPow N T : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hlD_pos hP_le)
    have hlt2 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) < 2 := by
      have h1 : (prodSigma N T : ℚ) / (prodPow N T : ℚ) ≤ (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) := by
        rw [div_le_div_iff₀ hP_q huD_q]
        have hhi' : prodSigma N T * uDenOf st.entries ≤ uNumOf st.entries * prodPow N T := by
          rw [mul_comm (uNumOf st.entries)]; exact hhi
        exact_mod_cast hhi'
      have h2 : (uNumOf st.entries : ℚ) / (uDenOf st.entries : ℚ) < 2 := by
        rw [div_lt_iff₀ huD_q]
        have hq : ((uNumOf st.entries : ℕ) : ℚ) < ((2 * uDenOf st.entries : ℕ) : ℚ) :=
          Nat.cast_lt.mpr huN_lt
        rw [Nat.cast_mul, Nat.cast_ofNat] at hq
        linarith
      linarith
    have hlo_q : (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ) ≤
        (prodSigma N T : ℚ) / (prodPow N T : ℚ) := by
      rw [div_le_div_iff₀ hlD_q hP_q]
      have hlo' : lNumOf st.entries * prodPow N T ≤ prodSigma N T * lDenOf st.entries := by
        rw [mul_comm (prodSigma N T)]; exact hlo
      exact_mod_cast hlo'
    have hgap_l : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 50000 ≤ 4 := by
      have h1 : (2 - (lNumOf st.entries : ℚ) / (lDenOf st.entries : ℚ)) * 50000 =
          ((2 * (lDenOf st.entries : ℚ) - (lNumOf st.entries : ℚ)) * 50000) /
            (lDenOf st.entries : ℚ) := by
        field_simp [ne_of_gt hlD_q]
      rw [h1, div_le_iff₀ hlD_q]
      have hq : (((2 * lDenOf st.entries - lNumOf st.entries) * 50000 : ℕ) : ℚ) ≤
          ((4 * lDenOf st.entries : ℕ) : ℚ) := Nat.cast_le.mpr hgap
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlN_lt), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at hq
      linarith
    have hgap_q : (2 - (prodSigma N T : ℚ) / (prodPow N T : ℚ)) * 50000 ≤ 4 := by
      linarith
    have hTcard5 : T.card = 5 := by omega
    exact ⟨hNcard, h3m, h5m,
      Or.inr (Or.inr ⟨T, hsub, hTcard5, h3T, h5T, hlt2, hgap_q⟩)⟩

end UALBF.QPN.Div3Omega8
