import UALBF.QPN.Div3Omega8Core
import UALBF.QPN.ReflectiveCertSoundness
import UALBF.QPN.HagisCohen
import UALBF.QPN.TouchardQPN
import UALBF.QPN.PrasadSunitha

/-!
# Soundness Proof for the Pure-Kernel 7-Prime Reflective Verifier (`3 ∣ N ∧ ω(N) = 7`)

Proves soundness of the pure-kernel `Nat`/`Bool` sharded 7-prime partition checker
defined in `UALBF.QPN.Div3Omega8Core`, delegating all shared primality, entry
arithmetic, exponent-witness, last-prime-witness, and multilinear-lift soundness
lemmas to `UALBF.QPN.ReflectiveCertSoundness`:
```lean
theorem checkDiv3Omega8_sound (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert)
    (hcheck : checkDiv3Omega8 root specs shards = true) :
    ∀ N, IsQuasiperfect N → 3 ∣ N → N.primeFactors.card ≠ 7
```

Every rule is backed strictly by existing proven Lean 4 theorems:
- Root valuation (`3^4 ∣ N`): `UALBF.QPN.Valuation.val_3_ge_4`
- Automatic prime valuation lower bounds: `UALBF.QPN.Valuation.val_ge_6_of_mod8_5`,
  `UALBF.QPN.Valuation.qpn_exp_ge_four_of_mod`, `UALBF.QPN.BasicProperties.qpn_factorization_ge_two`
- Cattaneo mod-8 exponent & prime obstructions: `qpn_exp_mod8_1`, `qpn_exp_mod8_3`,
  `qpn_exp_mod8_5`, `qpn_exp_ne_of_cattaneo`
- Hagis–Cohen mod-3 rule: `qpn_exp_mod3_rule`, `rust_sieve_soundness_mod_3`
- Touchard mod-24 obstruction: `UALBF.QPN.TouchardQPN.qpn_sigma_mod_24`
- Odd special factors obstruction: `UALBF.QPN.PrasadSunitha.qpn_odd_special_factors`
- Coprimality (`gcd(N, σ(N)) = 1`): `qpn_exp_ne_of_coprime`
- Abundancy overflow & starvation: `qpn_abundant_contra`, `qpn_deficient_contra`

Zero `sorry`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.Div3Omega8

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.TouchardQPN
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.HagisCohen
open UALBF.QPN.ReflectiveCert
open UALBF.Engine.SieveSoundness

/-- `Div3Omega8` state invariant: `ValidState` from `ReflectiveCertSoundness` in `.eq` mode. -/
abbrev ValidState (N : ℕ) (st : PartitionState) : Prop :=
  ReflectiveCert.ValidState .eq N st

/-! ### Part 1: Div3Omega8-Specific Arithmetic & Touchard Helpers -/

lemma minExpForDiv3_sound {N p : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hp : p ∈ N.primeFactors) :
    2 ∣ minExpForDiv3 p ∧ minExpForDiv3 p ≤ N.factorization p := by
  unfold minExpForDiv3
  simp only [ReflectiveCert.cond_eq_ite, nat_mod_eq, Bool.or_eq_true, Nat.beq_eq]
  split_ifs with h5 h31
  · exact ⟨⟨3, rfl⟩, val_ge_6_of_mod8_5 h_qpn hp h5⟩
  · exact ⟨⟨2, rfl⟩, qpn_exp_ge_four_of_mod h_qpn h3 hp (by rcases h31 with h | h <;> tauto)⟩
  · exact ⟨⟨1, rfl⟩, qpn_factorization_ge_two h_qpn hp⟩

private def fixedPrimeSet (es : List Entry) : Finset ℕ :=
  ((es.filter (fun x => x.fixed)).map Entry.p).toFinset

private lemma fixedPrimeSet_subset {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    fixedPrimeSet es ⊆ N.primeFactors := by
  intro p hp
  unfold fixedPrimeSet at hp
  rw [List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨x, hx, rfl⟩
  rw [List.mem_filter] at hx
  exact (hv.2 x hx.1).1

private lemma fixedSigmaMod_sound {N m : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    prodSigma N (fixedPrimeSet es) % m = fixedSigmaMod m es := by
  induction es with
  | nil => simp [fixedPrimeSet, prodSigma, fixedSigmaMod, nat_mod_eq]
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_mem : a.p ∉ fixedPrimeSet as := by
      intro hm
      unfold fixedPrimeSet at hm
      rw [List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨y, hy, hyp⟩
      rw [List.mem_filter] at hy
      exact hnodup.1 (List.mem_map.mpr ⟨y, hy.1, hyp⟩)
    unfold fixedSigmaMod
    cases hf : a.fixed
    · have hset : fixedPrimeSet (a :: as) = fixedPrimeSet as := by
        simp [fixedPrimeSet, hf]
      rw [hset]
      exact ih has
    · have hset : fixedPrimeSet (a :: as) = insert a.p (fixedPrimeSet as) := by
        simp [fixedPrimeSet, hf, List.toFinset_cons]
      have hS_eq : prodSigma N (fixedPrimeSet (a :: as)) =
          sigma (a.p ^ (N.factorization a.p)) * prodSigma N (fixedPrimeSet as) := by
        rw [hset, prodSigma, Finset.prod_insert ha_not_mem]; rfl
      rw [hS_eq, Nat.mul_mod, ih has, ha.2.2 hf,
        ← sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors ha.1)]
      rfl

lemma checkTouchardResidues_sound {s : ℕ} :
    ∀ n, checkTouchardResidues s n = true →
      ∀ r < n, (s * r) % 24 ≠ 3 ∧ (s * r) % 24 ≠ 19 := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    unfold checkTouchardResidues at h
    simp only [nat_mul_eq, nat_mod_eq, Bool.and_eq_true, Bool.not_eq_true',
      nat_beq_false_iff] at h
    rcases h with ⟨⟨h3, h19⟩, hrest⟩
    by_cases heq : r = n
    · subst heq; exact ⟨h3, h19⟩
    · exact ih hrest r (by omega)

lemma nat_uniform_tail_bound (S : Finset ℕ) (m : ℕ)
    (hm : 1 ≤ m) (hS : ∀ p ∈ S, m + 1 ≤ p) :
    (∏ p ∈ S, p) * m ^ S.card ≤ (∏ p ∈ S, (p - 1)) * (m + 1) ^ S.card := by
  have h_prod : ∏ p ∈ S, (p * m) ≤ ∏ p ∈ S, ((p - 1) * (m + 1)) := by
    apply Finset.prod_le_prod'
    intro p hp
    have hge := hS p hp
    zify [show 1 ≤ p by omega]
    nlinarith
  simpa [Finset.prod_mul_distrib, Finset.prod_const] using h_prod

/-! ### Part 2: Last-Prime Range & Leaf Soundness -/

lemma checkLastPrimeRange_sound {N lo hi : ℕ} {st : PartitionState}
    {wits : List (Nat × P7Witness)}
    (h_qpn : IsQuasiperfect N) (hs : ValidState N st)
    (hcheck : Div3Omega8.checkLastPrimeRange st lo hi wits = true) :
    False := by
  unfold Div3Omega8.checkLastPrimeRange at hcheck
  simp only [ReflectiveCert.cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcheck
  obtain ⟨⟨⟨hrem1, hlt_lo⟩, hhi_def⟩, hbody⟩ := hcheck
  set Tpref := (st.entries.map Entry.p).toFinset
  set Stail := N.primeFactors \ Tpref
  have hsub := validEntries_subset hs.entries_valid
  have hb := validEntries_bounds hs.entries_valid
  have hpMin := validEntries_lDen_le_N h_qpn hs.entries_valid
  have hcard1 : Stail.card = 1 := by rw [hs.rem_ok, hrem1]
  obtain ⟨p7, hdiff⟩ := Finset.card_eq_one.mp hcard1
  have hp7_in : p7 ∈ Stail := by rw [hdiff]; exact Finset.mem_singleton_self p7
  have hp7_mem : p7 ∈ N.primeFactors := (Finset.mem_sdiff.mp hp7_in).1
  have hp7_not : p7 ∉ Tpref := (Finset.mem_sdiff.mp hp7_in).2
  have hp7_gt : st.lastP < p7 := validState_tail_gt hs hp7_in
  have hp7_prime := Nat.prime_of_mem_primeFactors hp7_mem
  by_cases hgt_hi : hi < p7
  · have hhi_pos : 0 < hi := by
      by_contra h0
      have hhi0 : hi = 0 := by omega
      rw [hhi0, mul_zero] at hhi_def
      have hu_pos : 0 < uNumOf st.entries := by
        by_contra hu0
        have : uNumOf st.entries = 0 := by omega
        have hhi' : prodSigma N Tpref * uDenOf st.entries ≤ prodPow N Tpref * uNumOf st.entries :=
          hb.2.2.2.2
        rw [this, mul_zero] at hhi'
        have hS_pos : 0 < prodSigma N Tpref := by
          rw [← sigma_prodPow hsub]
          exact lt_of_lt_of_le (prodPow_pos Tpref hsub) (sigma_ge_self (prodPow_pos Tpref hsub))
        have := Nat.mul_pos hS_pos hb.2.1; omega
      omega
    have hbound : uNumOf st.entries * p7 ≤ 2 * uDenOf st.entries * (p7 - 1) := by
      have hp7_ge : hi + 1 ≤ p7 := by omega
      have hstep : p7 * hi ≤ (p7 - 1) * (hi + 1) := by
        zify [show 1 ≤ p7 by have := hp7_prime.two_le; omega]; nlinarith
      have h1 : uNumOf st.entries * p7 * hi ≤ 2 * uDenOf st.entries * (p7 - 1) * hi := by
        calc uNumOf st.entries * p7 * hi
            = uNumOf st.entries * (p7 * hi) := by ring
          _ ≤ uNumOf st.entries * ((p7 - 1) * (hi + 1)) := Nat.mul_le_mul_left _ hstep
          _ = (uNumOf st.entries * (hi + 1)) * (p7 - 1) := by ring
          _ ≤ (2 * uDenOf st.entries * hi) * (p7 - 1) := Nat.mul_le_mul_right _ hhi_def
          _ = 2 * uDenOf st.entries * (p7 - 1) * hi := by ring
      exact Nat.le_of_mul_le_mul_right h1 hhi_pos
    have htail : prodSigma N Stail * (p7 - 1) ≤ prodPow N Stail * p7 := by
      rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
      exact le_of_lt (sigma_pp_lt_euler hp7_prime)
    exact qpn_deficient_contra h_qpn hsub hb.2.1 hb.2.2.2.2
      (by have := hp7_prime.two_le; omega) htail hbound
  · by_cases hhi_lt_lo : hi < lo
    · simp only [hhi_lt_lo, ↓reduceIte, Bool.or_eq_true, Nat.ble_eq] at hbody
      rcases hbody with hle_last | hab
      · omega
      · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp7_mem hp7_not (by omega) hab
    · simp only [hhi_lt_lo, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hbody
      obtain ⟨hlm, hrange⟩ := hbody
      by_cases hp7_lt_lo : p7 < lo
      · rcases hlm with hle_last | hab
        · omega
        · exact abundant_at_upper_bound h_qpn hsub hb.2.2.2.1 hpMin hp7_mem hp7_not (by omega) hab
      · exact ReflectiveCert.checkLastPrimeRange_sound h_qpn
          (fun _ => qpn_odd_special_factors h_qpn)
          hs.entries_valid hb.2.2.2.1 hb.2.2.2.2 hb.2.1 hpMin
          hp7_mem hp7_not hdiff (hi - lo + 1) lo (by omega) (by omega) hrange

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
    set Tpref := (st.entries.map Entry.p).toFinset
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
        simp [prodList, prodPredList] at hbound
        have hcard0 : Stail.card = 0 := by rw [hs.rem_ok, ← hlen]; rfl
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
              | nil => simp [prodList]
              | cons a as ih =>
                unfold prodList; simp only [nat_mul_eq]
                exact Nat.mul_pos (this a (List.mem_cons_self ..)) (ih fun r hr => this r (List.mem_cons_of_mem _ hr))
            simpa [uNumOf] using hpl
          have hpd0 : prodPredList qs = 0 := by
            clear hbound hcomp hlen hrange hq_pos
            induction qs with
            | nil => simp at hq
            | cons a as ih =>
              rcases List.mem_cons.mp hq with rfl | hq'
              · simp [prodPredList]
              · unfold prodPredList; simp only [nat_mul_eq, ih hq', mul_zero]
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
    have hcard_le : Stail.card ≤ qs.length := by rw [hs.rem_ok, hlen]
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
    set Tpref := (st.entries.map Entry.p).toFinset
    set Stail := N.primeFactors \ Tpref
    have hsub := validEntries_subset hs.entries_valid
    have hb := validEntries_bounds hs.entries_valid
    have hS_ge : ∀ p ∈ Stail, st.lastP + 1 ≤ p := fun p hp => validState_tail_gt hs hp
    have h_unif := nat_uniform_tail_bound Stail st.lastP hlast1 hS_ge
    rw [hs.rem_ok] at h_unif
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
    simp only [ReflectiveCert.cond_eq_ite] at hcheck
    have ht24 := qpn_sigma_mod_24 h_qpn
    by_cases hfull : (Nat.beq st.rem 0 && allFixed st.entries) = true
    · simp only [hfull, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff] at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq] at hfull
      obtain ⟨hrem0, hfix⟩ := hfull
      have hsub := validEntries_subset hs.entries_valid
      have hdiff_emp : N.primeFactors \ (st.entries.map Entry.p).toFinset = ∅ :=
        Finset.card_eq_zero.mp (by rw [hs.rem_ok, hrem0])
      have hsig_eq : sigma N = prodSigma N (st.entries.map Entry.p).toFinset := by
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
    have hdiff_emp : N.primeFactors \ (st.entries.map Entry.p).toFinset = ∅ :=
      Finset.card_eq_zero.mp (by rw [hs.rem_ok, hrem0])
    have hpf_eq : N.primeFactors = (st.entries.map Entry.p).toFinset := by
      ext q
      constructor
      · intro hq
        by_contra hnot
        have : q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset := Finset.mem_sdiff.mpr ⟨hq, hnot⟩
        rw [hdiff_emp] at this; exact Finset.notMem_empty q this
      · intro hq; exact hsub hq
    have hcount := specialFactorCount_sound hs.entries_valid hfix4
    have hodd := qpn_odd_special_factors h_qpn
    unfold specialFactors at hodd
    rw [hpf_eq, hcount] at hodd
    rcases hodd with ⟨k, hk⟩
    omega

/-! ### Part 3: Structural Soundness of Monolithic & Sharded Checkers -/

private lemma checkBranches_sound {N T : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (ps : List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert))
    (st : PartitionState)
    (hrec : ∀ p eInit wits child, (p, eInit, wits, child) ∈ ps →
      ∀ st', checkNode child st' = true → ValidState N st' → False)
    (hbl : checkNode.checkBranches ps st T = true)
    (hs : ValidState N st)
    (p : ℕ) (hp_mem : p ∈ N.primeFactors) (hp_gt : st.lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset, p ≤ q)
    (hmem : p ∈ ps.map (fun t => t.1)) :
    False := by
  induction ps with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨p', eInit, wits, child⟩
    unfold checkNode.checkBranches at hbl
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
        exact checkEvenRange_sound h_qpn hs.entries_valid hp_mem
          ((eInit - minExpForDiv3 p) / 2) (minExpForDiv3 p) h2min hrange
          (N.factorization p) hmin_le hhi hv_even rfl
      have hs' := add_prime_valid hs hp_mem hp_gt hp_min he_le
      exact hrec p eInit wits child (List.mem_cons_self ..) _ hchild hs'
    · exact ih (fun a b c d hm => hrec a b c d (List.mem_cons_of_mem _ hm)) hrest hmem_rest

/-- Structural soundness of the monolithic checker `checkNode` for any valid `PartitionState`. -/
theorem checkNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (tree : Div3Cert) (st : PartitionState)
    (hcheck : checkNode tree st = true) (hs : ValidState N st) :
    False := by
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound h_qpn h3 hs hcheck
  | .shardRef _ =>
    simp [checkNode] at hcheck
  | .splitExp idx eNext wits cEq cGe =>
    unfold checkNode at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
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
      · have hs' := updateEntry_validState (f' := true) hs hget hx_v.2.1 (fun _ => hveq)
        exact checkNode_sound h_qpn h3 cEq _ hEq hs'
      · have hge_next : eNext ≤ N.factorization x.p := by
          by_contra hlt_next
          have hlo : x.e + 2 ≤ N.factorization x.p := by
            obtain ⟨a, ha⟩ := hv_even
            omega
          have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
          exact checkEvenRange_sound h_qpn hs.entries_valid hx_v.1
            ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
            (N.factorization x.p) hlo hhi hv_even rfl
        have hs' := updateEntry_validState (f' := false) hs hget hge_next (fun h => by cases h)
        exact checkNode_sound h_qpn h3 cGe _ hGe hs'
  | .branchNext ps T cTail =>
    unfold checkNode at hcheck
    simp only [nat_add_eq, nat_sub_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
    obtain ⟨⟨⟨⟨hrem1, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
    set Tpref := (st.entries.map Entry.p).toFinset
    set Stail := N.primeFactors \ Tpref
    have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_ok]; omega)
    set pMin := Stail.min' hne
    have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
    have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
    have hpMin_gt : st.lastP < pMin := validState_tail_gt hs hpMin_in
    have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
    by_cases hpT : pMin < T
    · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
      have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
        checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
      exact checkBranches_sound h_qpn h3 ps st
        (fun p eInit wits child hm st' hc hs' =>
          have : sizeOf child < 1 + sizeOf ps + T + sizeOf cTail := by
            have h1 := List.sizeOf_lt_of_mem hm
            simp only [Prod.mk.sizeOf_spec] at h1
            omega
          checkNode_sound h_qpn h3 child st' hc hs')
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
         hs.rem_ok⟩
      exact checkNode_sound h_qpn h3 cTail _ htail hs'
  | .lastPrimeRange lo hi wits =>
    exact checkLastPrimeRange_sound h_qpn hs hcheck
  | .multilinearResolve lifts =>
    simp only [checkNode] at hcheck
    cases hml : applyMultilinearLifts lifts st.entries with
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
termination_by sizeOf tree

private lemma checkSkeletonBranches_sound {N T : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (ps : List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert))
    (st : PartitionState) (specs : List ShardSpec)
    (hrec : ∀ p eInit wits child, (p, eInit, wits, child) ∈ ps →
      ∀ st', checkSkeletonNode child st' specs = true → ValidState N st' → False)
    (hbl : checkSkeletonNode.checkSkeletonBranches ps st T specs = true)
    (hs : ValidState N st)
    (p : ℕ) (hp_mem : p ∈ N.primeFactors) (hp_gt : st.lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (st.entries.map Entry.p).toFinset, p ≤ q)
    (hmem : p ∈ ps.map (fun t => t.1)) :
    False := by
  induction ps with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨p', eInit, wits, child⟩
    unfold checkSkeletonNode.checkSkeletonBranches at hbl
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
        exact checkEvenRange_sound h_qpn hs.entries_valid hp_mem
          ((eInit - minExpForDiv3 p) / 2) (minExpForDiv3 p) h2min hrange
          (N.factorization p) hmin_le hhi hv_even rfl
      have hs' := add_prime_valid hs hp_mem hp_gt hp_min he_le
      exact hrec p eInit wits child (List.mem_cons_self ..) _ hchild hs'
    · exact ih (fun a b c d hm => hrec a b c d (List.mem_cons_of_mem _ hm)) hrest hmem_rest

/-- Structural soundness of `checkSkeletonNode` given verified shard trees for all `specs`. -/
theorem checkSkeletonNode_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) (shards : String → Option Div3Cert)
    (hcheck : checkSkeletonNode tree st specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedState = true)
    (hs : ValidState N st) :
    False := by
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound h_qpn h3 hs hcheck
  | .shardRef shardId =>
    unfold checkSkeletonNode at hcheck
    cases hfind : findShardSpec specs shardId with
    | none => rw [hfind] at hcheck; cases hcheck
    | some spec =>
      rw [hfind] at hcheck
      have hmem : spec ∈ specs := List.mem_of_find?_eq_some hfind
      have hst_eq : spec.expectedState = st := beqState_eq hcheck
      obtain ⟨shardTree, _, hshard_ok⟩ := hshards spec hmem
      rw [hst_eq] at hshard_ok
      exact checkNode_sound h_qpn h3 shardTree st hshard_ok hs
  | .splitExp idx eNext wits cEq cGe =>
    unfold checkSkeletonNode at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq] at hcheck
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
      · have hs' := updateEntry_validState (f' := true) hs hget hx_v.2.1 (fun _ => hveq)
        exact checkSkeletonNode_sound h_qpn h3 cEq _ specs shards hEq hshards hs'
      · have hge_next : eNext ≤ N.factorization x.p := by
          by_contra hlt_next
          have hlo : x.e + 2 ≤ N.factorization x.p := by
            obtain ⟨a, ha⟩ := hv_even
            omega
          have hhi : N.factorization x.p < (x.e + 2) + 2 * ((eNext - x.e) / 2 - 1) := by omega
          exact checkEvenRange_sound h_qpn hs.entries_valid hx_v.1
            ((eNext - x.e) / 2 - 1) (x.e + 2) (by omega) hrange
            (N.factorization x.p) hlo hhi hv_even rfl
        have hs' := updateEntry_validState (f' := false) hs hget hge_next (fun h => by cases h)
        exact checkSkeletonNode_sound h_qpn h3 cGe _ specs shards hGe hshards hs'
  | .branchNext ps T cTail =>
    unfold checkSkeletonNode at hcheck
    simp only [nat_add_eq, nat_sub_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcheck
    obtain ⟨⟨⟨⟨hrem1, hltT⟩, hcomp⟩, hbl⟩, htail⟩ := hcheck
    set Tpref := (st.entries.map Entry.p).toFinset
    set Stail := N.primeFactors \ Tpref
    have hne : Stail.Nonempty := Finset.card_pos.mp (by rw [hs.rem_ok]; omega)
    set pMin := Stail.min' hne
    have hpMin_in : pMin ∈ Stail := Finset.min'_mem Stail hne
    have hpMin_mem : pMin ∈ N.primeFactors := (Finset.mem_sdiff.mp hpMin_in).1
    have hpMin_gt : st.lastP < pMin := validState_tail_gt hs hpMin_in
    have hpMin_min : ∀ q ∈ Stail, pMin ≤ q := fun q hq => Finset.min'_le Stail q hq
    by_cases hpT : pMin < T
    · have hpMin_prime := Nat.prime_of_mem_primeFactors hpMin_mem
      have hmem_map : pMin ∈ ps.map (fun t => t.1) :=
        checkCompOutside_sound (T - st.lastP - 1) (st.lastP + 1) hcomp pMin (by omega) (by omega) hpMin_prime
      exact checkSkeletonBranches_sound h_qpn h3 ps st specs
        (fun p eInit wits child hm st' hc hs' =>
          have : sizeOf child < 1 + sizeOf ps + T + sizeOf cTail := by
            have h1 := List.sizeOf_lt_of_mem hm
            simp only [Prod.mk.sizeOf_spec] at h1
            omega
          checkSkeletonNode_sound h_qpn h3 child st' specs shards hc hshards hs')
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
         hs.rem_ok⟩
      exact checkSkeletonNode_sound h_qpn h3 cTail _ specs shards htail hshards hs'
  | .lastPrimeRange lo hi wits =>
    exact checkLastPrimeRange_sound h_qpn hs hcheck
  | .multilinearResolve lifts =>
    simp only [checkSkeletonNode] at hcheck
    cases hml : applyMultilinearLifts lifts st.entries with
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
termination_by sizeOf tree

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
  · dsimp only [RemMode.holds]
    have hset : (PartitionState.root.entries.map Entry.p).toFinset = {3} := by
      simp [PartitionState.root]
    rw [hset, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h3_mem, hcard7]
    rfl

/-- Top-level soundness theorem for sharded 7-prime refutation trees:
    if `checkDiv3Omega8 root specs shards = true`, then no quasiperfect number `N`
    with `3 ∣ N` and `N.primeFactors.card = 7` exists. -/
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

/-! ### Part 4: Pure-Kernel Self-Tests (Positive & Negative) -/

/-- Positive test: `minExpForDiv3` automatically enforces `v_5 ≥ 6` and `v_7 ≥ 4`. -/
theorem test_minExpForDiv3 :
    minExpForDiv3 5 = 6 ∧ minExpForDiv3 7 = 4 ∧ minExpForDiv3 11 = 4 ∧ minExpForDiv3 17 = 2 := by
  decide

/-- Positive test: `minExpMod` refutes `7^2` under `3 ∣ N` (via `qpn_exp_ge_four_of_mod`). -/
theorem test_minExpMod_accepts :
    checkLeaf (.minExpMod 0)
      { entries := [{ p := 7, e := 2, fixed := true }, { p := 3, e := 4, fixed := false }]
        lastP := 7
        rem := 5 } = true := by
  decide

/-- Positive test: `mod8Exp` refutes `3^6` (since `3 ≡ 3 (mod 8)` requires `4 ∣ v_3`). -/
theorem test_mod8Exp_accepts :
    checkLeaf (.mod8Exp 0)
      { entries := [{ p := 3, e := 6, fixed := true }]
        lastP := 3
        rem := 6 } = true := by
  decide

/-- Negative test: `mod8Exp` rejects valid `3^4`. -/
theorem test_mod8Exp_rejects_valid :
    checkLeaf (.mod8Exp 0)
      { entries := [{ p := 3, e := 4, fixed := true }]
        lastP := 3
        rem := 6 } = false := by
  decide

/-- Positive test: `cattaneoPrime` refutes `3^2` via `13 ∣ σ(3^2) = 13` with `13 ≡ 5 (mod 8)`. -/
theorem test_cattaneoPrime_accepts :
    checkLeaf (.cattaneoPrime 0 13)
      { entries := [{ p := 3, e := 2, fixed := true }]
        lastP := 3
        rem := 6 } = true := by
  decide

/-- Positive test: `coprime` refutes `7^2` when `3` is present (`3 ∣ σ(7^2) = 57`). -/
theorem test_coprime_accepts :
    checkLeaf (.coprime 0 3)
      { entries := [{ p := 7, e := 2, fixed := true }, { p := 3, e := 4, fixed := false }]
        lastP := 7
        rem := 5 } = true := by
  decide

/-- Positive test: `touchardMod24` refutes a fixed 7-prime state with `σ(N) % 24 ∉ {3, 19}`. -/
theorem test_touchardMod24_full_accepts :
    checkLeaf .touchardMod24
      { entries :=
          [{ p := 23, e := 2, fixed := true }, { p := 19, e := 4, fixed := true },
           { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := true },
           { p := 11, e := 4, fixed := true }, { p := 5, e := 6, fixed := true },
           { p := 3, e := 4, fixed := true }]
        lastP := 23
        rem := 0 } = true := by
  decide

/-- Positive test: `oddSpecialFactors` refutes a 7-prime state with 0 special factors (even). -/
theorem test_oddSpecialFactors_accepts :
    checkLeaf .oddSpecialFactors
      { entries :=
          [{ p := 23, e := 2, fixed := false }, { p := 19, e := 4, fixed := false },
           { p := 17, e := 8, fixed := true }, { p := 13, e := 8, fixed := true },
           { p := 11, e := 4, fixed := false }, { p := 5, e := 8, fixed := true },
           { p := 3, e := 4, fixed := false }]
        lastP := 23
        rem := 0 } = true := by
  decide

/-- Negative test: `oddSpecialFactors` rejects a 7-prime state with 1 special factor (odd). -/
theorem test_oddSpecialFactors_rejects_odd :
    checkLeaf .oddSpecialFactors
      { entries :=
          [{ p := 23, e := 2, fixed := false }, { p := 19, e := 4, fixed := false },
           { p := 17, e := 2, fixed := true }, { p := 13, e := 8, fixed := true },
           { p := 11, e := 4, fixed := false }, { p := 5, e := 8, fixed := true },
           { p := 3, e := 4, fixed := false }]
        lastP := 23
        rem := 0 } = false := by
  decide

/-- Positive test: `tailStarvation` refutes a 7-prime state whose Euler upper bound is `≤ 2`
    (`(3/2) * (24/23)^6 < 2`). -/
theorem test_tailStarvation_accepts :
    checkLeaf .tailStarvation
      { entries := [{ p := 3, e := 4, fixed := false }]
        lastP := 23
        rem := 6 } = true := by
  decide

/-- Negative test: `tailStarvation` rejects an unstarved state (`(3/2) * (20/19)^6 > 2`). -/
theorem test_tailStarvation_rejects_unstarved :
    checkLeaf .tailStarvation
      { entries := [{ p := 3, e := 4, fixed := false }]
        lastP := 19
        rem := 6 } = false := by
  decide

/-- Negative test: monolithic `checkNode` rejects `.shardRef`. -/
theorem test_monolithic_rejects_shardRef :
    checkNode (.shardRef "s0") PartitionState.root = false := by
  decide

/-- Positive & negative sharded composition self-tests on a valid sub-state. -/
private def sampleSubState : PartitionState :=
  { entries := [{ p := 3, e := 4, fixed := false }]
    lastP := 23
    rem := 6 }

private def sampleShardedSpecs : List ShardSpec :=
  [{ shardId := "s0", expectedState := sampleSubState }]

private def sampleShardedMap : String → Option Div3Cert
  | "s0" => some (.leaf .tailStarvation)
  | _ => none

theorem test_skeleton_accepts_matching_shard :
    checkSkeletonNode (.shardRef "s0") sampleSubState sampleShardedSpecs = true := by
  decide

theorem test_skeleton_rejects_mismatched_state :
    checkSkeletonNode (.shardRef "s0") PartitionState.root sampleShardedSpecs = false := by
  decide

theorem test_shard_tree_passes :
    checkShardTree (.leaf .tailStarvation) sampleSubState = true := by
  decide

end UALBF.QPN.Div3Omega8
