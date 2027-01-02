import Quasiperfect.Kernel.SmoothnessStraddleVerifier.Primitives
import Quasiperfect.Kernel.CompressionLeafSoundness.Entries

namespace UALBF.QPN.SmoothnessStraddle

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 5: Local Exponent Filter & Straddling Soundness -/

lemma checkExpGap_sound {N p cur target : ℕ} {has3 : Bool} {primesInS : List ℕ}
    {wits : List ExpWitness}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hcur_even : 2 ∣ cur)
    (hcur_le : cur ≤ N.factorization p)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hgap : checkExpGap has3 primesInS p cur target wits = true) :
    target ≤ N.factorization p ∧ 2 ∣ target := by
  refine ⟨UALBF.QPN.ReflectiveCertSoundness.checkExpGap_sound h_qpn h3
    (fun q hq => hS q (mem_of_memNat hq)) hp cur target wits hcur_even hcur_le hgap, ?_⟩
  clear hcur_le
  induction wits generalizing cur with
  | nil =>
    unfold checkExpGap ReflectiveCertCore.checkExpGap at hgap
    have heq : cur = target := Nat.beq_eq.mp hgap
    rwa [← heq]
  | cons w ws ih =>
    unfold checkExpGap ReflectiveCertCore.checkExpGap at hgap
    simp only [Bool.and_eq_true, nat_add_eq] at hgap
    obtain ⟨c, hc⟩ := hcur_even
    exact ih (cur := cur + 2) ⟨c + 1, by omega⟩ hgap.2

lemma getEntry_mem {idx : ℕ} {entries : List Entry} {ent : Entry}
    (h : getEntry? idx entries = some ent) : ent ∈ entries := by
  induction entries generalizing idx with
  | nil => simp [ReflectiveCertCore.getEntry?] at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp [ReflectiveCertCore.getEntry?] at h
      subst h
      exact List.mem_cons_self
    | succ i =>
      exact List.mem_cons_of_mem x (ih h)

lemma map_p_updateEntry {idx e' : ℕ} {f' : Bool} {entries : List Entry} :
    (updateEntry idx e' f' entries).map (·.p) = entries.map (·.p) := by
  induction entries generalizing idx with
  | nil => simp [ReflectiveCertCore.updateEntry]
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ i =>
      simp only [ReflectiveCertCore.updateEntry, List.map_cons]
      exact congrArg (x.p :: ·) ih

lemma validEntries_updateEntry {N idx e' : ℕ} {f' : Bool} {entries : List Entry}
    {ent : Entry}
    (hv : ValidEntries N entries)
    (hget : getEntry? idx entries = some ent)
    (he'_le : e' ≤ N.factorization ent.p)
    (he'_even : 2 ∣ e')
    (hf' : f' = true → N.factorization ent.p = e') :
    ValidEntries N (updateEntry idx e' f' entries) := by
  have hmem_upd : ∀ x ∈ updateEntry idx e' f' entries,
      x ∈ entries ∨ x = { ent with e := e', fixed := f' } := by
    induction entries generalizing idx with
    | nil => simp [ReflectiveCertCore.getEntry?] at hget
    | cons a as ih =>
      cases idx with
      | zero =>
        simp only [ReflectiveCertCore.getEntry?, Option.some.injEq] at hget
        subst hget
        intro x hx
        simp only [ReflectiveCertCore.updateEntry, List.mem_cons] at hx
        rcases hx with rfl | hxa
        · exact Or.inr rfl
        · exact Or.inl (List.mem_cons_of_mem a hxa)
      | succ i =>
        intro x hx
        simp only [ReflectiveCertCore.updateEntry, List.mem_cons] at hx
        rcases hx with rfl | hxa
        · exact Or.inl List.mem_cons_self
        · rcases ih (hv := {
              nodup := (List.nodup_cons.mp hv.nodup).2
              mem_pf := fun y hy => hv.mem_pf y (List.mem_cons_of_mem a hy)
              exp_le := fun y hy => hv.exp_le y (List.mem_cons_of_mem a hy)
              exp_even := fun y hy => hv.exp_even y (List.mem_cons_of_mem a hy)
              fixed_eq := fun y hy => hv.fixed_eq y (List.mem_cons_of_mem a hy)
            }) hget x hxa with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem a h1)
          · exact Or.inr h2
  have hent_mem : ent ∈ entries := getEntry_mem hget
  refine {
    nodup := by rw [map_p_updateEntry]; exact hv.nodup
    mem_pf := fun x hx => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.mem_pf x h1
      · exact hv.mem_pf ent hent_mem
    exp_le := fun x hx => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.exp_le x h1
      · exact he'_le
    exp_even := fun x hx => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.exp_even x h1
      · exact he'_even
    fixed_eq := fun x hx hfix => by
      rcases hmem_upd x hx with h1 | rfl
      · exact hv.fixed_eq x h1 hfix
      · exact hf' hfix
  }

lemma checkStraddle_sound {N fuel : ℕ} {has3 : Bool} {primesInS : List ℕ}
    {entries : List Entry} {t : StraddleTree}
    (h_qpn : IsQuasiperfect N)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors)
    (hcheck : checkStraddle has3 primesInS entries fuel t = true) :
    False := by
  induction fuel generalizing entries t with
  | zero => simp [checkStraddle] at hcheck
  | succ fuel ih =>
    cases t with
    | leaf plugin =>
      cases plugin with
      | straddleStarve =>
      unfold checkStraddle at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hle := prodSigma_uDenOf_le hv
      rw [hfull] at hle
      have hN_ne : N ≠ 0 := h_qpn.1.ne'
      have hpp : prodPow N N.primeFactors = N := prodPow_full hN_ne
      have hps : prodSigma N N.primeFactors = 2 * N + 1 := by
        rw [← sigma_prodPow (Finset.Subset.refl _), hpp, h_qpn.2]
      rw [hpp, hps] at hle
      have hpos : 0 < uDenOf entries := uDenOf_pos hv
      have hmul : N * uNumOf entries ≤ N * (2 * uDenOf entries) :=
        Nat.mul_le_mul_left N hcheck
      have hle2 : (2 * N + 1) * uDenOf entries ≤ N * (2 * uDenOf entries) :=
        le_trans hle hmul
      have hring : (2 * N + 1) * uDenOf entries = N * (2 * uDenOf entries) + uDenOf entries := by
        ring
      omega
      | straddleOverflow =>
      unfold checkStraddle at hcheck
      simp only [Nat.blt_eq, nat_add_eq, nat_mul_eq] at hcheck
      have hT : (entries.map (·.p)).toFinset ⊆ N.primeFactors := by rw [hfull]
      have hlo := lNumOf_lDenOf_le hv
      have hpMin : lDenOf entries ≤ N := by
        have h1 := (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.1
        rw [hfull, prodPow_full h_qpn.1.ne'] at h1
        exact h1
      have hlD_pos : 0 < lDenOf entries := by
        by_contra h0
        have hzd : lDenOf entries = 0 := by omega
        rw [hzd, zero_mul] at hlo
        have hpp_pos : 0 < prodPow N (entries.map (·.p)).toFinset := prodPow_pos _ hT
        have hzn : lNumOf entries = 0 := by
          rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hlo) with h | h
          · exact h
          · omega
        omega
      have h1 : 2 * lDenOf entries < lNumOf entries := by omega
      have h2 : lDenOf entries < (lNumOf entries - 2 * lDenOf entries) * lDenOf entries := by
        have hge2 : 2 ≤ lNumOf entries - 2 * lDenOf entries := by omega
        calc lDenOf entries
            < 2 * lDenOf entries := by omega
          _ ≤ (lNumOf entries - 2 * lDenOf entries) * lDenOf entries :=
              Nat.mul_le_mul_right _ hge2
      exact qpn_abundant_contra h_qpn hT hlo hpMin h1 h2
      | omegaCeiling =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 0 := by
          rw [hfull, Finset.sdiff_self]; simp
        exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
          h_qpn hv.toShared hrem hcheck
      | cofactorPowDvd idx =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 0 := by
          rw [hfull, Finset.sdiff_self]; simp
        exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
          h_qpn hv.toShared hrem hcheck
      | compression _ =>
        refine UALBF.Certificate.CompressionLeafSoundness.checkEntriesCompressionLeaf_sound
          (by intro hf; cases hf) h_qpn
          ⟨hv.toShared, ?_, ?_⟩ hcheck
        · intro p hp hnot; exfalso; rw [← hfull, List.mem_toFinset] at hp; exact hnot hp
        · intro r hr; cases hr; rw [hfull, Finset.sdiff_self]; simp
      | _ => simp [checkStraddle] at hcheck
    | splitExpGap idx nextE gapWits loFixed hiGe =>
      unfold checkStraddle at hcheck
      cases hget : getEntry? idx entries with
      | none => rw [hget] at hcheck; cases hcheck
      | some ent =>
        rw [hget] at hcheck
        cases hfix : ent.fixed with
        | true => simp [hfix] at hcheck
        | false =>
          simp only [hfix, cond_false, Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hcheck
          have hent_mem : ent ∈ entries := getEntry_mem hget
          have hent_pf : ent.p ∈ N.primeFactors := hv.mem_pf ent hent_mem
          have hent_le : ent.e ≤ N.factorization ent.p := hv.exp_le ent hent_mem
          have hent_even : 2 ∣ ent.e := hv.exp_even ent hent_mem
          by_cases hEq : N.factorization ent.p = ent.e
          · have hv_lo := validEntries_updateEntry (f' := true) hv hget hent_le hent_even (fun _ => hEq)
            have hfull_lo : (updateEntry idx ent.e true entries |>.map (·.p)).toFinset =
                N.primeFactors := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_lo hfull_lo hcheck.1.2
          · obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn ent.p
            obtain ⟨c, hc⟩ := hent_even
            have hnext_le : ent.e + 2 ≤ N.factorization ent.p := by omega
            have hnext_even : 2 ∣ ent.e + 2 := ⟨c + 1, by omega⟩
            obtain ⟨hge_next, heven_next⟩ :=
              checkExpGap_sound h_qpn hent_pf hnext_even hnext_le h3 hS hcheck.1.1.2
            have hv_hi := validEntries_updateEntry (f' := false) hv hget hge_next heven_next
              (fun h => by cases h)
            have hfull_hi : (updateEntry idx nextE false entries |>.map (·.p)).toFinset =
                N.primeFactors := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2
    | _ => simp [checkStraddle] at hcheck

lemma buildInitEntries_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} {has3 v3Fixed4 v7Fixed2 : Bool}
    {split17 v17Fixed2 split7 v7Fixed4 : Bool}
    {primesInS ps : List ℕ} {initExps : List (ℕ × List ExpWitness)} {entries : List Entry}
    (h_qpn : IsQuasiperfect N)
    (h3 : has3 = true → 3 ∣ N)
    (hS : ∀ q ∈ primesInS, q ∈ N.primeFactors)
    (hps_nodup : ps.Nodup)
    (hps_pf : ∀ p ∈ ps, p ∈ N.primeFactors)
    (hv3 : 3 ∈ ps → (v3Fixed4 = true → N.factorization 3 = 4) ∧
                    (v3Fixed4 = false → 12 ≤ N.factorization 3))
    (hv7 : 7 ∈ ps → has3 = false → (v7Fixed2 = true → N.factorization 7 = 2) ∧
                                   (v7Fixed2 = false → 4 ≤ N.factorization 7))
    (hv17 : split17 = true → 17 ∈ ps → (v17Fixed2 = true → N.factorization 17 = 2) ∧
                                       (v17Fixed2 = false → 8 ≤ N.factorization 17))
    (hv7s : split7 = true → 7 ∈ ps →
      (has3 = false → v7Fixed2 = true → N.factorization 7 = 2) ∧
      (v7Fixed4 = true → N.factorization 7 = 4) ∧
      ((!has3 && v7Fixed2) = false → v7Fixed4 = false → 8 ≤ N.factorization 7))
    (hbuild : buildInitEntries has3 v3Fixed4 v7Fixed2 primesInS ps initExps
      split17 v17Fixed2 split7 v7Fixed4 = some entries) :
    ValidEntries N entries ∧ entries.map (·.p) = ps := by
  induction ps generalizing initExps entries with
  | nil =>
    cases initExps with
    | nil =>
      simp only [buildInitEntries, Option.some.injEq] at hbuild
      subst hbuild
      exact ⟨{ nodup := List.nodup_nil, mem_pf := by simp, exp_le := by simp,
               exp_even := by simp, fixed_eq := by simp }, rfl⟩
    | cons _ _ => simp [buildInitEntries] at hbuild
  | cons p ps ih =>
    cases initExps with
    | nil => simp [buildInitEntries] at hbuild
    | cons ew ws =>
      rcases ew with ⟨e0, wits⟩
      unfold buildInitEntries at hbuild
      dsimp only at hbuild
      have hp_pf : p ∈ N.primeFactors := hps_pf p List.mem_cons_self
      -- Analyze entryOpt
      set entryOpt : Option Entry :=
        cond (Nat.beq p 3)
          (cond v3Fixed4
            (cond (Nat.beq e0 4 && wits.isEmpty)
              (some { p := 3, e := 4, fixed := true }) none)
            (cond (Nat.ble 12 e0 && checkExpGap has3 primesInS 3 12 e0 wits)
              (some { p := 3, e := e0, fixed := false }) none))
          (cond (Nat.beq p 7 && split7)
            (cond (!has3 && v7Fixed2)
              (cond (Nat.beq e0 2 && wits.isEmpty) (some { p := 7, e := 2, fixed := true }) none)
              (cond v7Fixed4
                (cond (Nat.beq e0 4 && wits.isEmpty) (some { p := 7, e := 4, fixed := true }) none)
                (cond (Nat.ble 8 e0 && checkExpGap has3 primesInS 7 8 e0 wits)
                  (some { p := 7, e := e0, fixed := false }) none)))
            (cond (Nat.beq p 7 && !has3)
              (cond v7Fixed2
                (cond (Nat.beq e0 2 && wits.isEmpty)
                  (some { p := 7, e := 2, fixed := true }) none)
                (cond (Nat.ble 4 e0 && checkExpGap has3 primesInS 7 4 e0 wits)
                  (some { p := 7, e := e0, fixed := false }) none))
              (cond (Nat.beq p 17 && split17)
                (cond v17Fixed2
                  (cond (Nat.beq e0 2 && wits.isEmpty)
                    (some { p := 17, e := 2, fixed := true }) none)
                  (cond (Nat.ble 8 e0 && checkExpGap has3 primesInS 17 8 e0 wits)
                    (some { p := 17, e := e0, fixed := false }) none))
                (let baseE := minExpFor has3 p
                 cond (Nat.ble baseE e0 && checkExpGap has3 primesInS p baseE e0 wits)
                   (some { p := p, e := e0, fixed := false }) none)))) with hentOpt_def
      cases hentOpt : entryOpt with
      | none => rw [hentOpt] at hbuild; cases hbuild
      | some ent =>
        rw [hentOpt] at hbuild
        cases hrec : buildInitEntries has3 v3Fixed4 v7Fixed2 primesInS ps ws
            split17 v17Fixed2 split7 v7Fixed4 with
        | none => rw [hrec] at hbuild; cases hbuild
        | some rest =>
          rw [hrec] at hbuild
          simp only [Option.some.injEq] at hbuild
          subst hbuild
          obtain ⟨hv_rest, hmap_rest⟩ :=
            ih (List.nodup_cons.mp hps_nodup).2
               (fun q hq => hps_pf q (List.mem_cons_of_mem p hq))
               (fun h3m => hv3 (List.mem_cons_of_mem p h3m))
               (fun h7m => hv7 (List.mem_cons_of_mem p h7m))
               (fun hs17 h17m => hv17 hs17 (List.mem_cons_of_mem p h17m))
               (fun hs7 h7m => hv7s hs7 (List.mem_cons_of_mem p h7m))
               hrec
          have hent_props : ent.p = p ∧ ent.e ≤ N.factorization p ∧ 2 ∣ ent.e ∧
              (ent.fixed = true → N.factorization p = ent.e) := by
            rw [hentOpt_def] at hentOpt
            cases hp3 : Nat.beq p 3 with
            | true =>
              have hp_eq : p = 3 := Nat.beq_eq.mp hp3
              subst hp_eq
              rw [hp3, cond_true] at hentOpt
              have hv3_self := hv3 List.mem_cons_self
              cases hv3f : v3Fixed4 with
              | true =>
                rw [hv3f, cond_true] at hentOpt
                cases hc : (Nat.beq e0 4 && wits.isEmpty) with
                | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                | true =>
                  rw [hc, cond_true, Option.some.injEq] at hentOpt
                  subst hentOpt
                  have h4 := hv3_self.1 hv3f
                  exact ⟨rfl, by dsimp only; omega, by decide, fun _ => h4⟩
              | false =>
                rw [hv3f, cond_false] at hentOpt
                cases hc : (Nat.ble 12 e0 && checkExpGap has3 primesInS 3 12 e0 wits) with
                | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                | true =>
                  rw [hc, cond_true, Option.some.injEq] at hentOpt
                  subst hentOpt
                  simp only [Bool.and_eq_true] at hc
                  have h12 := hv3_self.2 hv3f
                  obtain ⟨hle, hev⟩ := checkExpGap_sound h_qpn hp_pf (by decide) h12 h3 hS hc.2
                  exact ⟨rfl, hle, hev, fun h => by cases h⟩
            | false =>
              rw [hp3, cond_false] at hentOpt
              cases hp7s : (Nat.beq p 7 && split7) with
              | true =>
                rw [hp7s, cond_true] at hentOpt
                simp only [Bool.and_eq_true, Nat.beq_eq] at hp7s
                rcases hp7s with ⟨rfl, hs7⟩
                have hv7s_self := hv7s hs7 List.mem_cons_self
                cases h2b : (!has3 && v7Fixed2) with
                | true =>
                  rw [h2b, cond_true] at hentOpt
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2b
                  cases hc : (Nat.beq e0 2 && wits.isEmpty) with
                  | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                  | true =>
                    rw [hc, cond_true, Option.some.injEq] at hentOpt; subst hentOpt
                    have h2 := hv7s_self.1 h2b.1 h2b.2
                    exact ⟨rfl, by dsimp only; omega, dvd_refl 2, fun _ => h2⟩
                | false =>
                  rw [h2b, cond_false] at hentOpt
                  cases hv7f4 : v7Fixed4 with
                  | true =>
                    rw [hv7f4, cond_true] at hentOpt
                    cases hc : (Nat.beq e0 4 && wits.isEmpty) with
                    | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                    | true =>
                      rw [hc, cond_true, Option.some.injEq] at hentOpt; subst hentOpt
                      have h4 := hv7s_self.2.1 hv7f4
                      exact ⟨rfl, by dsimp only; omega, by decide, fun _ => h4⟩
                  | false =>
                    rw [hv7f4, cond_false] at hentOpt
                    cases hc : (Nat.ble 8 e0 && checkExpGap has3 primesInS 7 8 e0 wits) with
                    | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                    | true =>
                      rw [hc, cond_true, Option.some.injEq] at hentOpt; subst hentOpt
                      simp only [Bool.and_eq_true] at hc
                      have h8 := hv7s_self.2.2 h2b hv7f4
                      obtain ⟨hle, hev⟩ := checkExpGap_sound h_qpn hp_pf (by decide) h8 h3 hS hc.2
                      exact ⟨rfl, hle, hev, fun h => by cases h⟩
              | false =>
                rw [hp7s, cond_false] at hentOpt
                cases hp7 : (Nat.beq p 7 && !has3) with
                | true =>
                  rw [hp7, cond_true] at hentOpt
                  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hp7
                  rcases hp7 with ⟨rfl, hno3⟩
                  have hv7_self := hv7 List.mem_cons_self hno3
                  cases hv7f : v7Fixed2 with
                  | true =>
                    rw [hv7f, cond_true] at hentOpt
                    cases hc : (Nat.beq e0 2 && wits.isEmpty) with
                    | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                    | true =>
                      rw [hc, cond_true, Option.some.injEq] at hentOpt
                      subst hentOpt
                      have h2 := hv7_self.1 hv7f
                      exact ⟨rfl, by dsimp only; omega, dvd_refl 2, fun _ => h2⟩
                  | false =>
                    rw [hv7f, cond_false] at hentOpt
                    cases hc : (Nat.ble 4 e0 && checkExpGap has3 primesInS 7 4 e0 wits) with
                    | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                    | true =>
                      rw [hc, cond_true, Option.some.injEq] at hentOpt
                      subst hentOpt
                      simp only [Bool.and_eq_true] at hc
                      have h4 := hv7_self.2 hv7f
                      obtain ⟨hle, hev⟩ := checkExpGap_sound h_qpn hp_pf (by decide) h4 h3 hS hc.2
                      exact ⟨rfl, hle, hev, fun h => by cases h⟩
                | false =>
                  rw [hp7, cond_false] at hentOpt
                  cases hp17 : (Nat.beq p 17 && split17) with
                  | true =>
                    rw [hp17, cond_true] at hentOpt
                    simp only [Bool.and_eq_true, Nat.beq_eq] at hp17
                    rcases hp17 with ⟨rfl, hs17⟩
                    have hv17_self := hv17 hs17 List.mem_cons_self
                    cases hv17f : v17Fixed2 with
                    | true =>
                      rw [hv17f, cond_true] at hentOpt
                      cases hc : (Nat.beq e0 2 && wits.isEmpty) with
                      | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                      | true =>
                        rw [hc, cond_true, Option.some.injEq] at hentOpt
                        subst hentOpt
                        have h2 := hv17_self.1 hv17f
                        exact ⟨rfl, by dsimp only; omega, dvd_refl 2, fun _ => h2⟩
                    | false =>
                      rw [hv17f, cond_false] at hentOpt
                      cases hc : (Nat.ble 8 e0 && checkExpGap has3 primesInS 17 8 e0 wits) with
                      | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                      | true =>
                        rw [hc, cond_true, Option.some.injEq] at hentOpt
                        subst hentOpt
                        simp only [Bool.and_eq_true] at hc
                        have h8 := hv17_self.2 hv17f
                        obtain ⟨hle, hev⟩ := checkExpGap_sound h_qpn hp_pf (by decide) h8 h3 hS hc.2
                        exact ⟨rfl, hle, hev, fun h => by cases h⟩
                  | false =>
                    rw [hp17, cond_false] at hentOpt
                    dsimp only at hentOpt
                    cases hc : (Nat.ble (minExpFor has3 p) e0 &&
                        checkExpGap has3 primesInS p (minExpFor has3 p) e0 wits) with
                    | false => rw [hc, cond_false] at hentOpt; cases hentOpt
                    | true =>
                      rw [hc, cond_true, Option.some.injEq] at hentOpt
                      subst hentOpt
                      simp only [Bool.and_eq_true] at hc
                      obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_floor h_qpn hp_pf h3
                      obtain ⟨hle, hev⟩ :=
                        checkExpGap_sound h_qpn hp_pf hbase_ev hbase_le h3 hS hc.2
                      exact ⟨rfl, hle, hev, fun h => by cases h⟩
          obtain ⟨hent_p, hent_le, hent_ev, hent_fix⟩ := hent_props
          refine ⟨{
            nodup := by
              simp only [List.map_cons, hent_p, hmap_rest]
              exact hps_nodup
            mem_pf := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hent_p]; exact hp_pf
              · exact hv_rest.mem_pf x hx'
            exp_le := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hent_p]; exact hent_le
              · exact hv_rest.exp_le x hx'
            exp_even := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hent_ev
              · exact hv_rest.exp_even x hx'
            fixed_eq := fun x hx hfix => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hent_p]; exact hent_fix hfix
              · exact hv_rest.fixed_eq x hx' hfix
          }, by simp only [List.map_cons, hent_p, hmap_rest]⟩


end UALBF.QPN.SmoothnessStraddle
