import NumberTheory.Attributes
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.Kernel.CompressionLeafCore
import Quasiperfect.Kernel.CompressionLeafSoundness.Common
import Quasiperfect.Kernel.FarkasLP
import Quasiperfect.Kernel.LRATBridge
import Quasiperfect.Kernel.EllipticTailVerifier.ShardedSoundness
import Quasiperfect.Kernel.ReflectiveCertSoundness.Entries

/-!
# Soundness Bridge from `List Entry` States to `CompressionLeaf`

Proves `checkEntriesCompressionLeaf_sound` for any `List Entry` branch state
satisfying `EntriesContextValid` (shared across `Div3Omega8`, `HagisCohen`, and
`SmoothnessStraddle`), bridging `FarkasLP`, `LRATBridge`, and sharded
`EllipticTail` bundles directly into the DFS verifiers.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.CompressionLeafSoundness

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.Certificate
open UALBF.Certificate.FarkasLP
open UALBF.Certificate.LRATBridge
open UALBF.Certificate.EllipticTailCert
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.ReflectiveCertSoundness
open UALBF.QPN.ValuationOrder

/-- Shared semantic invariant for `List Entry` DFS states (`Div3Omega8`, `HagisCohen`,
    and `SmoothnessStraddle`). -/
structure EntriesContextValid (N : ℕ) (es : List Entry) (tailMin : ℕ) (remCap : Option ℕ) : Prop where
  entries_valid : ValidEntries N es
  tail_ge : ∀ p ∈ N.primeFactors, p ∉ es.map Entry.p → tailMin ≤ p
  rem_le : ∀ r, remCap = some r → (N.primeFactors \ (es.map Entry.p).toFinset).card ≤ r

private lemma entriesInBasis_sound {basis : List ℕ} :
    ∀ {es : List Entry}, entriesInBasis basis es = true →
      ∀ e ∈ es, e.p ∈ basis
  | [], _, _, h => nomatch h
  | e :: es, h, x, hx => by
    unfold entriesInBasis at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact memNat_iff.mp h.1
    · exact entriesInBasis_sound h.2 x hmem

private lemma hasCyclotomicExcl_sound {N pa pb : ℕ} (h_qpn : IsQuasiperfect N)
    (hpb : pb.Prime) :
    ∀ {es : List Entry}, ValidEntries N es → hasCyclotomicExcl pa pb es = true →
      ¬ (pa ∣ N ∧ pb ∣ N)
  | [], _, h => by simp [hasCyclotomicExcl] at h
  | e :: es, hv, h => by
    unfold hasCyclotomicExcl at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_blt_eq_decide, nat_mod_eq,
        beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨hfix, rfl⟩, _⟩, hmod⟩
      have he := hv.2 e (List.mem_cons_self ..)
      have hpa : e.p.Prime := Nat.prime_of_mem_primeFactors he.1
      have hfac_eq : N.factorization e.p = e.e := he.2.2 hfix
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn e.p
      have he_eq : e.e = 2 * k := by omega
      have hexact : ExactValuation e.p (2 * k) N := by
        refine ⟨(hpa.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega), ?_⟩
        intro hdvd
        have := (hpa.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hdvd
        omega
      have hsig_dvd : pb ∣ sigma (e.p ^ (2 * k)) := by
        rw [← he_eq, ← sigmaPP_eq_sigma hpa]
        exact Nat.dvd_of_mod_eq_zero hmod
      rintro ⟨_, hpb_dvd⟩
      exact qpn_exact_val_sigma_not_dvd h_qpn hpa hpb hexact hsig_dvd hpb_dvd
    · have hv' : ValidEntries N es :=
        ⟨(List.nodup_cons.mp hv.1).2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
      exact hasCyclotomicExcl_sound h_qpn hpb hv' h

private lemma hasPrime_of_mem {e : Entry} : ∀ {es : List Entry}, e ∈ es → hasPrime e.p es = true
  | [], h => nomatch h
  | x :: xs, h => by
    unfold hasPrime
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · cases hx : x.p.beq e.p <;> [exact hasPrime_of_mem hm; rfl]

private lemma isPrimeExcludedEntries_sound {N tailMin p : ℕ} {remCap : Option ℕ} {es : List Entry}
    (h_qpn : IsQuasiperfect N) (hctx : EntriesContextValid N es tailMin remCap)
    (hp : p.Prime) (h : isPrimeExcludedEntries es tailMin p = true) : ¬ (p ∣ N) := by
  unfold isPrimeExcludedEntries at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_blt_eq_decide, decide_eq_true_eq] at h
  intro hdvd
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt h_qpn.1⟩
  have hnot_in : p ∉ es.map Entry.p := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e, he_mem, rfl⟩
    have hhas := hasPrime_of_mem he_mem
    rw [hhas] at h; exact Bool.noConfusion h.2
  have hge := hctx.tail_ge p hp_mem hnot_in
  omega

theorem checkEntriesQPNRow_sound {N tailMin : ℕ} {remCap : Option ℕ} {es : List Entry}
    (h_qpn : IsQuasiperfect N) (hctx : EntriesContextValid N es tailMin remCap)
    (basis : List ℕ) (r : QPNLinearRow)
    (h : checkEntriesQPNRow es tailMin remCap basis r = true) :
    QPNRowJustified N basis r := by
  cases r with
  | abundancy tailPrime =>
    unfold checkEntriesQPNRow at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, nat_ble_eq_decide, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨hnodup, hge2⟩, ht2⟩, hinb⟩, htail_ok⟩
    refine ⟨nodupNat_sound hnodup, fun p hp => hge2 p hp, ht2, ?_⟩
    intro p hp hnotb
    have hnot_es : p ∉ es.map Entry.p := by
      intro hm
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      exact hnotb (entriesInBasis_sound hinb e he)
    rcases htail_ok with hle | hrem0
    · exact le_trans hle (hctx.tail_ge p hp hnot_es)
    · have hcard0 := hctx.rem_le 0 hrem0
      have hmem_sdiff : p ∈ N.primeFactors \ (es.map Entry.p).toFinset :=
        Finset.mem_sdiff.mpr ⟨hp, by simpa [List.mem_toFinset] using hnot_es⟩
      have hpos : 0 < (N.primeFactors \ (es.map Entry.p).toFinset).card :=
        Finset.card_pos.mpr ⟨p, hmem_sdiff⟩
      omega
  | cardinality k =>
    unfold checkEntriesQPNRow at h
    cases hrem : remCap with
    | none => rw [hrem] at h; simp at h
    | some r =>
      rw [hrem] at h
      simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_add_eq, decide_eq_true_eq] at h
      refine ⟨nodupNat_sound h.1, ?_⟩
      have hdiff := hctx.rem_le r hrem
      have hsub := validEntries_subset hctx.entries_valid
      have hcard_eq : N.primeFactors.card =
          (N.primeFactors \ (es.map Entry.p).toFinset).card + (es.map Entry.p).toFinset.card :=
        (Finset.card_sdiff_add_card_eq_card hsub).symm
      have hle_len : (es.map Entry.p).toFinset.card ≤ es.length := by
        simpa using List.toFinset_card_le (es.map Entry.p)
      omega
  | unitBound j =>
    unfold checkEntriesQPNRow at h
    simpa [QPNRowJustified, nat_blt_eq_decide] using h
  | pairExclusion a b =>
    unfold checkEntriesQPNRow at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, beq_eq_false_iff_ne] at h
    rcases h with ⟨hab, hmatch⟩
    cases ha : basis[a]? with
    | none => rw [ha] at hmatch; simp at hmatch
    | some pa =>
      cases hb : basis[b]? with
      | none => rw [ha, hb] at hmatch; simp at hmatch
      | some pb =>
        rw [ha, hb] at hmatch
        refine ⟨hab, pa, pb, ha, hb, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hmatch
        rcases hmatch with (⟨hpa_s, hexA⟩ | ⟨hpb_s, hexB⟩) | ⟨⟨hpa_s, hpb_s⟩, hcyc⟩
        · rintro ⟨hda, _⟩
          exact isPrimeExcludedEntries_sound h_qpn hctx (isPrimeSmall_sound pa hpa_s) hexA hda
        · rintro ⟨_, hdb⟩
          exact isPrimeExcludedEntries_sound h_qpn hctx (isPrimeSmall_sound pb hpb_s) hexB hdb
        · have hpa := isPrimeSmall_sound pa hpa_s
          have hpb := isPrimeSmall_sound pb hpb_s
          rcases hcyc with h1 | h2
          · exact hasCyclotomicExcl_sound h_qpn hpb hctx.entries_valid h1
          · exact fun ⟨hda, hdb⟩ => hasCyclotomicExcl_sound h_qpn hpa hctx.entries_valid h2 ⟨hdb, hda⟩
  | dischargingCut coeffs rhs =>
    simpa [QPNRowJustified, checkEntriesQPNRow] using h

private lemma checkEntriesLit_sound {N tailMin : ℕ} {remCap : Option ℕ} {es : List Entry}
    (h_qpn : IsQuasiperfect N) (hctx : EntriesContextValid N es tailMin remCap)
    (atoms : List QPNAtom) (l : Lit)
    (h : checkEntriesLit es tailMin atoms l = true) :
    l.eval (qpnVal N atoms) = true := by
  unfold checkEntriesLit at h
  cases hatom : atoms[l.var]? with
  | none => rw [hatom] at h; simp at h
  | some atom =>
    rw [hatom] at h
    unfold Lit.eval
    cases hpos : l.pos
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h
      simp only [cond, Bool.not_eq_true']
      rw [qpnVal_eq_false_iff N atoms hatom]
      cases atom with
      | primeDiv p =>
        simp only [Bool.and_eq_true] at h
        exact isPrimeExcludedEntries_sound h_qpn hctx (isPrimeSmall_sound p h.1) h.2
      | exactVal p k =>
        rw [List.any_eq_true] at h
        rcases h with ⟨e, he_mem, hc⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          nat_beq_eq_beq, nat_blt_eq_decide, nat_mul_eq,
          beq_iff_eq, decide_eq_true_eq, beq_eq_false_iff_ne] at hc
        rcases hc with ⟨rfl, hgt | ⟨hfix, hne⟩⟩
        · have he := hctx.entries_valid.2 e he_mem
          have hp := Nat.prime_of_mem_primeFactors he.1
          intro hex
          have hle : 2 * k + 1 ≤ N.factorization e.p := by omega
          exact hex.2 ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
        · have he := hctx.entries_valid.2 e he_mem
          have hp := Nat.prime_of_mem_primeFactors he.1
          have hfac := he.2.2 hfix
          intro hex
          have h1 := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hex.1
          have h2 : ¬ (2 * k + 1 ≤ N.factorization e.p) := fun hle =>
            hex.2 ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
          omega
      | valGe p k =>
        rw [List.any_eq_true] at h
        rcases h with ⟨e, he_mem, hc⟩
        simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_blt_eq_decide,
          beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨hfix, rfl⟩, hlt⟩
        have he := hctx.entries_valid.2 e he_mem
        have hfac := he.2.2 hfix
        change ¬ (k ≤ N.factorization e.p); omega
      | sigmaMod _ _ => simp at h
      | nMod _ _ => simp at h
    · simp only [hpos, ↓reduceIte] at h
      simp only [cond]
      rw [qpnVal_eq_true_iff N atoms hatom]
      cases atom with
      | primeDiv p =>
        exact Nat.dvd_of_mem_primeFactors (hasPrime_sound hctx.entries_valid h)
      | exactVal p k =>
        rw [List.any_eq_true] at h
        rcases h with ⟨e, he_mem, hc⟩
        simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_mul_eq, beq_iff_eq] at hc
        rcases hc with ⟨⟨hfix, rfl⟩, heq⟩
        have he := hctx.entries_valid.2 e he_mem
        have hp := Nat.prime_of_mem_primeFactors he.1
        have hfac := he.2.2 hfix
        refine ⟨(hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega), ?_⟩
        intro hdvd
        have := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hdvd
        omega
      | valGe p k =>
        rw [List.any_eq_true] at h
        rcases h with ⟨e, he_mem, hc⟩
        simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_ble_eq_decide,
          beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨rfl, hle⟩
        have he := hctx.entries_valid.2 e he_mem
        change k ≤ N.factorization e.p; omega
      | sigmaMod _ _ => simp at h
      | nMod _ _ => simp at h

theorem checkEntriesAssumptions_sound {N tailMin : ℕ} {remCap : Option ℕ} {es : List Entry}
    (h_qpn : IsQuasiperfect N) (hctx : EntriesContextValid N es tailMin remCap)
    (atoms : List QPNAtom) (assumptions : List Clause)
    (h : checkEntriesAssumptions es tailMin atoms assumptions = true) :
    ∀ cl ∈ assumptions, ClauseHolds N atoms cl := by
  intro cl hcl
  unfold checkEntriesAssumptions at h
  have hcl_ok := (List.all_eq_true.mp h) cl hcl
  rcases List.any_eq_true.mp hcl_ok with ⟨l, hl_mem, hl_ok⟩
  exact clause_eval_true_of_mem hl_mem (checkEntriesLit_sound h_qpn hctx atoms l hl_ok)

private lemma not_dvd_fixedEntryProd_of_not_mem {N p : ℕ} (hp : p.Prime) :
    ∀ {es : List Entry}, ValidEntries N es → p ∉ es.map Entry.p → ¬ (p ∣ fixedEntryProd es)
  | [], _, _ => fun hd => hp.not_dvd_one hd
  | y :: ys, hv, hnot => by
    have hne : p ≠ y.p := fun heq => hnot (by simp [heq])
    have hy := hv.2 y (List.mem_cons_self ..)
    have hyp := Nat.prime_of_mem_primeFactors hy.1
    have hys_v : ValidEntries N ys :=
      ⟨(List.nodup_cons.mp hv.1).2, fun z hz => hv.2 z (List.mem_cons_of_mem _ hz)⟩
    have hnot_ys : p ∉ ys.map Entry.p := fun hm => hnot (List.mem_cons_of_mem _ hm)
    unfold fixedEntryProd
    cases y.fixed
    · exact not_dvd_fixedEntryProd_of_not_mem hp hys_v hnot_ys
    · simp only [cond, nat_mul_eq, nat_pow_eq]
      intro hd
      rcases hp.dvd_mul.mp hd with hdy | hdys
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hyp).mp (hp.dvd_of_dvd_pow hdy))
      · exact not_dvd_fixedEntryProd_of_not_mem hp hys_v hnot_ys hdys

private lemma fixedEntryProd_dvd_and_coprime {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ {es : List Entry}, ValidEntries N es →
      fixedEntryProd es ∣ N ∧
      (fixedEntryProd es).Coprime (N / fixedEntryProd es) ∧
      ∀ p ∈ (es.filter (fun e => e.fixed)).map Entry.p, p ∣ fixedEntryProd es := by
  intro es
  induction es with
  | nil =>
    intro _
    simp [fixedEntryProd]
  | cons e rest ih =>
    intro hv
    have hnodup := List.nodup_cons.mp hv.1
    have hrest_v : ValidEntries N rest := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨hr_dvd, hr_cop, hr_mem⟩ := ih hrest_v
    have he := hv.2 e (List.mem_cons_self ..)
    have hp := Nat.prime_of_mem_primeFactors he.1
    unfold fixedEntryProd
    cases hfix : e.fixed
    · simp only [cond]
      refine ⟨hr_dvd, hr_cop, ?_⟩
      intro p hp_m
      have hp_m' : p ∈ (rest.filter (fun e => e.fixed)).map Entry.p := by
        simpa [hfix] using hp_m
      exact hr_mem p hp_m'
    · simp only [cond, nat_mul_eq, nat_pow_eq]
      have hfac_eq := he.2.2 hfix
      have hpe_dvd : e.p ^ e.e ∣ N :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr (by omega)
      have hp_not_rest : ¬ (e.p ∣ fixedEntryProd rest) :=
        not_dvd_fixedEntryProd_of_not_mem hp hrest_v hnodup.1
      have hcop_pe_r : (e.p ^ e.e).Coprime (fixedEntryProd rest) :=
        (hp.coprime_iff_not_dvd.mpr hp_not_rest).pow_left e.e
      have hmul_dvd : e.p ^ e.e * fixedEntryProd rest ∣ N :=
        hcop_pe_r.mul_dvd_of_dvd_of_dvd hpe_dvd hr_dvd
      have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
      have hpe_cop_div : (e.p ^ e.e).Coprime (N / (e.p ^ e.e * fixedEntryProd rest)) := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpdvd
        have hmul_eq := Nat.mul_div_cancel' hmul_dvd
        have hpe1 : e.p ^ (e.e + 1) ∣ N := by
          rw [← hmul_eq, pow_succ]
          exact mul_dvd_mul (dvd_mul_right _ _) hpdvd
        have := (hp.pow_dvd_iff_le_factorization hN_ne).mp hpe1
        omega
      have hr_cop_div : (fixedEntryProd rest).Coprime (N / (e.p ^ e.e * fixedEntryProd rest)) := by
        have hdiv_dvd : N / (e.p ^ e.e * fixedEntryProd rest) ∣ N / fixedEntryProd rest := by
          rw [mul_comm (e.p ^ e.e), ← Nat.div_div_eq_div_mul]
          exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd (mul_comm (e.p ^ e.e) _ ▸ hmul_dvd))
        exact hr_cop.coprime_dvd_right hdiv_dvd
      refine ⟨hmul_dvd, hpe_cop_div.mul_left hr_cop_div, ?_⟩
      intro p hp_m
      simp only [List.filter_cons, hfix, ↓reduceIte, List.map_cons, List.mem_cons] at hp_m
      rcases hp_m with rfl | hm
      · have he_pos : 1 ≤ e.e := by
          have := qpn_factorization_ge_two h_qpn he.1; omega
        exact dvd_mul_of_dvd_left (dvd_pow_self e.p (by omega)) _
      · exact dvd_mul_of_dvd_right (hr_mem p hm) _

private lemma unfixedCount_eq (es : List Entry) :
    unfixedCount es = (es.filter (fun e => !e.fixed)).length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    unfold unfixedCount
    cases hf : e.fixed <;> simp [hf, ih, Nat.add_comm]

/-- **Shared `List Entry` Compression Leaf Soundness**:
    Sound for `Div3Omega8`, `HagisCohen`, and `SmoothnessStraddle`. -/
@[ualbf_core_theorem]
theorem checkEntriesCompressionLeaf_sound {useTable : Bool} {N tailMin : ℕ}
    {remCap : Option ℕ} {es : List Entry} {leaf : CompressionLeaf}
    (h_floor : useTable = true → checkFloorTable improvedPrimeFloorTable = true)
    (h_qpn : IsQuasiperfect N)
    (hctx : EntriesContextValid N es tailMin remCap)
    (h : checkEntriesCompressionLeaf useTable es tailMin remCap leaf = true) :
    False := by
  cases leaf with
  | farkas fc =>
    unfold checkEntriesCompressionLeaf at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact qpn_general_farkas_sound h_qpn fc.basis fc.rows fc.multipliers h.1
      (fun r hr => checkEntriesQPNRow_sound h_qpn hctx fc.basis r (h.2 r hr))
  | lrat lc =>
    unfold checkEntriesCompressionLeaf at h
    simp only [Bool.and_eq_true] at h
    exact lrat_qpn_reflective_sound lc.atoms lc.assumptions lc.cnf lc.rules lc.proof
      h.1.1 h.1.2 (checkEntriesAssumptions_sound h_qpn hctx lc.atoms lc.assumptions h.2) h_qpn
  | ellipticTail b =>
    unfold checkEntriesCompressionLeaf at h
    dsimp only at h
    split at h
    · simp at h
    · rename_i hpref_not_false
      have hpref : (Nat.beq (fixedEntryProd es) (Nat.mul b.m0 b.m0) &&
          checkPrefixSigmaSq b.m0 b.D b.m0Cert &&
          !(Nat.beq b.D (Nat.add (Nat.mul 2 (Nat.mul b.m0 b.m0)) 1))) = true := by
        cases hb : (Nat.beq (fixedEntryProd es) (Nat.mul b.m0 b.m0) &&
            checkPrefixSigmaSq b.m0 b.D b.m0Cert &&
            !(Nat.beq b.D (Nat.add (Nat.mul 2 (Nat.mul b.m0 b.m0)) 1)))
        · exact False.elim (hpref_not_false (by rw [hb]; rfl))
        · rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, nat_mul_eq, nat_add_eq,
        beq_iff_eq, beq_eq_false_iff_ne] at hpref
      rcases hpref with ⟨⟨hprod_eq, hpfx⟩, hD_ne⟩
      obtain ⟨hm0_pos, hD⟩ := checkPrefixSigmaSq_sound hpfx
      have hm0sq : b.m0 * b.m0 = b.m0 ^ 2 := (pow_two b.m0).symm
      rw [hm0sq] at hprod_eq hD_ne
      obtain ⟨hdvd, hcop, hfix_mem⟩ := fixedEntryProd_dvd_and_coprime h_qpn hctx.entries_valid
      rw [hprod_eq] at hdvd hcop hfix_mem
      have hN_ne_m0sq : N ≠ b.m0 ^ 2 := by
        intro hEq; subst hEq
        have hq := h_qpn.2; rw [hD] at hq; exact hD_ne hq
      have hcard_cof : ∀ r, remCap = some r →
          (N / b.m0 ^ 2).primeFactors.card ≤ unfixedCount es + r := by
        intro r hrem
        set R := N / b.m0 ^ 2
        have hN_eq : b.m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
        have hsub : R.primeFactors ⊆
            ((es.filter (fun e => !e.fixed)).map Entry.p).toFinset ∪
              (N.primeFactors \ (es.map Entry.p).toFinset) := by
          intro p hp
          have hp_prime := (Nat.mem_primeFactors.mp hp).1
          have hp_dvd_R := (Nat.mem_primeFactors.mp hp).2.1
          have hp_N : p ∈ N.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp_prime, hN_eq ▸ dvd_mul_of_dvd_right hp_dvd_R _, Nat.ne_of_gt h_qpn.1⟩
          by_cases hin : p ∈ es.map Entry.p
          · rcases List.mem_map.mp hin with ⟨e, he_mem, rfl⟩
            cases hf : e.fixed
            · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he_mem, by simp [hf]⟩, rfl⟩))
            · exfalso
              have hpm0 : e.p ∣ b.m0 ^ 2 :=
                hfix_mem e.p (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he_mem, hf⟩, rfl⟩)
              exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm0 hp_dvd_R)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp_N, by simpa [List.mem_toFinset] using hin⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le ((es.filter (fun e => !e.fixed)).map Entry.p).toFinset
          (N.primeFactors \ (es.map Entry.p).toFinset)
        have h3 : ((es.filter (fun e => !e.fixed)).map Entry.p).toFinset.card ≤ unfixedCount es := by
          rw [unfixedCount_eq]
          simpa using List.toFinset_card_le ((es.filter (fun e => !e.fixed)).map Entry.p)
        have h4 := hctx.rem_le r hrem
        omega
      obtain ⟨h0, h1, h2⟩ := odd_square_cofactor_decomp h_qpn hm0_pos hdvd hcop
      split at h
      · cases hone : b.onePrimeCerts with
        | nil =>
          rw [hone] at h
          cases hrem : remCap <;> simp [hrem, checkShardedOnePrimeClosure] at h
        | cons c cs =>
          rw [hone] at h
          cases c with
          | onePrimeOverflow m0' D' _ =>
            cases cs with
            | nil =>
              simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
              rcases h with ⟨⟨rfl, rfl⟩, hcert⟩
              dsimp only [checkEllipticTailCert] at hcert
              rw [hpfx] at hcert
              simp only [cond, nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq, hm0sq] at hcert
              set R := N / b.m0 ^ 2
              have hN_eq : b.m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
              have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h0' => by
                rw [h0', mul_zero] at hN_eq; exact Nat.ne_of_gt h_qpn.1 hN_eq.symm
              have hR_gt1 : 1 < R := by
                by_contra hle1; have hR1 : R = 1 := by omega
                rw [hR1, mul_one] at hN_eq; exact hN_ne_m0sq hN_eq.symm
              have hlt := qpn_proper_unitary_sigma_lt_two_mul h_qpn (Nat.pow_pos hm0_pos) hR_gt1
                hN_eq.symm hcop
              rw [hD] at hlt; omega
            | cons _ _ =>
              cases hrem : remCap with
              | none => rw [hrem] at h; simp at h
              | some r =>
                rw [hrem] at h
                simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_add_eq, decide_eq_true_eq] at h
                have hcard := hcard_cof r hrem
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (N / b.m0 ^ 2).primeFactors.card ≤ 1) with hc0 | hc1
                · exact hN_ne_m0sq (h0 hc0)
                · obtain ⟨p, a, hp, ha, hcop_p, hN_eq⟩ := h1 hc1
                  exact checkShardedOnePrimeClosure_sound hD h.2 p a hp ha hcop_p (hN_eq ▸ h_qpn)
          | _ =>
            cases hrem : remCap with
            | none => rw [hrem] at h; simp at h
            | some r =>
              rw [hrem] at h
              simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_add_eq, decide_eq_true_eq] at h
              have hcard := hcard_cof r hrem
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (N / b.m0 ^ 2).primeFactors.card ≤ 1) with hc0 | hc1
              · exact hN_ne_m0sq (h0 hc0)
              · obtain ⟨p, a, hp, ha, hcop_p, hN_eq⟩ := h1 hc1
                exact checkShardedOnePrimeClosure_sound hD h.2 p a hp ha hcop_p (hN_eq ▸ h_qpn)
      · cases hrem : remCap with
        | none => rw [hrem] at h; simp at h
        | some r =>
          rw [hrem] at h
          simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_add_eq, decide_eq_true_eq] at h
          have hcard := hcard_cof r hrem
          have hcard_le2 : (N / b.m0 ^ 2).primeFactors.card ≤ 2 := by omega
          rcases (by omega : (N / b.m0 ^ 2).primeFactors.card = 0 ∨
              (N / b.m0 ^ 2).primeFactors.card = 1 ∨
              (N / b.m0 ^ 2).primeFactors.card = 2) with hc0 | hc1 | hc2
          · exact hN_ne_m0sq (h0 hc0)
          · obtain ⟨p, a, hp, ha, hcop_p, hN_eq⟩ := h1 hc1
            exact checkShardedOnePrimeClosure_sound hD h.1.2 p a hp ha hcop_p (hN_eq ▸ h_qpn)
          · obtain ⟨p, a, q, bb, hp, hq, hpq, ha, hbb, hcop_p, hcop_q, hN_eq⟩ := h2 hc2
            exact checkShardedTwoPrimeClosure_sound h_floor hm0_pos hD h.2
              p a q bb hp hq hpq ha hbb hcop_p hcop_q (hN_eq ▸ h_qpn)

end UALBF.Certificate.CompressionLeafSoundness
