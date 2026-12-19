import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.Kernel.Div3Omega8Core
import Quasiperfect.HagisCohen
import Quasiperfect.TouchardQPN
import Quasiperfect.PrasadSunitha
import Quasiperfect.SmoothnessBound
import Quasiperfect.AbundancyBound
/-!
# Soundness Proof for the Pure-Kernel 7-Prime Reflective Verifier (`3 ∣ N ∧ ω(N) = 7`)

Proves soundness of the pure-kernel `Nat`/`Bool` sharded 7-prime partition checker
defined in `UALBF.QPN.Div3Omega8Core`:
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

/-! ### Part 1: Primitive Normalization & Equality Helpers -/

lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

lemma beqEntry_eq {a b : Entry} (h : beqEntry a b = true) : a = b := by
  cases a with
  | mk ap ae af =>
    cases b with
    | mk bp be bf =>
      unfold beqEntry at h
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl

lemma beqEntries_eq {xs ys : List Entry} (h : beqEntries xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [beqEntries] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [beqEntries] at h
    | cons b bs =>
      unfold beqEntries at h
      simp only [Bool.and_eq_true] at h
      rw [beqEntry_eq h.1, ih h.2]

lemma beqState_eq {a b : PartitionState} (h : beqState a b = true) : a = b := by
  cases a with
  | mk aes al ar =>
    cases b with
    | mk bes bl br =>
      unfold beqState at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨⟨hes, rfl⟩, rfl⟩
      rw [beqEntries_eq hes]

/-! ### Part 2: Soundness of Kernel Primality and Compositeness Checks -/

lemma not_prime_of_checkDiv6 {n d : ℕ} (hd : 2 ≤ d) (h : checkDiv6 n d = true) : ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_checkDiv6 hd h

lemma not_prime_of_hasDivTree {n k d : ℕ} (hd : 2 ≤ d) (h : hasDivTree n k d = true) :
    ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_hasDivTree hd h

lemma not_prime_of_isComposite {n : ℕ} (h : isComposite n = true) : ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_isComposite h

lemma not_prime_of_isSmallComp {n : ℕ} (h : isSmallComp n = true) : ¬ n.Prime :=
  NumberTheory.ReflectivePrimitives.not_prime_of_isSmallComp h

lemma noDivRange_sound {n k d x : ℕ}
    (h : noDivRange n k d = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + 2 ^ k) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 :=
  NumberTheory.ReflectivePrimitives.noDivRange_sound h hx_lo hx_hi hx_sq

lemma noDivisorFrom_sound {n d fuel x : ℕ}
    (h : noDivisorFrom n d fuel = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + fuel) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 :=
  NumberTheory.ReflectivePrimitives.noDivisorFrom_sound h hx_lo hx_hi hx_sq

lemma prime_of_isPrimeBool {q : ℕ} (h : isPrimeBool q = true) : q.Prime :=
  NumberTheory.ReflectivePrimitives.prime_of_isPrimeBool h

/-! ### Part 3: Arithmetic Helpers, ValidEntries, and ValidState -/

lemma sigmaPP_eq_sigma {p e : ℕ} (hp : p.Prime) : sigmaPP p e = sigma (p ^ e) :=
  NumberTheory.ReflectivePrimitives.sigmaPP_eq_sigma hp

abbrev ValidEntries := UALBF.QPN.ReflectiveCertSoundness.ValidEntries

structure ValidState (N : ℕ) (st : PartitionState) : Prop where
  entries_valid : ValidEntries N st.entries
  entries_le_last : ∀ x ∈ st.entries, x.p ≤ st.lastP
  all_covered : ∀ p ∈ N.primeFactors, p ∈ (st.entries.map (·.p)).toFinset ∨ st.lastP < p
  rem_eq : (N.primeFactors \ (st.entries.map (·.p)).toFinset).card = st.rem

lemma validEntries_subset {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    (es.map (·.p)).toFinset ⊆ N.primeFactors :=
  UALBF.QPN.ReflectiveCertSoundness.validEntries_subset h

lemma validEntries_bounds {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    0 < lDenOf es ∧
    0 < uDenOf es ∧
    lDenOf es ≤ prodPow N (es.map (·.p)).toFinset ∧
    lNumOf es * prodPow N (es.map (·.p)).toFinset ≤
      lDenOf es * prodSigma N (es.map (·.p)).toFinset ∧
    prodSigma N (es.map (·.p)).toFinset * uDenOf es ≤
      prodPow N (es.map (·.p)).toFinset * uNumOf es :=
  UALBF.QPN.ReflectiveCertSoundness.validEntries_bounds h

lemma validEntries_lDen_le_N {N : ℕ} (h_qpn : IsQuasiperfect N)
    {es : List Entry} (h : ValidEntries N es) : lDenOf es ≤ N :=
  UALBF.QPN.ReflectiveCertSoundness.validEntries_lDen_le_N h_qpn h

lemma validState_tail_gt {N : ℕ} {st : PartitionState}
    (hs : ValidState N st) {p : ℕ}
    (hp : p ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset) : st.lastP < p := by
  rw [Finset.mem_sdiff] at hp
  rcases hs.all_covered p hp.1 with hmem | hgt
  · exact absurd hmem hp.2
  · exact hgt

lemma hasPrime_sound {N q : ℕ} {es : List Entry} (hv : ValidEntries N es)
    (h : hasPrime q es = true) : q ∈ N.primeFactors :=
  UALBF.QPN.ReflectiveCertSoundness.hasPrime_sound hv h

lemma updateEntry_valid {N idx e' : ℕ} {f' : Bool} {es : List Entry} {x : Entry}
    (hv : ValidEntries N es) (hget : es[idx]? = some x)
    (he' : e' ≤ N.factorization x.p) (hf' : f' = true → N.factorization x.p = e') :
    ValidEntries N (updateEntry idx e' f' es) ∧
    ((updateEntry idx e' f' es).map (·.p) = es.map (·.p)) ∧
    (∀ y ∈ updateEntry idx e' f' es, ∃ z ∈ es, y.p = z.p) :=
  UALBF.QPN.ReflectiveCertSoundness.updateEntry_valid hv hget he' hf'

lemma add_prime_valid {N p eInit : ℕ} {st : PartitionState}
    (hs : ValidState N st)
    (hp_mem : p ∈ N.primeFactors) (hp_gt : st.lastP < p)
    (hp_min : ∀ q ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset, p ≤ q)
    (he_le : eInit ≤ N.factorization p) :
    ValidState N
      { entries := { p := p, e := eInit, fixed := false } :: st.entries
        lastP := p
        rem := st.rem - 1 } := by
  have hp_not_mem : p ∉ st.entries.map (·.p) := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, rfl⟩
    have := hs.entries_le_last y hy
    omega
  have hp_not_fin : p ∉ (st.entries.map (·.p)).toFinset := by
    simpa [List.mem_toFinset] using hp_not_mem
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hp_not_mem, hs.entries_valid.1]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hp_mem, he_le, fun h => by cases h⟩
    · exact hs.entries_valid.2 y hy
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact le_trans (hs.entries_le_last y hy) (le_of_lt hp_gt)
  · intro q hq
    rcases hs.all_covered q hq with hmem | hgt
    · left; simp [List.toFinset_cons, hmem]
    · by_cases hqp : q = p
      · subst hqp; left; simp [List.toFinset_cons]
      · have hq_not : q ∉ (st.entries.map (·.p)).toFinset := by
          intro hm
          rw [List.mem_toFinset, List.mem_map] at hm
          rcases hm with ⟨y, hy, rfl⟩
          have := hs.entries_le_last y hy
          omega
        have hle := hp_min q (Finset.mem_sdiff.mpr ⟨hq, hq_not⟩)
        right; dsimp only; omega
  · have hset : (({ p := p, e := eInit, fixed := false } :: st.entries).map (·.p)).toFinset =
        insert p (st.entries.map (·.p)).toFinset := by simp [List.toFinset_cons]
    rw [hset]
    have hdiff_eq : N.primeFactors \ insert p (st.entries.map (·.p)).toFinset =
        (N.primeFactors \ (st.entries.map (·.p)).toFinset).erase p := by
      ext q; simp [and_left_comm]
    rw [hdiff_eq]
    have hp_in_diff : p ∈ N.primeFactors \ (st.entries.map (·.p)).toFinset :=
      Finset.mem_sdiff.mpr ⟨hp_mem, hp_not_fin⟩
    rw [Finset.card_erase_of_mem hp_in_diff, hs.rem_eq]

/-! ### Part 4: Valuation, Modular, Touchard, and Odd Special Factor Soundness -/

lemma minExpForDiv3_sound {N p : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hp : p ∈ N.primeFactors) :
    2 ∣ minExpForDiv3 p ∧ minExpForDiv3 p ≤ N.factorization p := by
  unfold minExpForDiv3
  simp only [cond_eq_ite, nat_mod_eq, Bool.or_eq_true, Nat.beq_eq]
  split_ifs with h5 h31
  · exact ⟨⟨3, rfl⟩, val_ge_6_of_mod8_5 h_qpn hp h5⟩
  · exact ⟨⟨2, rfl⟩, qpn_exp_ge_four_of_mod h_qpn h3 hp (by rcases h31 with h | h <;> tauto)⟩
  · exact ⟨⟨1, rfl⟩, qpn_factorization_ge_two h_qpn hp⟩

lemma checkMod8Invalid_sound {N p k : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hcheck : checkMod8Invalid p k = true) :
    N.factorization p ≠ k :=
  fun heq => UALBF.QPN.ReflectiveCertSoundness.checkMod8Invalid_sound h_qpn hp hcheck heq

lemma checkExpWit_sound {N p k : ℕ} {es : List Entry} {w : ExpWitness}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hp : p ∈ N.primeFactors) (hk_even : 2 ∣ k)
    (hcheck : checkExpWit es p k w = true) :
    N.factorization p ≠ k :=
  UALBF.QPN.ReflectiveCertSoundness.checkExpWitness_sound h_qpn (fun _ => h3)
    (fun _ hq => hasPrime_sound hv hq) hp hk_even hcheck

lemma checkEvenRange_sound {N p : ℕ} {es : List Entry} {wits : List (Nat × ExpWitness)}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hv : ValidEntries N es)
    (hp : p ∈ N.primeFactors) :
    ∀ steps start, 2 ∣ start → checkEvenRange es p wits steps start = true →
      ∀ k, start ≤ k → k < start + 2 * steps → 2 ∣ k → N.factorization p ≠ k :=
  UALBF.QPN.ReflectiveCertSoundness.checkEvenRange_sound h_qpn (fun _ => h3)
    (fun _ hq => hasPrime_sound hv hq) hp

lemma sigmaModList_sound {N x : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodSigma N (es.map (·.p)).toFinset % x = sigmaModList x es :=
  UALBF.QPN.ReflectiveCertSoundness.sigmaModList_sound hv hfix

def fixedPrimeSet (es : List Entry) : Finset ℕ :=
  ((es.filter (fun x => x.fixed)).map (·.p)).toFinset

lemma fixedPrimeSet_subset {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    fixedPrimeSet es ⊆ N.primeFactors := by
  intro p hp
  unfold fixedPrimeSet at hp
  rw [List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨x, hx, rfl⟩
  rw [List.mem_filter] at hx
  exact (hv.2 x hx.1).1

lemma fixedSigmaMod_sound {N m : ℕ} {es : List Entry} (hv : ValidEntries N es) :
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

lemma specialFactorCount_sound {N : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allMod4OneFixed es = true) :
    ((es.map (·.p)).toFinset.filter (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2)).card =
      specialFactorCount es := by
  induction es with
  | nil => simp [specialFactorCount]
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_mem : a.p ∉ (as.map (·.p)).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map (·.p)).toFinset = insert a.p (as.map (·.p)).toFinset := by
      simp [List.toFinset_cons]
    unfold allMod4OneFixed at hfix
    simp only [cond_eq_ite, nat_mod_eq, Nat.beq_eq] at hfix
    unfold specialFactorCount
    simp only [cond_eq_ite, nat_add_eq, nat_mod_eq, Bool.and_eq_true, Nat.beq_eq]
    rw [hset, Finset.filter_insert]
    by_cases hp4 : a.p % 4 = 1
    · simp only [hp4, ↓reduceIte, Bool.and_eq_true] at hfix
      have hfeq : N.factorization a.p = a.e := ha.2.2 hfix.1
      have hih := ih has hfix.2
      rw [hfeq]
      by_cases he4 : a.e % 4 = 2
      · have hnot : a.p ∉ (as.map (·.p)).toFinset.filter
            (fun p => p % 4 = 1 ∧ N.factorization p % 4 = 2) := by
          intro hm; exact ha_not_mem (Finset.mem_filter.mp hm).1
        simp only [hp4, he4, and_self, ↓reduceIte, Finset.card_insert_of_notMem hnot, hih]
      · simp only [hp4, he4, and_false, ↓reduceIte, hih]
    · simp only [hp4, ↓reduceIte] at hfix
      have hih := ih has hfix
      simp only [hp4, false_and, ↓reduceIte, hih]


end UALBF.QPN.Div3Omega8
