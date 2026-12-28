import Quasiperfect.Kernel.ReflectiveCertSoundness.Entries
import Quasiperfect.UpperBoundByOmega
import Quasiperfect.CofactorIdentity
/-!
# Shared Prefix-Aware Omega-Ceiling and Generalized Cofactor Soundness

Proves soundness of the canonical pure-`Init` entry-list leaf checkers in
`UALBF.QPN.ReflectiveCertCore`:
- `checkCofactorSqExceeds_sound`: backed by `qpn_cofactor_pow_sq_bound`
- `checkOmegaCeilingEntries_sound`: backed by `qpn_prefix_upper_bound_le` and
  `qpn_omega_branch_close`
- `checkCofactorPowDvdEntries_sound`: backed by `qpn_cofactor_pow_dvd` (full leaf)
  and `qpn_cofactor_pow_sq_bound` + `qpn_prefix_upper_bound_le` (partial prefix)

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.ReflectiveCertSoundness

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.UpperBoundByOmega
open UALBF.QPN.CofactorIdentity

/-! ### Part 1: Fixed-Prefix Finset & Product Correspondences -/

/-- Finset of primes in `es` whose valuation is marked `fixed = true`. -/
def fixedPrimeFinset (es : List Entry) : Finset ℕ :=
  ((es.filter (·.fixed)).map Entry.p).toFinset

lemma fixedPrimeFinset_subset_entries (es : List Entry) :
    fixedPrimeFinset es ⊆ (es.map Entry.p).toFinset := by
  intro p hp
  simp only [fixedPrimeFinset, List.mem_toFinset, List.mem_map, List.mem_filter] at hp ⊢
  rcases hp with ⟨x, ⟨hx, _⟩, rfl⟩
  exact ⟨x, hx, rfl⟩

lemma fixedPrimeFinset_subset {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    fixedPrimeFinset es ⊆ N.primeFactors :=
  Finset.Subset.trans (fixedPrimeFinset_subset_entries es) (validEntries_subset hv)

lemma fixedProdOf_eq_prod {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    fixedProdOf es = ∏ p ∈ fixedPrimeFinset es, p ^ N.factorization p := by
  induction es with
  | nil => simp [fixedProdOf, fixedPrimeFinset]
  | cons x xs ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have hxs : ValidEntries N xs := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have hx := hv.2 x (List.mem_cons_self ..)
    unfold fixedProdOf
    cases hf : x.fixed
    · simp only [cond_false]
      have hset : fixedPrimeFinset (x :: xs) = fixedPrimeFinset xs := by
        simp [fixedPrimeFinset, hf]
      rw [hset]
      exact ih hxs
    · simp only [cond_true, nat_mul_eq, nat_pow_eq]
      have hset : fixedPrimeFinset (x :: xs) = insert x.p (fixedPrimeFinset xs) := by
        simp [fixedPrimeFinset, hf, List.toFinset_cons]
      have hx_not : x.p ∉ fixedPrimeFinset xs := by
        intro hmem
        have hsub := fixedPrimeFinset_subset_entries xs hmem
        rw [List.mem_toFinset] at hsub
        exact hnodup.1 hsub
      rw [hset, Finset.prod_insert hx_not, hx.2.2 hf, ih hxs]

lemma fixedPrimeFinset_card_add_unfixed {es : List Entry} (hnodup : (es.map Entry.p).Nodup) :
    (fixedPrimeFinset es).card + unfixedCountOf es = es.length := by
  induction es with
  | nil => simp [fixedPrimeFinset, unfixedCountOf]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hnodup
    have hih := ih hnd.2
    unfold unfixedCountOf
    cases hf : x.fixed
    · simp only [cond_false, nat_add_eq]
      have hset : fixedPrimeFinset (x :: xs) = fixedPrimeFinset xs := by
        simp [fixedPrimeFinset, hf]
      rw [hset, List.length_cons]
      omega
    · simp only [cond_true]
      have hset : fixedPrimeFinset (x :: xs) = insert x.p (fixedPrimeFinset xs) := by
        simp [fixedPrimeFinset, hf, List.toFinset_cons]
      have hx_not : x.p ∉ fixedPrimeFinset xs := by
        intro hmem
        have hsub := fixedPrimeFinset_subset_entries xs hmem
        rw [List.mem_toFinset] at hsub
        exact hnd.1 hsub
      rw [hset, Finset.card_insert_of_notMem hx_not, List.length_cons]
      omega

lemma card_sdiff_fixedPrimeFinset_le {N rem : ℕ} {es : List Entry}
    (hv : ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map Entry.p).toFinset).card ≤ rem) :
    (N.primeFactors \ fixedPrimeFinset es).card ≤ remainingUnfixedCount es rem := by
  set T := (es.map Entry.p).toFinset
  set F := fixedPrimeFinset es
  have hFT : F ⊆ T := fixedPrimeFinset_subset_entries es
  have hTsub : T ⊆ N.primeFactors := validEntries_subset hv
  have hFsub : F ⊆ N.primeFactors := Finset.Subset.trans hFT hTsub
  have hTcard : T.card = es.length := by
    rw [List.toFinset_card_of_nodup hv.1, List.length_map]
  have hFadd : F.card + unfixedCountOf es = es.length := fixedPrimeFinset_card_add_unfixed hv.1
  have hsplit1 := Finset.card_sdiff_add_card_eq_card hTsub
  have hsplit2 := Finset.card_sdiff_add_card_eq_card hFsub
  unfold remainingUnfixedCount
  rw [nat_add_eq]
  change (N.primeFactors \ F).card ≤ unfixedCountOf es + rem
  omega

lemma fixedProdExcluding_eq_prod {N idx : ℕ} {es : List Entry} {x : Entry}
    (hv : ValidEntries N es) (hget : getEntry? idx es = some x) :
    fixedProdExcluding idx es = ∏ p ∈ (fixedPrimeFinset es).erase x.p, p ^ N.factorization p := by
  induction es generalizing idx with
  | nil => simp [getEntry?] at hget
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not : a.p ∉ fixedPrimeFinset as := by
      intro hmem
      have hsub := fixedPrimeFinset_subset_entries as hmem
      rw [List.mem_toFinset] at hsub
      exact hnodup.1 hsub
    cases idx with
    | zero =>
      simp only [getEntry?, Option.some.injEq] at hget
      subst hget
      unfold fixedProdExcluding
      cases hf : a.fixed
      · have hset : (fixedPrimeFinset (a :: as)).erase a.p = fixedPrimeFinset as := by
          have h1 : fixedPrimeFinset (a :: as) = fixedPrimeFinset as := by
            simp [fixedPrimeFinset, hf]
          rw [h1, Finset.erase_eq_of_notMem ha_not]
        rw [hset]
        exact fixedProdOf_eq_prod has
      · have hset : (fixedPrimeFinset (a :: as)).erase a.p = fixedPrimeFinset as := by
          have h1 : fixedPrimeFinset (a :: as) = insert a.p (fixedPrimeFinset as) := by
            simp [fixedPrimeFinset, hf, List.toFinset_cons]
          rw [h1, Finset.erase_insert ha_not]
        rw [hset]
        exact fixedProdOf_eq_prod has
    | succ i =>
      have hget' : getEntry? i as = some x := hget
      have hx_mem : x ∈ as := by
        rw [getEntry?_eq_getElem?] at hget'
        exact List.mem_of_getElem? hget'
      have hax_ne : a.p ≠ x.p := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨x, hx_mem, rfl⟩)
      unfold fixedProdExcluding
      cases hf : a.fixed
      · simp only [cond_false]
        have hset : (fixedPrimeFinset (a :: as)).erase x.p = (fixedPrimeFinset as).erase x.p := by
          simp [fixedPrimeFinset, hf]
        rw [hset]
        exact ih has hget'
      · simp only [cond_true, nat_mul_eq, nat_pow_eq]
        have hset : (fixedPrimeFinset (a :: as)).erase x.p =
            insert a.p ((fixedPrimeFinset as).erase x.p) := by
          have h1 : fixedPrimeFinset (a :: as) = insert a.p (fixedPrimeFinset as) := by
            simp [fixedPrimeFinset, hf, List.toFinset_cons]
          rw [h1, Finset.erase_insert_of_ne hax_ne]
        have ha_not' : a.p ∉ (fixedPrimeFinset as).erase x.p :=
          fun h => ha_not (Finset.mem_of_mem_erase h)
        rw [hset, Finset.prod_insert ha_not', (hv.2 a (List.mem_cons_self ..)).2.2 hf, ih has hget']

lemma fixedSigmaOf_eq_sigma {N : ℕ} {es : List Entry} (hv : ValidEntries N es) :
    fixedSigmaOf es = sigma (∏ p ∈ fixedPrimeFinset es, p ^ N.factorization p) := by
  induction es with
  | nil => simp [fixedSigmaOf, fixedPrimeFinset]; unfold sigma; decide
  | cons x xs ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have hxs : ValidEntries N xs := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have hx := hv.2 x (List.mem_cons_self ..)
    unfold fixedSigmaOf
    cases hf : x.fixed
    · simp only [cond_false]
      have hset : fixedPrimeFinset (x :: xs) = fixedPrimeFinset xs := by
        simp [fixedPrimeFinset, hf]
      rw [hset]
      exact ih hxs
    · simp only [cond_true, nat_mul_eq]
      have hset : fixedPrimeFinset (x :: xs) = insert x.p (fixedPrimeFinset xs) := by
        simp [fixedPrimeFinset, hf, List.toFinset_cons]
      have hx_not : x.p ∉ fixedPrimeFinset xs := by
        intro hmem
        have hsub := fixedPrimeFinset_subset_entries xs hmem
        rw [List.mem_toFinset] at hsub
        exact hnodup.1 hsub
      have hx_prime : x.p.Prime := Nat.prime_of_mem_primeFactors hx.1
      have hcop : Nat.Coprime (x.p ^ N.factorization x.p)
          (∏ p ∈ fixedPrimeFinset xs, p ^ N.factorization p) :=
        Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq =>
          Nat.Coprime.pow_right _ ((Nat.coprime_primes hx_prime
            (Nat.prime_of_mem_primeFactors (fixedPrimeFinset_subset hxs hq))).mpr
            (fun heq => hx_not (heq ▸ hq))))
      rw [hset, Finset.prod_insert hx_not]
      have hmul : sigma (x.p ^ N.factorization x.p * ∏ p ∈ fixedPrimeFinset xs, p ^ N.factorization p) =
          sigma (x.p ^ N.factorization x.p) * sigma (∏ p ∈ fixedPrimeFinset xs, p ^ N.factorization p) := by
        unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop
      rw [hmul, ← hx.2.2 hf, sigmaPP_eq_sigma hx_prime, ih hxs]

lemma fixedSigmaExcluding_eq_sigma {N idx : ℕ} {es : List Entry} {x : Entry}
    (hv : ValidEntries N es) (hget : getEntry? idx es = some x) :
    fixedSigmaExcluding idx es =
      sigma (∏ p ∈ (fixedPrimeFinset es).erase x.p, p ^ N.factorization p) := by
  induction es generalizing idx with
  | nil => simp [getEntry?] at hget
  | cons a as ih =>
    have hnodup := List.nodup_cons.mp hv.1
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not : a.p ∉ fixedPrimeFinset as := by
      intro hmem
      have hsub := fixedPrimeFinset_subset_entries as hmem
      rw [List.mem_toFinset] at hsub
      exact hnodup.1 hsub
    cases idx with
    | zero =>
      simp only [getEntry?, Option.some.injEq] at hget
      subst hget
      unfold fixedSigmaExcluding
      cases hf : a.fixed
      · have hset : (fixedPrimeFinset (a :: as)).erase a.p = fixedPrimeFinset as := by
          have h1 : fixedPrimeFinset (a :: as) = fixedPrimeFinset as := by
            simp [fixedPrimeFinset, hf]
          rw [h1, Finset.erase_eq_of_notMem ha_not]
        rw [hset]
        exact fixedSigmaOf_eq_sigma has
      · have hset : (fixedPrimeFinset (a :: as)).erase a.p = fixedPrimeFinset as := by
          have h1 : fixedPrimeFinset (a :: as) = insert a.p (fixedPrimeFinset as) := by
            simp [fixedPrimeFinset, hf, List.toFinset_cons]
          rw [h1, Finset.erase_insert ha_not]
        rw [hset]
        exact fixedSigmaOf_eq_sigma has
    | succ i =>
      have hget' : getEntry? i as = some x := hget
      have hx_mem : x ∈ as := by
        rw [getEntry?_eq_getElem?] at hget'
        exact List.mem_of_getElem? hget'
      have hax_ne : a.p ≠ x.p := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨x, hx_mem, rfl⟩)
      unfold fixedSigmaExcluding
      cases hf : a.fixed
      · simp only [cond_false]
        have hset : (fixedPrimeFinset (a :: as)).erase x.p = (fixedPrimeFinset as).erase x.p := by
          simp [fixedPrimeFinset, hf]
        rw [hset]
        exact ih has hget'
      · simp only [cond_true, nat_mul_eq]
        have hset : (fixedPrimeFinset (a :: as)).erase x.p =
            insert a.p ((fixedPrimeFinset as).erase x.p) := by
          have h1 : fixedPrimeFinset (a :: as) = insert a.p (fixedPrimeFinset as) := by
            simp [fixedPrimeFinset, hf, List.toFinset_cons]
          rw [h1, Finset.erase_insert_of_ne hax_ne]
        have ha_not' : a.p ∉ (fixedPrimeFinset as).erase x.p :=
          fun h => ha_not (Finset.mem_of_mem_erase h)
        have ha_valid := hv.2 a (List.mem_cons_self ..)
        have ha_prime : a.p.Prime := Nat.prime_of_mem_primeFactors ha_valid.1
        have hcop : Nat.Coprime (a.p ^ N.factorization a.p)
            (∏ p ∈ (fixedPrimeFinset as).erase x.p, p ^ N.factorization p) :=
          Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq =>
            Nat.Coprime.pow_right _ ((Nat.coprime_primes ha_prime
              (Nat.prime_of_mem_primeFactors
                (fixedPrimeFinset_subset has (Finset.mem_of_mem_erase hq)))).mpr
              (fun heq => ha_not' (heq ▸ hq))))
        rw [hset, Finset.prod_insert ha_not']
        have hmul : sigma (a.p ^ N.factorization a.p *
              ∏ p ∈ (fixedPrimeFinset as).erase x.p, p ^ N.factorization p) =
            sigma (a.p ^ N.factorization a.p) *
              sigma (∏ p ∈ (fixedPrimeFinset as).erase x.p, p ^ N.factorization p) := by
          unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop
        rw [hmul, ← ha_valid.2.2 hf, sigmaPP_eq_sigma ha_prime, ih has hget']

/-! ### Part 2: Soundness of `checkCofactorSqExceeds`, `checkOmegaCeilingEntries`, and `checkCofactorPowDvdEntries` -/

/-- Soundness of the pure-`Nat` quadratic cofactor-power check `checkCofactorSqExceeds`,
    backed by `qpn_cofactor_pow_sq_bound`. -/
@[ualbf_core_theorem]
theorem checkCofactorSqExceeds_sound {N p e B : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime)
    (h_exact : ExactValuation p e N) (hN_le : N ≤ B)
    (hcheck : checkCofactorSqExceeds p e B = true) :
    False := by
  unfold checkCofactorSqExceeds at hcheck
  simp only [nat_pow_eq, nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq,
    Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcheck
  obtain ⟨⟨he2, heven⟩, hge⟩ := hcheck
  set a := e / 2
  have ha1 : 1 ≤ a := by omega
  have he_eq : 2 * a = e := by omega
  have hexact' : ExactValuation p (2 * a) N := he_eq.symm ▸ h_exact
  have hsq := qpn_cofactor_pow_sq_bound h_qpn hp ha1 hexact'
  rw [he_eq] at hsq
  have hsq' : (2 * p ^ e - p) * (2 * p ^ e - p) < p * p + 8 * N := by
    simpa [pow_two] using hsq
  omega

/-- Soundness of the canonical prefix-aware `ω(N)` ceiling check `checkOmegaCeilingEntries`,
    backed by `qpn_prefix_upper_bound_le` (for `m ≥ 1`) and `qpn_omega_branch_close` (for `m = 0`). -/
@[ualbf_core_theorem]
theorem checkOmegaCeilingEntries_sound {N rem : ℕ} {es : List Entry}
    (h_qpn : IsQuasiperfect N) (hv : ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map Entry.p).toFinset).card ≤ rem)
    (hcheck : checkOmegaCeilingEntries es rem = true) :
    False := by
  unfold checkOmegaCeilingEntries at hcheck
  dsimp only at hcheck
  have hleN := validEntries_lDen_le_N h_qpn hv
  cases hm : Nat.blt 0 (remainingUnfixedCount es rem) with
  | true =>
    rw [hm, cond_true] at hcheck
    have hm1 : 1 ≤ remainingUnfixedCount es rem := Nat.blt_eq.mp hm
    have hceil : omegaUpperBoundAuxCore (remainingUnfixedCount es rem)
        (fixedProdOf es) (fixedSigmaOf es) ≤ lDenOf es :=
      Nat.ble_eq.mp hcheck
    rw [omegaUpperBoundAuxCore_eq, fixedProdOf_eq_prod hv, fixedSigmaOf_eq_sigma hv] at hceil
    have hlt := qpn_prefix_upper_bound_le h_qpn hm1 (fixedPrimeFinset_subset hv)
      (card_sdiff_fixedPrimeFinset_le hv hrem)
    omega
  | false =>
    rw [hm, cond_false] at hcheck
    have hceil : omegaUpperBound (es.length + rem) ≤ lDenOf es := by
      simpa [omegaUpperBound, nat_add_eq] using Nat.ble_eq.mp hcheck
    have hsub := validEntries_subset hv
    have hT_le : (es.map Entry.p).toFinset.card ≤ es.length := by
      simpa using List.toFinset_card_le (es.map Entry.p)
    have hcard : N.primeFactors.card ≤ es.length + rem := by
      have hsplit := Finset.card_sdiff_add_card_eq_card hsub
      omega
    exact qpn_omega_branch_close h_qpn hcard hleN hceil

/-- Soundness of the canonical generalized cofactor prime-power check `checkCofactorPowDvdEntries`,
    supporting both full-leaf divisibility (`qpn_cofactor_pow_dvd`) and partial-prefix quadratic
    bounds (`qpn_cofactor_pow_sq_bound` + `qpn_prefix_upper_bound_le`). -/
@[ualbf_core_theorem]
theorem checkCofactorPowDvdEntries_sound {N rem idx : ℕ} {es : List Entry}
    (h_qpn : IsQuasiperfect N) (hv : ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map Entry.p).toFinset).card ≤ rem)
    (hcheck : checkCofactorPowDvdEntries es rem idx = true) :
    False := by
  unfold checkCofactorPowDvdEntries at hcheck
  cases hget : getEntry? idx es with
  | none => rw [hget] at hcheck; cases hcheck
  | some x =>
    rw [hget] at hcheck
    rw [Bool.and_eq_true, Bool.or_eq_true] at hcheck
    obtain ⟨hx_fix, hbranch⟩ := hcheck
    have hget' : es[idx]? = some x := (getEntry?_eq_getElem? idx es) ▸ hget
    have hx_mem_list : x ∈ es := List.mem_of_getElem? hget'
    have hx_valid := hv.2 x hx_mem_list
    have hx_mem : x.p ∈ N.primeFactors := hx_valid.1
    have hx_prime : x.p.Prime := Nat.prime_of_mem_primeFactors hx_mem
    have hx_val : N.factorization x.p = x.e := hx_valid.2.2 hx_fix
    rcases hbranch with hfull | hquad
    · simp only [nat_pow_eq, nat_mod_eq, nat_div_eq, nat_add_eq, nat_sub_eq,
        Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq] at hfull
      obtain ⟨⟨hrem0, hfix_all⟩, ⟨⟨hsigP_pos, _⟩, hnot_dvd⟩⟩ := hfull
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn x.p
      have h2a_eq : 2 * (N.factorization x.p / 2) = x.e := by omega
      have hdvd := qpn_cofactor_pow_dvd h_qpn hx_mem
      dsimp only at hdvd
      rw [h2a_eq] at hdvd
      set T := (es.map Entry.p).toFinset
      have hsub := validEntries_subset hv
      have hdiff_emp : N.primeFactors \ T = ∅ := Finset.card_eq_zero.mp (by omega)
      have hsigN_eq : sigma N = lNumOf es := by
        have haux : ∀ (ys : List Entry), ValidEntries N ys →
            allFixed ys = true → prodSigma N (ys.map Entry.p).toFinset = lNumOf ys := by
          intro ys
          induction ys with
          | nil => intro _ _; simp [prodSigma, lNumOf]
          | cons a as ih =>
            intro hvy hfy
            simp only [allFixed, Bool.and_eq_true] at hfy
            have hnodup := List.nodup_cons.mp hvy.1
            have has : ValidEntries N as :=
              ⟨hnodup.2, fun z hz => hvy.2 z (List.mem_cons_of_mem _ hz)⟩
            have ha_not : a.p ∉ (as.map Entry.p).toFinset := by
              simpa [List.mem_toFinset] using hnodup.1
            have hset : ((a :: as).map Entry.p).toFinset = insert a.p (as.map Entry.p).toFinset := by
              simp [List.toFinset_cons]
            rw [hset, prodSigma, Finset.prod_insert ha_not]
            change sigma (a.p ^ (N.factorization a.p)) * prodSigma N (as.map Entry.p).toFinset =
              sigmaPP a.p a.e * lNumOf as
            rw [(hvy.2 a (List.mem_cons_self ..)).2.2 hfy.1,
              sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors (hvy.2 a (List.mem_cons_self ..)).1),
              ih has hfy.2]
        have h2 := sigma_split h_qpn.1.ne' hsub
        rw [hdiff_emp] at h2
        simp only [prodSigma, Finset.prod_empty, mul_one] at h2
        exact h2.trans (haux es hv hfix_all)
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
      have hsig_mul : lNumOf es = sigmaPP x.p x.e * sigma (N / x.p ^ x.e) := by
        rw [← hsigN_eq, sigmaPP_eq_sigma hx_prime]
        conv_lhs => rw [hN_eq]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop
      have hsig_r : lNumOf es / sigmaPP x.p x.e = sigma (N / x.p ^ x.e) := by
        rw [hsig_mul, Nat.mul_div_cancel_left _ hsigP_pos]
      rw [← hsig_r] at hdvd
      have hmod0 : (lNumOf es / sigmaPP x.p x.e + x.p - 1) % x.p ^ x.e = 0 :=
        Nat.mod_eq_zero_of_dvd hdvd
      rw [hmod0] at hnot_dvd
      exact Bool.noConfusion hnot_dvd
    · have hexact : ExactValuation x.p x.e N := by
        constructor
        · exact (hx_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
        · intro h
          have := (hx_prime.pow_dvd_iff_le_factorization h_qpn.1.ne').mp h
          omega
      set S' := (fixedPrimeFinset es).erase x.p
      have hS'_sub : S' ⊆ N.primeFactors :=
        Finset.Subset.trans (Finset.erase_subset x.p _) (fixedPrimeFinset_subset hv)
      have hcard_S' : (N.primeFactors \ S').card ≤ remainingUnfixedCount es rem + 1 := by
        have hFsub := fixedPrimeFinset_subset hv
        have hcardF := card_sdiff_fixedPrimeFinset_le hv hrem
        have hsplit1 := Finset.card_sdiff_add_card_eq_card hFsub
        have hsplit2 := Finset.card_sdiff_add_card_eq_card hS'_sub
        have hle_er : (fixedPrimeFinset es).card - 1 ≤ S'.card := by
          dsimp only [S']
          by_cases hm : x.p ∈ fixedPrimeFinset es
          · rw [Finset.card_erase_of_mem hm]
          · rw [Finset.erase_eq_of_notMem hm]; omega
        omega
      have hN_lt : N < omegaUpperBoundAuxCore (remainingUnfixedCount es rem + 1)
          (fixedProdExcluding idx es) (fixedSigmaExcluding idx es) := by
        rw [omegaUpperBoundAuxCore_eq, fixedProdExcluding_eq_prod hv hget,
          fixedSigmaExcluding_eq_sigma hv hget]
        exact qpn_prefix_upper_bound_le h_qpn (by omega) hS'_sub hcard_S'
      exact checkCofactorSqExceeds_sound h_qpn hx_prime hexact (Nat.le_of_lt hN_lt)
        (by simpa [nat_add_eq] using hquad)

end UALBF.QPN.ReflectiveCertSoundness
