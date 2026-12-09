import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import UALBF.Basic
import UALBF.QPN.BasicProperties
import UALBF.QPN.Valuation
import UALBF.QPN.AbundancyBound
import UALBF.Engine.SearchMonad
import UALBF.Engine.SieveSoundness
import UALBF.Engine.TouchardBridge
import UALBF.Engine.Bipartition
import UALBF.Certificate.Schema
import UALBF.Certificate.Checker

/-!
# UALBF Proof-Tree Certificate Soundness

Proves the global soundness theorem:
```lean
theorem checkCert_sound (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N
```

Every leaf refutation is backed strictly by existing proven Lean theorems:
- `targetBound`: `UALBF.Engine.ruleA_safe`
- `sieveMod8`: `UALBF.Engine.SieveSoundness.rust_sieve_soundness`
- `sieveMod3`: `UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_3`
- `sieveMod5`: `UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_5`
- `touchardMod24`: `UALBF.Engine.TouchardBridge.reachability_soundness`
- `prasadSunitha`: `UALBF.Engine.prasad_sunitha_component_bound_qpn`
- `eulerCeiling`: `UALBF.QPN.AbundancyBound.qpn_totient_bound`,
  `UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3`,
  `UALBF.QPN.AbundancyBound.qpn_totient_bound_unconditional`
- `coprime3Omega8`: `UALBF.Engine.coprime_3_component_bound_qpn`
- `div3Omega7`: `UALBF.Engine.baseline_component_bound_qpn`
- `mod8ExpBound`: `UALBF.QPN.Valuation.qpn_exp_mod8_3`, `UALBF.QPN.Valuation.qpn_exp_mod8_5`
- `suffixCongruence`: `UALBF.Engine.Bipartition.no_solution_no_qpn`
- `directCheck`: direct negation of `IsQuasiperfect` via `sigmaNat_eq_sigma`

Zero new axioms and zero `sorry`s are introduced.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.Valuation UALBF.QPN.AbundancyBound
open UALBF.Engine UALBF.Engine.SieveSoundness UALBF.Engine.TouchardBridge UALBF.Engine.Bipartition

/-! ## Arithmetic Helper Soundness Proofs -/

private lemma noDivisorFrom_sound (n d fuel : Nat)
    (h : noDivisorFrom n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2 _ _
    omega
  | succ fuel' ih =>
    unfold noDivisorFrom at h
    split at h
    · rename_i hgt
      intro k hk1 _ hk_sq _
      have hdd : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · split at h
      · simp at h
      · rename_i hle hmod
        intro k hk1 hk2 hk_sq hdvd
        by_cases hkeq : k = d
        · subst hkeq
          have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hmod
        · exact ih (d + 1) h k (by omega) (by omega) hk_sq hdvd

/-- Soundness of the computable trial-division primality test `isPrimeBool`. -/
theorem isPrimeBool_sound {n : Nat} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  split at h
  · simp at h
  · rename_i hge
    have hn2 : 2 ≤ n := by omega
    have hnodiv := noDivisorFrom_sound n 2 n h
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun m hm2 hmlt hm => ?_⟩
    rcases hm with ⟨q, hq⟩
    have hq_dvd : q ∣ n := ⟨m, by rw [hq, Nat.mul_comm]⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hq2 : 2 ≤ q := by
      by_contra hq1
      have : q = 1 := by omega
      rw [this, mul_one] at hq
      omega
    have hq_lt : q < n := by
      have : m * q = n := hq.symm
      nlinarith
    by_cases hmq : m ≤ q
    · have hm_sq : m * m ≤ n := by
        calc m * m ≤ m * q := Nat.mul_le_mul_left m hmq
          _ = n := hq.symm
      exact hnodiv m hm2 (by omega) hm_sq ⟨q, hq⟩
    · have hqm : q ≤ m := by omega
      have hq_sq : q * q ≤ n := by
        calc q * q ≤ q * m := Nat.mul_le_mul_left q hqm
          _ = m * q := Nat.mul_comm q m
          _ = n := hq.symm
      exact hnodiv q hq2 (by omega) hq_sq hq_dvd

/-- Completeness of `isPrimeBool` for prime inputs. -/
theorem isPrimeBool_complete {p : Nat} (hp : p.Prime) : isPrimeBool p = true := by
  unfold isPrimeBool
  have hp2 : ¬ (p < 2) := by have := hp.two_le; omega
  simp only [hp2, ↓reduceIte]
  suffices ∀ d fuel, 2 ≤ d → noDivisorFrom p d fuel = true from this 2 p (by omega)
  intro d fuel
  induction fuel generalizing d with
  | zero => intro _; rfl
  | succ fuel' ih =>
    intro hd2
    unfold noDivisorFrom
    split
    · rfl
    · rename_i hsq
      have hnot_dvd : ¬ (d ∣ p) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
        · omega
        · subst hdp
          have : d * d > d := by
            have := hp.two_le
            nlinarith
          omega
      have hmod : (p % d == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
      simp only [hmod, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega)

/-- Exactness of `sigmaPrimePow`: `sigmaPrimePow p k = sigma (p ^ k)` for prime `p`. -/
theorem sigmaPrimePow_eq_sigma {p : Nat} (hp : p.Prime) (k : Nat) :
    sigmaPrimePow p k = sigma (p ^ k) := by
  have hsum : sigma (p ^ k) = ∑ x ∈ Finset.range (k + 1), p ^ x := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  rw [hsum]
  induction k with
  | zero =>
    simp [sigmaPrimePow]
  | succ k' ih =>
    have ih' : sigmaPrimePow p k' = ∑ x ∈ Finset.range (k' + 1), p ^ x :=
      ih (by unfold sigma; exact Nat.sum_divisors_prime_pow hp)
    simp only [sigmaPrimePow, ih']
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero]
    rw [Finset.sum_mul]
    congr 1

private lemma sigmaNatAux_spec (n d acc : Nat) :
    sigmaNatAux n d acc = acc + ∑ x ∈ (Finset.Icc 1 d).filter (fun x => x ∣ n), x := by
  induction d generalizing acc with
  | zero =>
    simp [sigmaNatAux]
  | succ d' ih =>
    unfold sigmaNatAux
    rw [ih]
    have hIcc : Finset.Icc 1 (d' + 1) = insert (d' + 1) (Finset.Icc 1 d') := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : d' + 1 ∉ Finset.Icc 1 d' := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.filter_insert]
    by_cases hdvd : (d' + 1) ∣ n
    · have hmod : (n % (d' + 1) == 0) = true := by
        simp [Nat.mod_eq_zero_of_dvd hdvd]
      simp only [hmod, ↓reduceIte, hdvd]
      rw [Finset.sum_insert]
      · omega
      · simp [hnotmem]
    · have hmod : (n % (d' + 1) == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0
        exact hdvd (Nat.dvd_of_mod_eq_zero h0)
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, hdvd]

/-- Exactness of `sigmaNat`: `sigmaNat n = sigma n` for `n > 0`. -/
theorem sigmaNat_eq_sigma {n : Nat} (hn : 0 < n) : sigmaNat n = sigma n := by
  unfold sigmaNat sigma
  rw [sigmaNatAux_spec, Nat.zero_add]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hdvd⟩
    exact ⟨hdvd, Nat.ne_of_gt hn⟩
  · rintro ⟨hdvd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn, Nat.le_of_dvd hn hdvd⟩, hdvd⟩

/-! ## Branch Context Semantic Invariant -/

/-- Semantic invariant linking the checker's `BranchCtx` to a candidate integer `N`. -/
structure CtxHolds (ctx : BranchCtx) (N : Nat) : Prop where
  exact_valid : ∀ p e, (p, e) ∈ ctx.exactVals →
    p.Prime ∧ p % 2 = 1 ∧ 1 ≤ e ∧ ExactValuation p (2 * e) N
  exact_nodup : (ctx.exactVals.map Prod.fst).Nodup
  prefix_pos : 0 < ctx.prefixProd
  prefix_sq : ∃ a, ctx.prefixProd = a ^ 2
  prefix_dvd : ctx.prefixProd ∣ N
  prefix_coprime : ctx.prefixProd.Coprime (N / ctx.prefixProd)
  prefix_sigma : ctx.sigmaPrefix = sigma ctx.prefixProd
  prefix_prime_dvd : ∀ q, q.Prime → (q ∣ ctx.prefixProd ↔ ∃ e, (q, e) ∈ ctx.exactVals)
  excluded_not_dvd : ∀ p, p ∈ ctx.excluded → ¬ (p ∣ N)
  higher_valid : ∀ p k, (p, k) ∈ ctx.higherDivs →
    p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ N ∧ ¬ (p ∣ ctx.prefixProd)
  higher_nodup : (ctx.higherDivs.map Prod.fst).Nodup
  fixed_suffix : ∀ z, ctx.fixedSuffix = some z → N = ctx.prefixProd * (z * z)

private lemma ctxHolds_root (N : Nat) : CtxHolds BranchCtx.root N where
  exact_valid := by intro _ _ h; simp [BranchCtx.root] at h
  exact_nodup := by simp [BranchCtx.root]
  prefix_pos := by decide
  prefix_sq := ⟨1, by decide⟩
  prefix_dvd := one_dvd N
  prefix_coprime := Nat.coprime_one_left _
  prefix_sigma := by unfold BranchCtx.root sigma; decide
  prefix_prime_dvd := by
    intro q hq
    simp only [BranchCtx.root, List.not_mem_nil, exists_false, iff_false]
    exact hq.not_dvd_one
  excluded_not_dvd := by intro _ h; simp [BranchCtx.root] at h
  higher_valid := by intro _ _ h; simp [BranchCtx.root] at h
  higher_nodup := by simp [BranchCtx.root]
  fixed_suffix := by intro _ h; simp [BranchCtx.root] at h

private lemma higherDivProd_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => acc * pk.1 ^ pk.2) init = init * higherDivProd hs := by
  unfold higherDivProd
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons, Nat.one_mul]
    rw [ih (init * pk.1 ^ pk.2), ih (pk.1 ^ pk.2), Nat.mul_assoc]

private lemma higherDivProd_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivProd ((p, k) :: rest) = p ^ k * higherDivProd rest := by
  unfold higherDivProd
  simp only [List.foldl_cons, Nat.one_mul]
  exact higherDivProd_foldl_mul rest (p ^ k)

private lemma higherDivProd_coprime_prime {q : Nat} (hq : q.Prime) (hs : List (Nat × Nat))
    (hvalid : ∀ p k, (p, k) ∈ hs → p.Prime)
    (hnotmem : q ∉ hs.map Prod.fst) :
    q.Coprime (higherDivProd hs) := by
  induction hs with
  | nil =>
    unfold higherDivProd
    exact Nat.coprime_one_right q
  | cons pk rest ih =>
    rw [higherDivProd_cons]
    have hq_ne : q ≠ pk.1 := by
      intro heq
      apply hnotmem
      simp [heq]
    have hpk_prime : pk.1.Prime := hvalid pk.1 pk.2 (List.mem_cons_self ..)
    have hcop1 : q.Coprime (pk.1 ^ pk.2) :=
      Nat.Coprime.pow_right pk.2 ((Nat.coprime_primes hq hpk_prime).mpr hq_ne)
    have hcop2 : q.Coprime (higherDivProd rest) :=
      ih (fun p k hmem => hvalid p k (List.mem_cons_of_mem _ hmem))
         (fun hmem => hnotmem (List.mem_cons_of_mem _ hmem))
    exact Nat.Coprime.mul_right hcop1 hcop2

private lemma higherDivProd_dvd_and_coprime {ctx : BranchCtx} {N : Nat}
    (hctx : CtxHolds ctx N) :
    higherDivProd ctx.higherDivs ∣ N ∧ ctx.prefixProd.Coprime (higherDivProd ctx.higherDivs) := by
  suffices ∀ hs : List (Nat × Nat),
      (∀ p k, (p, k) ∈ hs → p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ N ∧ ¬ (p ∣ ctx.prefixProd)) →
      (hs.map Prod.fst).Nodup →
      higherDivProd hs ∣ N ∧ ctx.prefixProd.Coprime (higherDivProd hs) from
    this ctx.higherDivs hctx.higher_valid hctx.higher_nodup
  intro hs hvalid hnodup
  induction hs with
  | nil =>
    unfold higherDivProd
    exact ⟨one_dvd N, Nat.coprime_one_right _⟩
  | cons pk rest ih =>
    rw [higherDivProd_cons]
    rcases hvalid pk.1 pk.2 (List.mem_cons_self ..) with ⟨hp_prime, _, hp_dvd, hp_not_dvd⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_notmem, hrest_nodup⟩
    have hrest := ih (fun p k hm => hvalid p k (List.mem_cons_of_mem _ hm)) hrest_nodup
    have hcop_rest : (pk.1 ^ pk.2).Coprime (higherDivProd rest) := by
      apply Nat.Coprime.pow_left
      exact higherDivProd_coprime_prime hp_prime rest
        (fun p k hm => (hvalid p k (List.mem_cons_of_mem _ hm)).1) hp_notmem
    have hdvd_mul : pk.1 ^ pk.2 * higherDivProd rest ∣ N :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_rest hp_dvd hrest.1
    have hcop_pref : ctx.prefixProd.Coprime (pk.1 ^ pk.2) := by
      apply Nat.Coprime.pow_right
      exact (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd).symm
    exact ⟨hdvd_mul, Nat.Coprime.mul_right hcop_pref hrest.2⟩

private lemma forcedDiv_dvd {ctx : BranchCtx} {N : Nat} (hctx : CtxHolds ctx N) :
    ctx.forcedDiv ∣ N := by
  unfold BranchCtx.forcedDiv
  rcases higherDivProd_dvd_and_coprime hctx with ⟨hdvd_h, hcop⟩
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hctx.prefix_dvd hdvd_h

private lemma ctxHolds_withExcluded {ctx : BranchCtx} {N p : Nat}
    (hctx : CtxHolds ctx N) (hnotdvd : ¬ (p ∣ N)) :
    CtxHolds (ctx.withExcluded p) N where
  exact_valid := hctx.exact_valid
  exact_nodup := hctx.exact_nodup
  prefix_pos := hctx.prefix_pos
  prefix_sq := hctx.prefix_sq
  prefix_dvd := hctx.prefix_dvd
  prefix_coprime := hctx.prefix_coprime
  prefix_sigma := hctx.prefix_sigma
  prefix_prime_dvd := hctx.prefix_prime_dvd
  excluded_not_dvd := by
    intro q hq
    simp only [BranchCtx.withExcluded, List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact hnotdvd
    · exact hctx.excluded_not_dvd q hmem
  higher_valid := hctx.higher_valid
  higher_nodup := hctx.higher_nodup
  fixed_suffix := hctx.fixed_suffix

private lemma removeHigherPrime_mem {hs : List (Nat × Nat)} {p q k : Nat} :
    (q, k) ∈ removeHigherPrime hs p ↔ (q, k) ∈ hs ∧ q ≠ p := by
  simp [removeHigherPrime]

private lemma removeHigherPrime_nodup {hs : List (Nat × Nat)} {p : Nat}
    (hn : (hs.map Prod.fst).Nodup) :
    ((removeHigherPrime hs p).map Prod.fst).Nodup := by
  unfold removeHigherPrime
  induction hs with
  | nil => simp
  | cons pk rest ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨ab, hab, heq⟩
      rw [List.mem_filter] at hab
      exact hn.1 (List.mem_map.mpr ⟨ab, hab.1, heq⟩)
    · exact ih hn.2

private lemma ctxHolds_withHigher {ctx : BranchCtx} {N p e : Nat}
    (hctx : CtxHolds ctx N) (hp_prime : p.Prime)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_dvd : p ^ (2 * e + 2) ∣ N) :
    CtxHolds (ctx.withHigher p e) N where
  exact_valid := hctx.exact_valid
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
    simp only [BranchCtx.withHigher, setHigherDiv, List.mem_cons, removeHigherPrime_mem] at hmem
    rcases hmem with h_eq | ⟨h_old, _⟩
    · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
      refine ⟨hp_prime, by omega, hp_dvd, ?_⟩
      intro hdvd_pref
      rcases (hctx.prefix_prime_dvd q hp_prime).mp hdvd_pref with ⟨e', he'⟩
      have : ctx.hasExactPrime q = true := by
        unfold BranchCtx.hasExactPrime
        exact List.any_eq_true.mpr ⟨(q, e'), he', by simp⟩
      rw [this] at hp_not_exact
      exact Bool.noConfusion hp_not_exact
    · exact hctx.higher_valid q k h_old
  higher_nodup := by
    simp only [BranchCtx.withHigher, setHigherDiv, List.map_cons, List.nodup_cons]
    refine ⟨?_, removeHigherPrime_nodup hctx.higher_nodup⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨q, k⟩, hq, heq⟩
    simp only at heq
    subst heq
    exact (removeHigherPrime_mem.mp hq).2 rfl
  fixed_suffix := hctx.fixed_suffix

private lemma ctxHolds_withExact {ctx : BranchCtx} {N p e : Nat}
    (hctx : CtxHolds ctx N) (hp_prime : p.Prime) (hp_odd : p % 2 = 1) (he1 : 1 ≤ e)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hexact : ExactValuation p (2 * e) N) :
    CtxHolds (ctx.withExact p e) N := by
  have hp_not_dvd_pref : ¬ (p ∣ ctx.prefixProd) := by
    intro hdvd
    rcases (hctx.prefix_prime_dvd p hp_prime).mp hdvd with ⟨e', he'⟩
    have : ctx.hasExactPrime p = true := by
      unfold BranchCtx.hasExactPrime
      exact List.any_eq_true.mpr ⟨(p, e'), he', by simp⟩
    rw [this] at hp_not_exact
    exact Bool.noConfusion hp_not_exact
  have hcop_pref_pe : ctx.prefixProd.Coprime (p ^ (2 * e)) := by
    apply Nat.Coprime.pow_right
    exact (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_pref).symm
  have hnew_dvd : ctx.prefixProd * p ^ (2 * e) ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pref_pe hctx.prefix_dvd hexact.1
  have hpe_pos : 0 < p ^ (2 * e) := pow_pos hp_prime.pos (2 * e)
  have hnew_pos : 0 < ctx.prefixProd * p ^ (2 * e) := Nat.mul_pos hctx.prefix_pos hpe_pos
  have hnew_coprime : (ctx.prefixProd * p ^ (2 * e)).Coprime (N / (ctx.prefixProd * p ^ (2 * e))) := by
    apply Nat.Coprime.mul_left
    · have hdiv_dvd : N / (ctx.prefixProd * p ^ (2 * e)) ∣ N / ctx.prefixProd := by
        rcases hnew_dvd with ⟨m, hm⟩
        have h1 : N / (ctx.prefixProd * p ^ (2 * e)) = m := by
          rw [hm, Nat.mul_div_cancel_left _ hnew_pos]
        have h2 : N / ctx.prefixProd = p ^ (2 * e) * m := by
          rw [hm, Nat.mul_assoc, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [h1, h2]
        exact dvd_mul_left m (p ^ (2 * e))
      exact Nat.Coprime.coprime_dvd_right hdiv_dvd hctx.prefix_coprime
    · apply Nat.Coprime.pow_left
      rw [hp_prime.coprime_iff_not_dvd]
      intro hp_dvd_q
      rcases hnew_dvd with ⟨m, hm⟩
      have hm_eq : N / (ctx.prefixProd * p ^ (2 * e)) = m := by
        rw [hm, Nat.mul_div_cancel_left _ hnew_pos]
      rw [hm_eq] at hp_dvd_q
      rcases hp_dvd_q with ⟨r, hr⟩
      have hcontra : p ^ (2 * e + 1) ∣ N := by
        refine ⟨ctx.prefixProd * r, ?_⟩
        rw [hm, hr, pow_succ]
        ring
      exact hexact.2 hcontra
  refine
    { exact_valid := by
        intro q e' hmem
        simp only [BranchCtx.withExact, List.mem_cons] at hmem
        rcases hmem with h_eq | h_old
        · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
          exact ⟨hp_prime, hp_odd, he1, hexact⟩
        · exact hctx.exact_valid q e' h_old
      exact_nodup := by
        simp only [BranchCtx.withExact, List.map_cons, List.nodup_cons]
        refine ⟨?_, hctx.exact_nodup⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨q, e'⟩, hq, heq⟩
        simp only at heq
        subst heq
        have : ctx.hasExactPrime q = true := by
          unfold BranchCtx.hasExactPrime
          exact List.any_eq_true.mpr ⟨(q, e'), hq, by simp⟩
        rw [this] at hp_not_exact
        exact Bool.noConfusion hp_not_exact
      prefix_pos := hnew_pos
      prefix_sq := by
        rcases hctx.prefix_sq with ⟨a, ha⟩
        refine ⟨a * p ^ e, ?_⟩
        simp only [BranchCtx.withExact, ha]
        ring
      prefix_dvd := hnew_dvd
      prefix_coprime := hnew_coprime
      prefix_sigma := by
        simp only [BranchCtx.withExact]
        rw [hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime (2 * e)]
        unfold sigma
        exact (Nat.Coprime.sum_divisors_mul hcop_pref_pe).symm
      prefix_prime_dvd := by
        intro q hq
        simp only [BranchCtx.withExact, List.mem_cons]
        constructor
        · intro hdvd
          rcases hq.dvd_mul.mp hdvd with hdvd1 | hdvd2
          · rcases (hctx.prefix_prime_dvd q hq).mp hdvd1 with ⟨e', he'⟩
            exact ⟨e', Or.inr he'⟩
          · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow hdvd2)
            subst hqp
            exact ⟨e, Or.inl rfl⟩
        · rintro ⟨e', h_eq | h_old⟩
          · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
            exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
          · exact dvd_mul_of_dvd_left ((hctx.prefix_prime_dvd q hq).mpr ⟨e', h_old⟩) _
      excluded_not_dvd := hctx.excluded_not_dvd
      higher_valid := by
        intro q k hmem
        rcases removeHigherPrime_mem.mp hmem with ⟨h_old, hq_ne⟩
        rcases hctx.higher_valid q k h_old with ⟨hq_prime, hk1, hqk_dvd, hq_not_pref⟩
        refine ⟨hq_prime, hk1, hqk_dvd, ?_⟩
        intro hdvd_new
        rcases hq_prime.dvd_mul.mp hdvd_new with h1 | h2
        · exact hq_not_pref h1
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow h2)
          exact hq_ne hqp
      higher_nodup := removeHigherPrime_nodup hctx.higher_nodup
      fixed_suffix := by
        intro z hz
        simp [BranchCtx.withExact] at hz }

/-! ## Case-Split Exhaustiveness Lemmas -/

/-- For any odd perfect square `N` and prime `p`, either `¬ (p ∣ N)`,
    `ExactValuation p 2 N`, or `p^4 ∣ N`. -/
private lemma qpn_prime_power_trichotomy {N p : Nat}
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
private lemma qpn_prime_power_step {N p e : Nat}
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

/-! ## Leaf Soundness Theorem -/

private lemma zmod_mul_ne_neg_one_of_mod_ne_zero {a b m : Nat}
    (_hm : 0 < m) (h : (a * b + 1) % m ≠ 0) :
    (a : ZMod m) * (b : ZMod m) ≠ -1 := by
  intro heq
  have h0 : ((a * b + 1 : Nat) : ZMod m) = 0 := by
    push_cast
    rw [heq]
    ring
  have hdvd : m ∣ (a * b + 1) := (ZMod.natCast_eq_zero_iff (a * b + 1) m).mp h0
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- Soundness of every accepted leaf refutation rule. -/
theorem checkLeaf_sound {reason : LeafReason} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf reason ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  cases reason with
  | targetBound =>
    simp only [checkLeaf, decide_eq_true_eq] at hleaf
    let s : SearchState :=
      { n_l := ctx.forcedDiv, s_l := 0, last_idx := 0, factors := #[],
        sigma_factors := #[], sigma_factors_u64 := #[], active_mask := #[], sigma_mod24 := 0 }
    have hgt : bound < N := ruleA_safe s bound N hleaf (forcedDiv_dvd hctx) h_qpn.1
    omega
  | sieveMod8 p e q =>
    simp only [checkLeaf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hhas, hq_prime_b⟩, hq_ne2⟩, hq_mod⟩, hdiv_mod⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
    have hq_dvd : q ∣ sigma (p' ^ (2 * e')) := by
      rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
      exact Nat.dvd_of_mod_eq_zero hdiv_mod
    exact rust_sieve_soundness h_qpn hp_prime hq_prime hq_ne2 hq_mod hq_dvd hexact
  | sieveMod3 p e =>
    simp only [checkLeaf, Bool.and_eq_true, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨hhas, hdiv3⟩, hmod3⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have h3_dvd_N : 3 ∣ N := by
      unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv3
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv3
      rcases hdiv3 with ⟨⟨p3, e3⟩, hm3, rfl⟩ | ⟨⟨p3, k3⟩, hm3, rfl⟩
      · rcases hctx.exact_valid 3 e3 hm3 with ⟨_, _, he3, hex3⟩
        exact dvd_trans (dvd_pow_self 3 (by omega)) hex3.1
      · rcases hctx.higher_valid 3 k3 hm3 with ⟨_, hk3, hd3, _⟩
        exact dvd_trans (dvd_pow_self 3 (by omega)) hd3
    have hN_mod3 : N % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd_N
    have hbad : sigma (p' ^ (2 * e')) % 3 = 0 := by
      rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
      exact hmod3
    exact rust_sieve_soundness_mod_3 h_qpn hN_mod3 hp_prime hbad hexact
  | sieveMod5 p e =>
    simp only [checkLeaf, Bool.and_eq_true, beq_iff_eq] at hleaf
    rcases hleaf with ⟨hhas, hmod5⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have hbad : sigma (p' ^ (2 * e')) % 5 = 0 := by
      rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
      exact hmod5
    exact rust_sieve_soundness_mod_5 h_qpn hp_prime hbad hexact
  | touchardMod24 =>
    have hreach := reachability_soundness h_qpn
    have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
      (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
      rw [hctx.prefix_sigma]
      conv_lhs => rw [hN_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
    unfold checkLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hleaf
      let r := sigma (N / ctx.prefixProd) % 24
      have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
      have hbad := hleaf r hr_lt
      have hmod_eq : sigma N % 24 = (ctx.sigmaPrefix * r) % 24 := by
        rw [hsigma_mul, Nat.mul_mod]
        simp [r]
      rw [hmod_eq] at hreach
      rcases hreach with h3 | h19
      · exact hbad.1 h3
      · exact hbad.2 h19
    | some z =>
      rw [hfs] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      rw [hdiv_eq] at hsigma_mul
      by_cases hz1 : z = 1
      · subst hz1
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [hsigma_mul] at hreach
        rcases hreach with h3 | h19
        · exact hleaf.1 h3
        · exact hleaf.2 h19
      · have hz_beq : (z == 1) = false := by simp [hz1]
        simp only [hz_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
        rcases hreach with h3 | h19
        · exact hleaf.1 h3
        · exact hleaf.2 h19
  | prasadSunitha primeLimit components =>
    simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨⟨⟨⟨hex3, hex5⟩, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
    have hnot3 : ¬ (3 ∣ N) := by
      rw [List.any_eq_true] at hex3
      rcases hex3 with ⟨p, hpmem, hp3⟩
      simp only [beq_iff_eq] at hp3
      subst hp3
      exact hctx.excluded_not_dvd 3 hpmem
    have hnot5 : ¬ (5 ∣ N) := by
      rw [List.any_eq_true] at hex5
      rcases hex5 with ⟨p, hpmem, hp5⟩
      simp only [beq_iff_eq] at hp5
      subst hp5
      exact hctx.excluded_not_dvd 5 hpmem
    have hcop15 : N.gcd 15 = 1 := by
      have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
      have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
      have h15 : Nat.Coprime 15 N := Nat.Coprime.mul_left hcop3 hcop5
      exact h15.symm.gcd_eq_one
    have hsub : N.primeFactors ⊆ components.toFinset := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hq with ⟨hq_prime, hq_dvd, _⟩
      rw [List.mem_toFinset]
      by_cases hq_pref : q ∣ ctx.prefixProd
      · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
        rw [List.all_eq_true] at hex_in
        have hmem_c := hex_in (q, e) he
        rw [List.any_eq_true] at hmem_c
        rcases hmem_c with ⟨c, hcmem, hcq⟩
        simp only [beq_iff_eq] at hcq
        subst hcq
        exact hcmem
      · have hq_odd : q % 2 = 1 := by
          rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
          have hq_ne2 : q ≠ 2 := by
            intro h2
            subst h2
            rcases hodd with ⟨k, hk⟩
            rcases hq_dvd with ⟨j, hj⟩
            omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
          cases h : ctx.excluded.any (fun p => p == q)
          · rfl
          · exfalso
            rw [List.any_eq_true] at h
            rcases h with ⟨p, hpmem, hpq⟩
            simp only [beq_iff_eq] at hpq
            subst hpq
            exact hctx.excluded_not_dvd p hpmem hq_dvd
        have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
          rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
          have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
          have hq2_dvd_N : q ^ 2 ∣ N := by
            rcases hq_dvd_m with ⟨r, hr⟩
            exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
          have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
            Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
          have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
            (Nat.mul_div_cancel' hctx.prefix_dvd).symm
          rw [hN_eq] at hq2_dvd_N
          exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
        have hNR_pos : 0 < N / ctx.prefixProd := by
          have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
            (Nat.mul_div_cancel' hctx.prefix_dvd).symm
          have hpos := h_qpn.1
          rw [hN_eq] at hpos
          exact Nat.pos_of_mul_pos_left hpos
        have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
          have h1 : q * q ≤ N / ctx.prefixProd := by
            have := Nat.le_of_dvd hNR_pos hq_sq_dvd
            simpa [sq] using this
          have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd :=
            Nat.div_le_div_right hN_le
          omega
        have hq_le_lim : q ≤ primeLimit := by
          by_contra hgt
          have h1 : primeLimit + 1 ≤ q := by omega
          have h2 : (primeLimit + 1) * (primeLimit + 1) ≤ q * q := Nat.mul_le_mul h1 h1
          omega
        unfold allUnexcludedOddPrimesIn at hall_odd
        rw [List.all_eq_true] at hall_odd
        have hmem_c := hall_odd q (List.mem_range.mpr (by omega))
        simp only [isPrimeBool_complete hq_prime, hq_odd, beq_self_eq_true, hq_not_ex,
          Bool.not_false, Bool.and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hmem_c
        rcases hmem_c with ⟨c, hcmem, rfl⟩
        exact hcmem
    have hps := prasad_sunitha_component_bound_qpn h_qpn hcop15 hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | eulerCeiling =>
    unfold checkLeaf at hleaf
    simp only [decide_eq_true_eq] at hleaf
    have hN_gt1 : N > 1 := by
      by_contra hle
      have hp_cases : N = 0 ∨ N = 1 := by omega
      rcases hp_cases with rfl | rfl
      · have h_eq : sigma 0 = 2 * 0 + 1 := h_qpn.2; revert h_eq; decide
      · have h_eq : sigma 1 = 2 * 1 + 1 := h_qpn.2; revert h_eq; decide
    have hps_nodup : ctx.assignedPrimes.Nodup := by
      unfold BranchCtx.assignedPrimes
      rw [List.nodup_append]
      refine ⟨hctx.exact_nodup, hctx.higher_nodup, ?_⟩
      intro p hp_ex q hq_hi h_eq
      subst h_eq
      rw [List.mem_map] at hp_ex hq_hi
      rcases hp_ex with ⟨⟨p1, e1⟩, hm1, rfl⟩
      rcases hq_hi with ⟨⟨p2, k2⟩, hm2, hp_eq⟩
      simp only at hp_eq
      subst hp_eq
      rcases hctx.higher_valid p2 k2 hm2 with ⟨hp_prime, _, _, hnot_pref⟩
      exact hnot_pref ((hctx.prefix_prime_dvd p2 hp_prime).mpr ⟨e1, hm1⟩)
    have hps_sub : ctx.assignedPrimes.toFinset ⊆ N.primeFactors := by
      intro p hp
      rw [List.mem_toFinset] at hp
      unfold BranchCtx.assignedPrimes at hp
      rw [List.mem_append, List.mem_map, List.mem_map] at hp
      rcases hp with ⟨⟨p1, e1⟩, hm1, rfl⟩ | ⟨⟨p2, k2⟩, hm2, rfl⟩
      · rcases hctx.exact_valid p1 e1 hm1 with ⟨hp_prime, _, he1, hexact⟩
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p1 (by omega)) hexact.1, Nat.ne_of_gt h_qpn.1⟩
      · rcases hctx.higher_valid p2 k2 hm2 with ⟨hp_prime, hk2, hdvd, _⟩
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (dvd_pow_self p2 (by omega)) hdvd, Nat.ne_of_gt h_qpn.1⟩
    have hnum_fold : ∀ (l : List Nat) (init : Nat),
        l.foldl (fun acc p => acc * p) init = init * l.prod := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons, List.prod_cons]
        rw [ih (init * a), Nat.mul_assoc]
    have hden_fold : ∀ (l : List Nat) (init : Nat),
        l.foldl (fun acc p => acc * (p - 1)) init = init * (l.map (fun p => p - 1)).prod := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih (init * (a - 1)), Nat.mul_assoc]
    have hmap_prod : ∀ (f : Nat → Nat) (l : List Nat),
        l.Nodup → (l.map f).prod = ∏ p ∈ l.toFinset, f p := by
      intro f l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
        rw [Finset.prod_insert (by simp [hnd.1]), ih hnd.2]
    have hnum_q : (eulerProdNum ctx.assignedPrimes : ℚ) =
        ∏ p ∈ ctx.assignedPrimes.toFinset, (p : ℚ) := by
      unfold eulerProdNum
      rw [hnum_fold, Nat.one_mul]
      have h_nat : ctx.assignedPrimes.prod = ∏ p ∈ ctx.assignedPrimes.toFinset, p := by
        have h := hmap_prod id ctx.assignedPrimes hps_nodup
        simpa using h
      rw [h_nat, Nat.cast_prod]
    have hden_q : (eulerProdDen ctx.assignedPrimes : ℚ) =
        ∏ p ∈ ctx.assignedPrimes.toFinset, ((p : ℚ) - 1) := by
      unfold eulerProdDen
      rw [hden_fold, Nat.one_mul, hmap_prod (fun p => p - 1) ctx.assignedPrimes hps_nodup,
        Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge1 : 1 ≤ p := by have := (Nat.mem_primeFactors.mp (hps_sub hp)).1.two_le; omega
      rw [Nat.cast_sub hp_ge1, Nat.cast_one]
    have hden_pos : (0 : ℚ) < (eulerProdDen ctx.assignedPrimes : ℚ) := by
      rw [hden_q]
      apply Finset.prod_pos
      intro p hp
      have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp (hps_sub hp)).1.two_le
      linarith
    have hratio_eq :
        (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) =
        ∏ p ∈ ctx.assignedPrimes.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
      rw [hnum_q, hden_q, Finset.prod_div_distrib]
    have h_mono :
        (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) ≤
        (N : ℚ) / (N.totient : ℚ) := by
      rw [hratio_eq]
      exact prefix_euler_prod_le_totient_ratio hN_gt1 hps_sub
    have h_ceil :
        (N : ℚ) / (N.totient : ℚ) <
        ((ctx.eulerCeilingRat.1 : ℚ) / (ctx.eulerCeilingRat.2 : ℚ)) ∧
        (0 : ℚ) < (ctx.eulerCeilingRat.2 : ℚ) := by
      unfold BranchCtx.eulerCeilingRat
      split
      · rename_i hex35
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hex35
        rcases hex35 with ⟨⟨p3, hm3, rfl⟩, ⟨p5, hm5, rfl⟩⟩
        have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
        have hnot5 : ¬ (5 ∣ N) := hctx.excluded_not_dvd 5 hm5
        have hcop15 : N.gcd 15 = 1 := by
          have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
          have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
          exact (Nat.Coprime.mul_left hcop3 hcop5).symm.gcd_eq_one
        exact ⟨qpn_totient_bound h_qpn hcop15, by norm_num [UALBF.Manifest.EULER_CEILING_DEN]⟩
      · split
        · rename_i hex3
          rw [List.any_eq_true] at hex3
          rcases hex3 with ⟨p3, hm3, hp3⟩
          simp only [beq_iff_eq] at hp3
          subst hp3
          have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 hm3
          have hcop3 : N.gcd 3 = 1 :=
            ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
          exact ⟨qpn_totient_bound_coprime_3 h_qpn hcop3,
            by norm_num [UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN]⟩
        · exact ⟨qpn_totient_bound_unconditional h_qpn,
            by norm_num [UALBF.Manifest.EULER_CEILING_DIV_3_DEN]⟩
    have h_lt : (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) <
        (ctx.eulerCeilingRat.1 : ℚ) / (ctx.eulerCeilingRat.2 : ℚ) :=
      lt_of_le_of_lt h_mono h_ceil.1
    rw [div_lt_div_iff₀ hden_pos h_ceil.2] at h_lt
    have h_ge_q : ((eulerProdDen ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.1 : ℚ)) ≤
        ((eulerProdNum ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.2 : ℚ)) := by
      exact_mod_cast hleaf
    linarith
  | coprime3Omega8 primeLimit components =>
    simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hex3, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
    have hnot3 : ¬ (3 ∣ N) := by
      rw [List.any_eq_true] at hex3
      rcases hex3 with ⟨p, hpmem, hp3⟩
      simp only [beq_iff_eq] at hp3
      subst hp3
      exact hctx.excluded_not_dvd 3 hpmem
    have hcop3 : N.gcd 3 = 1 :=
      ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
    have hsub : N.primeFactors ⊆ components.toFinset := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hq with ⟨hq_prime, hq_dvd, _⟩
      rw [List.mem_toFinset]
      by_cases hq_pref : q ∣ ctx.prefixProd
      · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
        rw [List.all_eq_true] at hex_in
        have hmem_c := hex_in (q, e) he
        rw [List.any_eq_true] at hmem_c
        rcases hmem_c with ⟨c, hcmem, hcq⟩
        simp only [beq_iff_eq] at hcq
        subst hcq
        exact hcmem
      · have hq_odd : q % 2 = 1 := by
          rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
          have hq_ne2 : q ≠ 2 := by
            intro h2; subst h2
            rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
          cases h : ctx.excluded.any (fun p => p == q)
          · rfl
          · exfalso
            rw [List.any_eq_true] at h
            rcases h with ⟨p, hpmem, hpq⟩
            simp only [beq_iff_eq] at hpq; subst hpq
            exact hctx.excluded_not_dvd p hpmem hq_dvd
        have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
          rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
          have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
          have hq2_dvd_N : q ^ 2 ∣ N := by
            rcases hq_dvd_m with ⟨r, hr⟩
            exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
          have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
            Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
          have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
            (Nat.mul_div_cancel' hctx.prefix_dvd).symm
          rw [hN_eq] at hq2_dvd_N
          exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
        have hNR_pos : 0 < N / ctx.prefixProd := by
          have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
            (Nat.mul_div_cancel' hctx.prefix_dvd).symm
          have hpos := h_qpn.1; rw [hN_eq] at hpos
          exact Nat.pos_of_mul_pos_left hpos
        have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
          have h1 : q * q ≤ N / ctx.prefixProd := by
            have := Nat.le_of_dvd hNR_pos hq_sq_dvd; simpa [sq] using this
          have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd := Nat.div_le_div_right hN_le
          omega
        have hq_le_lim : q ≤ primeLimit := by
          by_contra hgt
          have h1 : primeLimit + 1 ≤ q := by omega
          have h2 : (primeLimit + 1) * (primeLimit + 1) ≤ q * q := Nat.mul_le_mul h1 h1
          omega
        unfold allUnexcludedOddPrimesIn at hall_odd
        rw [List.all_eq_true] at hall_odd
        have hmem_c := hall_odd q (List.mem_range.mpr (by omega))
        simp only [isPrimeBool_complete hq_prime, hq_odd, beq_self_eq_true, hq_not_ex,
          Bool.not_false, Bool.and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hmem_c
        rcases hmem_c with ⟨c, hcmem, rfl⟩
        exact hcmem
    have hps := coprime_3_component_bound_qpn h_qpn hcop3 hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | div3Omega7 primeLimit components =>
    simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨⟨⟨_, hplim⟩, hlen⟩, hex_in⟩, hall_odd⟩
    have hsub : N.primeFactors ⊆ components.toFinset := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hq with ⟨hq_prime, hq_dvd, _⟩
      rw [List.mem_toFinset]
      by_cases hq_pref : q ∣ ctx.prefixProd
      · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
        rw [List.all_eq_true] at hex_in
        have hmem_c := hex_in (q, e) he
        rw [List.any_eq_true] at hmem_c
        rcases hmem_c with ⟨c, hcmem, hcq⟩
        simp only [beq_iff_eq] at hcq
        subst hcq
        exact hcmem
      · have hq_odd : q % 2 = 1 := by
          rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
          have hq_ne2 : q ≠ 2 := by
            intro h2; subst h2
            rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_not_ex : ctx.excluded.any (fun p => p == q) = false := by
          cases h : ctx.excluded.any (fun p => p == q)
          · rfl
          · exfalso
            rw [List.any_eq_true] at h
            rcases h with ⟨p, hpmem, hpq⟩
            simp only [beq_iff_eq] at hpq; subst hpq
            exact hctx.excluded_not_dvd p hpmem hq_dvd
        have hq_sq_dvd : q ^ 2 ∣ N / ctx.prefixProd := by
          rcases qpn_is_odd_square h_qpn with ⟨_, m, hm⟩
          have hq_dvd_m : q ∣ m := hq_prime.dvd_of_dvd_pow (by rw [← hm]; exact hq_dvd)
          have hq2_dvd_N : q ^ 2 ∣ N := by
            rcases hq_dvd_m with ⟨r, hr⟩
            exact ⟨r ^ 2, by rw [hm, hr]; ring⟩
          have hcop_q_pref : (q ^ 2).Coprime ctx.prefixProd :=
            Nat.Coprime.pow_left 2 (hq_prime.coprime_iff_not_dvd.mpr hq_pref)
          have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
            (Nat.mul_div_cancel' hctx.prefix_dvd).symm
          rw [hN_eq] at hq2_dvd_N
          exact hcop_q_pref.dvd_of_dvd_mul_left hq2_dvd_N
        have hNR_pos : 0 < N / ctx.prefixProd := by
          have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
            (Nat.mul_div_cancel' hctx.prefix_dvd).symm
          have hpos := h_qpn.1; rw [hN_eq] at hpos
          exact Nat.pos_of_mul_pos_left hpos
        have hq_sq_le : q * q ≤ bound / ctx.prefixProd := by
          have h1 : q * q ≤ N / ctx.prefixProd := by
            have := Nat.le_of_dvd hNR_pos hq_sq_dvd; simpa [sq] using this
          have h2 : N / ctx.prefixProd ≤ bound / ctx.prefixProd := Nat.div_le_div_right hN_le
          omega
        have hq_le_lim : q ≤ primeLimit := by
          by_contra hgt
          have h1 : primeLimit + 1 ≤ q := by omega
          have h2 : (primeLimit + 1) * (primeLimit + 1) ≤ q * q := Nat.mul_le_mul h1 h1
          omega
        unfold allUnexcludedOddPrimesIn at hall_odd
        rw [List.all_eq_true] at hall_odd
        have hmem_c := hall_odd q (List.mem_range.mpr (by omega))
        simp only [isPrimeBool_complete hq_prime, hq_odd, beq_self_eq_true, hq_not_ex,
          Bool.not_false, Bool.and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hmem_c
        rcases hmem_c with ⟨c, hcmem, rfl⟩
        exact hcmem
    have hps := baseline_component_bound_qpn h_qpn hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | mod8ExpBound p e =>
    simp only [checkLeaf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hleaf
    rcases hleaf with ⟨hhas, hcond⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, he1, hexact⟩
    have hp_dvd : p' ∣ N := dvd_trans (dvd_pow_self p' (by omega)) hexact.1
    have hp_pf : p' ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, Nat.ne_of_gt h_qpn.1⟩
    have hfac_eq : N.factorization p' = 2 * e' := by
      have hge : 2 * e' ≤ N.factorization p' :=
        (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hexact.1
      have hlt : ¬ (2 * e' + 1 ≤ N.factorization p') := by
        intro hle
        exact hexact.2 ((hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
      omega
    rcases hcond with ⟨hmod3, hne4⟩ | ⟨⟨hmod5, hne0⟩, hne6⟩
    · have h4 := qpn_exp_mod8_3 h_qpn hp_pf hmod3
      rw [hfac_eq] at h4
      exact hne4 h4
    · have h8 := qpn_exp_mod8_5 h_qpn hp_pf hmod5
      rw [hfac_eq] at h8
      rcases h8 with h0 | h6
      · exact hne0 h0
      · exact hne6 h6
  | suffixCongruence =>
    unfold checkLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      simp at hleaf
    | some z =>
      rw [hfs] at hleaf
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hleaf
      rcases hleaf with ⟨hsp_pos, hmod_ne⟩
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hz_pos : 0 < z * z := by
        by_contra h0
        have : z * z = 0 := by omega
        rw [this, Nat.mul_zero] at hNz
        have := h_qpn.1
        omega
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      have hcop : ctx.prefixProd.Coprime (z * z) := by
        rw [← hdiv_eq]
        exact hctx.prefix_coprime
      let b : UALBF.Bipartition :=
        { N := N, N_L := ctx.prefixProd, N_R := z * z,
          h_mul := hNz, h_pos := ⟨hctx.prefix_pos, hz_pos⟩, h_coprime := hcop }
      have hne : (b.N_R : ZMod (sigma b.N_L)) * (2 * b.N_L : ZMod (sigma b.N_L)) ≠ -1 := by
        have hsp_eq : sigma b.N_L = ctx.sigmaPrefix := hctx.prefix_sigma.symm
        rw [hsp_eq]
        have hcast : (2 * b.N_L : ZMod ctx.sigmaPrefix) = ((2 * ctx.prefixProd : Nat) : ZMod ctx.sigmaPrefix) := by
          push_cast
          rfl
        rw [hcast]
        exact zmod_mul_ne_neg_one_of_mod_ne_zero hsp_pos hmod_ne
      exact no_solution_no_qpn b hne h_qpn
  | directCheck =>
    unfold checkLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      simp at hleaf
    | some z =>
      rw [hfs] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
        rw [hctx.prefix_sigma, ← hdiv_eq]
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        conv_lhs => rw [hN_eq]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
      by_cases hz1 : z = 1
      · subst hz1
        simp only [beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [← hsigma_mul, ← hNz] at hleaf
        exact hleaf h_qpn.2
      · have hz_beq : (z == 1) = false := by simp [hz1]
        simp only [hz_beq, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul, ← hNz] at hleaf
        exact hleaf h_qpn.2
  | unsound _ =>
    simp [checkLeaf] at hleaf

/-! ## Global Tree Soundness Theorem -/

private lemma checkChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx} {bound z : Nat}
    (hch : checkNode.checkChildren children ctx bound = true)
    (hz : z ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧ checkNode child (ctx.withFixedSuffix z) bound = true := by
  induction children with
  | nil => simp at hz
  | cons p rest ih =>
    rcases p with ⟨z', t⟩
    simp only [checkNode.checkChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · refine ⟨t, ?_, hch.1⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

/-- Structural soundness of `checkNode` for any valid `BranchCtx`. -/
theorem checkNode_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (hcheck : checkNode tree ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound hcheck hctx hN_le h_qpn
  | .splitPrimePower p e notDiv exact higher =>
    unfold checkNode at hcheck
    split at hcheck
    · simp at hcheck
    · rename_i hcond
      simp only [Bool.not_eq_true'] at hcond
      have hpre : isPrimeBool p = true ∧ p % 2 = 1 ∧ 1 ≤ e ∧
          ctx.hasExactPrime p = false ∧ ctx.excluded.any (fun q => q == p) = false := by
        by_contra hneg
        have hfalse : (isPrimeBool p && (p % 2 == 1) && decide (e ≥ 1) &&
            !ctx.hasExactPrime p && !ctx.excluded.any (fun q => q == p)) = false := by
          cases h1 : isPrimeBool p <;> cases h2 : (p % 2 == 1) <;>
            cases h3 : decide (e ≥ 1) <;> cases h4 : ctx.hasExactPrime p <;>
            cases h5 : ctx.excluded.any (fun q => q == p) <;> simp_all
        simp [hfalse] at hcond
      rcases hpre with ⟨hp_prime_b, hp_odd, he1, hp_not_exact, _⟩
      have hp_prime : p.Prime := isPrimeBool_sound hp_prime_b
      split at hcheck
      · rename_i heq1
        simp only [beq_iff_eq] at heq1
        subst heq1
        split at hcheck
        · simp at hcheck
        · simp only [Bool.and_eq_true] at hcheck
          rcases hcheck with ⟨⟨h_nd, h_ex⟩, h_hi⟩
          rcases qpn_prime_power_trichotomy h_qpn hp_prime with h1 | h2 | h3
          · exact checkNode_sound notDiv (ctx.withExcluded p) bound N h_nd
              (ctxHolds_withExcluded hctx h1) hN_le h_qpn
          · exact checkNode_sound exact (ctx.withExact p 1) bound N h_ex
              (ctxHolds_withExact hctx hp_prime hp_odd (by omega) hp_not_exact h2) hN_le h_qpn
          · exact checkNode_sound higher (ctx.withHigher p 1) bound N h_hi
              (ctxHolds_withHigher hctx hp_prime hp_not_exact h3) hN_le h_qpn
      · split at hcheck
        · simp at hcheck
        · rename_i hhas_hi
          have hhas_hi_true : ctx.hasHigherDiv p (2 * e) = true := by
            cases h : ctx.hasHigherDiv p (2 * e)
            · simp [h] at hhas_hi
            · rfl
          simp only [Bool.and_eq_true] at hcheck
          rcases hcheck with ⟨h_ex, h_hi⟩
          have hp2e_dvd : p ^ (2 * e) ∣ N := by
            unfold BranchCtx.hasHigherDiv at hhas_hi_true
            rw [List.any_eq_true] at hhas_hi_true
            rcases hhas_hi_true with ⟨⟨p', k'⟩, hmem, hpk⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hpk
            rcases hpk with ⟨hp_eq, hk_eq⟩
            rw [← hp_eq, ← hk_eq]
            exact (hctx.higher_valid p' k' hmem).2.2.1
          rcases qpn_prime_power_step h_qpn hp_prime hp2e_dvd with h_exact | h_higher
          · exact checkNode_sound exact (ctx.withExact p e) bound N h_ex
              (ctxHolds_withExact hctx hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
          · exact checkNode_sound higher (ctx.withHigher p e) bound N h_hi
              (ctxHolds_withHigher hctx hp_prime hp_not_exact h_higher) hN_le h_qpn
  | .splitBipartition zMax children =>
    unfold checkNode at hcheck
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
      have hz_exact : ctx.exactVals.all (fun pe => z % pe.1 != 0) = true := by
        rw [List.all_eq_true]
        intro ⟨p, e⟩ hmem
        simp only [bne_iff_ne]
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
      have hz_excl : ctx.excluded.all (fun p => z % p != 0) = true := by
        rw [List.all_eq_true]
        intro p hmem
        simp only [bne_iff_ne]
        intro hmod0
        have hp_dvd_z : p ∣ z := Nat.dvd_of_mod_eq_zero hmod0
        have hp_dvd_N : p ∣ N := by
          rw [hNz]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp_dvd_z z) _
        exact hctx.excluded_not_dvd p hmem hp_dvd_N
      have hz_adm : isAdmissibleSuffixRoot ctx z = true := by
        unfold isAdmissibleSuffixRoot
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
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
      have hz_in := hall_adm z (List.mem_range.mpr (by omega))
      simp only [hz_adm, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hz_in
      rcases hz_in with ⟨z', hz'mem, rfl⟩
      rcases checkChildren_mem hch_ok hz'mem with ⟨child, hsz, hchild_ok⟩
      have hctx_z : CtxHolds (ctx.withFixedSuffix z') N :=
        { hctx with
          fixed_suffix := by
            intro z0 hz0
            simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
            subst hz0
            exact hNz }
      exact checkNode_sound child (ctx.withFixedSuffix z') bound N hchild_ok hctx_z hN_le h_qpn
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega

/--
  Global Soundness Theorem for the UALBF Proof-Tree Certificate Checker.
  If `checkCert tree bound = true`, then no quasiperfect number `N ≤ bound` exists.
-/
theorem checkCert_sound (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  intro N hN_le h_qpn
  exact checkNode_sound tree BranchCtx.root bound N h (ctxHolds_root N) hN_le h_qpn

/-! ## Kernel Self-Tests (Positive & Negative) -/

/-- Positive kernel check: `N ≤ 100` ruled out by prime-power splits and sound leaves. -/
private def sampleValidTree100 : CertTree :=
  .splitPrimePower 3 1
    (.splitPrimePower 5 1
      (.leaf (.prasadSunitha 10 [7]))
      (.leaf (.sieveMod8 5 1 31))
      (.leaf .targetBound))
    (.splitBipartition 3 [(1, .leaf .touchardMod24)])
    (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.splitBipartition 1 [(1, .leaf .touchardMod24)])
      (.leaf .targetBound))

theorem sampleValidTree100_passes : checkCert sampleValidTree100 100 = true := by
  decide

theorem no_qpn_le_100 : ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkCert_sound sampleValidTree100 100 sampleValidTree100_passes

/-- Negative test: deleting a required suffix child branch causes rejection. -/
theorem negative_missing_child_rejected :
    checkCert (.splitBipartition 10 []) 100 = false := by
  decide

/-- Negative test: altering a prime witness (31 -> 29, which does not divide σ(25)=31) causes rejection. -/
theorem negative_altered_witness_rejected :
    checkCert (.splitPrimePower 5 1
      (.leaf .targetBound)
      (.leaf (.sieveMod8 5 1 29))
      (.leaf .targetBound)) 100 = false := by
  decide

/-- Negative test: emitting `cdg_forced_cascade` causes rejection. -/
theorem negative_cdg_forced_cascade_rejected :
    checkCert (.leaf (.unsound "cdg_forced_cascade")) 100 = false := by
  decide

/-- Negative test: emitting unverified `ruleB_pruning` causes rejection. -/
theorem negative_ruleB_pruning_rejected :
    checkCert (.leaf (.unsound "ruleB_pruning")) 100 = false := by
  decide

/-- Positive kernel test exercising `mod8ExpBound`, `coprime3Omega8`, and `div3Omega7`. -/
private def sampleNewRulesTree100 : CertTree :=
  .splitPrimePower 3 1
    (.leaf (.coprime3Omega8 10 [5, 7]))
    (.leaf (.mod8ExpBound 3 1))
    (.leaf (.div3Omega7 10 [3, 5, 7]))

theorem sampleNewRulesTree100_passes : checkCert sampleNewRulesTree100 100 = true := by
  decide

/-- Positive kernel test exercising `eulerCeiling` on `{3, 5, 7, 11}` (`3/2*5/4*7/6*11/10 = 77/32 = 2.40625 >= 20522/10000`). -/
theorem sampleEulerCeiling_passes :
    checkLeaf .eulerCeiling
      { exactVals := [(3, 2), (5, 3), (7, 2), (11, 2)] } 1000000000000 = true := by
  decide

/-- Negative kernel test: `eulerCeiling` rejects `{3, 5}` (`3/2 * 5/4 = 15/8 = 1.875 < 2.0522`). -/
theorem negative_eulerCeiling_rejected :
    checkLeaf .eulerCeiling
      { exactVals := [(3, 2), (5, 3)] } 1000000000000 = false := by
  decide

/-- Negative kernel test: `mod8ExpBound` rejects valid exponent `e = 2` (`2e = 4`) for `p = 3`. -/
theorem negative_mod8ExpBound_rejected :
    checkLeaf (.mod8ExpBound 3 2) { exactVals := [(3, 2)] } 1000 = false := by
  decide

end UALBF.Certificate.Soundness
