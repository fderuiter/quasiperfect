import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import UALBF.Basic
import UALBF.QPN.BasicProperties
import UALBF.QPN.Obstruction
import UALBF.QPN.PrasadSunitha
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
- `mod8ExpBound`: `UALBF.QPN.Valuation.qpn_exp_mod8_3`, `UALBF.QPN.Valuation.qpn_exp_mod8_5`,
  `UALBF.QPN.Valuation.qpn_exp_mod8_1`
- `suffixCongruence`: `UALBF.Engine.Bipartition.no_solution_no_qpn`
- `directCheck`: direct negation of `IsQuasiperfect` via `sigmaNat_eq_sigma`

Zero new axioms and zero `sorry`s are introduced.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.Valuation UALBF.QPN.AbundancyBound
open UALBF.Engine UALBF.Engine.SieveSoundness UALBF.Engine.TouchardBridge UALBF.Engine.Bipartition

/-! ## Core Pure-Init Normalization Helpers -/

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.beq_eq]
private lemma nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.ble_eq]
private lemma nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.blt_eq]
private lemma cond_eq_ite {α : Type*} (b : Bool) (t f : α) :
    cond b t f = if b = true then t else f := by
  cases b <;> rfl

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

/-! ## Arithmetic Helper Soundness Proofs -/

private lemma noDivRange_sound (n k d : Nat)
    (h : noDivRange n k d = true) :
    ∀ x, d ≤ x → x < d + 2 ^ k → x * x ≤ n → ¬ (x ∣ n) := by
  induction k generalizing d with
  | zero =>
    intro x hx1 hx2 hxsq hdvd
    have hxeq : x = d := by simp at hx2; omega
    subst hxeq
    unfold noDivRange at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq, nat_beq_eq_beq, nat_mod_eq] at h
    split at h
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      omega
    · have hmod : n % x = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod] at h
  | succ k' ih =>
    intro x hx1 hx2 hxsq hdvd
    unfold noDivRange at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      have hdd : d * d ≤ x * x := Nat.mul_le_mul hx1 hx1
      omega
    · rw [cond_eq_ite] at h
      split at h
      · rename_i hleft
        have hshift : Nat.add d (Nat.shiftLeft 1 k') = d + 2 ^ k' := by
          simp [Nat.shiftLeft_eq]
        rw [hshift] at h
        by_cases hmid : x < d + 2 ^ k'
        · exact ih d hleft x hx1 hmid hxsq hdvd
        · have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by ring
          exact ih (d + 2 ^ k') h x (by omega) (by omega) hxsq hdvd
      · simp at h

private lemma noDivRange_complete {p : Nat} (hp : p.Prime) (k d : Nat) (hd : 2 ≤ d) :
    noDivRange p k d = true := by
  induction k generalizing d with
  | zero =>
    unfold noDivRange
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq, nat_beq_eq_beq, nat_mod_eq]
    split
    · rfl
    · rename_i hge
      simp only [decide_eq_true_eq, not_lt] at hge
      have hnot_dvd : ¬ (d ∣ p) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
        · omega
        · subst hdp
          have := hp.two_le
          nlinarith
      have hmod : (p % d == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h0
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
      simp [hmod]
  | succ k' ih =>
    unfold noDivRange
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
    split
    · rfl
    · rw [cond_eq_ite]
      have h1 := ih d hd
      have h2 := ih (Nat.add d (Nat.shiftLeft 1 k')) (by rw [nat_add_eq]; omega)
      rw [h1, if_pos rfl]
      exact h2

private lemma noDivisorFrom_sound (n d fuel : Nat)
    (h : noDivisorFrom n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2 _ _
    omega
  | succ fuel' ih =>
    unfold noDivisorFrom at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hgt
      simp only [decide_eq_true_eq] at hgt
      intro k hk1 _ hk_sq _
      have hdd : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq] at h
      split at h
      · simp at h
      · rename_i hle hmod
        intro k hk1 hk2 hk_sq hdvd
        by_cases hkeq : k = d
        · subst hkeq
          have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hmod
        · exact ih (d + 1) h k (by omega) (by omega) hk_sq hdvd

/-- Soundness of the computable primality test `isPrimeBool`. -/
theorem isPrimeBool_sound {n : Nat} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  rw [cond_eq_ite, nat_blt_eq_decide] at h
  split at h
  · simp at h
  · rename_i hge
    simp only [decide_eq_true_eq, not_lt] at hge
    have hn2 : 2 ≤ n := by omega
    have hnodiv : ∀ k, 2 ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
      rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
      split at h
      · rename_i hlt
        simp only [decide_eq_true_eq] at hlt
        intro k hk2 hksq
        have hk_lt : k < 2 + 2 ^ 10 := by nlinarith
        exact noDivRange_sound n 10 2 h k hk2 hk_lt hksq
      · intro k hk2 hksq
        have hk_lt : k < 2 + n := by nlinarith
        exact noDivisorFrom_sound n 2 n h k hk2 hk_lt hksq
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
      exact hnodiv m hm2 hm_sq ⟨q, hq⟩
    · have hqm : q ≤ m := by omega
      have hq_sq : q * q ≤ n := by
        calc q * q ≤ q * m := Nat.mul_le_mul_left q hqm
          _ = m * q := Nat.mul_comm q m
          _ = n := hq.symm
      exact hnodiv q hq2 hq_sq hq_dvd

/-- Completeness of `isPrimeBool` for prime inputs. -/
theorem isPrimeBool_complete {p : Nat} (hp : p.Prime) : isPrimeBool p = true := by
  unfold isPrimeBool
  rw [cond_eq_ite, nat_blt_eq_decide]
  have hp2 : ¬ (p < 2) := by have := hp.two_le; omega
  simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
  split
  · exact noDivRange_complete hp 10 2 (by decide)
  · suffices ∀ d fuel, 2 ≤ d → noDivisorFrom p d fuel = true from this 2 p (by omega)
    intro d fuel
    induction fuel generalizing d with
    | zero => intro _; rfl
    | succ fuel' ih =>
      intro hd2
      unfold noDivisorFrom
      rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
      split
      · rfl
      · rename_i hsq
        simp only [decide_eq_true_eq, not_lt] at hsq
        have hnot_dvd : ¬ (d ∣ p) := by
          intro hdvd
          rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
          · omega
          · subst hdp
            have := hp.two_le
            nlinarith
        have hmod : (p % d == 0) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h0
          exact hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
        rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq]
        simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        exact ih (d + 1) (by omega)

private lemma sqrtUpperAux_spec (n fuel hi steps : Nat)
    (hhi : hi ≤ 2 ^ steps) :
    let res := sqrtUpperAux n fuel hi steps
    n < res.1 * res.1 ∧ res.1 ≤ 2 ^ res.2 := by
  induction fuel generalizing hi steps with
  | zero =>
    unfold sqrtUpperAux
    dsimp only
    rw [nat_add_eq]
    constructor
    · nlinarith
    · have hpow : n < 2 ^ n := Nat.lt_two_pow_self
      omega
  | succ fuel' ih =>
    unfold sqrtUpperAux
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
    split
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      exact ⟨hlt, hhi⟩
    · rw [nat_mul_eq, nat_add_eq]
      apply ih (hi * 2) (steps + 1)
      have hpow : 2 ^ (steps + 1) = 2 ^ steps * 2 := by ring
      omega

private lemma natSqrtStep_spec (n lo hi fuel : Nat)
    (hlo : lo * lo ≤ n) (hhi : n < hi * hi) (hlen : hi - lo ≤ 2 ^ fuel) :
    let r := natSqrtStep n lo hi fuel
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold natSqrtStep
    dsimp only
    have hhi_le : hi ≤ lo + 1 := by simp at hlen; omega
    refine ⟨hlo, ?_⟩
    have : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul hhi_le hhi_le
    omega
  | succ fuel' ih =>
    unfold natSqrtStep
    rw [cond_eq_ite, nat_ble_eq_decide, nat_add_eq]
    split
    · rename_i hle
      simp only [decide_eq_true_eq] at hle
      refine ⟨hlo, ?_⟩
      have : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul hle hle
      omega
    · rename_i hgt
      simp only [decide_eq_true_eq, not_le] at hgt
      dsimp only
      rw [cond_eq_ite, nat_ble_eq_decide, nat_mul_eq, nat_div_eq, nat_add_eq]
      have hpow : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by ring
      split
      · rename_i hmid_le
        simp only [decide_eq_true_eq] at hmid_le
        exact ih ((lo + hi) / 2) hi hmid_le hhi (by omega)
      · rename_i hmid_gt
        simp only [decide_eq_true_eq, not_le] at hmid_gt
        exact ih lo ((lo + hi) / 2) hlo hmid_gt (by omega)

/-- Exactness of pure-Init `natSqrt`: `natSqrt n = Nat.sqrt n` for all `n`. -/
theorem natSqrt_eq_sqrt (n : Nat) : natSqrt n = Nat.sqrt n := by
  unfold natSqrt
  rw [cond_eq_ite, nat_ble_eq_decide]
  split
  · rename_i hle
    simp only [decide_eq_true_eq] at hle
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> decide
  · rename_i hgt
    simp only [decide_eq_true_eq, not_le] at hgt
    have hup := sqrtUpperAux_spec n 256 2 1 (by decide)
    have hspec := natSqrtStep_spec n 1 (sqrtUpperAux n 256 2 1).1 (sqrtUpperAux n 256 2 1).2
      (by omega) hup.1 (by have := hup.2; omega)
    dsimp only
    exact Nat.eq_sqrt.mpr ⟨hspec.1, by omega⟩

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
    simp only [sigmaPrimePow, nat_add_eq, nat_mul_eq, ih']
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
    dsimp only
    rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, nat_add_eq]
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
  min_prime_le : ∀ q, q.Prime → q ∣ N → ¬ (q ∣ ctx.prefixProd) →
    (∀ k, (q, k) ∉ ctx.higherDivs) → ctx.minPrime ≤ q
  fixed_suffix : ∀ z, ctx.fixedSuffix = some z → N = ctx.prefixProd * (z * z)

private lemma ctxHolds_root {N : Nat} (hodd : Odd N) : CtxHolds BranchCtx.root N where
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
  min_prime_le := by
    intro q hq hqdvd _ _
    have hq2 : 2 ≤ q := hq.two_le
    have hq_ne2 : q ≠ 2 := by
      intro h2
      subst h2
      rcases hodd with ⟨k, hk⟩
      rcases hqdvd with ⟨j, hj⟩
      omega
    change 3 ≤ q
    omega
  fixed_suffix := by intro _ h; simp [BranchCtx.root] at h

private lemma higherDivProd_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc (Nat.pow pk.1 pk.2)) init = init * higherDivProd hs := by
  unfold higherDivProd
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init (Nat.pow pk.1 pk.2)), ih (Nat.mul 1 (Nat.pow pk.1 pk.2)),
      nat_mul_eq, nat_mul_eq, nat_pow_eq, Nat.one_mul, Nat.mul_assoc]

private lemma higherDivProd_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivProd ((p, k) :: rest) = p ^ k * higherDivProd rest := by
  unfold higherDivProd
  simp only [List.foldl_cons, nat_mul_eq, nat_pow_eq, Nat.one_mul]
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

private lemma odd_prime_of_dvd_odd {N q : Nat} (hodd : Odd N) (hq : q.Prime) (hdvd : q ∣ N) :
    q % 2 = 1 := by
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    rcases hodd with ⟨k, hk⟩
    rcases hdvd with ⟨j, hj⟩
    omega
  rcases hq.eq_two_or_odd with h2 | h1
  · exact absurd h2 hq_ne2
  · exact h1

private lemma advanceMinPrime_le {ctx : BranchCtx} {N p q : Nat}
    (hctx : CtxHolds ctx N) (hodd : Odd N)
    (hp_odd : p % 2 = 1) (hq_prime : q.Prime) (hq_dvd : q ∣ N) (hq_ne_p : q ≠ p)
    (hq_not_pref : ¬ (q ∣ ctx.prefixProd))
    (hq_not_hi : ∀ k, (q, k) ∉ ctx.higherDivs) :
    advanceMinPrime ctx p ≤ q := by
  have hq_ge : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd hq_not_pref hq_not_hi
  unfold advanceMinPrime
  rw [cond_eq_ite, nat_add_eq]
  split
  · rename_i hdec
    unfold allOddPrimesDecidedBelow at hdec
    rw [cond_eq_ite, nat_blt_eq_decide] at hdec
    split at hdec
    · simp at hdec
    · rename_i hle_p
      simp only [decide_eq_true_eq, not_lt] at hle_p
      have hq_odd : q % 2 = 1 := odd_prime_of_dvd_odd hodd hq_prime hq_dvd
      have hge_p : p ≤ q := by
        by_contra hlt
        have hd_lt : q - ctx.minPrime < p - ctx.minPrime := by omega
        rw [nat_sub_eq, List.all_eq_true] at hdec
        have hmem := hdec (q - ctx.minPrime) (List.mem_range.mpr hd_lt)
        have hq_eq : ctx.minPrime + (q - ctx.minPrime) = q := by omega
        simp only [nat_add_eq, cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, hq_eq,
          isPrimeBool_complete hq_prime, hq_odd, beq_self_eq_true,
          Bool.and_self, ↓reduceIte, Bool.or_eq_true] at hmem
        rcases hmem with (hex | hhi) | hexcl
        · unfold BranchCtx.hasExactPrime at hex
          rw [List.any_eq_true] at hex
          rcases hex with ⟨⟨q', e'⟩, hm, heq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at heq
          subst heq
          exact hq_not_pref ((hctx.prefix_prime_dvd q' hq_prime).mpr ⟨e', hm⟩)
        · unfold BranchCtx.hasAnyHigherPrime at hhi
          rw [List.any_eq_true] at hhi
          rcases hhi with ⟨⟨q', k'⟩, hm, heq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at heq
          subst heq
          exact hq_not_hi k' hm
        · rw [List.any_eq_true] at hexcl
          rcases hexcl with ⟨r, hm, heq⟩
          simp only [beq_iff_eq] at heq
          subst heq
          exact hctx.excluded_not_dvd r hm hq_dvd
      omega
  · exact hq_ge

private lemma ctxHolds_withExcluded {ctx : BranchCtx} {N p : Nat}
    (hctx : CtxHolds ctx N) (hodd : Odd N) (hp_odd : p % 2 = 1) (hnotdvd : ¬ (p ∣ N)) :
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
  min_prime_le := by
    intro q hq hqdvd hqnotpref hqnothi
    have hq_ne_p : q ≠ p := by
      intro h
      subst h
      exact hnotdvd hqdvd
    exact advanceMinPrime_le hctx hodd hp_odd hq hqdvd hq_ne_p hqnotpref hqnothi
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
    (hctx : CtxHolds ctx N) (hodd : Odd N) (hp_prime : p.Prime) (hp_odd : p % 2 = 1)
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
      refine ⟨hp_prime, by rw [nat_add_eq, nat_mul_eq]; omega, hp_dvd, ?_⟩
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
  min_prime_le := by
    intro q hq hqdvd hqnotpref hqnothi
    have hq_ne_p : q ≠ p := by
      intro h
      subst h
      exact hqnothi (2 * e + 2) (by simp [BranchCtx.withHigher, setHigherDiv])
    have hqnothi_old : ∀ k, (q, k) ∉ ctx.higherDivs := by
      intro k hmem
      exact hqnothi k (by simp [BranchCtx.withHigher, setHigherDiv, removeHigherPrime_mem, hmem, hq_ne_p])
    exact advanceMinPrime_le hctx hodd hp_odd hq hqdvd hq_ne_p hqnotpref hqnothi_old
  fixed_suffix := hctx.fixed_suffix

private lemma ctxHolds_withExact {ctx : BranchCtx} {N p e : Nat}
    (hctx : CtxHolds ctx N) (hodd : Odd N) (hp_prime : p.Prime) (hp_odd : p % 2 = 1) (he1 : 1 ≤ e)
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
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq, ha]
        ring
      prefix_dvd := hnew_dvd
      prefix_coprime := hnew_coprime
      prefix_sigma := by
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq]
        rw [hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime (2 * e)]
        unfold sigma
        exact (Nat.Coprime.sum_divisors_mul hcop_pref_pe).symm
      prefix_prime_dvd := by
        intro q hq
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq, List.mem_cons]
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
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq] at hdvd_new
        rcases hq_prime.dvd_mul.mp hdvd_new with h1 | h2
        · exact hq_not_pref h1
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow h2)
          exact hq_ne hqp
      higher_nodup := removeHigherPrime_nodup hctx.higher_nodup
      min_prime_le := by
        intro q hq hqdvd hqnotpref hqnothi
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq] at hqnotpref
        have hq_ne_p : q ≠ p := by
          intro h
          subst h
          exact hqnotpref (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
        have hqnotpref_old : ¬ (q ∣ ctx.prefixProd) := by
          intro h
          exact hqnotpref (dvd_mul_of_dvd_left h _)
        have hqnothi_old : ∀ k, (q, k) ∉ ctx.higherDivs := by
          intro k hmem
          exact hqnothi k (removeHigherPrime_mem.mpr ⟨hmem, hq_ne_p⟩)
        exact advanceMinPrime_le hctx hodd hp_odd hq hqdvd hq_ne_p hqnotpref_old hqnothi_old
      fixed_suffix := by
        intro z hz
        simp [BranchCtx.withExact] at hz }

/-! ## Asymptotic Abundancy Tail Bound & 1-to-2-Prime Terminal Lemmas -/

private lemma nextOdd_odd (n : Nat) : nextOdd n % 2 = 1 := by
  unfold nextOdd
  rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq]
  split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega

private lemma nextOdd_ge (n : Nat) : n ≤ nextOdd n := by
  unfold nextOdd
  rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq]
  split <;> omega

private lemma nextOdd_le_of_odd {n q : Nat} (hq_odd : q % 2 = 1) (hle : n ≤ q) :
    nextOdd n ≤ q := by
  unfold nextOdd
  rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq]
  split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega

private lemma list_sort_prod_eq_finset_prod (s : Finset Nat) (f : Nat → Nat) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ q ∈ s, f q := by
  change ((↑(s.sort (· ≤ ·)) : Multiset Nat).map f).prod = (s.val.map f).prod
  rw [Finset.sort_eq]

private lemma sigma_prime_pow_mul_pred_lt {p : Nat} (hp : p.Prime) (k : Nat) :
    sigma (p ^ k) * (p - 1) < p * p ^ k := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : sigma (p ^ k) = ∑ x ∈ Finset.range (k + 1), p ^ x := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  rw [hsum]
  have hgeom : (∑ x ∈ Finset.range (k + 1), p ^ x) * (p - 1) + 1 = p ^ (k + 1) := by
    clear hsum
    induction k with
    | zero =>
      simp
      omega
    | succ k' ih =>
      rw [Finset.sum_range_succ, Nat.add_mul]
      have hp_sub : p ^ (k' + 1) * (p - 1) + p ^ (k' + 1) = p ^ (k' + 1) * p := by
        calc p ^ (k' + 1) * (p - 1) + p ^ (k' + 1)
            = p ^ (k' + 1) * ((p - 1) + 1) := by ring
          _ = p ^ (k' + 1) * p := by rw [Nat.sub_add_cancel (by omega)]
      calc (∑ x ∈ Finset.range (k' + 1), p ^ x) * (p - 1) + p ^ (k' + 1) * (p - 1) + 1
          = ((∑ x ∈ Finset.range (k' + 1), p ^ x) * (p - 1) + 1) + p ^ (k' + 1) * (p - 1) := by ring
        _ = p ^ (k' + 1) + p ^ (k' + 1) * (p - 1) := by rw [ih]
        _ = p ^ (k' + 1) * (p - 1) + p ^ (k' + 1) := by ring
        _ = p ^ (k' + 1) * p := hp_sub
        _ = p ^ (k' + 1 + 1) := (pow_succ p (k' + 1)).symm
  rw [pow_succ, Nat.mul_comm (p ^ k) p] at hgeom
  omega

private lemma sigma_prime_pow_mul_pred_le {p : Nat} (hp : p.Prime) (k : Nat) :
    sigma (p ^ k) * (p - 1) ≤ p * p ^ k :=
  Nat.le_of_lt (sigma_prime_pow_mul_pred_lt hp k)

private lemma higherDivNum_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc pk.1) init = init * higherDivNum hs := by
  unfold higherDivNum
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init pk.1), ih (Nat.mul 1 pk.1),
      nat_mul_eq, nat_mul_eq, Nat.one_mul, Nat.mul_assoc]

private lemma higherDivNum_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivNum ((p, k) :: rest) = p * higherDivNum rest := by
  unfold higherDivNum
  simp only [List.foldl_cons, nat_mul_eq, Nat.one_mul]
  exact higherDivNum_foldl_mul rest p

private lemma higherDivDen_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc (Nat.sub pk.1 1)) init = init * higherDivDen hs := by
  unfold higherDivDen
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init (Nat.sub pk.1 1)), ih (Nat.mul 1 (Nat.sub pk.1 1)),
      nat_mul_eq, nat_mul_eq, nat_sub_eq, Nat.one_mul, Nat.mul_assoc]

private lemma higherDivDen_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivDen ((p, k) :: rest) = (p - 1) * higherDivDen rest := by
  unfold higherDivDen
  simp only [List.foldl_cons, nat_mul_eq, nat_sub_eq, Nat.one_mul]
  exact higherDivDen_foldl_mul rest (p - 1)

private lemma higherDivDen_pos (hs : List (Nat × Nat))
    (hvalid : ∀ p k, (p, k) ∈ hs → p.Prime) :
    0 < higherDivDen hs := by
  induction hs with
  | nil => unfold higherDivDen; decide
  | cons pk rest ih =>
    rw [higherDivDen_cons]
    have hp := hvalid pk.1 pk.2 (List.mem_cons_self ..)
    have hp2 := hp.two_le
    exact Nat.mul_pos (by omega) (ih (fun p k hm => hvalid p k (List.mem_cons_of_mem _ hm)))

private lemma not_prime_of_checkDiv6 {n d : Nat} (hd : 3 ≤ d) (h : checkDiv6 n d = true) :
    ¬ n.Prime := by
  unfold checkDiv6 at h
  simp only [cond_eq_ite, nat_add_eq, nat_mul_eq, nat_mod_eq, nat_blt_eq_decide, nat_beq_eq_beq,
    decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · exact Bool.noConfusion h
  · split at h
    · rename_i _ hm1
      intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm1) with h1 | hself <;> nlinarith
    · split at h
      · rename_i _ _ hm2
        intro hp
        rcases hp.eq_one_or_self_of_dvd (d + 2) (Nat.dvd_of_mod_eq_zero hm2) with h1 | hself <;> nlinarith
      · exact Bool.noConfusion h

private lemma not_prime_of_hasDivTree {n k d : Nat} (hd : 3 ≤ d) (h : hasDivTree n k d = true) :
    ¬ n.Prime := by
  induction k generalizing d with
  | zero => exact not_prime_of_checkDiv6 hd h
  | succ k ih =>
    unfold hasDivTree at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq, nat_blt_eq_decide, decide_eq_true_eq] at h
    split at h
    · exact Bool.noConfusion h
    · cases h1 : hasDivTree n k d
      · rw [h1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ih (by omega) h
      · exact ih hd h1

private lemma not_prime_of_isComposite {n : Nat} (h : isComposite n = true) : ¬ n.Prime := by
  unfold isComposite at h
  simp only [cond_eq_ite, nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq,
    nat_mul_eq, decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · rename_i h1; intro hp; have := hp.two_le; omega
  · split at h
    · exact Bool.noConfusion h
    · split at h
      · rename_i h1 h2 hm2
        intro hp
        rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm2) with h' | h' <;> omega
      · split at h
        · exact Bool.noConfusion h
        · split at h
          · rename_i _ _ _ _ hm3
            intro hp
            rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm3) with h' | h' <;> omega
          · cases hdt : hasDivTree n 7 5
            · rw [hdt] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              split at h
              · exact Bool.noConfusion h
              · intro hp
                have hpb := isPrimeBool_complete hp
                simp [hpb] at h
            · exact not_prime_of_hasDivTree (by omega) hdt

private lemma not_prime_of_isSmallCompWheel {n : Nat} (h : isSmallCompWheel n = true) :
    ¬ n.Prime := by
  unfold isSmallCompWheel at h
  simp only [cond_eq_ite, nat_ble_eq_decide, nat_beq_eq_beq, nat_mod_eq, decide_eq_true_eq,
    beq_iff_eq] at h
  split at h
  · exact Bool.noConfusion h
  · rename_i h13
    intro hp
    split at h
    · rename_i m7
      rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero m7) with h' | h' <;> omega
    · split at h
      · rename_i _ m11
        rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero m11) with h' | h' <;> omega
      · have m13 : n % 13 = 0 := beq_iff_eq.mp h
        rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero m13) with h' | h' <;> omega

private lemma memNat_iff {x : Nat} {l : List Nat} : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y ys ih =>
    unfold memNat
    simp only [cond_eq_ite, nat_beq_eq_beq, beq_iff_eq]
    by_cases h : x = y
    · subst h; simp
    · simp [h, ih]

private lemma checkCompOutside_sound {allowed : List Nat} :
    ∀ steps start, checkCompOutside allowed steps start = true →
      ∀ x, start ≤ x → x < start + steps → x.Prime → x ∈ allowed := by
  intro steps
  induction steps with
  | zero => intro start _ x h1 h2 _; omega
  | succ steps ih =>
    intro start hcheck x h1 h2 hxp
    unfold checkCompOutside at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    cases hmem : memNat start allowed
    · rw [hmem] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hcomp : isComposite start
      · rw [hcomp] at hcheck; simp at hcheck
      · rw [hcomp] at hcheck
        simp only [↓reduceIte] at hcheck
        by_cases hxeq : x = start
        · subst hxeq; exact absurd hxp (not_prime_of_isComposite hcomp)
        · exact ih (start + 1) hcheck x (by omega) (by omega) hxp
    · rw [hmem] at hcheck
      simp only [↓reduceIte] at hcheck
      by_cases hxeq : x = start
      · subst hxeq; exact memNat_iff.mp hmem
      · exact ih (start + 1) hcheck x (by omega) (by omega) hxp

private lemma isAbundantNat_sound {lNum lDen pMin : Nat}
    (h : isAbundantNat lNum lDen pMin = true) :
    2 * lDen < lNum ∧ lDen < (lNum - 2 * lDen) * pMin := by
  unfold isAbundantNat at h
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_true_eq] at h
  split at h
  · exact ⟨‹_›, decide_eq_true_eq.mp h⟩
  · exact Bool.noConfusion h

private lemma strictlyIncreasingInRange_sound {lo hi : Nat} {qs : List Nat}
    (h : strictlyIncreasingInRange lo hi qs = true) :
    qs.Nodup ∧ ∀ q ∈ qs, lo ≤ q ∧ q < hi := by
  induction qs generalizing lo with
  | nil => simp
  | cons q rest ih =>
    unfold strictlyIncreasingInRange at h
    simp only [Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide, nat_add_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨hlo, hhi⟩, hrest⟩
    rcases ih hrest with ⟨hnd, hall⟩
    refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro hm
      have := (hall q hm).1
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hlo, hhi⟩
      · have := hall x hx'
        omega

private lemma prodPredList_pos {qs : List Nat} (hqs : ∀ q ∈ qs, 2 ≤ q) :
    0 < prodPredList qs := by
  induction qs with
  | nil => simp [prodPredList]
  | cons q rest ih =>
    unfold prodPredList
    simp only [nat_mul_eq, nat_sub_eq]
    have hq := hqs q (List.mem_cons_self ..)
    exact Nat.mul_pos (by omega) (ih fun x hx => hqs x (List.mem_cons_of_mem _ hx))

private lemma prodSqList_eq_finset_prod {qs : List Nat} (hnd : qs.Nodup) :
    prodSqList qs = ∏ q ∈ qs.toFinset, (q * q) := by
  induction qs with
  | nil => simp [prodSqList]
  | cons q rest ih =>
    rw [List.nodup_cons] at hnd
    have hnot : q ∉ rest.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hnot]
    unfold prodSqList
    simp only [nat_mul_eq]
    rw [ih hnd.2]

private lemma prodList_eq_finset_prod {qs : List Nat} (hnd : qs.Nodup) :
    prodList qs = ∏ q ∈ qs.toFinset, q := by
  induction qs with
  | nil => simp [prodList]
  | cons q rest ih =>
    rw [List.nodup_cons] at hnd
    have hnot : q ∉ rest.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hnot]
    unfold prodList
    simp only [nat_mul_eq]
    rw [ih hnd.2]

private lemma prodPredList_eq_finset_prod {qs : List Nat} (hnd : qs.Nodup) :
    prodPredList qs = ∏ q ∈ qs.toFinset, (q - 1) := by
  induction qs with
  | nil => simp [prodPredList]
  | cons q rest ih =>
    rw [List.nodup_cons] at hnd
    have hnot : q ∉ rest.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hnot]
    unfold prodPredList
    simp only [nat_mul_eq, nat_sub_eq]
    rw [ih hnd.2]

private lemma sq_head_tail_bound (S : Finset Nat) (qs : List Nat) (T : Nat)
    (hnd : qs.Nodup)
    (hqs : ∀ q ∈ qs, q < T)
    (hhead : ∀ p ∈ S, p < T → p ∈ qs)
    (hcard : qs.length + 1 ≤ S.card) :
    prodSqList qs * (T * T) ≤ ∏ p ∈ S, (p * p) := by
  by_cases hT0 : T = 0
  · subst hT0; simp
  set Q := qs.toFinset
  set H := S.filter (fun p => p < T)
  set U := S.filter (fun p => ¬ (p < T))
  have hQ_card : Q.card = qs.length := List.toFinset_card_of_nodup hnd
  have hdisj : Disjoint H U := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : H ∪ U = S := Finset.filter_union_filter_not_eq _ S
  have hH_sub : H ⊆ Q := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpT⟩
    exact List.mem_toFinset.mpr (hhead p hpS hpT)
  have hS_card : S.card = H.card + U.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hQ_split : Q.card = H.card + (Q \ H).card := by
    rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hH_sub]
  have hU_ge : (Q \ H).card + 1 ≤ U.card := by omega
  have hS_prod : ∏ p ∈ S, (p * p) = (∏ p ∈ H, (p * p)) * (∏ p ∈ U, (p * p)) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hQ_prod : prodSqList qs = (∏ p ∈ H, (p * p)) * (∏ q ∈ Q \ H, (q * q)) := by
    rw [prodSqList_eq_finset_prod hnd, ← Finset.prod_sdiff hH_sub, Nat.mul_comm]
  have hQH_le : ∏ q ∈ Q \ H, (q * q) ≤ (T * T) ^ (Q \ H).card := by
    calc ∏ q ∈ Q \ H, (q * q)
        ≤ ∏ _q ∈ Q \ H, (T * T) := by
          apply Finset.prod_le_prod'
          intro q hq
          have hqQ : q ∈ qs := List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1
          have hle : q ≤ T := Nat.le_of_lt (hqs q hqQ)
          exact Nat.mul_le_mul hle hle
      _ = (T * T) ^ (Q \ H).card := Finset.prod_const _
  have hU_ge_pow : (T * T) ^ U.card ≤ ∏ p ∈ U, (p * p) := by
    calc (T * T) ^ U.card
        = ∏ _p ∈ U, (T * T) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ U, (p * p) := by
          apply Finset.prod_le_prod'
          intro p hp
          have hpT : T ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
          exact Nat.mul_le_mul hpT hpT
  have hT_pos : 1 ≤ T * T := Nat.mul_pos (by omega) (by omega)
  have hpow_le : (T * T) ^ ((Q \ H).card + 1) ≤ (T * T) ^ U.card :=
    Nat.pow_le_pow_right hT_pos hU_ge
  rw [hS_prod, hQ_prod, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc (∏ q ∈ Q \ H, (q * q)) * (T * T)
      ≤ (T * T) ^ (Q \ H).card * (T * T) := Nat.mul_le_mul_right _ hQH_le
    _ = (T * T) ^ ((Q \ H).card + 1) := by rw [pow_succ]
    _ ≤ (T * T) ^ U.card := hpow_le
    _ ≤ ∏ p ∈ U, (p * p) := hU_ge_pow

private lemma ratio_antitone {a b : Nat} (hb : 2 ≤ b) (hab : b ≤ a) :
    a * (b - 1) ≤ (a - 1) * b := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

private lemma nat_euler_head_tail_bound (S : Finset Nat) (qs : List Nat) (T : Nat)
    (hnd : qs.Nodup)
    (hT : 2 ≤ T)
    (_hS2 : ∀ p ∈ S, 2 ≤ p)
    (hhead : ∀ p ∈ S, p < T → p ∈ qs)
    (hqs : ∀ q ∈ qs, 2 ≤ q ∧ q < T)
    (hcard : S.card ≤ qs.length) :
    (∏ p ∈ S, p) * prodPredList qs ≤ (∏ p ∈ S, (p - 1)) * prodList qs := by
  set Q := qs.toFinset
  set H := S.filter (fun p => p < T)
  set U := S.filter (fun p => ¬ (p < T))
  have hQ_card : Q.card = qs.length := List.toFinset_card_of_nodup hnd
  have hdisj : Disjoint H U := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : H ∪ U = S := Finset.filter_union_filter_not_eq _ S
  have hH_sub : H ⊆ Q := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpT⟩
    exact List.mem_toFinset.mpr (hhead p hpS hpT)
  have hS_card : S.card = H.card + U.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hQ_split : Q.card = H.card + (Q \ H).card := by
    rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hH_sub]
  have hU_le : U.card ≤ (Q \ H).card := by omega
  have hU_ratio : (∏ p ∈ U, p) * (T - 1) ^ U.card ≤ (∏ p ∈ U, (p - 1)) * T ^ U.card := by
    rw [← Finset.prod_const (T - 1), ← Finset.prod_const T,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have hpT : T ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    exact ratio_antitone hT hpT
  have hQH_ratio : T ^ (Q \ H).card * (∏ q ∈ Q \ H, (q - 1)) ≤
      (T - 1) ^ (Q \ H).card * (∏ q ∈ Q \ H, q) := by
    rw [← Finset.prod_const T, ← Finset.prod_const (T - 1),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q hq
    have hqQ := hqs q (List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1)
    exact ratio_antitone hqQ.1 (Nat.le_of_lt hqQ.2)
  have hT_pow_ratio : T ^ U.card * (T - 1) ^ (Q \ H).card ≤
      (T - 1) ^ U.card * T ^ (Q \ H).card := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hU_le
    rw [hd, pow_add, pow_add]
    have h1 : (T - 1) ^ d ≤ T ^ d := Nat.pow_le_pow_left (by omega) d
    calc T ^ U.card * ((T - 1) ^ U.card * (T - 1) ^ d)
        = (T ^ U.card * (T - 1) ^ U.card) * (T - 1) ^ d := by ring
      _ ≤ (T ^ U.card * (T - 1) ^ U.card) * T ^ d := Nat.mul_le_mul_left _ h1
      _ = (T - 1) ^ U.card * (T ^ U.card * T ^ d) := by ring
  have hpos_T : 0 < T ^ (Q \ H).card * (T - 1) ^ U.card :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hUQ_ratio : (∏ p ∈ U, p) * (∏ q ∈ Q \ H, (q - 1)) ≤
      (∏ p ∈ U, (p - 1)) * (∏ q ∈ Q \ H, q) := by
    have hmul : (∏ p ∈ U, p) * (∏ q ∈ Q \ H, (q - 1)) * (T ^ (Q \ H).card * (T - 1) ^ U.card) ≤
        (∏ p ∈ U, (p - 1)) * (∏ q ∈ Q \ H, q) * (T ^ (Q \ H).card * (T - 1) ^ U.card) := by
      have hpos2 : 0 < (T - 1) ^ (Q \ H).card := Nat.pow_pos (by omega)
      have hmul2 : (∏ p ∈ U, p) * (∏ q ∈ Q \ H, (q - 1)) * (T ^ (Q \ H).card * (T - 1) ^ U.card) *
            (T - 1) ^ (Q \ H).card ≤
          (∏ p ∈ U, (p - 1)) * (∏ q ∈ Q \ H, q) * (T ^ (Q \ H).card * (T - 1) ^ U.card) *
            (T - 1) ^ (Q \ H).card := by
        calc (∏ p ∈ U, p) * (∏ q ∈ Q \ H, (q - 1)) * (T ^ (Q \ H).card * (T - 1) ^ U.card) *
              (T - 1) ^ (Q \ H).card
            = ((∏ p ∈ U, p) * (T - 1) ^ U.card) * (T ^ (Q \ H).card * (∏ q ∈ Q \ H, (q - 1))) *
                (T - 1) ^ (Q \ H).card := by ring
          _ ≤ ((∏ p ∈ U, (p - 1)) * T ^ U.card) * ((T - 1) ^ (Q \ H).card * (∏ q ∈ Q \ H, q)) *
                (T - 1) ^ (Q \ H).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hU_ratio hQH_ratio)
          _ = (∏ p ∈ U, (p - 1)) * (∏ q ∈ Q \ H, q) *
                (T ^ U.card * (T - 1) ^ (Q \ H).card) * (T - 1) ^ (Q \ H).card := by ring
          _ ≤ (∏ p ∈ U, (p - 1)) * (∏ q ∈ Q \ H, q) *
                ((T - 1) ^ U.card * T ^ (Q \ H).card) * (T - 1) ^ (Q \ H).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT_pow_ratio)
          _ = (∏ p ∈ U, (p - 1)) * (∏ q ∈ Q \ H, q) * (T ^ (Q \ H).card * (T - 1) ^ U.card) *
                (T - 1) ^ (Q \ H).card := by ring
      exact Nat.le_of_mul_le_mul_right hmul2 hpos2
    exact Nat.le_of_mul_le_mul_right hmul hpos_T
  rw [prodList_eq_finset_prod hnd, prodPredList_eq_finset_prod hnd,
    ← hunion, Finset.prod_union hdisj, Finset.prod_union hdisj,
    ← Finset.prod_sdiff hH_sub, ← Finset.prod_sdiff hH_sub]
  calc (∏ p ∈ H, p) * (∏ p ∈ U, p) * ((∏ q ∈ Q \ H, (q - 1)) * (∏ p ∈ H, (p - 1)))
      = (∏ p ∈ H, p) * (∏ p ∈ H, (p - 1)) * ((∏ p ∈ U, p) * (∏ q ∈ Q \ H, (q - 1))) := by ring
    _ ≤ (∏ p ∈ H, p) * (∏ p ∈ H, (p - 1)) * ((∏ p ∈ U, (p - 1)) * (∏ q ∈ Q \ H, q)) :=
        Nat.mul_le_mul_left _ hUQ_ratio
    _ = (∏ p ∈ H, (p - 1)) * (∏ p ∈ U, (p - 1)) * ((∏ q ∈ Q \ H, q) * (∏ p ∈ H, p)) := by ring

private lemma sigma_prime_sq_le {p R : Nat} (hp : p.Prime) (hR : 0 < R) (hdvd : p * p ∣ R) :
    (p * p + p + 1) * R ≤ sigma R * (p * p) := by
  set a := R.factorization p
  have hp_dvd : p ^ 2 ∣ R := by simpa [sq] using hdvd
  have ha2 : 2 ≤ a := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hR)).mp hp_dvd
  have hpa_dvd : p ^ a ∣ R := Nat.ordProj_dvd R p
  set R' := R / p ^ a
  have hR_eq : R = p ^ a * R' := (Nat.mul_div_cancel' hpa_dvd).symm
  have hR'_pos : 0 < R' := by
    by_contra h0
    have : R' = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, Nat.mul_zero] at hR_eq
    omega
  have hp_not_R' : ¬ (p ∣ R') := by
    intro hd
    rcases hd with ⟨r, hr⟩
    have hpa1 : p ^ (a + 1) ∣ R := ⟨r, by rw [hR_eq, hr, pow_succ]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hR)).mp hpa1
    omega
  have hcop : (p ^ a).Coprime R' := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hp_not_R')
  have hsig_mul : sigma R = sigma (p ^ a) * sigma R' := by
    conv_lhs => rw [hR_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  have hsig_R' : R' ≤ sigma R' := by
    have hmem : R' ∈ R'.divisors := Nat.mem_divisors.mpr ⟨dvd_refl R', Nat.ne_of_gt hR'_pos⟩
    unfold sigma
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem
  have hsig_pa : (p * p + p + 1) * p ^ a ≤ sigma (p ^ a) * (p * p) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha2
    rw [hd]
    have h1 : p ^ d ∈ (p ^ (2 + d)).divisors :=
      Nat.mem_divisors.mpr ⟨⟨p ^ 2, by rw [pow_add]; ring⟩, Nat.ne_of_gt (pow_pos hp.pos _)⟩
    have h2 : p ^ (d + 1) ∈ (p ^ (2 + d)).divisors :=
      Nat.mem_divisors.mpr ⟨⟨p, by rw [pow_add, pow_succ]; ring⟩, Nat.ne_of_gt (pow_pos hp.pos _)⟩
    have h3 : p ^ (d + 2) ∈ (p ^ (2 + d)).divisors :=
      Nat.mem_divisors.mpr ⟨⟨1, by ring_nf⟩, Nat.ne_of_gt (pow_pos hp.pos _)⟩
    have hne12 : p ^ d ≠ p ^ (d + 1) :=
      Nat.ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))
    have hne13 : p ^ d ≠ p ^ (d + 2) :=
      Nat.ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))
    have hne23 : p ^ (d + 1) ≠ p ^ (d + 2) :=
      Nat.ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))
    have hsub : ({p ^ d, p ^ (d + 1), p ^ (d + 2)} : Finset Nat) ⊆ (p ^ (2 + d)).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsum_le : p ^ d + p ^ (d + 1) + p ^ (d + 2) ≤ sigma (p ^ (2 + d)) := by
      unfold sigma
      calc p ^ d + p ^ (d + 1) + p ^ (d + 2)
          = ∑ x ∈ ({p ^ d, p ^ (d + 1), p ^ (d + 2)} : Finset Nat), x := by
              rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · ring
              · simp [hne23]
              · simp [hne12, hne13]
        _ ≤ ∑ x ∈ (p ^ (2 + d)).divisors, x :=
              Finset.sum_le_sum_of_subset hsub
    have heq : (p * p + p + 1) * p ^ (2 + d) = (p ^ d + p ^ (d + 1) + p ^ (d + 2)) * (p * p) := by
      rw [pow_add, pow_succ, pow_succ, pow_succ]
      ring
    rw [heq]
    exact Nat.mul_le_mul_right _ hsum_le
  rw [hsig_mul, hR_eq]
  calc (p * p + p + 1) * (p ^ a * R')
      = ((p * p + p + 1) * p ^ a) * R' := by ring
    _ ≤ (sigma (p ^ a) * (p * p)) * sigma R' := Nat.mul_le_mul hsig_pa hsig_R'
    _ = sigma (p ^ a) * sigma R' * (p * p) := by ring

private lemma sigma_mul_primeFactors_le (M : Nat) (hM : 0 < M) :
    sigma M * (∏ q ∈ M.primeFactors, (q - 1)) ≤ M * (∏ q ∈ M.primeFactors, q) := by
  induction hcard : M.primeFactors.card generalizing M with
  | zero =>
    have hM1 : M = 1 := by
      by_contra hne
      have hgt1 : 1 < M := by omega
      rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt1) with ⟨p, hp, hdvd⟩
      have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt hM⟩
      have hpos : 0 < M.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hM1
    simp [sigma]
  | succ n ih =>
    have hne : M.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨p, hp_mem⟩
    have hp_info := Nat.mem_primeFactors.mp hp_mem
    rcases hp_info with ⟨hp_prime, hp_dvd, hM_ne0⟩
    set a := M.factorization p
    have ha_pos : 0 < a := hp_prime.factorization_pos_of_dvd hM_ne0 hp_dvd
    have hpa_dvd : p ^ a ∣ M := Nat.ordProj_dvd M p
    set M' := M / p ^ a
    have hpa_pos : 0 < p ^ a := pow_pos hp_prime.pos a
    have hM_eq : M = p ^ a * M' := (Nat.mul_div_cancel' hpa_dvd).symm
    have hM'_pos : 0 < M' := by
      by_contra h0
      have h0' : M' = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.mul_zero] at hM_eq
      omega
    have hp_not_dvd_M' : ¬ (p ∣ M') := by
      intro hdvd'
      rcases hdvd' with ⟨r, hr⟩
      have hpa1 : p ^ (a + 1) ∣ M := ⟨r, by rw [hM_eq, hr, pow_succ]; ring⟩
      have hle := (hp_prime.pow_dvd_iff_le_factorization hM_ne0).mp hpa1
      omega
    have hcop : (p ^ a).Coprime M' :=
      Nat.Coprime.pow_left a (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_M')
    have hpf_eq : M.primeFactors = insert p M'.primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hqdvd, _⟩
        rw [hM_eq] at hqdvd
        rcases hq.dvd_mul.mp hqdvd with h1 | h2
        · left
          exact (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow h1)
        · right
          exact ⟨hq, h2, Nat.ne_of_gt hM'_pos⟩
      · rintro (rfl | ⟨hq, hqdvd, _⟩)
        · exact ⟨hp_prime, hp_dvd, hM_ne0⟩
        · exact ⟨hq, by rw [hM_eq]; exact dvd_mul_of_dvd_right hqdvd _, hM_ne0⟩
    have hp_not_mem : p ∉ M'.primeFactors := by
      intro hm
      exact hp_not_dvd_M' (Nat.mem_primeFactors.mp hm).2.1
    have hcard' : M'.primeFactors.card = n := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_mem] at hcard
      omega
    have hih := ih M' hM'_pos hcard'
    have hsigma_mul : sigma M = sigma (p ^ a) * sigma M' := by
      conv_lhs => rw [hM_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop
    have hprod_den : ∏ q ∈ M.primeFactors, (q - 1) =
        (p - 1) * ∏ q ∈ M'.primeFactors, (q - 1) := by
      rw [hpf_eq, Finset.prod_insert hp_not_mem]
    have hprod_num : ∏ q ∈ M.primeFactors, q =
        p * ∏ q ∈ M'.primeFactors, q := by
      rw [hpf_eq, Finset.prod_insert hp_not_mem]
    rw [hsigma_mul, hprod_den, hprod_num]
    have h1 := sigma_prime_pow_mul_pred_le hp_prime a
    calc sigma (p ^ a) * sigma M' * ((p - 1) * ∏ q ∈ M'.primeFactors, (q - 1))
        = (sigma (p ^ a) * (p - 1)) * (sigma M' * ∏ q ∈ M'.primeFactors, (q - 1)) := by ring
      _ ≤ (p * p ^ a) * (M' * ∏ q ∈ M'.primeFactors, q) := Nat.mul_le_mul h1 hih
      _ = (p ^ a * M') * (p * ∏ q ∈ M'.primeFactors, q) := by ring
      _ = M * (p * ∏ q ∈ M'.primeFactors, q) := by rw [← hM_eq]

private lemma sigma_mul_le_pow_of_card_le {R k h : Nat} (hR : 0 < R) (hh : 1 ≤ h)
    (hcard : R.primeFactors.card ≤ k)
    (hge : ∀ q ∈ R.primeFactors, h + 1 ≤ q) :
    sigma R * h ^ k ≤ R * (h + 1) ^ k := by
  have hsig := sigma_mul_primeFactors_le R hR
  have hratio : (∏ q ∈ R.primeFactors, q) * h ^ R.primeFactors.card ≤
      (∏ q ∈ R.primeFactors, (q - 1)) * (h + 1) ^ R.primeFactors.card := by
    rw [← Finset.prod_const h, ← Finset.prod_const (h + 1),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q hq
    have hle := hge q hq
    have := ratio_antitone (b := h + 1) (by omega) hle
    simpa using this
  have hden_pos : 0 < ∏ q ∈ R.primeFactors, (q - 1) := by
    apply Finset.prod_pos
    intro q hq
    have := (Nat.mem_primeFactors.mp hq).1.two_le
    omega
  have hR_c : sigma R * h ^ R.primeFactors.card ≤ R * (h + 1) ^ R.primeFactors.card := by
    have hmul : sigma R * h ^ R.primeFactors.card * (∏ q ∈ R.primeFactors, (q - 1)) ≤
        R * (h + 1) ^ R.primeFactors.card * (∏ q ∈ R.primeFactors, (q - 1)) := by
      calc sigma R * h ^ R.primeFactors.card * (∏ q ∈ R.primeFactors, (q - 1))
          = (sigma R * (∏ q ∈ R.primeFactors, (q - 1))) * h ^ R.primeFactors.card := by ring
        _ ≤ (R * (∏ q ∈ R.primeFactors, q)) * h ^ R.primeFactors.card :=
            Nat.mul_le_mul_right _ hsig
        _ = R * ((∏ q ∈ R.primeFactors, q) * h ^ R.primeFactors.card) := by ring
        _ ≤ R * ((∏ q ∈ R.primeFactors, (q - 1)) * (h + 1) ^ R.primeFactors.card) :=
            Nat.mul_le_mul_left _ hratio
        _ = R * (h + 1) ^ R.primeFactors.card * (∏ q ∈ R.primeFactors, (q - 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden_pos
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard
  rw [hd, pow_add, pow_add]
  have hpow : h ^ d ≤ (h + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  calc sigma R * (h ^ R.primeFactors.card * h ^ d)
      = (sigma R * h ^ R.primeFactors.card) * h ^ d := by ring
    _ ≤ (R * (h + 1) ^ R.primeFactors.card) * (h + 1) ^ d := Nat.mul_le_mul hR_c hpow
    _ = R * ((h + 1) ^ R.primeFactors.card * (h + 1) ^ d) := by ring

private lemma higher_part_decomposition (hs : List (Nat × Nat)) (N : Nat) (hN : 0 < N)
    (hvalid : ∀ p k, (p, k) ∈ hs → p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ N)
    (hnodup : (hs.map Prod.fst).Nodup) :
    ∃ nh, 0 < nh ∧ nh ∣ N ∧ nh.Coprime (N / nh) ∧
      higherDivProd hs ∣ nh ∧
      sigma nh * higherDivDen hs ≤ nh * higherDivNum hs ∧
      (∀ q, q.Prime → (q ∣ nh ↔ q ∈ hs.map Prod.fst)) := by
  induction hs with
  | nil =>
    refine ⟨1, by decide, one_dvd N, Nat.coprime_one_left _, ?_, ?_, ?_⟩
    · unfold higherDivProd; exact one_dvd 1
    · unfold higherDivDen higherDivNum sigma; decide
    · intro q hq
      simp only [List.map_nil, List.not_mem_nil, iff_false]
      exact hq.not_dvd_one
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_notmem, hrest_nodup⟩
    rcases hvalid p k (List.mem_cons_self ..) with ⟨hp_prime, hk1, hpk_dvd⟩
    rcases ih (fun q j hm => hvalid q j (List.mem_cons_of_mem _ hm)) hrest_nodup with
      ⟨nh_r, hnh_r_pos, hnh_r_dvd, hnh_r_cop, hprod_r_dvd, hsigma_r, hprime_r⟩
    set a := N.factorization p
    have hp_dvd_N : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hpk_dvd
    have hka : k ≤ a := (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt hN)).mp hpk_dvd
    have hpa_dvd : p ^ a ∣ N := Nat.ordProj_dvd N p
    have hpa_pos : 0 < p ^ a := pow_pos hp_prime.pos a
    have hp_not_dvd_r : ¬ (p ∣ nh_r) := by
      intro hd
      exact hp_notmem ((hprime_r p hp_prime).mp hd)
    have hcop_pa_r : (p ^ a).Coprime nh_r :=
      Nat.Coprime.pow_left a (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_r)
    have hmul_dvd : p ^ a * nh_r ∣ N :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pa_r hpa_dvd hnh_r_dvd
    have hmul_pos : 0 < p ^ a * nh_r := Nat.mul_pos hpa_pos hnh_r_pos
    have hmul_cop : (p ^ a * nh_r).Coprime (N / (p ^ a * nh_r)) := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.pow_left
        rw [hp_prime.coprime_iff_not_dvd]
        intro hdvd_q
        rcases hmul_dvd with ⟨m, hm⟩
        have hq_eq : N / (p ^ a * nh_r) = m := by
          rw [hm, Nat.mul_div_cancel_left _ hmul_pos]
        rw [hq_eq] at hdvd_q
        rcases hdvd_q with ⟨r, hr⟩
        have hpa1 : p ^ (a + 1) ∣ N := ⟨nh_r * r, by rw [hm, hr, pow_succ]; ring⟩
        have hle := (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt hN)).mp hpa1
        omega
      · have hdiv_dvd : N / (p ^ a * nh_r) ∣ N / nh_r := by
          rcases hmul_dvd with ⟨m, hm⟩
          have h1 : N / (p ^ a * nh_r) = m := by
            rw [hm, Nat.mul_div_cancel_left _ hmul_pos]
          have h2 : N / nh_r = p ^ a * m := by
            have hm' : N = nh_r * (p ^ a * m) := by rw [hm]; ring
            rw [hm', Nat.mul_div_cancel_left _ hnh_r_pos]
          rw [h1, h2]
          exact dvd_mul_left m (p ^ a)
        exact Nat.Coprime.coprime_dvd_right hdiv_dvd hnh_r_cop
    refine ⟨p ^ a * nh_r, hmul_pos, hmul_dvd, hmul_cop, ?_, ?_, ?_⟩
    · rw [higherDivProd_cons]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hka) hprod_r_dvd
    · rw [higherDivDen_cons, higherDivNum_cons]
      have hsig_mul : sigma (p ^ a * nh_r) = sigma (p ^ a) * sigma nh_r := by
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop_pa_r
      rw [hsig_mul]
      have h1 := sigma_prime_pow_mul_pred_le hp_prime a
      calc sigma (p ^ a) * sigma nh_r * ((p - 1) * higherDivDen rest)
          = (sigma (p ^ a) * (p - 1)) * (sigma nh_r * higherDivDen rest) := by ring
        _ ≤ (p * p ^ a) * (nh_r * higherDivNum rest) := Nat.mul_le_mul h1 hsigma_r
        _ = p ^ a * nh_r * (p * higherDivNum rest) := by ring
    · intro q hq
      simp only [List.map_cons, List.mem_cons]
      constructor
      · intro hdvd
        rcases hq.dvd_mul.mp hdvd with h1 | h2
        · left
          exact (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow h1)
        · right
          exact (hprime_r q hq).mp h2
      · rintro (rfl | hm)
        · exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
        · exact dvd_mul_of_dvd_right ((hprime_r q hq).mpr hm) _

private lemma noSinglePrimeSquareSolution_sound {ctx : BranchCtx} {bound m N q : Nat}
    (hcheck : noSinglePrimeSquareSolution ctx bound m = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N)
    (hq_prime : q.Prime) (hq_odd : q % 2 = 1) (hq_ge : m ≤ q)
    (hq_not_pref : ¬ (q ∣ ctx.prefixProd))
    (hNq : N = ctx.prefixProd * (q * q)) :
    False := by
  have hcop : ctx.prefixProd.Coprime (q * q) := by
    have : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hq_not_pref).symm
    exact Nat.Coprime.mul_right this this
  have hsigma_q2 : sigma (q * q) = q * q + q + 1 := by
    have h1 : q * q = q ^ 2 := by ring
    rw [h1, ← sigmaPrimePow_eq_sigma hq_prime 2]
    simp [sigmaPrimePow]
    ring
  have hsigma_N : sigma N = ctx.sigmaPrefix * (q * q + q + 1) := by
    rw [hNq, hctx.prefix_sigma, ← hsigma_q2]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  have hqpn_eq : ctx.sigmaPrefix * (q * q + q + 1) = 2 * (ctx.prefixProd * (q * q)) + 1 := by
    rw [← hsigma_N, ← hNq]
    exact h_qpn.2
  unfold noSinglePrimeSquareSolution at hcheck
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_blt_eq_decide,
    nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, natSqrt_eq_sqrt] at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i hs_ne0
    have hs_pos : 1 ≤ ctx.sigmaPrefix := by
      simp only [beq_iff_eq] at hs_ne0
      omega
    split at hcheck
    · rename_i hs_ge
      simp only [decide_eq_true_eq] at hs_ge
      have hq_pos : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
      have hpref_pos : 1 ≤ ctx.prefixProd := hctx.prefix_pos
      nlinarith
    · rename_i hs_lt
      simp only [decide_eq_true_eq, not_le] at hs_lt
      have hA_pos : 0 < 2 * ctx.prefixProd - ctx.sigmaPrefix := by omega
      set a := 2 * ctx.prefixProd - ctx.sigmaPrefix
      set s := ctx.sigmaPrefix
      set disc := s * s + 4 * a * (s - 1)
      have ha_eq : a * (q * q) = s * q + (s - 1) := by
        have h1 : a + s = 2 * ctx.prefixProd := by omega
        zify [hs_pos] at h1 hqpn_eq ⊢
        nlinarith
      have h2aq_ge_s : s ≤ 2 * a * q := by
        have hq1 : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
        nlinarith
      have hsq : (2 * a * q - s) * (2 * a * q - s) = disc := by
        dsimp only [disc]
        zify [h2aq_ge_s, hs_pos] at ha_eq ⊢
        nlinarith
      have hsqrt_eq : Nat.sqrt disc = 2 * a * q - s := by
        rw [← hsq, Nat.sqrt_eq]
      have hrr : (!(Nat.sqrt disc * Nat.sqrt disc == disc)) = false := by
        simp [hsqrt_eq, hsq]
      have hsr_eq : s + Nat.sqrt disc = 2 * a * q := by
        rw [hsqrt_eq]
        omega
      have hmod0 : (!((s + Nat.sqrt disc) % (2 * a) == 0)) = false := by
        rw [hsr_eq]
        have : (2 * a * q) % (2 * a) = 0 := Nat.mul_mod_right (2 * a) q
        simp [this]
      have hq_div : (s + Nat.sqrt disc) / (2 * a) = q := by
        rw [hsr_eq]
        exact Nat.mul_div_cancel_left q (by omega)
      change (if (!(Nat.sqrt disc * Nat.sqrt disc == disc)) = true then true
        else if (!((s + Nat.sqrt disc) % (2 * a) == 0)) = true then true
        else decide ((s + Nat.sqrt disc) / (2 * a) < m) ||
          decide (bound < ctx.prefixProd * (((s + Nat.sqrt disc) / (2 * a)) * ((s + Nat.sqrt disc) / (2 * a)))) ||
          !(isPrimeBool ((s + Nat.sqrt disc) / (2 * a)) && ((s + Nat.sqrt disc) / (2 * a)) % 2 == 1) ||
          ctx.hasExactPrime ((s + Nat.sqrt disc) / (2 * a)) ||
          ctx.excluded.any (fun p => p == ((s + Nat.sqrt disc) / (2 * a)))) = true at hcheck
      rw [hrr, hmod0, hq_div] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff] at hcheck
      have hq_not_exact : ctx.hasExactPrime q = false := by
        cases h : ctx.hasExactPrime q
        · rfl
        · exfalso
          unfold BranchCtx.hasExactPrime at h
          rw [List.any_eq_true] at h
          rcases h with ⟨⟨q', e'⟩, hm, heq⟩
          simp only [nat_beq_eq_beq, beq_iff_eq] at heq
          subst heq
          exact hq_not_pref ((hctx.prefix_prime_dvd q' hq_prime).mpr ⟨e', hm⟩)
      have hq_not_excl : ctx.excluded.any (fun p => p == q) = false := by
        cases h : ctx.excluded.any (fun p => p == q)
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨p, hm, heq⟩
          simp only [beq_iff_eq] at heq
          subst heq
          exact hctx.excluded_not_dvd p hm (by rw [hNq]; exact dvd_mul_of_dvd_right (dvd_mul_left p p) _)
      have hq_prime_b : isPrimeBool q = true := isPrimeBool_complete hq_prime
      have hq_odd_b : (q % 2 == 1) = true := by simp [hq_odd]
      rcases hcheck with (((h1 | h2) | (h3 | h4)) | h5) | h6
      · omega
      · rw [← hNq] at h2; omega
      · rw [hq_prime_b] at h3; exact Bool.noConfusion h3
      · rw [hq_odd_b] at h4; exact Bool.noConfusion h4
      · rw [hq_not_exact] at h5; exact Bool.noConfusion h5
      · rw [hq_not_excl] at h6; exact Bool.noConfusion h6

private lemma checkTwoPrimeCand_sound {ctx : BranchCtx} {bound p : Nat}
    (hc : checkTwoPrimeCand ctx bound p = true)
    (hp_prime : p.Prime)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    noSinglePrimeSquareSolution (ctx.withExact p 1) bound (p + 2) = true ∧
    (ctx.prefixProd * (p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 4 ≠ 2 * (ctx.prefixProd * (p * p * p * p)) + 1) := by
  unfold checkTwoPrimeCand at hc
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_blt_eq_decide, nat_add_eq, nat_mul_eq] at hc
  have h1 : (ctx.hasExactPrime p || ctx.excluded.any (fun r => r == p)) = false := by
    simp [hp_not_exact, hp_not_excl]
  rw [h1] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  cases hsc : isSmallCompWheel p
  · rw [hsc] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, isPrimeBool_complete hp_prime, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    refine ⟨hc.1, ?_⟩
    rcases hc.2 with hgt | hne
    · left; have : p * p * (p * p) = p * p * p * p := by ring
      rw [this] at hgt; exact hgt
    · right; have : p * p * (p * p) = p * p * p * p := by ring
      rw [this] at hne; exact hne
  · exact absurd hp_prime (not_prime_of_isSmallCompWheel hsc)

private lemma checkTwoPrimeWheelBlock_at {ctx : BranchCtx} {bound lo hi base p : Nat}
    (hb : checkTwoPrimeWheelBlock ctx bound lo hi base = true)
    (hp_ge : lo ≤ p) (hp_le : p ≤ hi)
    (hres : p = base + 1 ∨ p = base + 7 ∨ p = base + 11 ∨ p = base + 13 ∨
            p = base + 17 ∨ p = base + 19 ∨ p = base + 23 ∨ p = base + 29) :
    checkTwoPrimeCand ctx bound p = true := by
  unfold checkTwoPrimeWheelBlock at hb
  simp only [cond_eq_ite, nat_add_eq] at hb
  have hextract : ∀ x, checkTwoPrimeWheelCand ctx bound lo hi x = true → lo ≤ x → x ≤ hi →
      checkTwoPrimeCand ctx bound x = true := by
    intro x hx h1 h2
    unfold checkTwoPrimeWheelCand at hx
    simp only [cond_eq_ite, nat_blt_eq_decide, decide_eq_true_eq] at hx
    have hnot1 : ¬ (x < lo) := by omega
    have hnot2 : ¬ (hi < x) := by omega
    simp only [hnot1, hnot2, ↓reduceIte] at hx
    exact hx
  split at hb
  · split at hb
    · split at hb
      · split at hb
        · split at hb
          · split at hb
            · split at hb
              · rcases hres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact hextract _ ‹_› hp_ge hp_le
              · exact Bool.noConfusion hb
            · exact Bool.noConfusion hb
          · exact Bool.noConfusion hb
        · exact Bool.noConfusion hb
      · exact Bool.noConfusion hb
    · exact Bool.noConfusion hb
  · exact Bool.noConfusion hb

private lemma mod30_of_coprime {p : Nat} (h2 : p % 2 ≠ 0) (h3 : p % 3 ≠ 0) (h5 : p % 5 ≠ 0) :
    p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
    p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have hlt : p % 30 < 30 := Nat.mod_lt p (by decide)
  have hm2 : (p % 30) % 2 ≠ 0 := by omega
  have hm3 : (p % 30) % 3 ≠ 0 := by omega
  have hm5 : (p % 30) % 5 ≠ 0 := by omega
  generalize p % 30 = r at hlt hm2 hm3 hm5 ⊢
  interval_cases r <;> simp_all

private lemma sweepTwoPrimeWheelBlocks_at {ctx : BranchCtx} {bound lo hi blocks base p : Nat}
    (hs : sweepTwoPrimeWheelBlocks ctx bound lo hi blocks base = true)
    (hp_ge : lo ≤ p) (hp_le : p ≤ hi)
    (hdiv30 : base % 30 = 0)
    (hbase_le : base ≤ 30 * (p / 30))
    (hblocks : 30 * (p / 30) < base + 30 * blocks)
    (hcop : p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0) :
    checkTwoPrimeCand ctx bound p = true := by
  induction blocks generalizing base with
  | zero => omega
  | succ blocks' ih =>
    unfold sweepTwoPrimeWheelBlocks at hs
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_add_eq, decide_eq_true_eq] at hs
    have hnot_gt : ¬ (hi < base) := by omega
    simp only [hnot_gt, ↓reduceIte] at hs
    split at hs
    · rename_i hblk
      by_cases heq : base = 30 * (p / 30)
      · have hmod := mod30_of_coprime hcop.1 hcop.2.1 hcop.2.2
        have hres : p = base + 1 ∨ p = base + 7 ∨ p = base + 11 ∨ p = base + 13 ∨
            p = base + 17 ∨ p = base + 19 ∨ p = base + 23 ∨ p = base + 29 := by omega
        exact checkTwoPrimeWheelBlock_at hblk hp_ge hp_le hres
      · exact ih hs (by omega) (by omega) (by omega)
    · exact Bool.noConfusion hs

private lemma checkTwoPrimeRange_at {ctx : BranchCtx} {bound lo hi p : Nat}
    (hr : checkTwoPrimeRange ctx bound lo hi = true)
    (hp_prime : p.Prime) (hp_odd : p % 2 = 1)
    (hp_ge : lo ≤ p) (hp_le : p ≤ hi)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    noSinglePrimeSquareSolution (ctx.withExact p 1) bound (p + 2) = true ∧
    (ctx.prefixProd * (p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 4 ≠ 2 * (ctx.prefixProd * (p * p * p * p)) + 1) := by
  unfold checkTwoPrimeRange at hr
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_mul_eq, nat_div_eq,
    nat_sub_eq, nat_add_eq, decide_eq_true_eq] at hr
  have hnot_lt : ¬ (hi < lo) := by omega
  simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true] at hr
  rcases hr with ⟨⟨hok3, hok5⟩, hsweep⟩
  have hcand : checkTwoPrimeCand ctx bound p = true := by
    by_cases hp3 : p = 3
    · subst hp3
      have h3 : (decide (lo ≤ 3) && decide (3 ≤ hi)) = true := by simp [hp_ge, hp_le]
      simpa [h3] using hok3
    · by_cases hp5 : p = 5
      · subst hp5
        have h5 : (decide (lo ≤ 5) && decide (5 ≤ hi)) = true := by simp [hp_ge, hp_le]
        simpa [h5] using hok5
      · have hmod3 : p % 3 ≠ 0 := by
          intro hm
          rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
        have hmod5 : p % 5 ≠ 0 := by
          intro hm
          rcases hp_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
        exact sweepTwoPrimeWheelBlocks_at hsweep hp_ge hp_le (by omega) (by omega) (by omega)
          ⟨by omega, hmod3, hmod5⟩
  exact checkTwoPrimeCand_sound hcand hp_prime hp_not_exact hp_not_excl

private lemma checkTwoPrimeCore_sound {ctx : BranchCtx} {bound m pLo pHi N : Nat}
    (hcore : checkTwoPrimeCore ctx bound m pLo pHi = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N)
    (hR_min : ∀ q ∈ (N / ctx.prefixProd).primeFactors, m ≤ q) : False := by
  unfold checkTwoPrimeCore at hcore
  simp only [nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_beq, nat_add_eq, nat_sub_eq,
    nat_mul_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hcore
  rcases hcore with ⟨⟨⟨⟨⟨⟨⟨hhi_empty, hm3⟩, hm6_gt⟩, hnot_nl⟩, hno_sq⟩, hlo_cond⟩, hhi_cond⟩, hrange⟩
  rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
  set R := N / ctx.prefixProd
  have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hR_pos : 0 < R := by
    by_contra h0
    have h0' : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.mul_zero] at hN_eq
    have := h_qpn.1
    omega
  have hR_prime_info : ∀ q ∈ R.primeFactors, m ≤ q ∧ q % 2 = 1 ∧ ¬ (q ∣ ctx.prefixProd) := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp hq
    have hq_dvd_N : q ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
      intro hd
      have hgcd : q ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hpf.2.1
      rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    exact ⟨hR_min q hq, odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N, hq_not_pref⟩
  have hR_sq : ∃ z, R = z * z := by
    rcases hctx.prefix_sq with ⟨a, ha⟩
    have ha2 : a ^ 2 ∣ rootN ^ 2 := by rw [← ha, ← hrootN]; exact hctx.prefix_dvd
    rcases (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ha2 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h1 : ctx.prefixProd * R = ctx.prefixProd * (z * z) := by
      rw [← hN_eq, hrootN, hz, ha]; ring
    exact Nat.eq_of_mul_eq_mul_left hctx.prefix_pos h1
  rcases hR_sq with ⟨z, hz⟩
  by_cases hR1 : R = 1
  · rw [hR1, Nat.mul_one] at hN_eq
    have hsig : sigma N = ctx.sigmaPrefix := by rw [hN_eq, hctx.prefix_sigma]
    have hqpn_eq := h_qpn.2
    rw [hsig, hN_eq] at hqpn_eq
    exact hnot_nl hqpn_eq
  · have hz_pos : 0 < z := by
      by_contra h0
      have : z = 0 := by omega
      rw [this] at hz; simp at hz; omega
    have hz_gt1 : 1 < z := by
      by_contra hle
      have : z = 1 := by omega
      rw [this] at hz; omega
    set p := z.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hz_gt1)
    have hp_dvd_z : p ∣ z := Nat.minFac_dvd z
    have hp_dvd_R : p ∣ R := by rw [hz]; exact dvd_mul_of_dvd_left hp_dvd_z z
    have hp_mem : p ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_R, Nat.ne_of_gt hR_pos⟩
    rcases hR_prime_info p hp_mem with ⟨hp_ge, hp_odd, hp_not_pref⟩
    rcases hp_dvd_z with ⟨u, hu⟩
    have hR_pu : R = p * p * (u * u) := by rw [hz, hu]; ring
    have hu_pos : 0 < u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this] at hu; simp at hu; omega
    by_cases hu1 : u = 1
    · subst hu1
      simp only [Nat.mul_one] at hR_pu
      rw [hR_pu] at hN_eq
      exact noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hp_prime hp_odd hp_ge hp_not_pref hN_eq
    · have hu_gt1 : 1 < u := by omega
      set q := u.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (Nat.ne_of_gt hu_gt1)
      have hq_dvd_u : q ∣ u := Nat.minFac_dvd u
      have hq_dvd_z : q ∣ z := by rw [hu]; exact dvd_mul_of_dvd_right hq_dvd_u p
      have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_z
      have hq_dvd_R : q ∣ R := by rw [hR_pu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq_dvd_u u) _
      have hq_mem : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_info q hq_mem with ⟨hq_ge, hq_odd, hq_not_pref⟩
      rcases hq_dvd_u with ⟨v, hv⟩
      have hR_pqv : R = p * p * (q * q) * (v * v) := by rw [hR_pu, hv]; ring
      have hv_pos : 0 < v := by
        by_contra h0
        have : v = 0 := by omega
        rw [this] at hv; simp at hv; omega
      have hv1 : v = 1 := by
        by_contra hv_ne
        have hv_gt1 : 1 < v := by omega
        rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hv_gt1) with ⟨r, hr_prime, hr_dvd_v⟩
        have hr_dvd_R : r ∣ R := by rw [hR_pqv]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_v v) _
        have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
        rcases hR_prime_info r hr_mem with ⟨hr_ge, _, _⟩
        have hr_le_v : r ≤ v := Nat.le_of_dvd hv_pos hr_dvd_v
        have hR_ge_m6 : m * m * (m * m) * (m * m) ≤ R := by
          rw [hR_pqv]
          have h1 : m * m ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
          have h2 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
          have h3 : m * m ≤ v * v := Nat.mul_le_mul (le_trans hr_ge hr_le_v) (le_trans hr_ge hr_le_v)
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        have hN_gt : bound < N := calc
          bound < ctx.prefixProd * (m * m * (m * m) * (m * m)) := hm6_gt
          _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m6
          _ = N := hN_eq.symm
        omega
      subst hv1
      simp only [Nat.mul_one] at hR_pqv
      have hsig_N : sigma N = ctx.sigmaPrefix * sigma R := by
        rw [hctx.prefix_sigma]
        conv_lhs => rw [hN_eq]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
      -- Lower bound: pLo ≤ p
      have hp_ge_pLo : pLo ≤ p := by
        rcases hlo_cond with hlo_le | habund
        · omega
        · by_contra hlt
          set lm := pLo - 1
          have hp_le_lm : p ≤ lm := by omega
          have hlm_ge3 : 3 ≤ lm := by omega
          obtain ⟨hgt, hgap⟩ := isAbundantNat_sound habund
          have hratio_lm : (lm * lm + lm + 1) * (p * p) ≤ (p * p + p + 1) * (lm * lm) := by
            have h1 : p * lm ≤ lm * lm := Nat.mul_le_mul_right lm hp_le_lm
            have h2 : p * p ≤ lm * lm := Nat.mul_le_mul hp_le_lm hp_le_lm
            have h3 : lm * (p * p) ≤ p * (lm * lm) := by
              calc lm * (p * p) = (p * lm) * p := by ring
                _ ≤ (lm * lm) * p := Nat.mul_le_mul_right p h1
                _ = p * (lm * lm) := by ring
            linarith
          have hp2_dvd_R : p * p ∣ R := ⟨q * q, by rw [hR_pqv]⟩
          have hsig_p := sigma_prime_sq_le hp_prime hR_pos hp2_dvd_R
          have hR_ge_m4 : m * m * (m * m) ≤ R := by
            rw [hR_pqv]
            exact Nat.mul_le_mul (Nat.mul_le_mul hp_ge hp_ge) (Nat.mul_le_mul hq_ge hq_ge)
          have hN_ge_m4 : ctx.prefixProd * (m * m * (m * m)) ≤ N := by
            rw [hN_eq]; exact Nat.mul_le_mul_left _ hR_ge_m4
          have hsig_lm : (lm * lm + lm + 1) * R ≤ sigma R * (lm * lm) := by
            have hmul : (lm * lm + lm + 1) * R * (p * p) ≤ sigma R * (lm * lm) * (p * p) := by
              calc (lm * lm + lm + 1) * R * (p * p)
                  = ((lm * lm + lm + 1) * (p * p)) * R := by ring
                _ ≤ ((p * p + p + 1) * (lm * lm)) * R := Nat.mul_le_mul_right _ hratio_lm
                _ = ((p * p + p + 1) * R) * (lm * lm) := by ring
                _ ≤ (sigma R * (p * p)) * (lm * lm) := Nat.mul_le_mul_right _ hsig_p
                _ = sigma R * (lm * lm) * (p * p) := by ring
            exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hp_prime.pos hp_prime.pos)
          set lNum := ctx.sigmaPrefix * (lm * lm + lm + 1)
          set lDen := ctx.prefixProd * (lm * lm)
          have hlDen_pos : 0 < lDen := Nat.mul_pos hctx.prefix_pos (Nat.mul_pos (by omega) (by omega))
          have hlo_N : lNum * N ≤ lDen * sigma N := by
            rw [hsig_N, hN_eq]
            calc ctx.sigmaPrefix * (lm * lm + lm + 1) * (ctx.prefixProd * R)
                = ctx.sigmaPrefix * ctx.prefixProd * ((lm * lm + lm + 1) * R) := by ring
              _ ≤ ctx.sigmaPrefix * ctx.prefixProd * (sigma R * (lm * lm)) :=
                  Nat.mul_le_mul_left _ hsig_lm
              _ = ctx.prefixProd * (lm * lm) * (ctx.sigmaPrefix * sigma R) := by ring
          have hgap_N : lDen < (lNum - 2 * lDen) * N :=
            lt_of_lt_of_le hgap (Nat.mul_le_mul_left _ hN_ge_m4)
          have h2N1 : lDen * (2 * N + 1) < lNum * N := by
            have hsub : (lNum - 2 * lDen) * N + 2 * lDen * N = lNum * N := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
            linarith
          have hlt_sig : lDen * (2 * N + 1) < lDen * sigma N := lt_of_lt_of_le h2N1 hlo_N
          have : 2 * N + 1 < sigma N := Nat.lt_of_mul_lt_mul_left hlt_sig
          have := h_qpn.2
          omega
      -- Upper bound: p ≤ pHi
      have hp_le_pHi : p ≤ pHi := by
        by_contra hgt
        have hge : pHi + 1 ≤ p := by omega
        rcases hhi_cond with hmag | ⟨hpHi1, habund⟩
        · have hp4_le_R : (pHi + 1) * (pHi + 1) * ((pHi + 1) * (pHi + 1)) ≤ R := by
            rw [hR_pqv]
            have h1 : (pHi + 1) * (pHi + 1) ≤ p * p := Nat.mul_le_mul hge hge
            have h2 : (pHi + 1) * (pHi + 1) ≤ q * q :=
              Nat.mul_le_mul (le_trans hge hp_le_q) (le_trans hge hp_le_q)
            exact Nat.mul_le_mul h1 h2
          have hN_gt : bound < N := calc
            bound < ctx.prefixProd * ((pHi + 1) * (pHi + 1) * ((pHi + 1) * (pHi + 1))) := hmag
            _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hp4_le_R
            _ = N := hN_eq.symm
          omega
        · have hpf_sub : R.primeFactors ⊆ {p, q} := by
            intro r hr
            have hpf := Nat.mem_primeFactors.mp hr
            rw [hR_pqv] at hpf
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hpf.1.dvd_mul.mp hpf.2.1 with h1 | h2
            · left
              exact (Nat.prime_dvd_prime_iff_eq hpf.1 hp_prime).mp (hpf.1.dvd_mul.mp h1 |>.elim id id)
            · right
              exact (Nat.prime_dvd_prime_iff_eq hpf.1 hq_prime).mp (hpf.1.dvd_mul.mp h2 |>.elim id id)
          have hcard2 : R.primeFactors.card ≤ 2 :=
            le_trans (Finset.card_le_card hpf_sub) Finset.card_le_two
          have hpf_ge : ∀ r ∈ R.primeFactors, pHi + 1 ≤ r := by
            intro r hr
            have := hpf_sub hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> omega
          have hsig_R := sigma_mul_le_pow_of_card_le hR_pos hpHi1 hcard2 hpf_ge
          have hsig_R' : sigma R * (pHi * pHi) ≤ R * ((pHi + 1) * (pHi + 1)) := by
            simpa [sq] using hsig_R
          have hden_pos : 0 < ctx.prefixProd * (pHi * pHi) :=
            Nat.mul_pos hctx.prefix_pos (Nat.mul_pos (by omega) (by omega))
          have hle2 : sigma N * (ctx.prefixProd * (pHi * pHi)) ≤
              (2 * N) * (ctx.prefixProd * (pHi * pHi)) := by
            rw [hsig_N, hN_eq]
            calc ctx.sigmaPrefix * sigma R * (ctx.prefixProd * (pHi * pHi))
                = ctx.sigmaPrefix * ctx.prefixProd * (sigma R * (pHi * pHi)) := by ring
              _ ≤ ctx.sigmaPrefix * ctx.prefixProd * (R * ((pHi + 1) * (pHi + 1))) :=
                  Nat.mul_le_mul_left _ hsig_R'
              _ = ctx.prefixProd * R * (ctx.sigmaPrefix * ((pHi + 1) * (pHi + 1))) := by ring
              _ ≤ ctx.prefixProd * R * (2 * ctx.prefixProd * (pHi * pHi)) :=
                  Nat.mul_le_mul_left _ habund
              _ = 2 * (ctx.prefixProd * R) * (ctx.prefixProd * (pHi * pHi)) := by ring
          have hsigma_le : sigma N ≤ 2 * N := Nat.le_of_mul_le_mul_right hle2 hden_pos
          have := h_qpn.2
          omega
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
          exact hctx.excluded_not_dvd p hm (by rw [hN_eq]; exact dvd_mul_of_dvd_right hp_dvd_R _)
      rcases checkTwoPrimeRange_at hrange hp_prime hp_odd hp_ge_pLo hp_le_pHi
          hp_not_exact hp_not_excl with ⟨hok_p2q2, hok_p4⟩
      by_cases hpq : p = q
      · have hNp4 : N = ctx.prefixProd * (p * p * p * p) := by rw [hN_eq, hR_pqv, ← hpq]; ring
        rcases hok_p4 with hgt | hne
        · rw [← hNp4] at hgt; omega
        · have hcop_p4 : ctx.prefixProd.Coprime (p ^ 4) :=
            Nat.Coprime.pow_right 4 (hp_prime.coprime_iff_not_dvd.mpr hp_not_pref).symm
          have hsig_Np4 : sigma N = ctx.sigmaPrefix * sigmaPrimePow p 4 := by
            have hNp4' : N = ctx.prefixProd * p ^ 4 := by rw [hNp4]; ring
            rw [hNp4', hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime 4]
            unfold sigma
            exact Nat.Coprime.sum_divisors_mul hcop_p4
          have hqpn_eq := h_qpn.2
          rw [hsig_Np4, hNp4] at hqpn_eq
          exact hne hqpn_eq
      · have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hpq
        have hp2_le_q : p + 2 ≤ q := by omega
        have hexact_p : ExactValuation p 2 N := by
          have hNpq : N = ctx.prefixProd * (p * p) * (q * q) := by rw [hN_eq, hR_pqv]; ring
          constructor
          · exact ⟨ctx.prefixProd * (q * q), by rw [hNpq]; ring⟩
          · intro h3
            have hcop_p3 : (p ^ 3).Coprime (ctx.prefixProd * (q * q)) := by
              apply Nat.Coprime.pow_left
              apply Nat.Coprime.mul_right
              · exact hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
              · have hc := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
                exact Nat.Coprime.mul_right hc hc
            have hN_rearr : N = (ctx.prefixProd * (q * q)) * (p * p) := by rw [hNpq]; ring
            rw [hN_rearr] at h3
            have hp3_dvd_p2 : p ^ 3 ∣ p * p := hcop_p3.dvd_of_dvd_mul_left h3
            have hle := Nat.le_of_dvd (Nat.mul_pos hp_prime.pos hp_prime.pos) hp3_dvd_p2
            have hp3 : p ^ 3 = p * p * p := by ring
            have hlt : p * p < p * p * p := lt_mul_of_one_lt_right (Nat.mul_pos hp_prime.pos hp_prime.pos) hp_prime.one_lt
            omega
        have hctx_p := ctxHolds_withExact (e := 1) hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact hexact_p
        have hq_not_pref' : ¬ (q ∣ (ctx.withExact p 1).prefixProd) := by
          simp only [BranchCtx.withExact]
          intro hd
          rcases hq_prime.dvd_mul.mp hd with h1 | h2
          · exact hq_not_pref h1
          · have := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow h2)
            exact hpq this.symm
        have hN_p_q2 : N = (ctx.withExact p 1).prefixProd * (q * q) := by
          simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq]
          rw [hN_eq, hR_pqv]
          ring
        exact noSinglePrimeSquareSolution_sound hok_p2q2 hctx_p hN_le h_qpn
          hq_prime hq_odd hp2_le_q hq_not_pref' hN_p_q2

private lemma checkTwoPrimeWindowAuto_sound {ctx1 : BranchCtx} {bound m1 N : Nat}
    (hauto : checkTwoPrimeWindowAuto ctx1 bound m1 = true)
    (hctx1 : CtxHolds ctx1 N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N)
    (hR_gt1 : 1 < N / ctx1.prefixProd)
    (hR_min : ∀ q ∈ (N / ctx1.prefixProd).primeFactors, m1 ≤ q) : False := by
  unfold checkTwoPrimeWindowAuto at hauto
  simp only [cond_eq_ite, nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hauto
  split at hauto
  · rename_i hge
    have hN_eq : N = ctx1.prefixProd * (N / ctx1.prefixProd) :=
      (Nat.mul_div_cancel' hctx1.prefix_dvd).symm
    have hsig_N : sigma N = ctx1.sigmaPrefix * sigma (N / ctx1.prefixProd) := by
      rw [hctx1.prefix_sigma]
      conv_lhs => rw [hN_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hctx1.prefix_coprime
    have hsig_R : N / ctx1.prefixProd + 1 ≤ sigma (N / ctx1.prefixProd) := by
      have h1 : 1 ∈ (N / ctx1.prefixProd).divisors :=
        Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
      have h2 : N / ctx1.prefixProd ∈ (N / ctx1.prefixProd).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
      have hsub : ({1, N / ctx1.prefixProd} : Finset Nat) ⊆ (N / ctx1.prefixProd).divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      unfold sigma
      have hsum := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
      rw [Finset.sum_pair (by omega : 1 ≠ N / ctx1.prefixProd)] at hsum
      simpa [Nat.add_comm] using hsum
    have hpref_pos := hctx1.prefix_pos
    have hqpn_eq := h_qpn.2
    nlinarith
  · exact checkTwoPrimeCore_sound hauto hctx1 hN_le h_qpn hR_min

private lemma checkThreePrimeCand_sound {ctx : BranchCtx} {bound p : Nat}
    (hc : checkThreePrimeCand ctx bound p = true)
    (hp_prime : p.Prime)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    checkTwoPrimeWindowAuto (ctx.withExact p 1) bound (p + 2) = true ∧
    (ctx.prefixProd * (p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 4 ≠ 2 * (ctx.prefixProd * (p * p * p * p)) + 1) ∧
    (ctx.prefixProd * (p * p * p * p * ((p + 2) * (p + 2))) > bound ∨
      noSinglePrimeSquareSolution (ctx.withExact p 2) bound (p + 2) = true) ∧
    (ctx.prefixProd * (p * p * p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 6 ≠ 2 * (ctx.prefixProd * (p * p * p * p * p * p)) + 1) := by
  unfold checkThreePrimeCand at hc
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_blt_eq_decide, nat_add_eq, nat_mul_eq] at hc
  have h1 : (ctx.hasExactPrime p || ctx.excluded.any (fun r => r == p)) = false := by
    simp [hp_not_exact, hp_not_excl]
  rw [h1] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  cases hsc : isSmallCompWheel p
  · rw [hsc] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, isPrimeBool_complete hp_prime, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    rcases hc with ⟨⟨⟨hok2, hok4⟩, hok4r2⟩, hok6⟩
    refine ⟨hok2, ?_, ?_, ?_⟩
    · rcases hok4 with hgt | hne
      · left; have : p * p * (p * p) = p * p * p * p := by ring
        rw [this] at hgt; exact hgt
      · right; have : p * p * (p * p) = p * p * p * p := by ring
        rw [this] at hne; exact hne
    · rcases hok4r2 with hgt | hno
      · left; have : p * p * (p * p) * ((p + 2) * (p + 2)) =
            p * p * p * p * ((p + 2) * (p + 2)) := by ring
        rw [this] at hgt; exact hgt
      · right; exact hno
    · rcases hok6 with hgt | hne
      · left; have : p * p * (p * p) * (p * p) = p * p * p * p * p * p := by ring
        rw [this] at hgt; exact hgt
      · right; have : p * p * (p * p) * (p * p) = p * p * p * p * p * p := by ring
        rw [this] at hne; exact hne
  · exact absurd hp_prime (not_prime_of_isSmallCompWheel hsc)

private lemma checkThreePrimeWheelBlock_at {ctx : BranchCtx} {bound lo hi base p : Nat}
    (hb : checkThreePrimeWheelBlock ctx bound lo hi base = true)
    (hp_ge : lo ≤ p) (hp_le : p ≤ hi)
    (hres : p = base + 1 ∨ p = base + 7 ∨ p = base + 11 ∨ p = base + 13 ∨
            p = base + 17 ∨ p = base + 19 ∨ p = base + 23 ∨ p = base + 29) :
    checkThreePrimeCand ctx bound p = true := by
  unfold checkThreePrimeWheelBlock at hb
  simp only [cond_eq_ite, nat_add_eq] at hb
  have hextract : ∀ x, checkThreePrimeWheelCand ctx bound lo hi x = true → lo ≤ x → x ≤ hi →
      checkThreePrimeCand ctx bound x = true := by
    intro x hx h1 h2
    unfold checkThreePrimeWheelCand at hx
    simp only [cond_eq_ite, nat_blt_eq_decide, decide_eq_true_eq] at hx
    have hnot1 : ¬ (x < lo) := by omega
    have hnot2 : ¬ (hi < x) := by omega
    simp only [hnot1, hnot2, ↓reduceIte] at hx
    exact hx
  split at hb
  · split at hb
    · split at hb
      · split at hb
        · split at hb
          · split at hb
            · split at hb
              · rcases hres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact hextract _ ‹_› hp_ge hp_le
              · exact Bool.noConfusion hb
            · exact Bool.noConfusion hb
          · exact Bool.noConfusion hb
        · exact Bool.noConfusion hb
      · exact Bool.noConfusion hb
    · exact Bool.noConfusion hb
  · exact Bool.noConfusion hb

private lemma sweepThreePrimeWheelBlocks_at {ctx : BranchCtx} {bound lo hi blocks base p : Nat}
    (hs : sweepThreePrimeWheelBlocks ctx bound lo hi blocks base = true)
    (hp_ge : lo ≤ p) (hp_le : p ≤ hi)
    (hdiv30 : base % 30 = 0)
    (hbase_le : base ≤ 30 * (p / 30))
    (hblocks : 30 * (p / 30) < base + 30 * blocks)
    (hcop : p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0) :
    checkThreePrimeCand ctx bound p = true := by
  induction blocks generalizing base with
  | zero => omega
  | succ blocks' ih =>
    unfold sweepThreePrimeWheelBlocks at hs
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_add_eq, decide_eq_true_eq] at hs
    have hnot_gt : ¬ (hi < base) := by omega
    simp only [hnot_gt, ↓reduceIte] at hs
    split at hs
    · rename_i hblk
      by_cases heq : base = 30 * (p / 30)
      · have hmod := mod30_of_coprime hcop.1 hcop.2.1 hcop.2.2
        have hres : p = base + 1 ∨ p = base + 7 ∨ p = base + 11 ∨ p = base + 13 ∨
            p = base + 17 ∨ p = base + 19 ∨ p = base + 23 ∨ p = base + 29 := by omega
        exact checkThreePrimeWheelBlock_at hblk hp_ge hp_le hres
      · exact ih hs (by omega) (by omega) (by omega)
    · exact Bool.noConfusion hs

private lemma checkThreePrimeRange_at {ctx : BranchCtx} {bound lo hi p : Nat}
    (hr : checkThreePrimeRange ctx bound lo hi = true)
    (hp_prime : p.Prime) (hp_odd : p % 2 = 1)
    (hp_ge : lo ≤ p) (hp_le : p ≤ hi)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    checkTwoPrimeWindowAuto (ctx.withExact p 1) bound (p + 2) = true ∧
    (ctx.prefixProd * (p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 4 ≠ 2 * (ctx.prefixProd * (p * p * p * p)) + 1) ∧
    (ctx.prefixProd * (p * p * p * p * ((p + 2) * (p + 2))) > bound ∨
      noSinglePrimeSquareSolution (ctx.withExact p 2) bound (p + 2) = true) ∧
    (ctx.prefixProd * (p * p * p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 6 ≠ 2 * (ctx.prefixProd * (p * p * p * p * p * p)) + 1) := by
  unfold checkThreePrimeRange at hr
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_mul_eq, nat_div_eq,
    nat_sub_eq, nat_add_eq, decide_eq_true_eq] at hr
  have hnot_lt : ¬ (hi < lo) := by omega
  simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true] at hr
  rcases hr with ⟨⟨hok3, hok5⟩, hsweep⟩
  have hcand : checkThreePrimeCand ctx bound p = true := by
    by_cases hp3 : p = 3
    · subst hp3
      have h3 : (decide (lo ≤ 3) && decide (3 ≤ hi)) = true := by simp [hp_ge, hp_le]
      simpa [h3] using hok3
    · by_cases hp5 : p = 5
      · subst hp5
        have h5 : (decide (lo ≤ 5) && decide (5 ≤ hi)) = true := by simp [hp_ge, hp_le]
        simpa [h5] using hok5
      · have hmod3 : p % 3 ≠ 0 := by
          intro hm
          rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
        have hmod5 : p % 5 ≠ 0 := by
          intro hm
          rcases hp_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
        exact sweepThreePrimeWheelBlocks_at hsweep hp_ge hp_le (by omega) (by omega) (by omega)
          ⟨by omega, hmod3, hmod5⟩
  exact checkThreePrimeCand_sound hcand hp_prime hp_not_exact hp_not_excl

private lemma allUnassignedPrimesPresentLoop_at {ps : List Nat} {ctx : BranchCtx}
    {pStart pMax fuel p : Nat}
    (hloop : allUnassignedPrimesPresentLoop ps ctx pStart pMax fuel = true)
    (hp_ge : pStart ≤ p) (hp_le : p ≤ pMax)
    (hpar : p % 2 = pStart % 2)
    (hfuel : p < pStart + 2 * fuel)
    (hp_prime : isPrimeBool p = true) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : ctx.excluded.any (fun r => r == p) = false) :
    p ∈ ps := by
  induction fuel generalizing pStart with
  | zero => omega
  | succ fuel' ih =>
    unfold allUnassignedPrimesPresentLoop at hloop
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq] at hloop
    split at hloop
    · rename_i hgt; simp only [decide_eq_true_eq] at hgt; omega
    · simp only [Bool.and_eq_true] at hloop
      by_cases heq : p = pStart
      · subst heq
        have hthis := hloop.1
        split at hthis
        · simp only [List.any_eq_true, beq_iff_eq] at hthis
          rcases hthis with ⟨p', hmem, rfl⟩
          exact hmem
        · rename_i hneg
          exfalso
          exact hneg (by simp [hp_prime, hp_odd, hp_not_exact, hp_not_excl])
      · exact ih hloop.2 (by omega) (by omega) (by omega)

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
    simp only [checkLeaf, nat_blt_eq_decide, decide_eq_true_eq] at hleaf
    let s : SearchState :=
      { n_l := ctx.forcedDiv, s_l := 0, last_idx := 0, factors := #[],
        sigma_factors := #[], sigma_factors_u64 := #[], active_mask := #[],
        sigma_mod24 := 0, sigma_mod72 := 0, sigma_mod5 := 0, special_factor_parity := 0 }
    have hgt : bound < N := ruleA_safe s bound N hleaf (forcedDiv_dvd hctx) h_qpn.1
    omega
  | sieveMod8 p e q =>
    simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hhas, hq_prime_b⟩, hq_ne2⟩, hq_mod⟩, hdiv_mod⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
    have hq_dvd : q ∣ sigma (p' ^ (2 * e')) := by
      rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
      exact Nat.dvd_of_mod_eq_zero hdiv_mod
    exact rust_sieve_soundness h_qpn hp_prime hq_prime hq_ne2 hq_mod hq_dvd hexact
  | sieveMod3 p e =>
    simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨hhas, hdiv3⟩, hmod3⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have h3_dvd_N : 3 ∣ N := by
      unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv3
      simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv3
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
    simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true, beq_iff_eq] at hleaf
    rcases hleaf with ⟨hhas, hmod5⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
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
      simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
        Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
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
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      rw [hdiv_eq] at hsigma_mul
      by_cases hz1 : z = 1
      · subst hz1
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [hsigma_mul] at hreach
        rcases hreach with h3 | h19
        · exact hleaf.1 h3
        · exact hleaf.2 h19
      · have hz_beq : (z == 1) = false := by simp [hz1]
        simp only [hz_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hleaf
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
  | touchardMod72 =>
    have hreach := reachability_soundness h_qpn
    have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
      (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
      rw [hctx.prefix_sigma]
      conv_lhs => rw [hN_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
    dsimp only [checkLeaf] at hleaf
    rw [cond_eq_ite] at hleaf
    split at hleaf
    · rename_i hdiv3
      have h3_dvd : 3 ∣ N := by
        unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv3
        simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv3
        rcases hdiv3 with ⟨⟨p3, e3⟩, hm3, rfl⟩ | ⟨⟨p3, k3⟩, hm3, rfl⟩
        · rcases hctx.exact_valid 3 e3 hm3 with ⟨_, _, he3, hex3⟩
          exact dvd_trans (dvd_pow_self 3 (by omega)) hex3.1
        · rcases hctx.higher_valid 3 k3 hm3 with ⟨_, hk3, hd3, _⟩
          exact dvd_trans (dvd_pow_self 3 (by omega)) hd3
      have h9_dvd : 9 ∣ N := by
        have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
        have h3m : 3 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (by rw [← hm_sq]; exact h3_dvd)
        rcases h3m with ⟨k, rfl⟩
        rw [hm_sq]
        exact ⟨k ^ 2, by ring⟩
      have hmod9 : sigma N % 9 = 1 := UALBF.QPN.Obstruction.qpn_mod_9_eq_1 h_qpn h9_dvd
      have hmod72 : sigma N % 72 = 19 := by omega
      cases hfs : ctx.fixedSuffix with
      | none =>
        rw [hfs] at hleaf
        simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
          Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        let r := sigma (N / ctx.prefixProd) % 72
        have hr_lt : r < 72 := Nat.mod_lt _ (by decide)
        have hbad := hleaf r hr_lt
        have hmod_eq : sigma N % 72 = (ctx.sigmaPrefix * r) % 72 := by
          rw [hsigma_mul, Nat.mul_mod]
          simp [r]
        rw [hmod_eq] at hmod72
        exact hbad hmod72
      | some z =>
        rw [hfs] at hleaf
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hleaf
        have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
        have hdiv_eq : N / ctx.prefixProd = z * z := by
          rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [hdiv_eq] at hsigma_mul
        by_cases hz1 : z = 1
        · subst hz1
          simp only [beq_self_eq_true, ↓reduceIte] at hleaf
          have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
          rw [hs1, Nat.mul_one] at hsigma_mul
          rw [← hsigma_mul] at hleaf
          exact hleaf hmod72
        · have hz_beq : (z == 1) = false := by simp [hz1]
          simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
          have hz_pos : 0 < z * z := by
            by_contra h0
            have : z * z = 0 := by omega
            rw [this, Nat.mul_zero] at hNz
            have := h_qpn.1
            omega
          rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
          exact hleaf hmod72
    · rw [cond_eq_ite] at hleaf
      split at hleaf
      · rename_i hex3
        have hnot3 : ¬ (3 ∣ N) := by
          simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at hex3
          rcases hex3 with ⟨p, hpmem, rfl⟩
          exact hctx.excluded_not_dvd 3 hpmem
        have hmod24_3 : sigma N % 24 = 3 := by
          have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
          have hnot3m : ¬ (3 ∣ m) := by
            intro h3m
            apply hnot3
            rw [hm_sq]
            exact dvd_pow h3m (by decide)
          have hm_mod3 : m % 3 = 1 ∨ m % 3 = 2 := by
            have : m % 3 ≠ 0 := fun h0 => hnot3m (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hsigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
          have hm2 : (m ^ 2) % 3 = 1 := by
            rw [sq, Nat.mul_mod]
            rcases hm_mod3 with h1 | h2
            · simp [h1]
            · simp [h2]
          have hmod3 : sigma N % 3 = 0 := by omega
          omega
        cases hfs : ctx.fixedSuffix with
        | none =>
          rw [hfs] at hleaf
          simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
            Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
          let r := sigma (N / ctx.prefixProd) % 24
          have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
          have hbad := hleaf r hr_lt
          have hmod_eq : sigma N % 24 = (ctx.sigmaPrefix * r) % 24 := by
            rw [hsigma_mul, Nat.mul_mod]
            simp [r]
          rw [hmod_eq] at hmod24_3
          exact hbad hmod24_3
        | some z =>
          rw [hfs] at hleaf
          simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hleaf
          have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hdiv_eq] at hsigma_mul
          by_cases hz1 : z = 1
          · subst hz1
            simp only [beq_self_eq_true, ↓reduceIte] at hleaf
            have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
            rw [hs1, Nat.mul_one] at hsigma_mul
            rw [← hsigma_mul] at hleaf
            exact hleaf hmod24_3
          · have hz_beq : (z == 1) = false := by simp [hz1]
            simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
            have hz_pos : 0 < z * z := by
              by_contra h0
              have : z * z = 0 := by omega
              rw [this, Nat.mul_zero] at hNz
              have := h_qpn.1
              omega
            rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
            exact hleaf hmod24_3
      · cases hfs : ctx.fixedSuffix with
        | none =>
          rw [hfs] at hleaf
          simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq, nat_beq_eq_beq,
            Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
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
          simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
            Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
          have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hdiv_eq] at hsigma_mul
          by_cases hz1 : z = 1
          · subst hz1
            simp only [beq_self_eq_true, ↓reduceIte] at hleaf
            have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
            rw [hs1, Nat.mul_one] at hsigma_mul
            rw [← hsigma_mul] at hleaf
            rcases hreach with h3 | h19
            · exact hleaf.1 h3
            · exact hleaf.2 h19
          · have hz_beq : (z == 1) = false := by simp [hz1]
            simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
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
  | mod5Reachability =>
    have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
      (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
      rw [hctx.prefix_sigma]
      conv_lhs => rw [hN_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
    have htarget : isTargetMod5 (ctx.primeDivides 5) (sigma N % 5) = true := by
      unfold isTargetMod5
      rw [cond_eq_ite]
      split
      · rename_i hdiv5
        have h5_dvd : 5 ∣ N := by
          unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv5
          simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv5
          rcases hdiv5 with ⟨⟨p5, e5⟩, hm5, rfl⟩ | ⟨⟨p5, k5⟩, hm5, rfl⟩
          · rcases hctx.exact_valid 5 e5 hm5 with ⟨_, _, he5, hex5⟩
            exact dvd_trans (dvd_pow_self 5 (by omega)) hex5.1
          · rcases hctx.higher_valid 5 k5 hm5 with ⟨_, hk5, hd5, _⟩
            exact dvd_trans (dvd_pow_self 5 (by omega)) hd5
        have hmod5 : sigma N % 5 = 1 := UALBF.QPN.Obstruction.qpn_mod_5_eq_1 h_qpn h5_dvd
        simp [hmod5]
      · have ⟨hne0, hne2⟩ := UALBF.QPN.Obstruction.qpn_mod_5_neq h_qpn
        have hlt : sigma N % 5 < 5 := Nat.mod_lt _ (by decide)
        simp only [nat_beq_eq_beq, Bool.or_eq_true, beq_iff_eq]
        omega
    unfold checkLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      simp only [List.all_eq_true, List.mem_range, nat_mod_eq, nat_mul_eq,
        Bool.not_eq_true'] at hleaf
      let r := sigma (N / ctx.prefixProd) % 5
      have hr_lt : r < 5 := Nat.mod_lt _ (by decide)
      have hbad := hleaf r hr_lt
      have hmod_eq : sigma N % 5 = (ctx.sigmaPrefix * r) % 5 := by
        rw [hsigma_mul, Nat.mul_mod]
        simp [r]
      rw [hmod_eq] at htarget
      rw [hbad] at htarget
      exact Bool.false_ne_true htarget
    | some z =>
      rw [hfs] at hleaf
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true'] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      rw [hdiv_eq] at hsigma_mul
      by_cases hz1 : z = 1
      · subst hz1
        simp only [beq_self_eq_true, ↓reduceIte] at hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [← hsigma_mul] at hleaf
        rw [hleaf] at htarget
        exact Bool.false_ne_true htarget
      · have hz_beq : (z == 1) = false := by simp [hz1]
        simp only [hz_beq, Bool.false_eq_true, ↓reduceIte] at hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
        rw [hleaf] at htarget
        exact Bool.false_ne_true htarget
  | specialFactorParity =>
    have hodd_special : Odd (UALBF.QPN.PrasadSunitha.specialFactors N).card :=
      UALBF.QPN.PrasadSunitha.qpn_odd_special_factors h_qpn
    have hcount_eq_filter :
        countSpecialExact ctx.exactVals =
          (ctx.exactVals.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)).length := by
      have hfold : ∀ (xs : List (Nat × Nat)) (init : Nat),
          xs.foldl
            (fun acc pe =>
              cond (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1)
                (Nat.add acc 1) acc)
            init =
          init + (xs.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)).length := by
        intro xs
        induction xs with
        | nil => intro init; simp
        | cons pe rest ih =>
          intro init
          rw [List.foldl_cons, List.filter_cons]
          have hcond :
              (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1) =
                (pe.1 % 4 == 1 && pe.2 % 2 == 1) := by
            simp [nat_beq_eq_beq, nat_mod_eq]
          rw [hcond]
          cases hpe : (pe.1 % 4 == 1 && pe.2 % 2 == 1)
          · simpa [cond_eq_ite] using ih init
          · rw [cond_eq_ite, if_pos rfl, if_pos rfl, nat_add_eq, ih (init + 1), List.length_cons]
            omega
      unfold countSpecialExact
      simpa using hfold ctx.exactVals 0
    have hcard_of_sub :
        (∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd) →
        (UALBF.QPN.PrasadSunitha.specialFactors N).card = countSpecialExact ctx.exactVals := by
      intro hsub
      let filt := ctx.exactVals.filter (fun pe => pe.1 % 4 == 1 && pe.2 % 2 == 1)
      let ps := filt.map Prod.fst
      have hps_nodup : ps.Nodup :=
        hctx.exact_nodup.sublist ((List.filter_sublist).map Prod.fst)
      have hset_eq : UALBF.QPN.PrasadSunitha.specialFactors N = ps.toFinset := by
        ext q
        simp only [UALBF.QPN.PrasadSunitha.specialFactors, Finset.mem_filter,
          Nat.mem_primeFactors, List.mem_toFinset, ps, filt, List.mem_map, List.mem_filter,
          Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨hq_prime, hq_dvd, hN_ne⟩, hq4, hfac⟩
          have hq_pref : q ∣ ctx.prefixProd := hsub q (by
            simp only [UALBF.QPN.PrasadSunitha.specialFactors, Finset.mem_filter,
              Nat.mem_primeFactors]
            exact ⟨⟨hq_prime, hq_dvd, hN_ne⟩, hq4, hfac⟩)
          rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he_mem⟩
          rcases hctx.exact_valid q e he_mem with ⟨_, _, _, hex⟩
          have hfac_eq : N.factorization q = 2 * e := by
            have hle : 2 * e ≤ N.factorization q :=
              (hq_prime.pow_dvd_iff_le_factorization hN_ne).mp hex.1
            have hlt : ¬ (2 * e + 1 ≤ N.factorization q) := fun h =>
              hex.2 ((hq_prime.pow_dvd_iff_le_factorization hN_ne).mpr h)
            omega
          refine ⟨(q, e), ⟨he_mem, hq4, by omega⟩, rfl⟩
        · rintro ⟨⟨p, e⟩, ⟨hmem, hp4, he2⟩, rfl⟩
          dsimp only at hp4 he2 ⊢
          rcases hctx.exact_valid p e hmem with ⟨hp_prime, _, he1, hex⟩
          have hN_ne : N ≠ 0 := by have := h_qpn.1; omega
          have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hex.1
          have hfac_eq : N.factorization p = 2 * e := by
            have hle : 2 * e ≤ N.factorization p :=
              (hp_prime.pow_dvd_iff_le_factorization hN_ne).mp hex.1
            have hlt : ¬ (2 * e + 1 ≤ N.factorization p) := fun h =>
              hex.2 ((hp_prime.pow_dvd_iff_le_factorization hN_ne).mpr h)
            omega
          exact ⟨⟨hp_prime, hp_dvd, hN_ne⟩, hp4, by omega⟩
      rw [hset_eq, List.toFinset_card_of_nodup hps_nodup, List.length_map, hcount_eq_filter]
    unfold checkLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | some z =>
      rw [hfs] at hleaf
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq] at hleaf
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      by_cases hz1 : z = 1
      · subst hz1
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hleaf
        have hN_pref : N = ctx.prefixProd := by simpa using hNz
        have hsub : ∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd := by
          intro q hq
          rw [← hN_pref]
          exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
        have hcard := hcard_of_sub hsub
        rw [← hcard] at hleaf
        rcases hodd_special with ⟨k, hk⟩
        omega
      · have hz_beq : (z == 1) = false := by simp [hz1]
        simp only [hz_beq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
          have hdiv_eq : N / ctx.prefixProd = z * z := by
            rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [hctx.prefix_sigma, ← hdiv_eq]
          conv_lhs => rw [hN_eq]
          unfold sigma
          exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at hleaf
        have hmod4 : sigma N % 4 = 3 := UALBF.QPN.Obstruction.qpn_mod_4_eq_3 h_qpn
        exact hleaf hmod4
    | none =>
      rw [hfs] at hleaf
      simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at hleaf
      rcases hleaf with ⟨⟨hhi_no1, hno_fits⟩, heven⟩
      have hsub : ∀ q ∈ UALBF.QPN.PrasadSunitha.specialFactors N, q ∣ ctx.prefixProd := by
        intro q hq
        by_contra hnot_pref
        have hq_pf := (Finset.mem_filter.mp hq).1
        have hq4 : q % 4 = 1 := (Finset.mem_filter.mp hq).2.1
        have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_pf).1
        have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq_pf).2.1
        have hnot_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
          intro k hmem
          rw [List.all_eq_true] at hhi_no1
          have hbad := hhi_no1 (q, k) hmem
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hbad
          exact hbad hq4
        have hq_min : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd hnot_pref hnot_hi
        have hq_ge5 : 5 ≤ q := by
          have := hq_prime.two_le
          omega
        have hq1_spec : ∀ m, nextMod4Eq1 m % 4 = 1 ∧ ∀ x, m ≤ x → x % 4 = 1 → nextMod4Eq1 m ≤ x := by
          intro m
          unfold nextMod4Eq1
          simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, beq_iff_eq]
          split
          · exact ⟨by omega, fun x _ _ => by omega⟩
          · split
            · exact ⟨by omega, fun x _ _ => by omega⟩
            · split
              · exact ⟨by omega, fun x _ _ => by omega⟩
              · exact ⟨by omega, fun x _ _ => by omega⟩
        have hq1_le : nextMod4Eq1 (max 5 ctx.minPrime) ≤ q :=
          (hq1_spec (max 5 ctx.minPrime)).2 q (Nat.max_le.mpr ⟨hq_ge5, hq_min⟩) hq4
        have hq1_mod4 : nextMod4Eq1 (max 5 ctx.minPrime) % 4 = 1 :=
          (hq1_spec (max 5 ctx.minPrime)).1
        have hforced_q2 : ctx.forcedDiv * (q * q) ≤ N := by
          have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
          have hqm : q ∣ m := Nat.Prime.dvd_of_dvd_pow hq_prime (by rw [← hm_sq]; exact hq_dvd)
          have hq2_dvd : q * q ∣ N := by
            rcases hqm with ⟨k, rfl⟩
            rw [hm_sq]
            exact ⟨k * k, by ring⟩
          have hcop_pref : ctx.prefixProd.Coprime (q * q) := by
            have h1 : ctx.prefixProd.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr hnot_pref).symm
            exact h1.mul_right h1
          have hcop_hi : (higherDivProd ctx.higherDivs).Coprime (q * q) := by
            have hq_not_map : q ∉ ctx.higherDivs.map Prod.fst := by
              intro hm
              rw [List.mem_map] at hm
              rcases hm with ⟨⟨p', k'⟩, hpk, rfl⟩
              exact hnot_hi k' hpk
            have h1 : q.Coprime (higherDivProd ctx.higherDivs) :=
              higherDivProd_coprime_prime hq_prime ctx.higherDivs
                (fun p k hm => (hctx.higher_valid p k hm).1) hq_not_map
            exact h1.symm.mul_right h1.symm
          have hcop_forced : ctx.forcedDiv.Coprime (q * q) := by
            unfold BranchCtx.forcedDiv
            exact hcop_pref.mul_left hcop_hi
          have hmul_dvd : ctx.forcedDiv * (q * q) ∣ N :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_forced (forcedDiv_dvd hctx) hq2_dvd
          exact Nat.le_of_dvd h_qpn.1 hmul_dvd
        have haux_contra : ∀ (fuel q0 : Nat),
            noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv q0 fuel = true →
            q0 % 4 = 1 → q0 ≤ q → False := by
          intro fuel
          induction fuel with
          | zero =>
            intro q0 h0 _ hq0_le
            unfold noMod4Eq1PrimeFitsAux at h0
            simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at h0
            have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le hq0_le)
            omega
          | succ fuel' ih =>
            intro q0 hs hq0_4 hq0_le
            unfold noMod4Eq1PrimeFitsAux at hs
            rw [cond_eq_ite] at hs
            split at hs
            · rename_i hlt
              simp only [nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at hlt
              have hle : ctx.forcedDiv * (q0 * q0) ≤ ctx.forcedDiv * (q * q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq0_le hq0_le)
              omega
            · rw [cond_eq_ite] at hs
              split at hs
              · exact Bool.false_ne_true hs
              · rename_i hnot_cand
                have hne : q0 ≠ q := by
                  intro heq
                  subst heq
                  apply hnot_cand
                  have hp_b : isPrimeBool q0 = true := isPrimeBool_complete hq_prime
                  have hnot_ex : ctx.hasExactPrime q0 = false := by
                    cases h : ctx.hasExactPrime q0
                    · rfl
                    · exfalso
                      unfold BranchCtx.hasExactPrime at h
                      simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                      rcases h with ⟨⟨p', e'⟩, hmem, rfl⟩
                      exact hnot_pref ((hctx.prefix_prime_dvd p' hq_prime).mpr ⟨e', hmem⟩)
                  have hnot_excl : ctx.excluded.any (fun r => Nat.beq r q0) = false := by
                    cases h : ctx.excluded.any (fun r => Nat.beq r q0)
                    · rfl
                    · exfalso
                      simp only [nat_beq_eq_beq, List.any_eq_true, beq_iff_eq] at h
                      rcases h with ⟨r, hrmem, rfl⟩
                      exact hctx.excluded_not_dvd r hrmem hq_dvd
                  rw [hp_b, hnot_ex, hnot_excl]
                  rfl
                exact ih (q0 + 4) hs (by omega) (by omega)
        exact haux_contra 64 (nextMod4Eq1 (max 5 ctx.minPrime)) hno_fits hq1_mod4 hq1_le
      have hcard := hcard_of_sub hsub
      rw [← hcard] at heven
      rcases hodd_special with ⟨k, hk⟩
      omega
  | prasadSunitha primeLimit components =>
    simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
      Bool.and_eq_true, decide_eq_true_eq] at hleaf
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
        have hmem_c := hall_odd q (List.mem_range.mpr (by rw [nat_add_eq]; omega))
        simp only [cond_eq_ite, nat_mod_eq, nat_beq_eq_beq, isPrimeBool_complete hq_prime,
          hq_odd, beq_self_eq_true, hq_not_ex, Bool.not_false, Bool.and_self, ↓reduceIte,
          List.any_eq_true, beq_iff_eq] at hmem_c
        rcases hmem_c with ⟨c, hcmem, rfl⟩
        exact hcmem
    have hps := prasad_sunitha_component_bound_qpn h_qpn hcop15 hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | eulerCeiling =>
    unfold checkLeaf at hleaf
    simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hleaf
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
        l.foldl (fun acc p => Nat.mul acc p) init = init * l.prod := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons, List.prod_cons]
        rw [ih, nat_mul_eq, Nat.mul_assoc]
    have hden_fold : ∀ (l : List Nat) (init : Nat),
        l.foldl (fun acc p => Nat.mul acc (Nat.sub p 1)) init = init * (l.map (fun p => p - 1)).prod := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih, nat_mul_eq, nat_sub_eq, Nat.mul_assoc]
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
      simp only [cond_eq_ite, nat_beq_eq_beq]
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
    simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
      Bool.and_eq_true, decide_eq_true_eq] at hleaf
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
        have hmem_c := hall_odd q (List.mem_range.mpr (by rw [nat_add_eq]; omega))
        simp only [cond_eq_ite, nat_mod_eq, nat_beq_eq_beq, isPrimeBool_complete hq_prime,
          hq_odd, beq_self_eq_true, hq_not_ex, Bool.not_false, Bool.and_self, ↓reduceIte,
          List.any_eq_true, beq_iff_eq] at hmem_c
        rcases hmem_c with ⟨c, hcmem, rfl⟩
        exact hcmem
    have hps := coprime_3_component_bound_qpn h_qpn hcop3 hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | div3Omega7 primeLimit components =>
    simp only [checkLeaf, nat_add_eq, nat_blt_eq_decide, nat_div_eq, nat_mul_eq, nat_beq_eq_beq,
      Bool.and_eq_true, decide_eq_true_eq] at hleaf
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
        have hmem_c := hall_odd q (List.mem_range.mpr (by rw [nat_add_eq]; omega))
        simp only [cond_eq_ite, nat_mod_eq, nat_beq_eq_beq, isPrimeBool_complete hq_prime,
          hq_odd, beq_self_eq_true, hq_not_ex, Bool.not_false, Bool.and_self, ↓reduceIte,
          List.any_eq_true, beq_iff_eq] at hmem_c
        rcases hmem_c with ⟨c, hcmem, rfl⟩
        exact hcmem
    have hps := baseline_component_bound_qpn h_qpn hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | mod8ExpBound p e =>
    simp only [checkLeaf, nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hleaf
    rcases hleaf with ⟨hhas, hcond⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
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
    rcases hcond with (⟨hmod3, hne4⟩ | ⟨⟨hmod5, hne0⟩, hne6⟩) | ⟨⟨hmod1, hne0⟩, hne2⟩
    · have h4 := qpn_exp_mod8_3 h_qpn hp_pf hmod3
      rw [hfac_eq] at h4
      exact hne4 h4
    · have h8 := qpn_exp_mod8_5 h_qpn hp_pf hmod5
      rw [hfac_eq] at h8
      rcases h8 with h0 | h6
      · exact hne0 h0
      · exact hne6 h6
    · have h8 := qpn_exp_mod8_1 h_qpn hp_pf hmod1
      rw [hfac_eq] at h8
      rcases h8 with h0 | h2
      · exact hne0 h0
      · exact hne2 h2
  | suffixCongruence =>
    unfold checkLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      simp at hleaf
    | some z =>
      rw [hfs] at hleaf
      simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, nat_mul_eq,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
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
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mul_eq, nat_add_eq, beq_self_eq_true,
          ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [← hsigma_mul, ← hNz] at hleaf
        exact hleaf h_qpn.2
      · have hz_beq : (z == 1) = false := by simp [hz1]
        simp only [cond_eq_ite, nat_beq_eq_beq, nat_mul_eq, nat_add_eq, hz_beq,
          Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul, ← hNz] at hleaf
        exact hleaf h_qpn.2
  | abundancyOverflow =>
    simp only [checkLeaf, nat_blt_eq_decide, nat_add_eq, nat_mul_eq, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hleaf
    have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
      (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hR_pos : 1 ≤ N / ctx.prefixProd := by
      by_contra h0
      have h0' : N / ctx.prefixProd = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.mul_zero] at hN_eq
      have := h_qpn.1
      omega
    have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
      rw [hctx.prefix_sigma]
      conv_lhs => rw [hN_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
    have hqpn_eq : sigma N = 2 * N + 1 := h_qpn.2
    rcases hleaf with hstrict | ⟨hhi_ne, hgt2⟩
    · have hsigma_R_ge : N / ctx.prefixProd ≤ sigma (N / ctx.prefixProd) := by
        unfold sigma
        have hmem : N / ctx.prefixProd ∈ (N / ctx.prefixProd).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
      nlinarith
    · cases hhd : ctx.higherDivs with
      | nil => rw [hhd] at hhi_ne; simp at hhi_ne
      | cons pk rest =>
        rcases pk with ⟨p, k⟩
        have hmem : (p, k) ∈ ctx.higherDivs := by rw [hhd]; exact List.mem_cons_self ..
        rcases hctx.higher_valid p k hmem with ⟨hp_prime, hk1, hpk_dvd, hp_not_pref⟩
        have hp_dvd_N : p ∣ N := dvd_trans (dvd_pow_self p (by omega)) hpk_dvd
        have hp_cop : p.Coprime ctx.prefixProd := hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
        have hp_dvd_R : p ∣ N / ctx.prefixProd := by
          rw [hN_eq] at hp_dvd_N
          exact hp_cop.dvd_of_dvd_mul_left hp_dvd_N
        have hR_gt1 : 1 < N / ctx.prefixProd :=
          lt_of_lt_of_le hp_prime.one_lt (Nat.le_of_dvd (by omega) hp_dvd_R)
        have hsigma_R_ge : N / ctx.prefixProd + 1 ≤ sigma (N / ctx.prefixProd) := by
          unfold sigma
          have hmem1 : 1 ∈ (N / ctx.prefixProd).divisors :=
            Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
          have hmemR : N / ctx.prefixProd ∈ (N / ctx.prefixProd).divisors :=
            Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
          have hsub : ({1, N / ctx.prefixProd} : Finset Nat) ⊆ (N / ctx.prefixProd).divisors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
          rw [Finset.sum_pair (by omega : 1 ≠ N / ctx.prefixProd)] at hsum
          simp only [id_eq] at hsum
          omega
        have hpref_pos := hctx.prefix_pos
        nlinarith
  | abundancyStarvation qs T | abundancyTailBound qs T =>
    simp only [checkLeaf, checkAbundancyStarvation, nat_ble_eq_decide, nat_blt_eq_decide,
      nat_sub_eq, nat_mul_eq, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with ⟨⟨⟨hm3, hm_le_T⟩, hinc⟩, ⟨⟨hcomp, hbound_gt⟩, habund_le⟩⟩
    set m := nextOdd ctx.minPrime
    have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
    rcases strictlyIncreasingInRange_sound hinc with ⟨hqs_nd, hqs_range⟩
    rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
    have hN_pos : 0 < N := h_qpn.1
    rcases higher_part_decomposition ctx.higherDivs N hN_pos
        (fun p k hm => ⟨(hctx.higher_valid p k hm).1, (hctx.higher_valid p k hm).2.1,
          (hctx.higher_valid p k hm).2.2.1⟩)
        hctx.higher_nodup with
      ⟨nh, hnh_pos, hnh_dvd, hnh_cop, hprod_dvd, hsigma_nh, hprime_nh⟩
    have hcop_pref_nh : ctx.prefixProd.Coprime nh := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      rcases Nat.exists_prime_and_dvd hne1 with ⟨q, hq, hqdvd⟩
      have hq_pref : q ∣ ctx.prefixProd := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
      have hq_nh : q ∣ nh := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
      have hq_mem : q ∈ ctx.higherDivs.map Prod.fst := (hprime_nh q hq).mp hq_nh
      rw [List.mem_map] at hq_mem
      rcases hq_mem with ⟨⟨q', k'⟩, hm, rfl⟩
      exact (hctx.higher_valid q' k' hm).2.2.2 hq_pref
    have hLH_dvd : ctx.prefixProd * nh ∣ N :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pref_nh hctx.prefix_dvd hnh_dvd
    have hLH_pos : 0 < ctx.prefixProd * nh := Nat.mul_pos hctx.prefix_pos hnh_pos
    set nt := N / (ctx.prefixProd * nh)
    have hN_split : N = ctx.prefixProd * nh * nt := (Nat.mul_div_cancel' hLH_dvd).symm
    have hnt_pos : 0 < nt := by
      by_contra h0
      have h0' : nt = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.mul_zero] at hN_split
      omega
    have hcop_LH_nt : (ctx.prefixProd * nh).Coprime nt := by
      apply Nat.Coprime.mul_left
      · have hnt_dvd : nt ∣ N / ctx.prefixProd := by
          rcases hLH_dvd with ⟨r, hr⟩
          have h1 : nt = r := by
            rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
          have h2 : N / ctx.prefixProd = nh * r := by
            rw [hr, Nat.mul_assoc, Nat.mul_div_cancel_left _ hctx.prefix_pos]
          rw [h1, h2]
          exact dvd_mul_left r nh
        exact Nat.Coprime.coprime_dvd_right hnt_dvd hctx.prefix_coprime
      · have hnt_dvd : nt ∣ N / nh := by
          rcases hLH_dvd with ⟨r, hr⟩
          have h1 : nt = r := by
            rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
          have h2 : N / nh = ctx.prefixProd * r := by
            have hr' : N = nh * (ctx.prefixProd * r) := by rw [hr]; ring
            rw [hr', Nat.mul_div_cancel_left _ hnh_pos]
          rw [h1, h2]
          exact dvd_mul_left r ctx.prefixProd
        exact Nat.Coprime.coprime_dvd_right hnt_dvd hnh_cop
    set S := nt.primeFactors
    have hS_info : ∀ q ∈ S, m ≤ q ∧ q.Prime ∧
        q ∉ ctx.exactVals.map Prod.fst ∧
        q ∉ ctx.higherDivs.map Prod.fst ∧
        q ∉ ctx.excluded := by
      intro q hq
      have hpf := Nat.mem_primeFactors.mp hq
      have hq_dvd_N : q ∣ N := by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _
      have hq_odd := odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N
      have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
        intro hd
        have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
          Nat.dvd_gcd (dvd_mul_of_dvd_left hd nh) hpf.2.1
        rw [hcop_LH_nt.gcd_eq_one] at hgcd
        exact hpf.1.not_dvd_one hgcd
      have hq_not_exact : q ∉ ctx.exactVals.map Prod.fst := by
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨⟨q', e'⟩, hme, rfl⟩
        exact hq_not_pref ((hctx.prefix_prime_dvd q' hpf.1).mpr ⟨e', hme⟩)
      have hq_not_hi : q ∉ ctx.higherDivs.map Prod.fst := by
        intro hm
        have hq_nh : q ∣ nh := (hprime_nh q hpf.1).mpr hm
        have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
          Nat.dvd_gcd (dvd_mul_of_dvd_right hq_nh ctx.prefixProd) hpf.2.1
        rw [hcop_LH_nt.gcd_eq_one] at hgcd
        exact hpf.1.not_dvd_one hgcd
      have hq_not_excl : q ∉ ctx.excluded := fun hm => hctx.excluded_not_dvd q hm hq_dvd_N
      have hq_ge_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref
        (fun k hk => hq_not_hi (List.mem_map.mpr ⟨(q, k), hk, rfl⟩))
      exact ⟨nextOdd_le_of_odd hq_odd hq_ge_min, hpf.1, hq_not_exact, hq_not_hi, hq_not_excl⟩
    have hhead : ∀ p ∈ S, p < T → p ∈ qs := by
      intro p hp hpT
      rcases hS_info p hp with ⟨hp_ge, hp_prime, hp_not_ex, hp_not_hi, hp_not_excl⟩
      have hmem := checkCompOutside_sound (T - m) m hcomp p hp_ge (by omega) hp_prime
      simp only [List.mem_append] at hmem
      rcases hmem with ((h1 | h2) | h3) | h4
      · exact h1
      · exact absurd h2 hp_not_ex
      · exact absurd h3 hp_not_hi
      · exact absurd h4 hp_not_excl
    have hsq_dvd_nt : (∏ q ∈ S, (q * q)) ∣ nt := by
      set L := S.sort (· ≤ ·)
      have hL_nd : L.Nodup := Finset.sort_nodup _ _
      have hL_mem : ∀ q, q ∈ L ↔ q ∈ S := fun q => Finset.mem_sort _
      have haux : ∀ (xs : List Nat), xs.Nodup → (∀ q ∈ xs, q.Prime ∧ q * q ∣ nt) →
          (xs.map (fun q => q * q)).prod ∣ nt := by
        intro xs hnd hall
        induction xs with
        | nil => simp
        | cons x rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons]
          rcases hall x (List.mem_cons_self ..) with ⟨hx_prime, hx_sq_dvd⟩
          have hrest_dvd := ih hnd.2 (fun q hq => hall q (List.mem_cons_of_mem _ hq))
          have hcop_x : (x * x).Coprime (rest.map (fun q => q * q)).prod := by
            have hcop_single : ∀ ys : List Nat, (∀ y ∈ ys, y.Prime ∧ x ≠ y) →
                (x * x).Coprime (ys.map (fun q => q * q)).prod := by
              intro ys hys
              induction ys with
              | nil => simp
              | cons y ys' ihy =>
                simp only [List.map_cons, List.prod_cons]
                rcases hys y (List.mem_cons_self ..) with ⟨hy_prime, hxy⟩
                have hc : x.Coprime y := (Nat.coprime_primes hx_prime hy_prime).mpr hxy
                have hc2 : (x * x).Coprime (y * y) :=
                  Nat.Coprime.mul_left (Nat.Coprime.mul_right hc hc) (Nat.Coprime.mul_right hc hc)
                exact Nat.Coprime.mul_right hc2 (ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz)))
            exact hcop_single rest (fun y hy => ⟨(hall y (List.mem_cons_of_mem _ hy)).1,
              fun heq => hnd.1 (heq ▸ hy)⟩)
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_x hx_sq_dvd hrest_dvd
      have hprod_eq : (L.map (fun q => q * q)).prod = ∏ q ∈ S, (q * q) :=
        list_sort_prod_eq_finset_prod S (fun q => q * q)
      rw [← hprod_eq]
      apply haux L hL_nd
      intro q hq
      have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
      refine ⟨hpf.1, ?_⟩
      have hq_dvd_N : q ∣ N := by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _
      have hq_dvd_root : q ∣ rootN := hpf.1.dvd_of_dvd_pow (by rw [← hrootN]; exact hq_dvd_N)
      have hq2_dvd_N : q * q ∣ N := by
        rcases hq_dvd_root with ⟨r, hr⟩
        exact ⟨r * r, by rw [hrootN, hr]; ring⟩
      have hq_not_LH : ¬ (q ∣ ctx.prefixProd * nh) := by
        intro hd
        have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt := Nat.dvd_gcd hd hpf.2.1
        rw [hcop_LH_nt.gcd_eq_one] at hgcd
        exact hpf.1.not_dvd_one hgcd
      have hcop_q2 : (q * q).Coprime (ctx.prefixProd * nh) := by
        have hc := hpf.1.coprime_iff_not_dvd.mpr hq_not_LH
        exact Nat.Coprime.mul_left hc hc
      rw [hN_split] at hq2_dvd_N
      exact hcop_q2.dvd_of_dvd_mul_left hq2_dvd_N
    have hcard_le : S.card ≤ qs.length := by
      by_contra hgt
      have hge : qs.length + 1 ≤ S.card := by omega
      have hsq_bound := sq_head_tail_bound S qs T hqs_nd (fun q hq => (hqs_range q hq).2) hhead hge
      have h2 : (∏ q ∈ S, (q * q)) ≤ nt := Nat.le_of_dvd hnt_pos hsq_dvd_nt
      have h3 : ctx.forcedDiv ≤ ctx.prefixProd * nh := by
        unfold BranchCtx.forcedDiv
        exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hnh_pos hprod_dvd)
      have h4 : ctx.forcedDiv * prodSqList qs * (T * T) ≤ N := by
        calc ctx.forcedDiv * prodSqList qs * (T * T)
            = ctx.forcedDiv * (prodSqList qs * (T * T)) := by ring
          _ ≤ (ctx.prefixProd * nh) * nt := Nat.mul_le_mul h3 (le_trans hsq_bound h2)
          _ = N := hN_split.symm
      omega
    have hnt_sigma := sigma_mul_primeFactors_le nt hnt_pos
    have hS2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (hS_info p hp).2.1.two_le
    have hqs2 : ∀ q ∈ qs, 2 ≤ q ∧ q < T := fun q hq => ⟨by have := (hqs_range q hq).1; omega, (hqs_range q hq).2⟩
    have h_eb := nat_euler_head_tail_bound S qs T hqs_nd (by omega) hS2 hhead hqs2 hcard_le
    have hnt_den_pos : 0 < ∏ q ∈ S, (q - 1) := by
      apply Finset.prod_pos
      intro q hq
      have := hS2 q hq
      omega
    have hnt_tail : sigma nt * prodPredList qs ≤ nt * prodList qs := by
      have hmul : sigma nt * prodPredList qs * (∏ q ∈ S, (q - 1)) ≤
          nt * prodList qs * (∏ q ∈ S, (q - 1)) := by
        calc sigma nt * prodPredList qs * (∏ q ∈ S, (q - 1))
            = (sigma nt * (∏ q ∈ S, (q - 1))) * prodPredList qs := by ring
          _ ≤ (nt * (∏ q ∈ S, q)) * prodPredList qs := Nat.mul_le_mul_right _ hnt_sigma
          _ = nt * ((∏ q ∈ S, q) * prodPredList qs) := by ring
          _ ≤ nt * ((∏ q ∈ S, (q - 1)) * prodList qs) := Nat.mul_le_mul_left _ h_eb
          _ = nt * prodList qs * (∏ q ∈ S, (q - 1)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hnt_den_pos
    have hsigma_N : sigma N = ctx.sigmaPrefix * sigma nh * sigma nt := by
      rw [hctx.prefix_sigma]
      conv_lhs => rw [hN_split]
      unfold sigma
      rw [Nat.Coprime.sum_divisors_mul hcop_LH_nt, Nat.Coprime.sum_divisors_mul hcop_pref_nh]
    set aNum := ctx.sigmaPrefix * higherDivNum ctx.higherDivs * prodList qs
    set aDen := ctx.prefixProd * higherDivDen ctx.higherDivs * prodPredList qs
    have haDen_pos : 0 < aDen :=
      Nat.mul_pos (Nat.mul_pos hctx.prefix_pos
        (higherDivDen_pos ctx.higherDivs (fun p k hm => (hctx.higher_valid p k hm).1)))
        (prodPredList_pos (fun q hq => (hqs2 q hq).1))
    have hsigma_le : sigma N * aDen ≤ N * aNum := by
      rw [hsigma_N, hN_split]
      calc ctx.sigmaPrefix * sigma nh * sigma nt *
            (ctx.prefixProd * higherDivDen ctx.higherDivs * prodPredList qs)
          = ctx.sigmaPrefix * ctx.prefixProd *
            ((sigma nh * higherDivDen ctx.higherDivs) * (sigma nt * prodPredList qs)) := by ring
        _ ≤ ctx.sigmaPrefix * ctx.prefixProd *
            ((nh * higherDivNum ctx.higherDivs) * (nt * prodList qs)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hsigma_nh hnt_tail)
        _ = ctx.prefixProd * nh * nt * aNum := by ring
    have hle2 : sigma N * aDen ≤ (2 * N) * aDen := by
      calc sigma N * aDen ≤ N * aNum := hsigma_le
        _ ≤ N * (2 * aDen) := Nat.mul_le_mul_left N habund_le
        _ = (2 * N) * aDen := by ring
    have hsigma_le_2N : sigma N ≤ 2 * N := Nat.le_of_mul_le_mul_right hle2 haDen_pos
    have hqpn_eq := h_qpn.2
    omega
  | prefixSigmaCoprime d =>
    simp only [checkLeaf, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hleaf
    rcases hleaf with ⟨⟨hd_gt1, hd_pref⟩, hd_sig⟩
    have hd_dvd_pref : d ∣ ctx.prefixProd := Nat.dvd_of_mod_eq_zero hd_pref
    have hd_dvd_sig : d ∣ ctx.sigmaPrefix := Nat.dvd_of_mod_eq_zero hd_sig
    have hd_dvd_N : d ∣ N := dvd_trans hd_dvd_pref hctx.prefix_dvd
    have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
      (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
      rw [hctx.prefix_sigma]
      conv_lhs => rw [hN_eq]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
    have hd_dvd_sigmaN : d ∣ sigma N := by
      rw [hsigma_mul]
      exact dvd_mul_of_dvd_left hd_dvd_sig _
    have hd_dvd_2N : d ∣ 2 * N := dvd_mul_of_dvd_right hd_dvd_N 2
    have hd_dvd_2N1 : d ∣ 2 * N + 1 := by rw [← h_qpn.2]; exact hd_dvd_sigmaN
    have hd_dvd_1 : d ∣ 1 := (Nat.dvd_add_right hd_dvd_2N).mp hd_dvd_2N1
    have hd_le_1 : d ≤ 1 := Nat.le_of_dvd (by decide) hd_dvd_1
    omega
  | lastPrimeDiscriminant | singlePrimeQuadratic =>
    simp only [checkLeaf, checkLastPrimeDiscriminant, nat_ble_eq_decide, nat_blt_eq_decide,
      nat_beq_eq_beq, nat_add_eq, nat_mul_eq, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hhi_empty, hm3⟩, hm4_gt⟩, hnot_nl⟩, hno_sq⟩
    set m := nextOdd ctx.minPrime
    have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
    rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
    set R := N / ctx.prefixProd
    have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hR_pos : 0 < R := by
      by_contra h0
      have h0' : R = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.mul_zero] at hN_eq
      have := h_qpn.1
      omega
    have hR_prime_ge : ∀ q ∈ R.primeFactors, m ≤ q ∧ q % 2 = 1 ∧ ¬ (q ∣ ctx.prefixProd) := by
      intro q hq
      have hpf := Nat.mem_primeFactors.mp hq
      have hq_dvd_N : q ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hpf.2.1 _
      have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
        intro hd
        have hgcd : q ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hpf.2.1
        rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
        exact hpf.1.not_dvd_one hgcd
      have hq_odd := odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N
      have hq_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref (by simp [hhi_nil])
      exact ⟨nextOdd_le_of_odd hq_odd hq_min, hq_odd, hq_not_pref⟩
    have hR_sq : ∃ z, R = z * z := by
      rcases hctx.prefix_sq with ⟨a, ha⟩
      have ha2 : a ^ 2 ∣ rootN ^ 2 := by rw [← ha, ← hrootN]; exact hctx.prefix_dvd
      rcases (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ha2 with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have h1 : ctx.prefixProd * R = ctx.prefixProd * (z * z) := by
        rw [← hN_eq, hrootN, hz, ha]; ring
      exact Nat.eq_of_mul_eq_mul_left hctx.prefix_pos h1
    rcases hR_sq with ⟨z, hz⟩
    by_cases hR1 : R = 1
    · rw [hR1, Nat.mul_one] at hN_eq
      have hsig : sigma N = ctx.sigmaPrefix := by rw [hN_eq, hctx.prefix_sigma]
      have hqpn_eq := h_qpn.2
      rw [hsig, hN_eq] at hqpn_eq
      exact hnot_nl hqpn_eq
    · have hR_gt1 : 1 < R := by omega
      rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hR_gt1) with ⟨q, hq_prime, hq_dvd_R⟩
      have hq_mem : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_ge q hq_mem with ⟨hq_ge, hq_odd, hq_not_pref⟩
      have hq_dvd_z : q ∣ z := (hq_prime.dvd_mul.mp (by rw [← hz]; exact hq_dvd_R)).elim id id
      rcases hq_dvd_z with ⟨u, hu⟩
      have hR_qu : R = q * q * (u * u) := by rw [hz, hu]; ring
      have hu_pos : 0 < u := by
        by_contra h0
        have : u = 0 := by omega
        rw [this] at hR_qu
        simp at hR_qu
        omega
      by_cases hu1 : u = 1
      · subst hu1
        simp only [Nat.mul_one] at hR_qu
        rw [hR_qu] at hN_eq
        exact noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hq_prime hq_odd hq_ge hq_not_pref hN_eq
      · have hu_gt1 : 1 < u := by omega
        rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hu_gt1) with ⟨r, hr_prime, hr_dvd_u⟩
        have hr_dvd_R : r ∣ R := by rw [hR_qu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_u u) _
        have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
        rcases hR_prime_ge r hr_mem with ⟨hr_ge, _, _⟩
        have hr_le_u : r ≤ u := Nat.le_of_dvd hu_pos hr_dvd_u
        have hR_ge_m4 : m * m * m * m ≤ R := by
          rw [hR_qu]
          have h1 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
          have h2 : m * m ≤ u * u := Nat.mul_le_mul (le_trans hr_ge hr_le_u) (le_trans hr_ge hr_le_u)
          calc m * m * m * m = (m * m) * (m * m) := by ring
            _ ≤ (q * q) * (u * u) := Nat.mul_le_mul h1 h2
        have hN_gt : bound < N := by
          have hm4_eq : m * m * (m * m) = m * m * m * m := by ring
          rw [hm4_eq] at hm4_gt
          calc bound < ctx.prefixProd * (m * m * m * m) := hm4_gt
            _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m4
            _ = N := hN_eq.symm
        omega
  | twoPrimeTerminal pLo pHi =>
    simp only [checkLeaf] at hleaf
    have hhi_empty : ctx.higherDivs.isEmpty = true := by
      unfold checkTwoPrimeCore at hleaf
      simp only [Bool.and_eq_true] at hleaf
      exact hleaf.1.1.1.1.1.1.1
    have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
    rcases qpn_is_odd_square h_qpn with ⟨hodd_N, _, _⟩
    have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
      (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hR_min : ∀ q ∈ (N / ctx.prefixProd).primeFactors, nextOdd ctx.minPrime ≤ q := by
      intro q hq
      have hpf := Nat.mem_primeFactors.mp hq
      have hq_dvd_N : q ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hpf.2.1 _
      have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
        intro hd
        have hgcd : q ∣ Nat.gcd ctx.prefixProd (N / ctx.prefixProd) := Nat.dvd_gcd hd hpf.2.1
        rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
        exact hpf.1.not_dvd_one hgcd
      have hq_odd := odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N
      have hq_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref (by simp [hhi_nil])
      exact nextOdd_le_of_odd hq_odd hq_min
    exact checkTwoPrimeCore_sound hleaf hctx hN_le h_qpn hR_min
  | threePrimeTerminal pLo pHi =>
    simp only [checkLeaf, checkThreePrimeCore, nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_beq,
      nat_add_eq, nat_sub_eq, nat_mul_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
    rcases hleaf with ⟨⟨⟨⟨⟨⟨⟨hhi_empty, hm3⟩, hm8_gt⟩, hnot_nl⟩, hno_sq⟩, hlo_cond⟩, hhi_cond⟩, hrange⟩
    set m := nextOdd ctx.minPrime
    have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
    rcases qpn_is_odd_square h_qpn with ⟨hodd_N, rootN, hrootN⟩
    set R := N / ctx.prefixProd
    have hN_eq : N = ctx.prefixProd * R := (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hR_pos : 0 < R := by
      by_contra h0
      have h0' : R = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.mul_zero] at hN_eq
      have := h_qpn.1
      omega
    have hR_prime_info : ∀ q ∈ R.primeFactors, m ≤ q ∧ q % 2 = 1 ∧ ¬ (q ∣ ctx.prefixProd) := by
      intro q hq
      have hpf := Nat.mem_primeFactors.mp hq
      have hq_dvd_N : q ∣ N := by rw [hN_eq]; exact dvd_mul_of_dvd_right hpf.2.1 _
      have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
        intro hd
        have hgcd : q ∣ Nat.gcd ctx.prefixProd R := Nat.dvd_gcd hd hpf.2.1
        rw [hctx.prefix_coprime.gcd_eq_one] at hgcd
        exact hpf.1.not_dvd_one hgcd
      have hq_odd := odd_prime_of_dvd_odd hodd_N hpf.1 hq_dvd_N
      have hq_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref (by simp [hhi_nil])
      exact ⟨nextOdd_le_of_odd hq_odd hq_min, hq_odd, hq_not_pref⟩
    have hR_sq : ∃ z, R = z * z := by
      rcases hctx.prefix_sq with ⟨a, ha⟩
      have ha2 : a ^ 2 ∣ rootN ^ 2 := by rw [← ha, ← hrootN]; exact hctx.prefix_dvd
      rcases (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ha2 with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have h1 : ctx.prefixProd * R = ctx.prefixProd * (z * z) := by
        rw [← hN_eq, hrootN, hz, ha]; ring
      exact Nat.eq_of_mul_eq_mul_left hctx.prefix_pos h1
    rcases hR_sq with ⟨z, hz⟩
    by_cases hR1 : R = 1
    · rw [hR1, Nat.mul_one] at hN_eq
      have hsig : sigma N = ctx.sigmaPrefix := by rw [hN_eq, hctx.prefix_sigma]
      have hqpn_eq := h_qpn.2
      rw [hsig, hN_eq] at hqpn_eq
      exact hnot_nl hqpn_eq
    · have hz_pos : 0 < z := by
        by_contra h0
        have : z = 0 := by omega
        rw [this] at hz; simp at hz; omega
      have hz_gt1 : 1 < z := by
        by_contra hle
        have : z = 1 := by omega
        rw [this] at hz; omega
      set p := z.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hz_gt1)
      have hp_dvd_z : p ∣ z := Nat.minFac_dvd z
      have hp_dvd_R : p ∣ R := by rw [hz]; exact dvd_mul_of_dvd_left hp_dvd_z z
      have hp_mem : p ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_info p hp_mem with ⟨hp_ge, hp_odd, hp_not_pref⟩
      rcases hp_dvd_z with ⟨u, hu⟩
      have hR_pu : R = p * p * (u * u) := by rw [hz, hu]; ring
      have hu_pos : 0 < u := by
        by_contra h0
        have : u = 0 := by omega
        rw [this] at hu; simp at hu; omega
      by_cases hu1 : u = 1
      · subst hu1
        simp only [Nat.mul_one] at hR_pu
        rw [hR_pu] at hN_eq
        exact noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hp_prime hp_odd hp_ge hp_not_pref hN_eq
      · have hu_gt1 : 1 < u := by omega
        set q := u.minFac
        have hq_prime : q.Prime := Nat.minFac_prime (Nat.ne_of_gt hu_gt1)
        have hq_dvd_u : q ∣ u := Nat.minFac_dvd u
        have hq_dvd_z : q ∣ z := by rw [hu]; exact dvd_mul_of_dvd_right hq_dvd_u p
        have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_z
        have hq_dvd_R : q ∣ R := by rw [hR_pu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq_dvd_u u) _
        have hq_mem : q ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_R, Nat.ne_of_gt hR_pos⟩
        rcases hR_prime_info q hq_mem with ⟨hq_ge, hq_odd, hq_not_pref⟩
        rcases hq_dvd_u with ⟨v, hv⟩
        have hR_pqv : R = p * p * (q * q) * (v * v) := by rw [hR_pu, hv]; ring
        have hv_pos : 0 < v := by
          by_contra h0
          have : v = 0 := by omega
          rw [this] at hv; simp at hv; omega
        have hsig_N : sigma N = ctx.sigmaPrefix * sigma R := by
          rw [hctx.prefix_sigma]
          conv_lhs => rw [hN_eq]
          unfold sigma
          exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
        -- Prove v is either 1 or prime (otherwise R >= m^8 so N > bound)
        have hv_le1_or_prime : v = 1 ∨ (v.Prime ∧ q ≤ v ∧ m ≤ v ∧ v % 2 = 1 ∧ ¬ (v ∣ ctx.prefixProd)) := by
          by_cases hv1 : v = 1
          · left; exact hv1
          · right
            have hv_gt1 : 1 < v := by omega
            set r := v.minFac
            have hr_prime : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hv_gt1)
            have hr_dvd_v : r ∣ v := Nat.minFac_dvd v
            have hr_dvd_u : r ∣ u := by rw [hv]; exact dvd_mul_of_dvd_right hr_dvd_v q
            have hq_le_r : q ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd_u
            have hr_dvd_R : r ∣ R := by rw [hR_pqv]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_v v) _
            have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
            rcases hR_prime_info r hr_mem with ⟨hr_ge, hr_odd, hr_not_pref⟩
            rcases hr_dvd_v with ⟨w, hw⟩
            have hw_pos : 0 < w := by
              by_contra h0
              have : w = 0 := by omega
              rw [this] at hw; simp at hw; omega
            have hw1 : w = 1 := by
              by_contra hw_ne
              have hw_gt1 : 1 < w := by omega
              rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hw_gt1) with ⟨s, hs_prime, hs_dvd_w⟩
              have hs_dvd_R : s ∣ R := by
                rw [hR_pqv, hw]
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs_dvd_w r) _) _
              have hs_mem : s ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hs_prime, hs_dvd_R, Nat.ne_of_gt hR_pos⟩
              rcases hR_prime_info s hs_mem with ⟨hs_ge, _, _⟩
              have hs_le_w : s ≤ w := Nat.le_of_dvd hw_pos hs_dvd_w
              have hR_ge_m8 : m * m * (m * m) * (m * m * (m * m)) ≤ R := by
                have hR_eq4 : R = (p * p * (q * q)) * (r * r * (w * w)) := by rw [hR_pqv, hw]; ring
                rw [hR_eq4]
                have h1 : m * m ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
                have h2 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
                have h3 : m * m ≤ r * r := Nat.mul_le_mul hr_ge hr_ge
                have h4 : m * m ≤ w * w := Nat.mul_le_mul (le_trans hs_ge hs_le_w) (le_trans hs_ge hs_le_w)
                exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4)
              have hN_gt : bound < N := calc
                bound < ctx.prefixProd * (m * m * (m * m) * (m * m * (m * m))) := hm8_gt
                _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m8
                _ = N := hN_eq.symm
              omega
            have hvr : v = r := by rw [hw, hw1, Nat.mul_one]
            rw [hvr]
            exact ⟨hr_prime, hq_le_r, hr_ge, hr_odd, hr_not_pref⟩
        -- Lower bound: pLo ≤ p
        have hp_ge_pLo : pLo ≤ p := by
          rcases hlo_cond with hlo_le | habund
          · omega
          · by_contra hlt
            set lm := pLo - 1
            have hp_le_lm : p ≤ lm := by omega
            have hlm_ge3 : 3 ≤ lm := by omega
            obtain ⟨hgt, hgap⟩ := isAbundantNat_sound habund
            have hratio_lm : (lm * lm + lm + 1) * (p * p) ≤ (p * p + p + 1) * (lm * lm) := by
              have h1 : p * lm ≤ lm * lm := Nat.mul_le_mul_right lm hp_le_lm
              have h2 : p * p ≤ lm * lm := Nat.mul_le_mul hp_le_lm hp_le_lm
              have h3 : lm * (p * p) ≤ p * (lm * lm) := by
                calc lm * (p * p) = (p * lm) * p := by ring
                  _ ≤ (lm * lm) * p := Nat.mul_le_mul_right p h1
                  _ = p * (lm * lm) := by ring
              linarith
            have hp2_dvd_R : p * p ∣ R := ⟨q * q * (v * v), by rw [hR_pqv]; ring⟩
            have hsig_p := sigma_prime_sq_le hp_prime hR_pos hp2_dvd_R
            have hR_ge_m4 : m * m * (m * m) ≤ R := by
              rw [hR_pqv]
              have h1 : m * m * (m * m) ≤ p * p * (q * q) :=
                Nat.mul_le_mul (Nat.mul_le_mul hp_ge hp_ge) (Nat.mul_le_mul hq_ge hq_ge)
              have hv2 : 1 ≤ v * v := Nat.mul_pos hv_pos hv_pos
              calc m * m * (m * m) = m * m * (m * m) * 1 := (Nat.mul_one _).symm
                _ ≤ p * p * (q * q) * (v * v) := Nat.mul_le_mul h1 hv2
            have hN_ge_m4 : ctx.prefixProd * (m * m * (m * m)) ≤ N := by
              rw [hN_eq]; exact Nat.mul_le_mul_left _ hR_ge_m4
            have hsig_lm : (lm * lm + lm + 1) * R ≤ sigma R * (lm * lm) := by
              have hmul : (lm * lm + lm + 1) * R * (p * p) ≤ sigma R * (lm * lm) * (p * p) := by
                calc (lm * lm + lm + 1) * R * (p * p)
                    = ((lm * lm + lm + 1) * (p * p)) * R := by ring
                  _ ≤ ((p * p + p + 1) * (lm * lm)) * R := Nat.mul_le_mul_right _ hratio_lm
                  _ = ((p * p + p + 1) * R) * (lm * lm) := by ring
                  _ ≤ (sigma R * (p * p)) * (lm * lm) := Nat.mul_le_mul_right _ hsig_p
                  _ = sigma R * (lm * lm) * (p * p) := by ring
              exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hp_prime.pos hp_prime.pos)
            set lNum := ctx.sigmaPrefix * (lm * lm + lm + 1)
            set lDen := ctx.prefixProd * (lm * lm)
            have hlo_N : lNum * N ≤ lDen * sigma N := by
              rw [hsig_N, hN_eq]
              calc ctx.sigmaPrefix * (lm * lm + lm + 1) * (ctx.prefixProd * R)
                  = ctx.sigmaPrefix * ctx.prefixProd * ((lm * lm + lm + 1) * R) := by ring
                _ ≤ ctx.sigmaPrefix * ctx.prefixProd * (sigma R * (lm * lm)) :=
                    Nat.mul_le_mul_left _ hsig_lm
                _ = ctx.prefixProd * (lm * lm) * (ctx.sigmaPrefix * sigma R) := by ring
            have hgap_N : lDen < (lNum - 2 * lDen) * N :=
              lt_of_lt_of_le hgap (Nat.mul_le_mul_left _ hN_ge_m4)
            have h2N1 : lDen * (2 * N + 1) < lNum * N := by
              have hsub : (lNum - 2 * lDen) * N + 2 * lDen * N = lNum * N := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
              linarith
            have hlt_sig : lDen * (2 * N + 1) < lDen * sigma N := lt_of_lt_of_le h2N1 hlo_N
            have : 2 * N + 1 < sigma N := Nat.lt_of_mul_lt_mul_left hlt_sig
            have := h_qpn.2
            omega
        -- Upper bound: p ≤ pHi
        have hp_le_pHi : p ≤ pHi := by
          by_contra hgt
          have hge : pHi + 1 ≤ p := by omega
          rcases hhi_cond with hmag | ⟨hpHi1, habund⟩
          · have hp4_le_R : (pHi + 1) * (pHi + 1) * ((pHi + 1) * (pHi + 1)) ≤ R := by
              rw [hR_pqv]
              have h1 : (pHi + 1) * (pHi + 1) ≤ p * p := Nat.mul_le_mul hge hge
              have h2 : (pHi + 1) * (pHi + 1) ≤ q * q :=
                Nat.mul_le_mul (le_trans hge hp_le_q) (le_trans hge hp_le_q)
              have hv2 : 1 ≤ v * v := Nat.mul_pos hv_pos hv_pos
              calc (pHi + 1) * (pHi + 1) * ((pHi + 1) * (pHi + 1))
                  = (pHi + 1) * (pHi + 1) * ((pHi + 1) * (pHi + 1)) * 1 := (Nat.mul_one _).symm
                _ ≤ p * p * (q * q) * (v * v) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hv2
            have hN_gt : bound < N := calc
              bound < ctx.prefixProd * ((pHi + 1) * (pHi + 1) * ((pHi + 1) * (pHi + 1))) := hmag
              _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hp4_le_R
              _ = N := hN_eq.symm
            omega
          · have hpf_card3 : R.primeFactors.card ≤ 3 ∧ ∀ r ∈ R.primeFactors, pHi + 1 ≤ r := by
              rcases hv_le1_or_prime with hv1 | ⟨hv_prime, hqv, _, _, _⟩
              · have hpf_sub : R.primeFactors ⊆ {p, q} := by
                  intro r hr
                  have hpf := Nat.mem_primeFactors.mp hr
                  rw [hR_pqv, hv1, Nat.mul_one] at hpf
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases hpf.1.dvd_mul.mp hpf.2.1 with h1 | h2
                  · left
                    exact (Nat.prime_dvd_prime_iff_eq hpf.1 hp_prime).mp (hpf.1.dvd_mul.mp h1 |>.elim id id)
                  · right
                    exact (Nat.prime_dvd_prime_iff_eq hpf.1 hq_prime).mp (hpf.1.dvd_mul.mp h2 |>.elim id id)
                refine ⟨le_trans (le_trans (Finset.card_le_card hpf_sub) Finset.card_le_two) (by decide), ?_⟩
                intro r hr
                have := hpf_sub hr
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> omega
              · have hpf_sub : R.primeFactors ⊆ {p, q, v} := by
                  intro r hr
                  have hpf := Nat.mem_primeFactors.mp hr
                  rw [hR_pqv] at hpf
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases hpf.1.dvd_mul.mp hpf.2.1 with h12 | h3
                  · rcases hpf.1.dvd_mul.mp h12 with h1 | h2
                    · left
                      exact (Nat.prime_dvd_prime_iff_eq hpf.1 hp_prime).mp (hpf.1.dvd_mul.mp h1 |>.elim id id)
                    · right; left
                      exact (Nat.prime_dvd_prime_iff_eq hpf.1 hq_prime).mp (hpf.1.dvd_mul.mp h2 |>.elim id id)
                  · right; right
                    exact (Nat.prime_dvd_prime_iff_eq hpf.1 hv_prime).mp (hpf.1.dvd_mul.mp h3 |>.elim id id)
                refine ⟨le_trans (Finset.card_le_card hpf_sub) Finset.card_le_three, ?_⟩
                intro r hr
                have := hpf_sub hr
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> omega
            have hsig_R := sigma_mul_le_pow_of_card_le hR_pos hpHi1 hpf_card3.1 hpf_card3.2
            have hsig_R' : sigma R * (pHi * pHi * pHi) ≤
                R * ((pHi + 1) * (pHi + 1) * (pHi + 1)) := by
              have h1 : pHi ^ 3 = pHi * pHi * pHi := by ring
              have h2 : (pHi + 1) ^ 3 = (pHi + 1) * (pHi + 1) * (pHi + 1) := by ring
              rwa [h1, h2] at hsig_R
            have hden_pos : 0 < ctx.prefixProd * (pHi * pHi * pHi) :=
              Nat.mul_pos hctx.prefix_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
            have hle2 : sigma N * (ctx.prefixProd * (pHi * pHi * pHi)) ≤
                (2 * N) * (ctx.prefixProd * (pHi * pHi * pHi)) := by
              rw [hsig_N, hN_eq]
              calc ctx.sigmaPrefix * sigma R * (ctx.prefixProd * (pHi * pHi * pHi))
                  = ctx.sigmaPrefix * ctx.prefixProd * (sigma R * (pHi * pHi * pHi)) := by ring
                _ ≤ ctx.sigmaPrefix * ctx.prefixProd * (R * ((pHi + 1) * (pHi + 1) * (pHi + 1))) :=
                    Nat.mul_le_mul_left _ hsig_R'
                _ = ctx.prefixProd * R * (ctx.sigmaPrefix * ((pHi + 1) * (pHi + 1) * (pHi + 1))) := by ring
                _ ≤ ctx.prefixProd * R * (2 * ctx.prefixProd * (pHi * pHi * pHi)) :=
                    Nat.mul_le_mul_left _ habund
                _ = 2 * (ctx.prefixProd * R) * (ctx.prefixProd * (pHi * pHi * pHi)) := by ring
            have hsigma_le : sigma N ≤ 2 * N := Nat.le_of_mul_le_mul_right hle2 hden_pos
            have := h_qpn.2
            omega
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
            exact hctx.excluded_not_dvd p hm (by rw [hN_eq]; exact dvd_mul_of_dvd_right hp_dvd_R _)
        rcases checkThreePrimeRange_at hrange hp_prime hp_odd hp_ge_pLo hp_le_pHi
            hp_not_exact hp_not_excl with ⟨hok_two, hok_p4, hok_p4r2, hok_p6⟩
        by_cases hpq : p = q
        · -- p = q, so p^4 | R; now split on v = 1, v = p, or p < v
          rcases hv_le1_or_prime with hv1 | ⟨hv_prime, hqv, _, hv_odd, hv_not_pref⟩
          · -- N = N_L * p^4
            have hNp4 : N = ctx.prefixProd * (p * p * p * p) := by
              rw [hN_eq, hR_pqv, ← hpq, hv1]; ring
            rcases hok_p4 with hgt | hne
            · rw [← hNp4] at hgt; omega
            · have hcop_p4 : ctx.prefixProd.Coprime (p ^ 4) :=
                Nat.Coprime.pow_right 4 (hp_prime.coprime_iff_not_dvd.mpr hp_not_pref).symm
              have hsig_Np4 : sigma N = ctx.sigmaPrefix * sigmaPrimePow p 4 := by
                have hNp4' : N = ctx.prefixProd * p ^ 4 := by rw [hNp4]; ring
                rw [hNp4', hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime 4]
                unfold sigma
                exact Nat.Coprime.sum_divisors_mul hcop_p4
              have hqpn_eq := h_qpn.2
              rw [hsig_Np4, hNp4] at hqpn_eq
              exact hne hqpn_eq
          · by_cases hpv : p = v
            · -- N = N_L * p^6
              have hNp6 : N = ctx.prefixProd * (p * p * p * p * p * p) := by
                rw [hN_eq, hR_pqv, ← hpq, ← hpv]; ring
              rcases hok_p6 with hgt | hne
              · rw [← hNp6] at hgt; omega
              · have hcop_p6 : ctx.prefixProd.Coprime (p ^ 6) :=
                  Nat.Coprime.pow_right 6 (hp_prime.coprime_iff_not_dvd.mpr hp_not_pref).symm
                have hsig_Np6 : sigma N = ctx.sigmaPrefix * sigmaPrimePow p 6 := by
                  have hNp6' : N = ctx.prefixProd * p ^ 6 := by rw [hNp6]; ring
                  rw [hNp6', hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime 6]
                  unfold sigma
                  exact Nat.Coprime.sum_divisors_mul hcop_p6
                have hqpn_eq := h_qpn.2
                rw [hsig_Np6, hNp6] at hqpn_eq
                exact hne hqpn_eq
            · -- N = N_L * p^4 * v^2 with p + 2 <= v
              have hp2_le_v : p + 2 ≤ v := by omega
              rcases hok_p4r2 with hgt | hno_p4r2
              · have hN_ge : ctx.prefixProd * (p * p * p * p * ((p + 2) * (p + 2))) ≤ N := by
                  rw [hN_eq, hR_pqv, ← hpq]
                  have hv2 : (p + 2) * (p + 2) ≤ v * v := Nat.mul_le_mul hp2_le_v hp2_le_v
                  have : ctx.prefixProd * (p * p * (p * p) * (v * v)) =
                      ctx.prefixProd * (p * p * p * p * (v * v)) := by ring
                  rw [this]
                  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv2)
                omega
              · have hexact_p4 : ExactValuation p 4 N := by
                  have hNpv : N = ctx.prefixProd * (p ^ 4) * (v * v) := by
                    rw [hN_eq, hR_pqv, ← hpq]; ring
                  constructor
                  · exact ⟨ctx.prefixProd * (v * v), by rw [hNpv]; ring⟩
                  · intro h5
                    have hcop_p5 : (p ^ 5).Coprime (ctx.prefixProd * (v * v)) := by
                      apply Nat.Coprime.pow_left
                      apply Nat.Coprime.mul_right
                      · exact hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
                      · have hc := (Nat.coprime_primes hp_prime hv_prime).mpr hpv
                        exact Nat.Coprime.mul_right hc hc
                    have hN_rearr : N = (ctx.prefixProd * (v * v)) * (p ^ 4) := by rw [hNpv]; ring
                    rw [hN_rearr] at h5
                    have hp5_dvd_p4 : p ^ 5 ∣ p ^ 4 := hcop_p5.dvd_of_dvd_mul_left h5
                    have hle := Nat.le_of_dvd (pow_pos hp_prime.pos 4) hp5_dvd_p4
                    have hp5 : p ^ 5 = p ^ 4 * p := by ring
                    have h4pos : 0 < p ^ 4 := pow_pos hp_prime.pos 4
                    have hlt : p ^ 4 < p ^ 4 * p := lt_mul_of_one_lt_right h4pos hp_prime.one_lt
                    omega
                have hctx_p2 := ctxHolds_withExact (e := 2) hctx hodd_N hp_prime hp_odd (by decide)
                  hp_not_exact hexact_p4
                have hv_not_pref' : ¬ (v ∣ (ctx.withExact p 2).prefixProd) := by
                  simp only [BranchCtx.withExact]
                  intro hd
                  rcases hv_prime.dvd_mul.mp hd with h1 | h2
                  · exact hv_not_pref h1
                  · have := (Nat.prime_dvd_prime_iff_eq hv_prime hp_prime).mp (hv_prime.dvd_of_dvd_pow h2)
                    exact hpv this.symm
                have hN_p4_v2 : N = (ctx.withExact p 2).prefixProd * (v * v) := by
                  simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq]
                  rw [hN_eq, hR_pqv, ← hpq]
                  ring
                exact noSinglePrimeSquareSolution_sound hno_p4r2 hctx_p2 hN_le h_qpn
                  hv_prime hv_odd hp2_le_v hv_not_pref' hN_p4_v2
        · -- p < q, so p + 2 <= q, ExactValuation p 2 N, and R' = q^2 * v^2 > 1 has all primes >= p + 2!
          have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hpq
          have hp2_le_q : p + 2 ≤ q := by omega
          have hp_not_dvd_qv : ¬ (p ∣ q * q * (v * v)) := by
            intro hd
            rcases hp_prime.dvd_mul.mp hd with h1 | h2
            · have := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_mul.mp h1 |>.elim id id)
              exact hpq this
            · rcases hv_le1_or_prime with hv1 | ⟨hv_prime, hqv, _, _, _⟩
              · rw [hv1, Nat.mul_one] at h2
                exact hp_prime.not_dvd_one h2
              · have := (Nat.prime_dvd_prime_iff_eq hp_prime hv_prime).mp (hp_prime.dvd_mul.mp h2 |>.elim id id)
                omega
          have hexact_p : ExactValuation p 2 N := by
            have hNpqv : N = ctx.prefixProd * (p * p) * (q * q * (v * v)) := by
              rw [hN_eq, hR_pqv]; ring
            constructor
            · exact ⟨ctx.prefixProd * (q * q * (v * v)), by rw [hNpqv]; ring⟩
            · intro h3
              have hcop_p3 : (p ^ 3).Coprime (ctx.prefixProd * (q * q * (v * v))) := by
                apply Nat.Coprime.pow_left
                apply Nat.Coprime.mul_right
                · exact hp_prime.coprime_iff_not_dvd.mpr hp_not_pref
                · exact hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_qv
              have hN_rearr : N = (ctx.prefixProd * (q * q * (v * v))) * (p * p) := by
                rw [hNpqv]; ring
              rw [hN_rearr] at h3
              have hp3_dvd_p2 : p ^ 3 ∣ p * p := hcop_p3.dvd_of_dvd_mul_left h3
              have hle := Nat.le_of_dvd (Nat.mul_pos hp_prime.pos hp_prime.pos) hp3_dvd_p2
              have hp3 : p ^ 3 = p * p * p := by ring
              have hlt : p * p < p * p * p :=
                lt_mul_of_one_lt_right (Nat.mul_pos hp_prime.pos hp_prime.pos) hp_prime.one_lt
              omega
          have hctx_p := ctxHolds_withExact (e := 1) hctx hodd_N hp_prime hp_odd (by decide)
            hp_not_exact hexact_p
          have hN_div_eq : N / (ctx.withExact p 1).prefixProd = q * q * (v * v) := by
            have hN_p : N = (ctx.withExact p 1).prefixProd * (q * q * (v * v)) := by
              simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq]
              rw [hN_eq, hR_pqv]; ring
            rw [hN_p, Nat.mul_div_cancel_left _ hctx_p.prefix_pos]
          have hR'_gt1 : 1 < N / (ctx.withExact p 1).prefixProd := by
            rw [hN_div_eq]
            have hq4 : 4 ≤ q * q := Nat.mul_le_mul hq_prime.two_le hq_prime.two_le
            have hv1 : 1 ≤ v * v := Nat.mul_pos hv_pos hv_pos
            have := Nat.mul_le_mul hq4 hv1
            omega
          have hR'_min : ∀ r ∈ (N / (ctx.withExact p 1).prefixProd).primeFactors, p + 2 ≤ r := by
            intro r hr
            rw [hN_div_eq] at hr
            have hpf := Nat.mem_primeFactors.mp hr
            rcases hpf.1.dvd_mul.mp hpf.2.1 with h1 | h2
            · have := (Nat.prime_dvd_prime_iff_eq hpf.1 hq_prime).mp (hpf.1.dvd_mul.mp h1 |>.elim id id)
              omega
            · rcases hv_le1_or_prime with hv1 | ⟨hv_prime, hqv, _, _, _⟩
              · rw [hv1, Nat.mul_one] at h2
                exact absurd h2 hpf.1.not_dvd_one
              · have := (Nat.prime_dvd_prime_iff_eq hpf.1 hv_prime).mp (hpf.1.dvd_mul.mp h2 |>.elim id id)
                omega
          exact checkTwoPrimeWindowAuto_sound hok_two hctx_p hN_le h_qpn hR'_gt1 hR'_min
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

private lemma checkMinPrimeChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx}
    {bound m pMax p : Nat}
    (hch : checkNode.checkMinPrimeChildren children ctx bound m pMax = true)
    (hp : p ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkNode child (ctx.withMinPrimeChoice p) bound = true := by
  induction children with
  | nil => simp at hp
  | cons pair rest ih =>
    rcases pair with ⟨p', t⟩
    simp only [checkNode.checkMinPrimeChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · refine ⟨t, ?_, hch.1.2⟩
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
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound hcheck hctx hN_le h_qpn
  | .shardRef _ =>
    simp [checkNode] at hcheck
  | .splitPrimePower p e notDiv exact higher =>
    unfold checkNode at hcheck
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_mul_eq] at hcheck
    split at hcheck
    · simp at hcheck
    · rename_i hcond
      simp only [Bool.not_eq_true'] at hcond
      have hpre : isPrimeBool p = true ∧ p % 2 = 1 ∧ 1 ≤ e ∧
          ctx.hasExactPrime p = false ∧ ctx.excluded.any (fun q => q == p) = false := by
        by_contra hneg
        have hfalse : (isPrimeBool p && (p % 2 == 1) && decide (1 ≤ e) &&
            !ctx.hasExactPrime p && !ctx.excluded.any (fun q => q == p)) = false := by
          cases h1 : isPrimeBool p <;> cases h2 : (p % 2 == 1) <;>
            cases h3 : decide (1 ≤ e) <;> cases h4 : ctx.hasExactPrime p <;>
            cases h5 : ctx.excluded.any (fun q => q == p) <;> simp_all
        simp [hfalse] at hcond
      rcases hpre with ⟨hp_prime_b, hp_odd, he1, hp_not_exact, _⟩
      have hp_prime : p.Prime := isPrimeBool_sound hp_prime_b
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
        · exact checkNode_sound exact (ctx.withExact p e) bound N h_ex
            (ctxHolds_withExact hctx hodd_N hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
        · exact checkNode_sound higher (ctx.withHigher p e) bound N h_hi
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
            · exact checkNode_sound notDiv (ctx.withExcluded p) bound N h_nd
                (ctxHolds_withExcluded hctx hodd_N hp_odd h1) hN_le h_qpn
            · exact checkNode_sound exact (ctx.withExact p 1) bound N h_ex
                (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact h2) hN_le h_qpn
            · exact checkNode_sound higher (ctx.withHigher p 1) bound N h_hi
                (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h3) hN_le h_qpn
        · simp at hcheck
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    unfold checkNode at hcheck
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
        exact checkNode_sound noMore (ctx.withFixedSuffix 1) bound N h_nomore hctx1 hN_le h_qpn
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
          rcases checkMinPrimeChildren_mem hch_ok hp_in with ⟨child, hsz, hchild_ok⟩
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
          exact checkNode_sound child (ctx.withMinPrimeChoice p) bound N hchild_ok hctx_p hN_le h_qpn
        · -- p > pMax, so every prime dividing R satisfies q >= p >= pMax + 1!
          have hctx_tail : CtxHolds (ctx.withMinPrime (pMax + 1)) N :=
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
          exact checkNode_sound tail (ctx.withMinPrime (pMax + 1)) bound N h_tail hctx_tail hN_le h_qpn
  | .splitBipartition zMax children =>
    unfold checkNode at hcheck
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
  exact checkNode_sound tree BranchCtx.root bound N h
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

/-! ## Sharded Proof-Tree Compositional Soundness -/

private lemma branchCtx_beq_eq {a b : BranchCtx} (h : (a == b) = true) : a = b := by
  rcases a with ⟨ev1, pp1, sp1, ex1, hd1, mp1, fs1⟩
  rcases b with ⟨ev2, pp2, sp2, ex2, hd2, mp2, fs2⟩
  dsimp only [BEq.beq, instBEqBranchCtx.beq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have h1' : ev1 = ev2 := eq_of_beq (show (ev1 == ev2) = true from h1)
  have h4' : ex1 = ex2 := eq_of_beq (show (ex1 == ex2) = true from h4)
  have h5' : hd1 = hd2 := eq_of_beq (show (hd1 == hd2) = true from h5)
  have h7' : fs1 = fs2 := eq_of_beq (show (fs1 == fs2) = true from h7)
  subst h1' h2 h3 h4' h5' h6 h7'
  rfl

private lemma findShardSpecSortedAux_mem {specs : Array ShardSpec} {shardId : String}
    {lo hi fuel : Nat} {spec : ShardSpec}
    (h : findShardSpecSortedAux specs shardId lo hi fuel = some spec) :
    spec ∈ specs.toList ∧ spec.shardId = shardId := by
  induction fuel generalizing lo hi with
  | zero => simp [findShardSpecSortedAux] at h
  | succ fuel ih =>
    unfold findShardSpecSortedAux at h
    split at h
    · dsimp only at h
      split at h
      · rename_i hmid
        split at h
        · rename_i heq
          cases h
          exact ⟨Array.getElem_mem_toList hmid, beq_iff_eq.mp heq⟩
        · split at h
          · exact ih h
          · exact ih h
      · simp at h
    · simp at h

/-- Pure membership lemma for `findShardSpecSorted`: any returned `ShardSpec` belongs to `specs`
    and carries the requested `shardId`. -/
theorem findShardSpecSorted_mem {specs : Array ShardSpec} {shardId : String} {spec : ShardSpec}
    (h : findShardSpecSorted specs shardId = some spec) :
    spec ∈ specs.toList ∧ spec.shardId = shardId :=
  findShardSpecSortedAux_mem h

private lemma mergeShardSpecs_mem {fuel : Nat} {xs ys : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ mergeShardSpecs fuel xs ys) :
    spec ∈ xs ∨ spec ∈ ys := by
  induction fuel generalizing xs ys with
  | zero =>
    unfold mergeShardSpecs at h
    exact List.mem_append.mp h
  | succ fuel ih =>
    match xs, ys with
    | [], ys =>
      unfold mergeShardSpecs at h
      exact Or.inr h
    | x :: xs, [] =>
      unfold mergeShardSpecs at h
      exact Or.inl h
    | x :: xs, y :: ys =>
      unfold mergeShardSpecs at h
      split at h
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih hrest with hx | hy
          · exact Or.inl hx
          · exact Or.inr (List.mem_cons_of_mem _ hy)
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact Or.inl (List.mem_cons_self ..)
        · rcases ih hrest with hx | hy
          · exact Or.inl (List.mem_cons_of_mem _ hx)
          · exact Or.inr hy

private lemma splitShardSpecs_mem {xs l r : List ShardSpec}
    (hsplit : splitShardSpecs xs = (l, r)) :
    ∀ spec, (spec ∈ l → spec ∈ xs) ∧ (spec ∈ r → spec ∈ xs) := by
  match xs with
  | [] =>
    simp only [splitShardSpecs, Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    intro spec
    exact ⟨fun h => h, fun h => h⟩
  | [x] =>
    simp only [splitShardSpecs, Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    intro spec
    exact ⟨fun h => h, fun h => by simp at h⟩
  | x :: y :: rest =>
    unfold splitShardSpecs at hsplit
    rcases hrec : splitShardSpecs rest with ⟨l', r'⟩
    rw [hrec] at hsplit
    simp only [Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    have ih := splitShardSpecs_mem hrec
    intro spec
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((ih spec).1 hrest))
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((ih spec).2 hrest))

private lemma mergeSortShardSpecsAux_mem {fuel : Nat} {xs : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ mergeSortShardSpecsAux fuel xs) :
    spec ∈ xs := by
  induction fuel generalizing xs with
  | zero => exact h
  | succ fuel ih =>
    match xs with
    | [] => exact h
    | [x] => exact h
    | x :: y :: rest =>
      unfold mergeSortShardSpecsAux at h
      rcases hsplit : splitShardSpecs (x :: y :: rest) with ⟨l, r⟩
      rw [hsplit] at h
      rcases mergeShardSpecs_mem h with hl | hr
      · exact (splitShardSpecs_mem hsplit spec).1 (ih hl)
      · exact (splitShardSpecs_mem hsplit spec).2 (ih hr)

private lemma sortShardSpecs_mem {specs : List ShardSpec} {spec : ShardSpec}
    (h : spec ∈ (sortShardSpecs specs).toList) :
    spec ∈ specs := by
  unfold sortShardSpecs at h
  rw [List.toList_toArray] at h
  exact mergeSortShardSpecsAux_mem h

private lemma checkSkeletonChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx}
    {bound z : Nat} {specs : Array ShardSpec}
    (hch : checkSkeletonNodeSorted.checkChildren children ctx bound specs = true)
    (hz : z ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkSkeletonNodeSorted child (ctx.withFixedSuffix z) bound specs = true := by
  induction children with
  | nil => simp at hz
  | cons p rest ih =>
    rcases p with ⟨z', t⟩
    simp only [checkSkeletonNodeSorted.checkChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · refine ⟨t, ?_, hch.1⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

private lemma checkSkeletonMinPrimeChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx}
    {bound m pMax p : Nat} {specs : Array ShardSpec}
    (hch : checkSkeletonNodeSorted.checkMinPrimeChildren children ctx bound specs m pMax = true)
    (hp : p ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkSkeletonNodeSorted child (ctx.withMinPrimeChoice p) bound specs = true := by
  induction children with
  | nil => simp at hp
  | cons pair rest ih =>
    rcases pair with ⟨p', t⟩
    simp only [checkSkeletonNodeSorted.checkMinPrimeChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · refine ⟨t, ?_, hch.1.2⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

/-- Structural compositional soundness of `checkSkeletonNodeSorted` given valid shards
    for every `ShardSpec` in `specs`. -/
theorem checkSkeletonNodeSorted_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNodeSorted tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedCtx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound hskel hctx hN_le h_qpn
  | .shardRef shardId =>
    unfold checkSkeletonNodeSorted at hskel
    cases hfind : findShardSpecSorted specs shardId with
    | none =>
      rw [hfind] at hskel
      simp at hskel
    | some spec =>
      rw [hfind] at hskel
      have hctx_eq : spec.expectedCtx = ctx := branchCtx_beq_eq hskel
      have hmem : spec ∈ specs.toList := (findShardSpecSorted_mem hfind).1
      rcases hshards spec hmem with ⟨shardTree, _, hshard_ok⟩
      rw [hctx_eq] at hshard_ok
      exact checkNode_sound shardTree ctx bound N hshard_ok hctx hN_le h_qpn
  | .splitPrimePower p e notDiv exact higher =>
    unfold checkSkeletonNodeSorted at hskel
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_mul_eq] at hskel
    split at hskel
    · simp at hskel
    · rename_i hcond
      simp only [Bool.not_eq_true'] at hcond
      have hpre : isPrimeBool p = true ∧ p % 2 = 1 ∧ 1 ≤ e ∧
          ctx.hasExactPrime p = false ∧ ctx.excluded.any (fun q => q == p) = false := by
        by_contra hneg
        have hfalse : (isPrimeBool p && (p % 2 == 1) && decide (1 ≤ e) &&
            !ctx.hasExactPrime p && !ctx.excluded.any (fun q => q == p)) = false := by
          cases h1 : isPrimeBool p <;> cases h2 : (p % 2 == 1) <;>
            cases h3 : decide (1 ≤ e) <;> cases h4 : ctx.hasExactPrime p <;>
            cases h5 : ctx.excluded.any (fun q => q == p) <;> simp_all
        simp [hfalse] at hcond
      rcases hpre with ⟨hp_prime_b, hp_odd, he1, hp_not_exact, _⟩
      have hp_prime : p.Prime := isPrimeBool_sound hp_prime_b
      split at hskel
      · rename_i hhas_hi_true
        simp only [Bool.and_eq_true] at hskel
        rcases hskel with ⟨h_ex, h_hi⟩
        have hp2e_dvd : p ^ (2 * e) ∣ N := by
          unfold BranchCtx.hasHigherDiv at hhas_hi_true
          rw [List.any_eq_true] at hhas_hi_true
          rcases hhas_hi_true with ⟨⟨p', k'⟩, hmem, hpk⟩
          simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpk
          rcases hpk with ⟨hp_eq, hk_eq⟩
          rw [← hp_eq, ← hk_eq]
          exact (hctx.higher_valid p' k' hmem).2.2.1
        rcases qpn_prime_power_step h_qpn hp_prime hp2e_dvd with h_exact | h_higher
        · exact checkSkeletonNodeSorted_sound exact (ctx.withExact p e) bound N specs shards h_ex hshards
            (ctxHolds_withExact hctx hodd_N hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
        · exact checkSkeletonNodeSorted_sound higher (ctx.withHigher p e) bound N specs shards h_hi hshards
            (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h_higher) hN_le h_qpn
      · split at hskel
        · rename_i heq1
          simp only [beq_iff_eq] at heq1
          subst heq1
          split at hskel
          · simp at hskel
          · simp only [Bool.and_eq_true] at hskel
            rcases hskel with ⟨⟨h_nd, h_ex⟩, h_hi⟩
            rcases qpn_prime_power_trichotomy h_qpn hp_prime with h1 | h2 | h3
            · exact checkSkeletonNodeSorted_sound notDiv (ctx.withExcluded p) bound N specs shards h_nd
                hshards (ctxHolds_withExcluded hctx hodd_N hp_odd h1) hN_le h_qpn
            · exact checkSkeletonNodeSorted_sound exact (ctx.withExact p 1) bound N specs shards h_ex
                hshards (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact h2)
                hN_le h_qpn
            · exact checkSkeletonNodeSorted_sound higher (ctx.withHigher p 1) bound N specs shards h_hi
                hshards (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h3) hN_le h_qpn
        · simp at hskel
  | .splitMinPrime pMax noMore children tail
  | .branchNextPrime pMax noMore children tail =>
    unfold checkSkeletonNodeSorted at hskel
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_add_eq] at hskel
    split at hskel
    · simp at hskel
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
      simp only [Bool.and_eq_true] at hskel
      rcases hskel with ⟨⟨⟨h_nomore, hall_pres⟩, hch_ok⟩, h_tail⟩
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
        exact checkSkeletonNodeSorted_sound noMore (ctx.withFixedSuffix 1) bound N specs shards h_nomore
          hshards hctx1 hN_le h_qpn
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
          rcases checkSkeletonMinPrimeChildren_mem hch_ok hp_in with ⟨child, hsz, hchild_ok⟩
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
          exact checkSkeletonNodeSorted_sound child (ctx.withMinPrimeChoice p) bound N specs shards
            hchild_ok hshards hctx_p hN_le h_qpn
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
          exact checkSkeletonNodeSorted_sound tail (ctx.withMinPrime (pMax + 1)) bound N specs shards
            h_tail hshards hctx_tail hN_le h_qpn
  | .splitBipartition zMax children =>
    unfold checkSkeletonNodeSorted at hskel
    simp only [cond_eq_ite, nat_beq_eq_beq, nat_add_eq, nat_blt_eq_decide, nat_div_eq,
      nat_mul_eq] at hskel
    split at hskel
    · simp at hskel
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hskel
      rcases hskel with ⟨⟨hzmax_ok, hall_adm⟩, hch_ok⟩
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
      rcases checkSkeletonChildren_mem hch_ok hz'mem with ⟨child, hsz, hchild_ok⟩
      have hctx_z : CtxHolds (ctx.withFixedSuffix z') N :=
        { hctx with
          fixed_suffix := by
            intro z0 hz0
            simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
            subst hz0
            exact hNz }
      exact checkSkeletonNodeSorted_sound child (ctx.withFixedSuffix z') bound N specs shards hchild_ok
        hshards hctx_z hN_le h_qpn
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega

/-- Structural compositional soundness of `checkSkeletonNode` given valid shards
    for every `ShardSpec` in `specs`. -/
theorem checkSkeletonNode_sound (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNode tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedCtx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkSkeletonNode at hskel
  exact checkSkeletonNodeSorted_sound tree ctx bound N (sortShardSpecs specs) shards hskel
    (fun spec hmem => hshards spec (sortShardSpecs_mem hmem)) hctx hN_le h_qpn

/--
  Global Compositional Soundness Theorem for Sharded Proof-Tree Certificate Bundles.
  If `checkShardedCert root bound specs shards = true`, then no quasiperfect
  number `N ≤ bound` exists.
-/
theorem checkShardedCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  unfold checkShardedCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTree shardTree spec.expectedCtx bound = true := by
    intro spec hmem
    have hsp := hspecs spec hmem
    cases hlookup : shards spec.shardId with
    | none =>
      rw [hlookup] at hsp
      simp at hsp
    | some st =>
      rw [hlookup] at hsp
      exact ⟨st, rfl, hsp⟩
  intro N hN_le h_qpn
  exact checkSkeletonNode_sound root BranchCtx.root bound N specs shards hskel hshards
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

/-! ## Kernel Self-Tests (Positive & Negative) -/

/-- Positive kernel check: `N ≤ 100` ruled out by prime-power splits and `abundancyTailBound`. -/
private def sampleValidTree100 : CertTree :=
  .splitPrimePower 3 1
    (.splitPrimePower 5 1
      (.leaf (.abundancyTailBound [7] 11))
      (.leaf (.sieveMod8 5 1 31))
      (.leaf .targetBound))
    (.leaf (.abundancyTailBound [] 5))
    (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.leaf (.abundancyTailBound [] 5))
      (.leaf .targetBound))

theorem sampleValidTree100_passes : checkCert sampleValidTree100 100 = true := by
  decide

theorem no_qpn_le_100 : ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkCert_sound sampleValidTree100 100 sampleValidTree100_passes

/-- Positive kernel check: `N ≤ 1000` ruled out using `splitMinPrime` and `abundancyTailBound`. -/
private def sampleSplitMinPrimeTree1000 : CertTree :=
  .splitMinPrime 5
    (.leaf .directCheck)
    [ (3, .splitPrimePower 3 1
        (.leaf .targetBound)
        (.leaf (.abundancyTailBound [5] 7))
        (.splitPrimePower 3 2
          (.leaf .targetBound)
          (.leaf (.abundancyTailBound [] 5))
          (.splitPrimePower 3 3
            (.leaf .targetBound)
            (.leaf (.abundancyTailBound [] 5))
            (.leaf .targetBound)))),
      (5, .splitPrimePower 5 1
        (.leaf .targetBound)
        (.leaf (.sieveMod8 5 1 31))
        (.splitPrimePower 5 2
          (.leaf .targetBound)
          (.leaf (.sieveMod8 5 2 71))
          (.leaf .targetBound))) ]
    (.leaf (.abundancyTailBound [7] 11))

theorem sampleSplitMinPrimeTree1000_passes :
    checkCert sampleSplitMinPrimeTree1000 1000 = true := by
  decide

theorem no_qpn_le_1000 : ∀ N ≤ 1000, ¬ IsQuasiperfect N :=
  checkCert_sound sampleSplitMinPrimeTree1000 1000 sampleSplitMinPrimeTree1000_passes

/-- Positive kernel check: `singlePrimeQuadratic` reduces directly via `decide` using pure `natSqrt`. -/
theorem sampleSinglePrimeQuadratic_passes :
    checkNode (.leaf .singlePrimeQuadratic) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Positive kernel check: `lastPrimeDiscriminant` reduces directly via `decide`. -/
theorem sampleLastPrimeDiscriminant_passes :
    checkNode (.leaf .lastPrimeDiscriminant) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Negative kernel check: `lastPrimeDiscriminant` rejects when `prefixProd * m^4 ≤ bound`. -/
theorem negative_lastPrimeDiscriminant_rejected :
    checkCert (.leaf .lastPrimeDiscriminant) 100 = false := by
  decide

/-- Positive kernel check: `abundancyOverflow` accepts strict overflow `σ(N_L) > 2 N_L + 1`. -/
theorem sampleAbundancyOverflow_strict_passes :
    checkLeaf .abundancyOverflow { prefixProd := 10, sigmaPrefix := 22 } 1000 = true := by
  decide

/-- Positive kernel check: `abundancyOverflow` accepts `σ(N_L) > 2 N_L` when `higherDivs` is non-empty. -/
theorem sampleAbundancyOverflow_higher_passes :
    checkLeaf .abundancyOverflow
      { prefixProd := 10, sigmaPrefix := 21, higherDivs := [(7, 2)] } 1000 = true := by
  decide

/-- Negative kernel check: `abundancyOverflow` rejects `σ(N_L) = 2 N_L + 1` when `higherDivs` is empty. -/
theorem negative_abundancyOverflow_empty_higher_rejected :
    checkLeaf .abundancyOverflow { prefixProd := 10, sigmaPrefix := 21 } 1000 = false := by
  decide

/-- Positive kernel check: `abundancyStarvation` accepts a starved branch. -/
theorem sampleAbundancyStarvation_passes :
    checkLeaf (.abundancyStarvation [] 5) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Positive kernel check: prime-filtered `abundancyStarvation` skips odd composite `9` and excluded `7`. -/
theorem sampleAbundancyStarvation_skips_composite_and_excluded :
    checkLeaf (.abundancyStarvation [11] 13)
      { minPrime := 7, excluded := [7] } (10 ^ 4) = true := by
  decide

/-- Negative kernel check: `abundancyStarvation` rejects omitted prime `11` in `[7, 13)`. -/
theorem negative_abundancyStarvation_missing_prime_rejected :
    checkLeaf (.abundancyStarvation [] 13)
      { minPrime := 7, excluded := [7] } (10 ^ 4) = false := by
  decide

/-- Negative kernel check: `abundancyStarvation` rejects insufficient threshold `T`. -/
theorem negative_abundancyStarvation_rejected :
    checkCert (.leaf (.abundancyStarvation [] 3)) 100 = false := by
  decide

/-- Positive kernel check: windowed `twoPrimeTerminal` passes with abundancy clamping and mod-30 wheel. -/
theorem sampleTwoPrimeTerminal_windowed_passes :
    checkLeaf (.twoPrimeTerminal 5 10) (BranchCtx.root.withExact 3 1) 100000 = true := by
  decide

/-- Positive kernel check: `threePrimeTerminal` passes on `prefixProd * m^8 > bound`. -/
theorem sampleThreePrimeTerminal_passes :
    checkLeaf (.threePrimeTerminal 5 10) (BranchCtx.root.withExact 3 1) 3000000 = true := by
  decide

/-- Negative kernel check: `threePrimeTerminal` rejects when `prefixProd * m^8 ≤ bound`. -/
theorem negative_threePrimeTerminal_bound_rejected :
    checkLeaf (.threePrimeTerminal 5 10) (BranchCtx.root.withExact 3 1) (10 ^ 7) = false := by
  decide

/-- Positive kernel check: `prefixSigmaCoprime` accepts common divisor `d = 7` of `N_L` and `σ(N_L)`. -/
theorem samplePrefixSigmaCoprime_passes :
    checkLeaf (.prefixSigmaCoprime 7) { prefixProd := 49, sigmaPrefix := 56 } 1000 = true := by
  decide

/-- Negative kernel check: `prefixSigmaCoprime` rejects `d = 1` and non-divisors. -/
theorem negative_prefixSigmaCoprime_d1_rejected :
    checkLeaf (.prefixSigmaCoprime 1) { prefixProd := 49, sigmaPrefix := 56 } 1000 = false := by
  decide

theorem negative_prefixSigmaCoprime_nondivisor_rejected :
    checkLeaf (.prefixSigmaCoprime 3) { prefixProd := 49, sigmaPrefix := 56 } 1000 = false := by
  decide

/-- Positive kernel check: `branchNextPrime` rules out `N ≤ 1000` via `decide`. -/
private def sampleBranchNextPrimeTree1000 : CertTree :=
  .branchNextPrime 5
    (.leaf .directCheck)
    [ (3, .splitPrimePower 3 1
        (.leaf .targetBound)
        (.leaf (.abundancyStarvation [5] 7))
        (.splitPrimePower 3 2
          (.leaf .targetBound)
          (.leaf (.abundancyStarvation [] 5))
          (.splitPrimePower 3 3
            (.leaf .targetBound)
            (.leaf (.abundancyStarvation [] 5))
            (.leaf .targetBound)))),
      (5, .splitPrimePower 5 1
        (.leaf .targetBound)
        (.leaf (.sieveMod8 5 1 31))
        (.splitPrimePower 5 2
          (.leaf .targetBound)
          (.leaf (.sieveMod8 5 2 71))
          (.leaf .targetBound))) ]
    (.leaf (.abundancyStarvation [7] 11))

theorem sampleBranchNextPrimeTree1000_passes :
    checkCert sampleBranchNextPrimeTree1000 1000 = true := by
  decide

/-- Negative kernel check: `branchNextPrime` rejects missing prime `5` in `[3, 5]`. -/
theorem negative_branchNextPrime_missing_prime_rejected :
    checkCert (.branchNextPrime 5
      (.leaf .directCheck)
      [ (3, .leaf .targetBound) ]
      (.leaf (.abundancyStarvation [7] 11))) 1000 = false := by
  decide

/-- Negative test: `abundancyTailBound` with insufficient threshold is rejected. -/
theorem negative_abundancy_tail_insufficient_kmax_rejected :
    checkCert (.leaf (.abundancyTailBound [] 3)) 100 = false := by
  decide

/-- Negative test: `singlePrimeQuadratic` when `prefixProd * m^4 ≤ bound` is rejected. -/
theorem negative_single_prime_quadratic_too_large_bound_rejected :
    checkCert (.leaf .singlePrimeQuadratic) 100 = false := by
  decide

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

/-- Positive kernel test: `mod8ExpBound` accepts invalid exponent `e = 2` (`2e = 4`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem positive_mod8ExpBound_p17_e2_accepted :
    checkLeaf (.mod8ExpBound 17 2) { exactVals := [(17, 2)] } 1000 = true := by
  decide

/-- Positive kernel test: `mod8ExpBound` accepts invalid exponent `e = 3` (`2e = 6`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem positive_mod8ExpBound_p17_e3_accepted :
    checkLeaf (.mod8ExpBound 17 3) { exactVals := [(17, 3)] } 1000 = true := by
  decide

/-- Negative kernel test: `mod8ExpBound` rejects valid exponent `e = 1` (`2e = 2`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem negative_mod8ExpBound_p17_e1_rejected :
    checkLeaf (.mod8ExpBound 17 1) { exactVals := [(17, 1)] } 1000 = false := by
  decide

/-- Negative kernel test: `mod8ExpBound` rejects valid exponent `e = 4` (`2e = 8`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem negative_mod8ExpBound_p17_e4_rejected :
    checkLeaf (.mod8ExpBound 17 4) { exactVals := [(17, 4)] } 1000 = false := by
  decide

/-! ## Sharded Certificate Kernel Self-Tests (Positive & Negative) -/

private def sampleShardedSkeleton100 : CertTree :=
  .splitPrimePower 3 1
    (.shardRef "shard_0000")
    (.leaf (.abundancyTailBound [] 5))
    (.shardRef "shard_0001")

private def sampleShardSpecs100 : List ShardSpec :=
  [ { shardId := "shard_0000"
      file := "shards/shard_0000.json"
      sha256 := ""
      expectedCtx := BranchCtx.root.withExcluded 3 },
    { shardId := "shard_0001"
      file := "shards/shard_0001.json"
      sha256 := ""
      expectedCtx := BranchCtx.root.withHigher 3 1 } ]

private def sampleShardMap100 : String → Option CertTree
  | "shard_0000" =>
    some (.splitPrimePower 5 1
      (.leaf (.abundancyTailBound [7] 11))
      (.leaf (.sieveMod8 5 1 31))
      (.leaf .targetBound))
  | "shard_0001" =>
    some (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.leaf (.abundancyTailBound [] 5))
      (.leaf .targetBound))
  | _ => none

/-- Positive kernel check: sharded certificate for `N ≤ 100` passes `checkShardedCert`. -/
theorem sampleSharded100_passes :
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100 sampleShardMap100 = true := by
  decide

/-- Positive kernel theorem derived directly from `checkShardedCert_sound`. -/
theorem no_qpn_le_100_sharded : ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkShardedCert_sound sampleShardedSkeleton100 100 sampleShardSpecs100 sampleShardMap100
    sampleSharded100_passes

/-- Negative test: monolithic `checkCert` unconditionally rejects `.shardRef`. -/
theorem negative_monolithic_shardRef_rejected :
    checkCert sampleShardedSkeleton100 100 = false := by
  decide

/-- Negative test: missing shard in shard map is rejected by `checkShardedCert`. -/
theorem negative_sharded_missing_shard_rejected :
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100
      (fun id => if id == "shard_0000" then sampleShardMap100 id else none) = false := by
  decide

/-- Negative test: mismatched `expectedCtx` in shard spec is rejected. -/
theorem negative_sharded_ctx_mismatch_rejected :
    checkShardedCert sampleShardedSkeleton100 100
      [ { shardId := "shard_0000"
          file := "shards/shard_0000.json"
          sha256 := ""
          expectedCtx := BranchCtx.root },
        { shardId := "shard_0001"
          file := "shards/shard_0001.json"
          sha256 := ""
          expectedCtx := BranchCtx.root.withHigher 3 1 } ]
      sampleShardMap100 = false := by
  decide

/-- Negative test: unsound leaf inside a shard is rejected by `checkShardedCert`. -/
theorem negative_sharded_unsound_leaf_rejected :
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100
      (fun id =>
        if id == "shard_0000" then some (.leaf (.unsound "cdg_forced_cascade"))
        else sampleShardMap100 id) = false := by
  decide

/-- Positive kernel test: `findShardSpecSorted` locates entries in `O(log S)` and returns `none` when absent,
    and `checkShardedCert` succeeds even when `specs` is supplied in unsorted order. -/
theorem positive_findShardSpecSorted_binary_search :
    (findShardSpecSorted (sortShardSpecs sampleShardSpecs100.reverse) "shard_0000").isSome = true ∧
    (findShardSpecSorted (sortShardSpecs sampleShardSpecs100.reverse) "shard_0001").isSome = true ∧
    (findShardSpecSorted (sortShardSpecs sampleShardSpecs100.reverse) "shard_9999").isNone = true ∧
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100.reverse sampleShardMap100 = true := by
  decide

/-! ## Conditioned Mod-72, Mod-5, and Special-Factor Parity Kernel Self-Tests -/

/-- Positive kernel test: `touchardMod72` with `3 ∣ N` refutes `σ(N) ≡ 43 (mod 72)`
    (which passes unconditioned mod-24 since `43 ≡ 19 (mod 24)`). -/
theorem positive_touchardMod72_div3_mod9_refuted :
    checkLeaf .touchardMod72
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 43, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Positive kernel test: `touchardMod72` with `3 ∣ N` and no fixed suffix refutes `3 ∣ σ(N_L)`. -/
theorem positive_touchardMod72_div3_open_refuted :
    checkLeaf .touchardMod72
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 21, fixedSuffix := none }
      1000 = true := by
  decide

/-- Positive kernel test: `touchardMod72` with `3 ∤ N` refutes `σ(N) ≡ 19 (mod 24)`. -/
theorem positive_touchardMod72_coprime3_refuted :
    checkLeaf .touchardMod72
      { excluded := [3], prefixProd := 25, sigmaPrefix := 19, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Negative kernel test: `touchardMod72` with `3 ∣ N` rejects `σ(N) ≡ 19 (mod 72)`. -/
theorem negative_touchardMod72_div3_valid_rejected :
    checkLeaf .touchardMod72
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 19, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Negative kernel test: `touchardMod72` with `3 ∤ N` rejects `σ(N) ≡ 3 (mod 24)`. -/
theorem negative_touchardMod72_coprime3_valid_rejected :
    checkLeaf .touchardMod72
      { excluded := [3], prefixProd := 25, sigmaPrefix := 3, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Positive kernel test: `mod5Reachability` with `5 ∣ N` refutes `σ(N) ≡ 3 (mod 5)`. -/
theorem positive_mod5Reachability_div5_refuted :
    checkLeaf .mod5Reachability
      { exactVals := [(5, 1)], prefixProd := 25, sigmaPrefix := 3, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Positive kernel test: `mod5Reachability` refutes `5 ∣ σ(N_L)` with open suffix. -/
theorem positive_mod5Reachability_open_zero_refuted :
    checkLeaf .mod5Reachability
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 25, fixedSuffix := none }
      1000 = true := by
  decide

/-- Positive kernel test: `mod5Reachability` with `5 ∤ N` refutes `σ(N) ≡ 2 (mod 5)`. -/
theorem positive_mod5Reachability_coprime5_refuted :
    checkLeaf .mod5Reachability
      { excluded := [5], prefixProd := 81, sigmaPrefix := 2, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Negative kernel test: `mod5Reachability` with `5 ∣ N` rejects `σ(N) ≡ 1 (mod 5)`. -/
theorem negative_mod5Reachability_div5_valid_rejected :
    checkLeaf .mod5Reachability
      { exactVals := [(5, 1)], prefixProd := 25, sigmaPrefix := 31, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Negative kernel test: `mod5Reachability` with `5 ∤ N` rejects `σ(N) ≡ 3 (mod 5)`. -/
theorem negative_mod5Reachability_coprime5_valid_rejected :
    checkLeaf .mod5Reachability
      { excluded := [5], prefixProd := 81, sigmaPrefix := 13, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Positive kernel test: `specialFactorParity` refutes `fixedSuffix = some 1` with 0 special factors. -/
theorem positive_specialFactorParity_fixed1_even_refuted :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Positive kernel test: `specialFactorParity` refutes `fixedSuffix = some 5` with 1 special factor in prefix (total 2). -/
theorem positive_specialFactorParity_fixed5_even_refuted :
    checkLeaf .specialFactorParity
      { exactVals := [(13, 1)], prefixProd := 169, sigmaPrefix := 183, fixedSuffix := some 5 }
      5000 = true := by
  decide

/-- Positive kernel test: `specialFactorParity` refutes open branch with 0 special factors when no `p ≡ 1 (mod 4)` fits below bound. -/
theorem positive_specialFactorParity_open_no_fit_refuted :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121,
        excluded := [5], minPrime := 7, fixedSuffix := none }
      13000 = true := by
  decide

/-- Negative kernel test: `specialFactorParity` rejects `fixedSuffix = some 1` with 1 (odd) special factor. -/
theorem negative_specialFactorParity_fixed1_odd_rejected :
    checkLeaf .specialFactorParity
      { exactVals := [(5, 1)], prefixProd := 25, sigmaPrefix := 31, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Negative kernel test: `specialFactorParity` rejects open branch when `p = 13 ≡ 1 (mod 4)` still fits (`81 * 169 = 13689 ≤ 14000`). -/
theorem negative_specialFactorParity_open_fits_rejected :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121,
        excluded := [5], minPrime := 7, fixedSuffix := none }
      14000 = false := by
  decide

/-- Negative kernel test: `specialFactorParity` rejects open branch when `higherDivs` contains `p = 5 ≡ 1 (mod 4)`. -/
theorem negative_specialFactorParity_higher_mod4_eq1_rejected :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121,
        higherDivs := [(5, 4)], minPrime := 7, fixedSuffix := none }
      100000 = false := by
  decide

end UALBF.Certificate.Soundness
