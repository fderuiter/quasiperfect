import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import UALBF.Basic
import UALBF.QPN.BasicProperties
import UALBF.Certificate.Schema
import UALBF.Certificate.Checker

/-!
# Certificate Soundness: Core Normalization, Arithmetic Helpers, and Branch Context Invariant

Provides Pure-Init normalization lemmas, soundness proofs for arithmetic helpers
(`noDivRange`, `isPrimeBool`, `natSqrt`, `sigmaPrimePow`, `sigmaNat`), and the
`CtxHolds` semantic invariant with transition lemmas for `BranchCtx`.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties

/-! ## Core Pure-Init Normalization Helpers -/

lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
lemma nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.beq_eq]
lemma nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.ble_eq]
lemma nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.blt_eq]
lemma cond_eq_ite {α : Type*} (b : Bool) (t f : α) :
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

lemma ctxHolds_root {N : Nat} (hodd : Odd N) : CtxHolds BranchCtx.root N where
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

lemma higherDivProd_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
    hs.foldl (fun acc pk => Nat.mul acc (Nat.pow pk.1 pk.2)) init = init * higherDivProd hs := by
  unfold higherDivProd
  induction hs generalizing init with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.mul init (Nat.pow pk.1 pk.2)), ih (Nat.mul 1 (Nat.pow pk.1 pk.2)),
      nat_mul_eq, nat_mul_eq, nat_pow_eq, Nat.one_mul, Nat.mul_assoc]

lemma higherDivProd_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivProd ((p, k) :: rest) = p ^ k * higherDivProd rest := by
  unfold higherDivProd
  simp only [List.foldl_cons, nat_mul_eq, nat_pow_eq, Nat.one_mul]
  exact higherDivProd_foldl_mul rest (p ^ k)

lemma higherDivProd_coprime_prime {q : Nat} (hq : q.Prime) (hs : List (Nat × Nat))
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

lemma higherDivProd_dvd_and_coprime {ctx : BranchCtx} {N : Nat}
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

lemma forcedDiv_dvd {ctx : BranchCtx} {N : Nat} (hctx : CtxHolds ctx N) :
    ctx.forcedDiv ∣ N := by
  unfold BranchCtx.forcedDiv
  rcases higherDivProd_dvd_and_coprime hctx with ⟨hdvd_h, hcop⟩
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hctx.prefix_dvd hdvd_h

lemma odd_prime_of_dvd_odd {N q : Nat} (hodd : Odd N) (hq : q.Prime) (hdvd : q ∣ N) :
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

lemma advanceMinPrime_le {ctx : BranchCtx} {N p q : Nat}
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

lemma ctxHolds_withExcluded {ctx : BranchCtx} {N p : Nat}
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

lemma removeHigherPrime_mem {hs : List (Nat × Nat)} {p q k : Nat} :
    (q, k) ∈ removeHigherPrime hs p ↔ (q, k) ∈ hs ∧ q ≠ p := by
  simp [removeHigherPrime]

lemma removeHigherPrime_nodup {hs : List (Nat × Nat)} {p : Nat}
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

lemma ctxHolds_withHigher {ctx : BranchCtx} {N p e : Nat}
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

lemma ctxHolds_withExact {ctx : BranchCtx} {N p e : Nat}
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



end UALBF.Certificate.Soundness
