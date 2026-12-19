import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Quasiperfect.Basic
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.Schema
import Quasiperfect.Kernel.Checker
/-!
# Certificate Soundness: Normalization, Arithmetic Helpers & Branch Context Invariant

Pure-Init normalization lemmas, soundness of computable arithmetic helpers
(`isPrimeBool`, `natSqrt`, `sigmaPrimePow`, `sigmaNat`), and the semantic
`CtxHolds` invariant with its transition lemmas (`withExcluded`, `withHigher`,
`withExact`).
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

/-- Soundness of the computable primality test `isPrimeBool`. -/
theorem isPrimeBool_sound {n : Nat} (h : isPrimeBool n = true) : n.Prime :=
  NumberTheory.ReflectivePrimitives.prime_of_isPrimeBool h

/-- Completeness of `isPrimeBool` for prime inputs. -/
theorem isPrimeBool_complete {p : Nat} (hp : p.Prime) : isPrimeBool p = true :=
  NumberTheory.ReflectivePrimitives.isPrimeBool_complete hp

/-- Exactness of pure-Init `natSqrt`: `natSqrt n = Nat.sqrt n` for all `n`. -/
theorem natSqrt_eq_sqrt (n : Nat) : natSqrt n = Nat.sqrt n :=
  NumberTheory.PrimalityCert.natSqrt_eq_sqrt n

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

private lemma higherDivProd_foldl_mul (hs : List (Nat × Nat)) (init : Nat) :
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


end UALBF.Certificate.Soundness
