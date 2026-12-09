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
import UALBF.Certificate.Core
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

private lemma lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  simpa [Nat.blt] using h

private lemma blt_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  simpa [Nat.blt] using h

private lemma ble_true_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h

private lemma ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · have := Nat.le_of_ble_eq_true hb; omega

private lemma beq_true_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private lemma cond_ble_le_iff {a b c : Nat} :
    (cond (Nat.ble a b) b a) ≤ c ↔ a ≤ c ∧ b ≤ c := by
  cases h : Nat.ble a b
  · have hlt : b < a := by
      by_contra hge
      have := Nat.ble_eq_true_of_le (Nat.le_of_not_lt hge)
      simp [h] at this
    simp; omega
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp; omega

private lemma memNat_iff {x : Nat} {xs : List Nat} : memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons y ys ih =>
    unfold memNat
    cases hxy : Nat.beq x y with
    | true =>
      have heq : x = y := Nat.eq_of_beq_eq_true hxy
      subst heq
      simp
    | false =>
      have hne : x ≠ y := Nat.ne_of_beq_eq_false hxy
      simp [ih, hne]

private lemma memNat_eq_false_iff {x : Nat} {xs : List Nat} : memNat x xs = false ↔ x ∉ xs := by
  rw [← Bool.not_eq_true, memNat_iff]

private lemma noDivRange_sound (n k d : Nat) (h : noDivRange n k d = true) :
    ∀ m, d ≤ m → m < d + 2 ^ k → m * m ≤ n → ¬ (m ∣ n) := by
  induction k generalizing d with
  | zero =>
    intro m hm1 hm2 hmsq hdvd
    have hmeq : m = d := by simp at hm2; omega
    subst hmeq
    unfold noDivRange at h
    cases hlt : Nat.blt n (m * m) with
    | true =>
      have : n < m * m := lt_of_blt_true hlt
      omega
    | false =>
      simp only [hlt, cond_false, Bool.not_eq_true'] at h
      have h0 : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have : Nat.beq (n % m) 0 = true := beq_true_of_eq h0
      rw [this] at h
      exact Bool.noConfusion h
  | succ k' ih =>
    intro m hm1 hm2 hmsq hdvd
    unfold noDivRange at h
    cases hlt : Nat.blt n (d * d) with
    | true =>
      have hdd : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
      have : n < d * d := lt_of_blt_true hlt
      omega
    | false =>
      simp only [hlt, cond_false] at h
      cases hleft : noDivRange n k' d with
      | false =>
        rw [hleft] at h
        simp at h
      | true =>
        rw [hleft] at h
        simp only [cond_true] at h
        have hshift : Nat.shiftLeft 1 k' = 2 ^ k' := by simp [Nat.shiftLeft_eq]
        rw [hshift] at h
        by_cases hmid : m < d + 2 ^ k'
        · exact ih d hleft m hm1 hmid hmsq hdvd
        · have h2k : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by ring
          exact ih (d + 2 ^ k') h m (by omega) (by omega) hmsq hdvd

private lemma noDivRange_complete {p : Nat} (hp : p.Prime) (k d : Nat) (hd2 : 2 ≤ d) :
    noDivRange p k d = true := by
  induction k generalizing d with
  | zero =>
    unfold noDivRange
    cases hlt : Nat.blt p (d * d) with
    | true => rfl
    | false =>
      simp only [cond_false, Bool.not_eq_true']
      have hsq : d * d ≤ p := Nat.le_of_not_lt (fun h => by rw [blt_true_of_lt h] at hlt; exact Bool.noConfusion hlt)
      have hnot_dvd : ¬ (d ∣ p) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
        · omega
        · subst hdp
          have := hp.two_le
          nlinarith
      cases hmod : Nat.beq (p % d) 0 with
      | false => rfl
      | true =>
        exfalso
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod))
  | succ k' ih =>
    unfold noDivRange
    cases hlt : Nat.blt p (d * d) with
    | true => rfl
    | false =>
      simp only [cond_false]
      rw [ih d hd2, cond_true]
      exact ih (d + Nat.shiftLeft 1 k') (by omega)

private lemma noDivisorFrom_sound (n d fuel : Nat)
    (h : noDivisorFrom n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2 _ _
    omega
  | succ fuel' ih =>
    unfold noDivisorFrom at h
    cases hlt : Nat.blt n (d * d) with
    | true =>
      intro k hk1 _ hk_sq _
      have hdd : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      have : n < d * d := lt_of_blt_true hlt
      omega
    | false =>
      simp only [hlt, cond_false] at h
      cases hmod : Nat.beq (n % d) 0 with
      | true =>
        rw [hmod] at h
        simp at h
      | false =>
        rw [hmod] at h
        simp only [cond_false] at h
        intro k hk1 hk2 hk_sq hdvd
        by_cases hkeq : k = d
        · subst hkeq
          have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have hbeq : Nat.beq (n % k) 0 = true := beq_true_of_eq this
          rw [hbeq] at hmod
          exact Bool.noConfusion hmod
        · exact ih (d + 1) h k (by omega) (by omega) hk_sq hdvd

private lemma noDivisorFrom_complete {p : Nat} (hp : p.Prime) (d fuel : Nat) (hd2 : 2 ≤ d) :
    noDivisorFrom p d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel' ih =>
    unfold noDivisorFrom
    cases hlt : Nat.blt p (d * d) with
    | true => rfl
    | false =>
      simp only [cond_false]
      have hsq : d * d ≤ p := Nat.le_of_not_lt (fun h => by rw [blt_true_of_lt h] at hlt; exact Bool.noConfusion hlt)
      have hnot_dvd : ¬ (d ∣ p) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
        · omega
        · subst hdp
          have := hp.two_le
          nlinarith
      cases hmod : Nat.beq (p % d) 0 with
      | true =>
        exfalso
        exact hnot_dvd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod))
      | false =>
        simp only [cond_false]
        exact ih (d + 1) (by omega)

/-- Soundness of the computable trial-division primality test `isPrimeBool`. -/
theorem isPrimeBool_sound {n : Nat} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  cases hle1 : Nat.ble n 1 with
  | true => rw [hle1] at h; simp at h
  | false =>
    simp only [hle1, cond_false] at h
    have hn2 : 2 ≤ n := by
      have : ¬ (n ≤ 1) := fun h1 => by rw [ble_true_of_le h1] at hle1; exact Bool.noConfusion hle1
      omega
    cases h2 : Nat.beq n 2 with
    | true =>
      have : n = 2 := Nat.eq_of_beq_eq_true h2
      subst this
      exact Nat.prime_two
    | false =>
      simp only [h2, cond_false] at h
      have hnodiv : ∀ k, 2 ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
        cases hsmall : Nat.blt n (1026 * 1026) with
        | true =>
          rw [hsmall, cond_true] at h
          have hlt_small : n < 1026 * 1026 := lt_of_blt_true hsmall
          intro k hk2 hksq
          have hk_lt : k < 2 + 2 ^ 10 := by
            by_contra hge
            have : 1026 ≤ k := by omega
            have : 1026 * 1026 ≤ k * k := Nat.mul_le_mul this this
            omega
          exact noDivRange_sound n 10 2 h k hk2 hk_lt hksq
        | false =>
          rw [hsmall, cond_false] at h
          intro k hk2 hksq
          have hk_lt : k < 2 + n := by
            have : k ≤ k * k := Nat.le_mul_self k
            omega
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
  have hp2 : 2 ≤ p := hp.two_le
  have hle1 : Nat.ble p 1 = false := ble_false_of_lt (by omega)
  rw [hle1, cond_false]
  cases h2 : Nat.beq p 2 with
  | true => rfl
  | false =>
    simp only [cond_false]
    cases Nat.blt p (1026 * 1026) with
    | true => exact noDivRange_complete hp 10 2 (by omega)
    | false => exact noDivisorFrom_complete hp 2 p (by omega)

private lemma isqrtAux_spec (n k acc : Nat)
    (hlo : acc * acc ≤ n) (hhi : n < (acc + 2 ^ k) * (acc + 2 ^ k)) :
    isqrtAux n k acc * isqrtAux n k acc ≤ n ∧
    n < (isqrtAux n k acc + 1) * (isqrtAux n k acc + 1) := by
  induction k generalizing acc with
  | zero =>
    simpa [isqrtAux] using ⟨hlo, hhi⟩
  | succ k' ih =>
    unfold isqrtAux
    have hshift : Nat.shiftLeft 1 k' = 2 ^ k' := by simp [Nat.shiftLeft_eq]
    dsimp only
    rw [hshift]
    cases hle : Nat.ble ((acc + 2 ^ k') * (acc + 2 ^ k')) n with
    | true =>
      simp only [cond_true]
      have hlo' : (acc + 2 ^ k') * (acc + 2 ^ k') ≤ n := Nat.le_of_ble_eq_true hle
      have hhi' : n < (acc + 2 ^ k' + 2 ^ k') * (acc + 2 ^ k' + 2 ^ k') := by
        have h2 : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by ring
        rw [h2] at hhi
        simpa [Nat.add_assoc] using hhi
      exact ih (acc + 2 ^ k') hlo' hhi'
    | false =>
      simp only [cond_false]
      have hhi' : n < (acc + 2 ^ k') * (acc + 2 ^ k') := by
        by_contra hge
        have hle' : (acc + 2 ^ k') * (acc + 2 ^ k') ≤ n := by omega
        rw [ble_true_of_le hle'] at hle
        exact Bool.noConfusion hle
      exact ih acc hlo hhi'

private lemma isqrtNat_eq_sqrt (n : Nat) : isqrtNat n = Nat.sqrt n := by
  unfold isqrtNat
  set k := Nat.log2 n / 2 + 1
  have hhi : n < (0 + 2 ^ k) * (0 + 2 ^ k) := by
    simp only [Nat.zero_add]
    have hpow : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    rw [hpow]
    by_cases hn0 : n = 0
    · subst hn0; exact pow_pos (by decide) _
    · have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      have hle : n.log2 + 1 ≤ 2 * k := by omega
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)
  have hspec := isqrtAux_spec n k 0 (by omega) hhi
  exact Nat.eq_sqrt.mpr ⟨hspec.1, hspec.2⟩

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
    · have hmod : Nat.beq (n % (d' + 1)) 0 = true :=
        beq_true_of_eq (Nat.mod_eq_zero_of_dvd hdvd)
      simp only [hmod, cond_true, hdvd, ↓reduceIte]
      rw [Finset.sum_insert]
      · omega
      · simp [hnotmem]
    · have hmod : Nat.beq (n % (d' + 1)) 0 = false := by
        cases h : Nat.beq (n % (d' + 1)) 0
        · rfl
        · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)) hdvd
      simp only [hmod, cond_false, hdvd, ↓reduceIte]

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

private lemma higherDivProd_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivProd ((p, k) :: rest) = p ^ k * higherDivProd rest := rfl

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

private lemma allOddPrimesDecidedLoop_at {ctx : BranchCtx} {steps q0 q : Nat}
    (hloop : allOddPrimesDecidedLoop ctx steps q0 = true)
    (hq1 : q0 ≤ q) (hq2 : q < q0 + steps)
    (hq_prime : isPrimeBool q = true) (hq_odd : q % 2 = 1) :
    (ctx.hasExactPrime q || ctx.hasAnyHigherPrime q || memNat q ctx.excluded) = true := by
  induction steps generalizing q0 with
  | zero => omega
  | succ s ih =>
    unfold allOddPrimesDecidedLoop at hloop
    dsimp only at hloop
    cases hok : cond (isPrimeBool q0 && Nat.beq (q0 % 2) 1)
        (ctx.hasExactPrime q0 || ctx.hasAnyHigherPrime q0 || memNat q0 ctx.excluded) true with
    | false => rw [hok] at hloop; simp at hloop
    | true =>
      rw [hok, cond_true] at hloop
      by_cases heq : q = q0
      · subst heq
        have hc : (isPrimeBool q && Nat.beq (q % 2) 1) = true := by
          simp [hq_prime, hq_odd]
        rw [hc, cond_true] at hok
        exact hok
      · exact ih hloop (by omega) (by omega)

private lemma advanceMinPrime_le {ctx : BranchCtx} {N p q : Nat}
    (hctx : CtxHolds ctx N) (hodd : Odd N)
    (hp_odd : p % 2 = 1) (hq_prime : q.Prime) (hq_dvd : q ∣ N) (hq_ne_p : q ≠ p)
    (hq_not_pref : ¬ (q ∣ ctx.prefixProd))
    (hq_not_hi : ∀ k, (q, k) ∉ ctx.higherDivs) :
    advanceMinPrime ctx p ≤ q := by
  have hq_ge : ctx.minPrime ≤ q := hctx.min_prime_le q hq_prime hq_dvd hq_not_pref hq_not_hi
  unfold advanceMinPrime
  cases hdec : allOddPrimesDecidedBelow ctx p with
  | false => exact hq_ge
  | true =>
    simp only [cond_true]
    unfold allOddPrimesDecidedBelow at hdec
    cases hltp : Nat.blt p ctx.minPrime with
    | true => rw [hltp] at hdec; simp at hdec
    | false =>
      rw [hltp, cond_false] at hdec
      have hle_p : ctx.minPrime ≤ p := by
        by_contra hlt
        rw [blt_true_of_lt (by omega)] at hltp
        exact Bool.noConfusion hltp
      have hq_odd : q % 2 = 1 := odd_prime_of_dvd_odd hodd hq_prime hq_dvd
      have hge_p : p ≤ q := by
        by_contra hlt
        have hmem := allOddPrimesDecidedLoop_at hdec hq_ge (by omega) (isPrimeBool_complete hq_prime) hq_odd
        simp only [Bool.or_eq_true] at hmem
        rcases hmem with (hex | hhi) | hexcl
        · unfold BranchCtx.hasExactPrime at hex
          rw [List.any_eq_true] at hex
          rcases hex with ⟨⟨q', e'⟩, hm, heq⟩
          have heq' : q' = q := Nat.eq_of_beq_eq_true heq
          subst heq'
          exact hq_not_pref ((hctx.prefix_prime_dvd q' hq_prime).mpr ⟨e', hm⟩)
        · unfold BranchCtx.hasAnyHigherPrime at hhi
          rw [List.any_eq_true] at hhi
          rcases hhi with ⟨⟨q', k'⟩, hm, heq⟩
          have heq' : q' = q := Nat.eq_of_beq_eq_true heq
          subst heq'
          exact hq_not_hi k' hm
        · exact hctx.excluded_not_dvd q (memNat_iff.mp hexcl) hq_dvd
      omega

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
  unfold removeHigherPrime
  simp only [List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.ne_of_beq_eq_false h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases hb : Nat.beq q p
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h2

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
      min_prime_le := by
        intro q hq hqdvd hqnotpref hqnothi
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
  cases h : Nat.beq (n % 2) 1 with
  | true =>
    simp only [cond_true]
    exact Nat.eq_of_beq_eq_true h
  | false =>
    simp only [cond_false]
    have hne : n % 2 ≠ 1 := Nat.ne_of_beq_eq_false h
    omega

private lemma nextOdd_ge (n : Nat) : n ≤ nextOdd n := by
  unfold nextOdd
  cases Nat.beq (n % 2) 1 <;> simp

private lemma nextOdd_le_of_odd {n q : Nat} (hq_odd : q % 2 = 1) (hle : n ≤ q) :
    nextOdd n ≤ q := by
  unfold nextOdd
  cases h : Nat.beq (n % 2) 1 with
  | true => simp [hle]
  | false =>
    simp only [cond_false]
    have hne : n % 2 ≠ 1 := Nat.ne_of_beq_eq_false h
    omega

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

private lemma higherDivNum_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivNum ((p, k) :: rest) = p * higherDivNum rest := rfl

private lemma higherDivDen_cons (p k : Nat) (rest : List (Nat × Nat)) :
    higherDivDen ((p, k) :: rest) = (p - 1) * higherDivDen rest := rfl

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

private lemma oddTailDen_pos (m k : Nat) (hm : 3 ≤ m) : 0 < oddTailDen m k := by
  induction k with
  | zero => unfold oddTailDen; decide
  | succ k' ih =>
    unfold oddTailDen
    exact Nat.mul_pos ih (by omega)

private lemma oddSqProd_pos (m k : Nat) (hm : 3 ≤ m) : 0 < oddSqProd m k := by
  induction k with
  | zero => unfold oddSqProd; decide
  | succ k' ih =>
    unfold oddSqProd
    exact Nat.mul_pos ih (Nat.mul_pos (by omega) (by omega))

private lemma oddSqProd_mono {m k1 k2 : Nat} (hm : 3 ≤ m) (hle : k1 ≤ k2) :
    oddSqProd m k1 ≤ oddSqProd m k2 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k' _ ih =>
    have hge1 : 1 ≤ (m + 2 * k') * (m + 2 * k') := by nlinarith
    calc oddSqProd m k1 ≤ oddSqProd m k' := ih
      _ = oddSqProd m k' * 1 := (Nat.mul_one _).symm
      _ ≤ oddSqProd m k' * ((m + 2 * k') * (m + 2 * k')) := Nat.mul_le_mul_left _ hge1
      _ = oddSqProd m (k' + 1) := rfl

private lemma oddTail_ratio_mono {m k1 k2 : Nat} (hm : 3 ≤ m) (hle : k1 ≤ k2) :
    oddTailNum m k1 * oddTailDen m k2 ≤ oddTailDen m k1 * oddTailNum m k2 := by
  induction hle with
  | refl =>
    rw [Nat.mul_comm]
  | @step k' _ ih =>
    have hstep : m + 2 * k' - 1 ≤ m + 2 * k' := by omega
    calc oddTailNum m k1 * oddTailDen m (k' + 1)
        = (oddTailNum m k1 * oddTailDen m k') * (m + 2 * k' - 1) := by
            change oddTailNum m k1 * (oddTailDen m k' * (m + 2 * k' - 1)) = _
            ring
      _ ≤ (oddTailDen m k1 * oddTailNum m k') * (m + 2 * k') :=
          Nat.mul_le_mul ih hstep
      _ = oddTailDen m k1 * oddTailNum m (k' + 1) := by
          change _ = oddTailDen m k1 * (oddTailNum m k' * (m + 2 * k'))
          ring

private lemma ratio_antitone {a b : Nat} (hb : 2 ≤ b) (hab : b ≤ a) :
    a * (b - 1) ≤ (a - 1) * b := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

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

private lemma odd_sorted_list_ge (L : List Nat) (m : Nat)
    (hm_odd : m % 2 = 1)
    (hsorted : L.Pairwise (· < ·))
    (hall_ge : ∀ q ∈ L, m ≤ q)
    (hall_odd : ∀ q ∈ L, q % 2 = 1) :
    oddSqProd m L.length ≤ (L.map (fun q => q * q)).prod ∧
    L.prod * oddTailDen m L.length ≤ (L.map (fun q => q - 1)).prod * oddTailNum m L.length := by
  induction L generalizing m with
  | nil =>
    simp [oddSqProd, oddTailDen, oddTailNum]
  | cons q rest ih =>
    rw [List.pairwise_cons] at hsorted
    have hq_ge : m ≤ q := hall_ge q (List.mem_cons_self ..)
    have hq_odd : q % 2 = 1 := hall_odd q (List.mem_cons_self ..)
    have hrest_ge : ∀ r ∈ rest, m + 2 ≤ r := by
      intro r hr
      have hqr : q < r := hsorted.1 r hr
      have hr_odd : r % 2 = 1 := hall_odd r (List.mem_cons_of_mem _ hr)
      omega
    have hrest_odd : ∀ r ∈ rest, r % 2 = 1 :=
      fun r hr => hall_odd r (List.mem_cons_of_mem _ hr)
    have hih := ih (m + 2) (by omega) hsorted.2 hrest_ge hrest_odd
    have hsq_shift : ∀ k, oddSqProd m (k + 1) = (m * m) * oddSqProd (m + 2) k := by
      intro k
      induction k with
      | zero => simp [oddSqProd]
      | succ k' ihk =>
        change oddSqProd m (k' + 1) * ((m + 2 * (k' + 1)) * (m + 2 * (k' + 1))) =
          m * m * (oddSqProd (m + 2) k' * ((m + 2 + 2 * k') * (m + 2 + 2 * k')))
        rw [ihk]
        have h1 : m + 2 * (k' + 1) = m + 2 + 2 * k' := by omega
        rw [h1]
        ring
    have hnum_shift : ∀ k, oddTailNum m (k + 1) = m * oddTailNum (m + 2) k := by
      intro k
      induction k with
      | zero => simp [oddTailNum]
      | succ k' ihk =>
        change oddTailNum m (k' + 1) * (m + 2 * (k' + 1)) =
          m * (oddTailNum (m + 2) k' * (m + 2 + 2 * k'))
        rw [ihk]
        have h1 : m + 2 * (k' + 1) = m + 2 + 2 * k' := by omega
        rw [h1]
        ring
    have hden_shift : ∀ k, oddTailDen m (k + 1) = (m - 1) * oddTailDen (m + 2) k := by
      intro k
      induction k with
      | zero => simp [oddTailDen]
      | succ k' ihk =>
        change oddTailDen m (k' + 1) * (m + 2 * (k' + 1) - 1) =
          (m - 1) * (oddTailDen (m + 2) k' * (m + 2 + 2 * k' - 1))
        rw [ihk]
        have h1 : m + 2 * (k' + 1) - 1 = m + 2 + 2 * k' - 1 := by omega
        rw [h1]
        ring
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [hsq_shift, hnum_shift, hden_shift]
    constructor
    · exact Nat.mul_le_mul (Nat.mul_le_mul hq_ge hq_ge) hih.1
    · have hq_ratio : q * (m - 1) ≤ (q - 1) * m := by
        by_cases hm2 : 2 ≤ m
        · exact ratio_antitone hm2 hq_ge
        · have hm1 : m = 1 := by omega
          subst hm1
          simp
      calc q * rest.prod * ((m - 1) * oddTailDen (m + 2) rest.length)
          = (q * (m - 1)) * (rest.prod * oddTailDen (m + 2) rest.length) := by ring
        _ ≤ ((q - 1) * m) * ((rest.map (fun q => q - 1)).prod * oddTailNum (m + 2) rest.length) :=
            Nat.mul_le_mul hq_ratio hih.2
        _ = (q - 1) * (rest.map (fun q => q - 1)).prod * (m * oddTailNum (m + 2) rest.length) := by ring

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

private lemma noSinglePrimeSquareWithWit_sound {ctx : BranchCtx} {bound m s N q : Nat}
    (hcheck : noSinglePrimeSquareWithWit ctx bound m s = true)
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
  unfold noSinglePrimeSquareWithWit at hcheck
  cases hs0 : Nat.beq ctx.sigmaPrefix 0 with
  | true => rw [hs0] at hcheck; simp at hcheck
  | false =>
    rw [hs0, cond_false] at hcheck
    have hs_pos : 1 ≤ ctx.sigmaPrefix := by
      have : ctx.sigmaPrefix ≠ 0 := Nat.ne_of_beq_eq_false hs0
      omega
    cases hge : Nat.ble (2 * ctx.prefixProd) ctx.sigmaPrefix with
    | true =>
      have hge' : 2 * ctx.prefixProd ≤ ctx.sigmaPrefix := Nat.le_of_ble_eq_true hge
      have hq_pos : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
      have hpref_pos : 1 ≤ ctx.prefixProd := hctx.prefix_pos
      nlinarith
    | false =>
      rw [hge, cond_false] at hcheck
      have hs_lt : ctx.sigmaPrefix < 2 * ctx.prefixProd := by
        by_contra hnot
        rw [ble_true_of_le (by omega)] at hge
        exact Bool.noConfusion hge
      set a := 2 * ctx.prefixProd - ctx.sigmaPrefix
      set sp := ctx.sigmaPrefix
      set disc := sp * sp + 4 * a * (sp - 1)
      have ha_pos : 0 < a := by omega
      have ha_eq : a * (q * q) = sp * q + (sp - 1) := by
        have h1 : a + sp = 2 * ctx.prefixProd := by omega
        zify [hs_pos] at h1 hqpn_eq ⊢
        nlinarith
      have h2aq_ge_sp : sp ≤ 2 * a * q := by
        have hq1 : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
        nlinarith
      have hsq : (2 * a * q - sp) * (2 * a * q - sp) = disc := by
        dsimp only [disc]
        zify [h2aq_ge_sp, hs_pos] at ha_eq ⊢
        nlinarith
      dsimp only at hcheck
      cases hbtw : (Nat.blt (s * s) disc && Nat.blt disc ((s + 1) * (s + 1))) with
      | true =>
        simp only [Bool.and_eq_true] at hbtw
        have hlo : s * s < disc := lt_of_blt_true hbtw.1
        have hhi : disc < (s + 1) * (s + 1) := lt_of_blt_true hbtw.2
        rw [← hsq] at hlo hhi
        have h1 : s < 2 * a * q - sp := by
          by_contra hge
          have hle : 2 * a * q - sp ≤ s := Nat.le_of_not_lt hge
          have := Nat.mul_le_mul hle hle
          omega
        have h2 : 2 * a * q - sp < s + 1 := by
          by_contra hge
          have hle : s + 1 ≤ 2 * a * q - sp := Nat.le_of_not_lt hge
          have := Nat.mul_le_mul hle hle
          omega
        omega
      | false =>
        rw [hbtw, cond_false] at hcheck
        cases heq : Nat.beq (s * s) disc with
        | false => rw [heq] at hcheck; simp at hcheck
        | true =>
          rw [heq, cond_true] at hcheck
          have hss : s * s = disc := Nat.eq_of_beq_eq_true heq
          have hs_eq : s = 2 * a * q - sp := by
            rw [← hsq] at hss
            nlinarith
          have hsr_eq : sp + s = 2 * a * q := by omega
          have hmod0 : Nat.beq ((sp + s) % (2 * a)) 0 = true := by
            change Nat.beq ((sp + s) % (2 * a)) 0 = true
            rw [hsr_eq, Nat.mul_mod_right]
            rfl
          have hq_div : (sp + s) / (2 * a) = q := by
            change (sp + s) / (2 * a) = q
            rw [hsr_eq]
            exact Nat.mul_div_cancel_left q (by omega)
          rw [hmod0] at hcheck
          simp only [Bool.not_true, cond_false] at hcheck
          rw [hq_div] at hcheck
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hcheck
          have hq_not_exact : ctx.hasExactPrime q = false := by
            cases h : ctx.hasExactPrime q
            · rfl
            · exfalso
              unfold BranchCtx.hasExactPrime at h
              rw [List.any_eq_true] at h
              rcases h with ⟨⟨q', e'⟩, hm, heq'⟩
              have hqq : q' = q := Nat.eq_of_beq_eq_true heq'
              subst hqq
              exact hq_not_pref ((hctx.prefix_prime_dvd q' hq_prime).mpr ⟨e', hm⟩)
          have hq_not_excl : memNat q ctx.excluded = false := by
            rw [memNat_eq_false_iff]
            intro hm
            exact hctx.excluded_not_dvd q hm (by rw [hNq]; exact dvd_mul_of_dvd_right (dvd_mul_left q q) _)
          have hq_prime_b : isPrimeBool q = true := isPrimeBool_complete hq_prime
          have hq_odd_b : Nat.beq (q % 2) 1 = true := beq_true_of_eq hq_odd
          rcases hcheck with (((h1 | h2) | (h3 | h4)) | h5) | h6
          · have := lt_of_blt_true h1; omega
          · have : bound < ctx.prefixProd * (q * q) := lt_of_blt_true h2
            rw [← hNq] at this; omega
          · rw [hq_prime_b] at h3; exact Bool.noConfusion h3
          · rw [hq_odd_b] at h4; exact Bool.noConfusion h4
          · rw [hq_not_exact] at h5; exact Bool.noConfusion h5
          · rw [hq_not_excl] at h6; exact Bool.noConfusion h6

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
  cases hs0 : Nat.beq ctx.sigmaPrefix 0 with
  | true => rw [hs0] at hcheck; simp at hcheck
  | false =>
    rw [hs0, cond_false] at hcheck
    have hs_pos : 1 ≤ ctx.sigmaPrefix := by
      have : ctx.sigmaPrefix ≠ 0 := Nat.ne_of_beq_eq_false hs0
      omega
    cases hge : Nat.ble (2 * ctx.prefixProd) ctx.sigmaPrefix with
    | true =>
      have hge' : 2 * ctx.prefixProd ≤ ctx.sigmaPrefix := Nat.le_of_ble_eq_true hge
      have hq_pos : 1 ≤ q := Nat.one_le_of_lt hq_prime.one_lt
      have hpref_pos : 1 ≤ ctx.prefixProd := hctx.prefix_pos
      nlinarith
    | false =>
      rw [hge, cond_false] at hcheck
      have hs_lt : ctx.sigmaPrefix < 2 * ctx.prefixProd := by
        by_contra hnot
        rw [ble_true_of_le (by omega)] at hge
        exact Bool.noConfusion hge
      set a := 2 * ctx.prefixProd - ctx.sigmaPrefix
      set s := ctx.sigmaPrefix
      set disc := s * s + 4 * a * (s - 1)
      have ha_pos : 0 < a := by omega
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
      have hsqrt_eq : isqrtNat disc = 2 * a * q - s := by
        rw [isqrtNat_eq_sqrt, ← hsq, Nat.sqrt_eq]
      have hrr : Nat.beq (isqrtNat disc * isqrtNat disc) disc = true := by
        change Nat.beq (isqrtNat disc * isqrtNat disc) disc = true
        rw [hsqrt_eq, hsq]
        exact beq_true_of_eq rfl
      have hsr_eq : s + isqrtNat disc = 2 * a * q := by
        rw [hsqrt_eq]
        omega
      have hmod0 : Nat.beq ((s + isqrtNat disc) % (2 * a)) 0 = true := by
        change Nat.beq ((s + isqrtNat disc) % (2 * a)) 0 = true
        rw [hsr_eq, Nat.mul_mod_right]
        rfl
      have hq_div : (s + isqrtNat disc) / (2 * a) = q := by
        change (s + isqrtNat disc) / (2 * a) = q
        rw [hsr_eq]
        exact Nat.mul_div_cancel_left q (by omega)
      dsimp only at hcheck
      rw [hrr] at hcheck
      simp only [Bool.not_true, cond_false] at hcheck
      rw [hmod0] at hcheck
      simp only [Bool.not_true, cond_false] at hcheck
      rw [hq_div] at hcheck
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hcheck
      have hq_not_exact : ctx.hasExactPrime q = false := by
        cases h : ctx.hasExactPrime q
        · rfl
        · exfalso
          unfold BranchCtx.hasExactPrime at h
          rw [List.any_eq_true] at h
          rcases h with ⟨⟨q', e'⟩, hm, heq⟩
          have hqq : q' = q := Nat.eq_of_beq_eq_true heq
          subst hqq
          exact hq_not_pref ((hctx.prefix_prime_dvd q' hq_prime).mpr ⟨e', hm⟩)
      have hq_not_excl : memNat q ctx.excluded = false := by
        rw [memNat_eq_false_iff]
        intro hm
        exact hctx.excluded_not_dvd q hm (by rw [hNq]; exact dvd_mul_of_dvd_right (dvd_mul_left q q) _)
      have hq_prime_b : isPrimeBool q = true := isPrimeBool_complete hq_prime
      have hq_odd_b : Nat.beq (q % 2) 1 = true := beq_true_of_eq hq_odd
      rcases hcheck with (((h1 | h2) | (h3 | h4)) | h5) | h6
      · have := lt_of_blt_true h1; omega
      · have : bound < ctx.prefixProd * (q * q) := lt_of_blt_true h2
        rw [← hNq] at this; omega
      · rw [hq_prime_b] at h3; exact Bool.noConfusion h3
      · rw [hq_odd_b] at h4; exact Bool.noConfusion h4
      · rw [hq_not_exact] at h5; exact Bool.noConfusion h5
      · rw [hq_not_excl] at h6; exact Bool.noConfusion h6

private lemma checkTwoPrimeLoop_at {ctx : BranchCtx} {bound pStart pMax fuel p : Nat}
    (hloop : checkTwoPrimeLoop ctx bound pStart pMax fuel = true)
    (hp_ge : pStart ≤ p) (hp_le : p ≤ pMax)
    (hpar : p % 2 = pStart % 2)
    (hfuel : p < pStart + 2 * fuel)
    (hp_prime : isPrimeBool p = true) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : memNat p ctx.excluded = false) :
    noSinglePrimeSquareSolution (ctx.withExact p 1) bound (p + 2) = true ∧
    (ctx.prefixProd * (p * p * p * p) > bound ∨
      ctx.sigmaPrefix * sigmaPrimePow p 4 ≠ 2 * (ctx.prefixProd * (p * p * p * p)) + 1) := by
  induction fuel generalizing pStart with
  | zero => omega
  | succ fuel' ih =>
    unfold checkTwoPrimeLoop at hloop
    cases hgt : Nat.blt pMax pStart with
    | true =>
      have : pMax < pStart := lt_of_blt_true hgt
      omega
    | false =>
      rw [hgt, cond_false] at hloop
      dsimp only at hloop
      cases hthis : cond (isPrimeBool pStart && Nat.beq (pStart % 2) 1 && !ctx.hasExactPrime pStart && !memNat pStart ctx.excluded)
          (let p2 := pStart * pStart
           let p4 := p2 * p2
           let okP2Q2 := noSinglePrimeSquareSolution (ctx.withExact pStart 1) bound (pStart + 2)
           let okP4 := Nat.blt bound (ctx.prefixProd * p4) ||
             !(Nat.beq (ctx.sigmaPrefix * sigmaPrimePow pStart 4)
               (2 * (ctx.prefixProd * p4) + 1))
           okP2Q2 && okP4) true with
      | false => rw [hthis] at hloop; simp at hloop
      | true =>
        rw [hthis, cond_true] at hloop
        by_cases heq : p = pStart
        · subst heq
          have hc : (isPrimeBool p && Nat.beq (p % 2) 1 && !ctx.hasExactPrime p && !memNat p ctx.excluded) = true := by
            simp [hp_prime, hp_odd, hp_not_exact, hp_not_excl]
          rw [hc, cond_true] at hthis
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hthis
          refine ⟨hthis.1, ?_⟩
          rcases hthis.2 with h1 | h2
          · left
            have := lt_of_blt_true h1
            simpa [Nat.mul_assoc] using this
          · right
            have := Nat.ne_of_beq_eq_false h2
            simpa [Nat.mul_assoc] using this
        · exact ih hloop (by omega) (by omega) (by omega)

private lemma allUnassignedPrimesPresentLoop_at {ps : List Nat} {ctx : BranchCtx}
    {pStart pMax fuel p : Nat}
    (hloop : allUnassignedPrimesPresentLoop ps ctx pStart pMax fuel = true)
    (hp_ge : pStart ≤ p) (hp_le : p ≤ pMax)
    (hpar : p % 2 = pStart % 2)
    (hfuel : p < pStart + 2 * fuel)
    (hp_prime : isPrimeBool p = true) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_not_excl : memNat p ctx.excluded = false) :
    p ∈ ps := by
  induction fuel generalizing pStart with
  | zero => omega
  | succ fuel' ih =>
    unfold allUnassignedPrimesPresentLoop at hloop
    cases hgt : Nat.blt pMax pStart with
    | true =>
      have : pMax < pStart := lt_of_blt_true hgt
      omega
    | false =>
      rw [hgt, cond_false] at hloop
      dsimp only at hloop
      cases hthis : cond (isPrimeBool pStart && Nat.beq (pStart % 2) 1 && !ctx.hasExactPrime pStart && !memNat pStart ctx.excluded)
          (memNat pStart ps) true with
      | false => rw [hthis] at hloop; simp at hloop
      | true =>
        rw [hthis, cond_true] at hloop
        by_cases heq : p = pStart
        · subst heq
          have hc : (isPrimeBool p && Nat.beq (p % 2) 1 && !ctx.hasExactPrime p && !memNat p ctx.excluded) = true := by
            simp [hp_prime, hp_odd, hp_not_exact, hp_not_excl]
          rw [hc, cond_true] at hthis
          exact memNat_iff.mp hthis
        · exact ih hloop (by omega) (by omega) (by omega)

private lemma touchardMod24Loop_at {s steps r0 r : Nat}
    (hloop : touchardMod24Loop s steps r0 = true)
    (hr1 : r0 ≤ r) (hr2 : r < r0 + steps) :
    (s * r) % 24 ≠ 3 ∧ (s * r) % 24 ≠ 19 := by
  induction steps generalizing r0 with
  | zero => omega
  | succ k ih =>
    unfold touchardMod24Loop at hloop
    dsimp only at hloop
    cases hc : (!(Nat.beq ((s * r0) % 24) 3) && !(Nat.beq ((s * r0) % 24) 19)) with
    | false => rw [hc] at hloop; simp at hloop
    | true =>
      rw [hc, cond_true] at hloop
      by_cases heq : r = r0
      · subst heq
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨Nat.ne_of_beq_eq_false hc.1, Nat.ne_of_beq_eq_false hc.2⟩
      · exact ih hloop (by omega) (by omega)

private lemma allUnexcludedOddPrimesLoop_at {excluded components : List Nat} {steps q0 q : Nat}
    (hloop : allUnexcludedOddPrimesLoop excluded components steps q0 = true)
    (hq1 : q0 ≤ q) (hq2 : q < q0 + steps)
    (hq_prime : isPrimeBool q = true) (hq_odd : q % 2 = 1)
    (hq_not_ex : memNat q excluded = false) :
    q ∈ components := by
  induction steps generalizing q0 with
  | zero => omega
  | succ s ih =>
    unfold allUnexcludedOddPrimesLoop at hloop
    dsimp only at hloop
    cases hok : cond (isPrimeBool q0 && Nat.beq (q0 % 2) 1 && !memNat q0 excluded)
        (memNat q0 components) true with
    | false => rw [hok] at hloop; simp at hloop
    | true =>
      rw [hok, cond_true] at hloop
      by_cases heq : q = q0
      · subst heq
        have hc : (isPrimeBool q && Nat.beq (q % 2) 1 && !memNat q excluded) = true := by
          simp [hq_prime, hq_odd, hq_not_ex]
        rw [hc, cond_true] at hok
        exact memNat_iff.mp hok
      · exact ih hloop (by omega) (by omega)

private lemma allAdmissiblePresentLoop_at {zs : List Nat} {ctx : BranchCtx} {steps z0 z : Nat}
    (hloop : allAdmissiblePresentLoop zs ctx steps z0 = true)
    (hz1 : z0 ≤ z) (hz2 : z < z0 + steps)
    (hz_adm : isAdmissibleSuffixRoot ctx z = true) :
    z ∈ zs := by
  induction steps generalizing z0 with
  | zero => omega
  | succ s ih =>
    unfold allAdmissiblePresentLoop at hloop
    dsimp only at hloop
    cases hok : cond (isAdmissibleSuffixRoot ctx z0) (memNat z0 zs) true with
    | false => rw [hok] at hloop; simp at hloop
    | true =>
      rw [hok, cond_true] at hloop
      by_cases heq : z = z0
      · subst heq
        rw [hz_adm, cond_true] at hok
        exact memNat_iff.mp hok
      · exact ih hloop (by omega) (by omega)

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

private lemma checkAbundancyStarvation_sound {ctx : BranchCtx} {bound kMax N : Nat}
    (hleaf : checkAbundancyStarvation ctx bound kMax = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkAbundancyStarvation at hleaf
  dsimp only at hleaf
  simp only [Bool.and_eq_true] at hleaf
  rcases hleaf with ⟨⟨hm3_b, hbound_gt_b⟩, habund_le_b⟩
  have hm3 : 3 ≤ nextOdd ctx.minPrime := Nat.le_of_ble_eq_true hm3_b
  have hbound_gt : bound < ctx.forcedDiv * oddSqProd (nextOdd ctx.minPrime) (kMax + 1) :=
    lt_of_blt_true hbound_gt_b
  have habund_le :
      ctx.sigmaPrefix * higherDivNum ctx.higherDivs * oddTailNum (nextOdd ctx.minPrime) kMax ≤
      2 * (ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen (nextOdd ctx.minPrime) kMax) :=
    Nat.le_of_ble_eq_true habund_le_b
  set m := nextOdd ctx.minPrime
  have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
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
        have h1 : nt = r := by rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
        have h2 : N / ctx.prefixProd = nh * r := by
          rw [hr, Nat.mul_assoc, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [h1, h2]
        exact dvd_mul_left r nh
      exact Nat.Coprime.coprime_dvd_right hnt_dvd hctx.prefix_coprime
    · have hnt_dvd : nt ∣ N / nh := by
        rcases hLH_dvd with ⟨r, hr⟩
        have h1 : nt = r := by rw [show nt = N / (ctx.prefixProd * nh) from rfl, hr, Nat.mul_div_cancel_left _ hLH_pos]
        have h2 : N / nh = ctx.prefixProd * r := by
          have hr' : N = nh * (ctx.prefixProd * r) := by rw [hr]; ring
          rw [hr', Nat.mul_div_cancel_left _ hnh_pos]
        rw [h1, h2]
        exact dvd_mul_left r ctx.prefixProd
      exact Nat.Coprime.coprime_dvd_right hnt_dvd hnh_cop
  set L := nt.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted_le ⊢
    rw [List.nodup_iff_injective_getElem] at hL_nodup
    intro i j hi hj hij
    have hle := hL_sorted_le i j hi hj hij
    have hne : L[i] ≠ L[j] :=
      fun heq => Nat.ne_of_lt hij (Fin.mk.inj (@hL_nodup ⟨i, hi⟩ ⟨j, hj⟩ heq))
    omega
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ nt.primeFactors := fun q => Finset.mem_sort _
  have hL_odd : ∀ q ∈ L, q % 2 = 1 := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    exact odd_prime_of_dvd_odd hodd_N hpf.1 (by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _)
  have hL_ge : ∀ q ∈ L, m ≤ q := by
    intro q hq
    have hpf := Nat.mem_primeFactors.mp ((hL_mem q).mp hq)
    have hq_dvd_N : q ∣ N := by rw [hN_split]; exact dvd_mul_of_dvd_right hpf.2.1 _
    have hq_not_pref : ¬ (q ∣ ctx.prefixProd) := by
      intro hd
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left hd nh) hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_not_hi : ∀ k, (q, k) ∉ ctx.higherDivs := by
      intro k hm
      have hq_nh : q ∣ nh := (hprime_nh q hpf.1).mpr (List.mem_map.mpr ⟨(q, k), hm, rfl⟩)
      have hgcd : q ∣ Nat.gcd (ctx.prefixProd * nh) nt :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right hq_nh ctx.prefixProd) hpf.2.1
      rw [hcop_LH_nt.gcd_eq_one] at hgcd
      exact hpf.1.not_dvd_one hgcd
    have hq_ge_min := hctx.min_prime_le q hpf.1 hq_dvd_N hq_not_pref hq_not_hi
    exact nextOdd_le_of_odd (hL_odd q hq) hq_ge_min
  have hlist_bounds := odd_sorted_list_ge L m hm_odd hL_sorted hL_ge hL_odd
  have hsq_dvd_nt : (L.map (fun q => q * q)).prod ∣ nt := by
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
    apply haux L hL_nodup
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
  have hlen_le : L.length ≤ kMax := by
    by_contra hgt
    have hge : kMax + 1 ≤ L.length := by omega
    have h1 : oddSqProd m (kMax + 1) ≤ oddSqProd m L.length := oddSqProd_mono hm3 hge
    have h2 : (L.map (fun q => q * q)).prod ≤ nt := Nat.le_of_dvd hnt_pos hsq_dvd_nt
    have h3 : ctx.forcedDiv ≤ ctx.prefixProd * nh := by
      unfold BranchCtx.forcedDiv
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hnh_pos hprod_dvd)
    have h4 : ctx.forcedDiv * oddSqProd m (kMax + 1) ≤ N := by
      calc ctx.forcedDiv * oddSqProd m (kMax + 1)
          ≤ (ctx.prefixProd * nh) * nt := Nat.mul_le_mul h3 (le_trans (le_trans h1 hlist_bounds.1) h2)
        _ = N := hN_split.symm
    omega
  have hprod_eq_num : L.prod = ∏ q ∈ nt.primeFactors, q := by
    have := list_sort_prod_eq_finset_prod nt.primeFactors (fun q => q)
    simpa [L] using this
  have hprod_eq_den : (L.map (fun q => q - 1)).prod = ∏ q ∈ nt.primeFactors, (q - 1) := by
    exact list_sort_prod_eq_finset_prod nt.primeFactors (fun q => q - 1)
  have hnt_sigma := sigma_mul_primeFactors_le nt hnt_pos
  rw [← hprod_eq_num, ← hprod_eq_den] at hnt_sigma
  have hnt_den_pos : 0 < (L.map (fun q => q - 1)).prod := by
    rw [hprod_eq_den]
    apply Finset.prod_pos
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1.two_le
    omega
  have hnt_tail_k : sigma nt * oddTailDen m L.length ≤ nt * oddTailNum m L.length := by
    have hmul : sigma nt * oddTailDen m L.length * (L.map (fun q => q - 1)).prod ≤
        nt * oddTailNum m L.length * (L.map (fun q => q - 1)).prod := by
      calc sigma nt * oddTailDen m L.length * (L.map (fun q => q - 1)).prod
          = (sigma nt * (L.map (fun q => q - 1)).prod) * oddTailDen m L.length := by ring
        _ ≤ (nt * L.prod) * oddTailDen m L.length := Nat.mul_le_mul_right _ hnt_sigma
        _ = nt * (L.prod * oddTailDen m L.length) := by ring
        _ ≤ nt * ((L.map (fun q => q - 1)).prod * oddTailNum m L.length) :=
            Nat.mul_le_mul_left _ hlist_bounds.2
        _ = nt * oddTailNum m L.length * (L.map (fun q => q - 1)).prod := by ring
    exact Nat.le_of_mul_le_mul_right hmul hnt_den_pos
  have hnt_tail : sigma nt * oddTailDen m kMax ≤ nt * oddTailNum m kMax := by
    have hmono := oddTail_ratio_mono hm3 hlen_le
    have hden_k_pos : 0 < oddTailDen m L.length := oddTailDen_pos m L.length hm3
    have hmul : sigma nt * oddTailDen m kMax * oddTailDen m L.length ≤
        nt * oddTailNum m kMax * oddTailDen m L.length := by
      calc sigma nt * oddTailDen m kMax * oddTailDen m L.length
          = (sigma nt * oddTailDen m L.length) * oddTailDen m kMax := by ring
        _ ≤ (nt * oddTailNum m L.length) * oddTailDen m kMax := Nat.mul_le_mul_right _ hnt_tail_k
        _ = nt * (oddTailNum m L.length * oddTailDen m kMax) := by ring
        _ ≤ nt * (oddTailDen m L.length * oddTailNum m kMax) := Nat.mul_le_mul_left _ hmono
        _ = nt * oddTailNum m kMax * oddTailDen m L.length := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden_k_pos
  have hsigma_N : sigma N = ctx.sigmaPrefix * sigma nh * sigma nt := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_split]
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_LH_nt, Nat.Coprime.sum_divisors_mul hcop_pref_nh]
  set aNum := ctx.sigmaPrefix * higherDivNum ctx.higherDivs * oddTailNum m kMax
  set aDen := ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax
  have haDen_pos : 0 < aDen :=
    Nat.mul_pos (Nat.mul_pos hctx.prefix_pos
      (higherDivDen_pos ctx.higherDivs (fun p k hm => (hctx.higher_valid p k hm).1)))
      (oddTailDen_pos m kMax hm3)
  have hsigma_le : sigma N * aDen ≤ N * aNum := by
    rw [hsigma_N, hN_split]
    calc ctx.sigmaPrefix * sigma nh * sigma nt *
          (ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax)
        = ctx.sigmaPrefix * ctx.prefixProd *
          ((sigma nh * higherDivDen ctx.higherDivs) * (sigma nt * oddTailDen m kMax)) := by ring
      _ ≤ ctx.sigmaPrefix * ctx.prefixProd *
          ((nh * higherDivNum ctx.higherDivs) * (nt * oddTailNum m kMax)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hsigma_nh hnt_tail)
      _ = ctx.prefixProd * nh * nt * aNum := by ring
  have hle2 : sigma N * aDen ≤ (2 * N) * aDen := by
    calc sigma N * aDen ≤ N * aNum := hsigma_le
      _ ≤ N * (2 * aDen) := Nat.mul_le_mul_left N habund_le
      _ = (2 * N) * aDen := by ring
  have hsigma_le_2N : sigma N ≤ 2 * N := Nat.le_of_mul_le_mul_right hle2 haDen_pos
  have hqpn_eq := h_qpn.2
  omega

private lemma eulerProdNum_eq_prod (l : List Nat) : eulerProdNum l = l.prod := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [eulerProdNum, ih]

private lemma eulerProdDen_eq_prod (l : List Nat) :
    eulerProdDen l = (l.map (fun p => p - 1)).prod := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [eulerProdDen, ih]

private lemma singlePrimeTail_sound {ctx : BranchCtx} {bound N : Nat}
    (hhi_empty : ctx.higherDivs.isEmpty = true)
    (hm4_gt : bound < ctx.prefixProd * ((nextOdd ctx.minPrime * nextOdd ctx.minPrime) *
      (nextOdd ctx.minPrime * nextOdd ctx.minPrime)))
    (hnot_nl : ctx.sigmaPrefix ≠ 2 * ctx.prefixProd + 1)
    (hno_sq : ∀ q, q.Prime → q % 2 = 1 → nextOdd ctx.minPrime ≤ q →
      ¬ (q ∣ ctx.prefixProd) → N = ctx.prefixProd * (q * q) → False)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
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
      exact hno_sq q hq_prime hq_odd hq_ge hq_not_pref hN_eq
    · have hu_gt1 : 1 < u := by omega
      rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hu_gt1) with ⟨r, hr_prime, hr_dvd_u⟩
      have hr_dvd_R : r ∣ R := by rw [hR_qu]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_u u) _
      have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
      rcases hR_prime_ge r hr_mem with ⟨hr_ge, _, _⟩
      have hr_le_u : r ≤ u := Nat.le_of_dvd hu_pos hr_dvd_u
      have hR_ge_m4 : (m * m) * (m * m) ≤ R := by
        rw [hR_qu]
        have h1 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
        have h2 : m * m ≤ u * u := Nat.mul_le_mul (le_trans hr_ge hr_le_u) (le_trans hr_ge hr_le_u)
        exact Nat.mul_le_mul h1 h2
      have hN_gt : bound < N := by
        calc bound < ctx.prefixProd * ((m * m) * (m * m)) := hm4_gt
          _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m4
          _ = N := hN_eq.symm
      omega

/-- Soundness of every accepted leaf refutation rule. -/
theorem checkLeaf_sound {reason : LeafReason} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf reason ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  cases reason with
  | targetBound =>
    unfold checkLeaf at hleaf
    have hlt : bound < ctx.forcedDiv := lt_of_blt_true hleaf
    let s : SearchState :=
      { n_l := ctx.forcedDiv, s_l := 0, last_idx := 0, factors := #[],
        sigma_factors := #[], sigma_factors_u64 := #[], active_mask := #[], sigma_mod24 := 0 }
    have hgt : bound < N := ruleA_safe s bound N hlt (forcedDiv_dvd hctx) h_qpn.1
    omega
  | sieveMod8 p e q =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hhas, hq_prime_b⟩, hq_ne2_b⟩, hq_mod_b⟩, hdiv_mod_b⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true] at hpe
    have hp_eq : p' = p := Nat.eq_of_beq_eq_true hpe.1
    have he_eq : e' = e := Nat.eq_of_beq_eq_true hpe.2
    subst hp_eq he_eq
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have hq_prime : q.Prime := isPrimeBool_sound hq_prime_b
    have hq_ne2 : q ≠ 2 := Nat.ne_of_beq_eq_false hq_ne2_b
    have hq_mod : q % 8 = 5 ∨ q % 8 = 7 := hq_mod_b.elim
      (fun h => Or.inl (Nat.eq_of_beq_eq_true h))
      (fun h => Or.inr (Nat.eq_of_beq_eq_true h))
    have hdiv_mod : sigmaPrimePow p' (2 * e') % q = 0 := Nat.eq_of_beq_eq_true hdiv_mod_b
    have hq_dvd : q ∣ sigma (p' ^ (2 * e')) := by
      rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
      exact Nat.dvd_of_mod_eq_zero hdiv_mod
    exact rust_sieve_soundness h_qpn hp_prime hq_prime hq_ne2 hq_mod hq_dvd hexact
  | sieveMod3 p e =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    rcases hleaf with ⟨⟨hhas, hdiv3⟩, hmod3_b⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true] at hpe
    have hp_eq : p' = p := Nat.eq_of_beq_eq_true hpe.1
    have he_eq : e' = e := Nat.eq_of_beq_eq_true hpe.2
    subst hp_eq he_eq
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have h3_dvd_N : 3 ∣ N := by
      unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv3
      simp only [Bool.or_eq_true, List.any_eq_true] at hdiv3
      rcases hdiv3 with ⟨⟨p3, e3⟩, hm3, hp3⟩ | ⟨⟨p3, k3⟩, hm3, hp3⟩
      · have hp3_eq : p3 = 3 := Nat.eq_of_beq_eq_true hp3
        subst hp3_eq
        rcases hctx.exact_valid 3 e3 hm3 with ⟨_, _, he3, hex3⟩
        exact dvd_trans (dvd_pow_self 3 (by omega)) hex3.1
      · have hp3_eq : p3 = 3 := Nat.eq_of_beq_eq_true hp3
        subst hp3_eq
        rcases hctx.higher_valid 3 k3 hm3 with ⟨_, hk3, hd3, _⟩
        exact dvd_trans (dvd_pow_self 3 (by omega)) hd3
    have hN_mod3 : N % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd_N
    have hbad : sigma (p' ^ (2 * e')) % 3 = 0 := by
      rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
      exact Nat.eq_of_beq_eq_true hmod3_b
    exact rust_sieve_soundness_mod_3 h_qpn hN_mod3 hp_prime hbad hexact
  | sieveMod5 p e =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    rcases hleaf with ⟨hhas, hmod5_b⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true] at hpe
    have hp_eq : p' = p := Nat.eq_of_beq_eq_true hpe.1
    have he_eq : e' = e := Nat.eq_of_beq_eq_true hpe.2
    subst hp_eq he_eq
    rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, _, hexact⟩
    have hbad : sigma (p' ^ (2 * e')) % 5 = 0 := by
      rw [← sigmaPrimePow_eq_sigma hp_prime (2 * e')]
      exact Nat.eq_of_beq_eq_true hmod5_b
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
      let r := sigma (N / ctx.prefixProd) % 24
      have hr_lt : r < 24 := Nat.mod_lt _ (by decide)
      have hbad := touchardMod24Loop_at hleaf (Nat.zero_le r) (by omega)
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
        simp only [Nat.beq_refl, cond_true] at hleaf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [hsigma_mul] at hreach
        rcases hreach with h3 | h19
        · exact Nat.ne_of_beq_eq_false hleaf.1 h3
        · exact Nat.ne_of_beq_eq_false hleaf.2 h19
      · have hz_beq : Nat.beq z 1 = false := by
          cases h : Nat.beq z 1
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hz1
        simp only [hz_beq, cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        have h3_ne : (ctx.sigmaPrefix * sigmaNat (z * z)) % 24 ≠ 3 := Nat.ne_of_beq_eq_false hleaf.1
        have h19_ne : (ctx.sigmaPrefix * sigmaNat (z * z)) % 24 ≠ 19 := Nat.ne_of_beq_eq_false hleaf.2
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul] at h3_ne h19_ne
        rcases hreach with h3 | h19
        · exact h3_ne h3
        · exact h19_ne h19
  | prasadSunitha primeLimit components =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    rcases hleaf with ⟨⟨⟨⟨⟨hex3, hex5⟩, hplim_b⟩, hlen_b⟩, hex_in⟩, hall_odd⟩
    have hplim : bound / ctx.prefixProd < (primeLimit + 1) * (primeLimit + 1) :=
      lt_of_blt_true hplim_b
    have hlen : components.length < UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND :=
      lt_of_blt_true hlen_b
    have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 (memNat_iff.mp hex3)
    have hnot5 : ¬ (5 ∣ N) := hctx.excluded_not_dvd 5 (memNat_iff.mp hex5)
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
        exact memNat_iff.mp (hex_in (q, e) he)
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
        have hq_not_ex : memNat q ctx.excluded = false := by
          cases h : memNat q ctx.excluded
          · rfl
          · exact absurd hq_dvd (hctx.excluded_not_dvd q (memNat_iff.mp h))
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
        exact allUnexcludedOddPrimesLoop_at hall_odd (Nat.zero_le q) (by omega)
          (isPrimeBool_complete hq_prime) hq_odd hq_not_ex
    have hps := prasad_sunitha_component_bound_qpn h_qpn hcop15 hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | eulerCeiling =>
    unfold checkLeaf at hleaf
    dsimp only at hleaf
    have hleaf_le : eulerProdDen ctx.assignedPrimes * ctx.eulerCeilingRat.1 ≤
        eulerProdNum ctx.assignedPrimes * ctx.eulerCeilingRat.2 :=
      Nat.le_of_ble_eq_true hleaf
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
      rw [eulerProdNum_eq_prod]
      have h_nat : ctx.assignedPrimes.prod = ∏ p ∈ ctx.assignedPrimes.toFinset, p := by
        have h := hmap_prod id ctx.assignedPrimes hps_nodup
        simpa using h
      rw [h_nat, Nat.cast_prod]
    have hden_q : (eulerProdDen ctx.assignedPrimes : ℚ) =
        ∏ p ∈ ctx.assignedPrimes.toFinset, ((p : ℚ) - 1) := by
      rw [eulerProdDen_eq_prod, hmap_prod (fun p => p - 1) ctx.assignedPrimes hps_nodup,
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
      cases hex35 : (memNat 3 ctx.excluded && memNat 5 ctx.excluded) with
      | true =>
        rw [cond_true]
        simp only [Bool.and_eq_true] at hex35
        have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 (memNat_iff.mp hex35.1)
        have hnot5 : ¬ (5 ∣ N) := hctx.excluded_not_dvd 5 (memNat_iff.mp hex35.2)
        have hcop15 : N.gcd 15 = 1 := by
          have hcop3 : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr hnot3
          have hcop5 : Nat.Coprime 5 N := (Nat.prime_five.coprime_iff_not_dvd).mpr hnot5
          exact (Nat.Coprime.mul_left hcop3 hcop5).symm.gcd_eq_one
        exact ⟨qpn_totient_bound h_qpn hcop15, by norm_num [UALBF.Manifest.EULER_CEILING_DEN]⟩
      | false =>
        rw [cond_false]
        cases hex3 : memNat 3 ctx.excluded with
        | true =>
          rw [cond_true]
          have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 (memNat_iff.mp hex3)
          have hcop3 : N.gcd 3 = 1 :=
            ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3).symm.gcd_eq_one
          exact ⟨qpn_totient_bound_coprime_3 h_qpn hcop3,
            by norm_num [UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN]⟩
        | false =>
          rw [cond_false]
          exact ⟨qpn_totient_bound_unconditional h_qpn,
            by norm_num [UALBF.Manifest.EULER_CEILING_DIV_3_DEN]⟩
    have h_lt : (eulerProdNum ctx.assignedPrimes : ℚ) / (eulerProdDen ctx.assignedPrimes : ℚ) <
        (ctx.eulerCeilingRat.1 : ℚ) / (ctx.eulerCeilingRat.2 : ℚ) :=
      lt_of_le_of_lt h_mono h_ceil.1
    rw [div_lt_div_iff₀ hden_pos h_ceil.2] at h_lt
    have h_ge_q : ((eulerProdDen ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.1 : ℚ)) ≤
        ((eulerProdNum ctx.assignedPrimes : ℚ) * (ctx.eulerCeilingRat.2 : ℚ)) := by
      exact_mod_cast hleaf_le
    linarith
  | coprime3Omega8 primeLimit components =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hex3, hplim_b⟩, hlen_b⟩, hex_in⟩, hall_odd⟩
    have hplim : bound / ctx.prefixProd < (primeLimit + 1) * (primeLimit + 1) :=
      lt_of_blt_true hplim_b
    have hlen : components.length < UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND :=
      lt_of_blt_true hlen_b
    have hnot3 : ¬ (3 ∣ N) := hctx.excluded_not_dvd 3 (memNat_iff.mp hex3)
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
        exact memNat_iff.mp (hex_in (q, e) he)
      · have hq_odd : q % 2 = 1 := by
          rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
          have hq_ne2 : q ≠ 2 := by
            intro h2; subst h2
            rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_not_ex : memNat q ctx.excluded = false := by
          cases h : memNat q ctx.excluded
          · rfl
          · exact absurd hq_dvd (hctx.excluded_not_dvd q (memNat_iff.mp h))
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
        exact allUnexcludedOddPrimesLoop_at hall_odd (Nat.zero_le q) (by omega)
          (isPrimeBool_complete hq_prime) hq_odd hq_not_ex
    have hps := coprime_3_component_bound_qpn h_qpn hcop3 hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | div3Omega7 primeLimit components =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    rcases hleaf with ⟨⟨⟨⟨_, hplim_b⟩, hlen_b⟩, hex_in⟩, hall_odd⟩
    have hplim : bound / ctx.prefixProd < (primeLimit + 1) * (primeLimit + 1) :=
      lt_of_blt_true hplim_b
    have hlen : components.length < UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND :=
      lt_of_blt_true hlen_b
    have hsub : N.primeFactors ⊆ components.toFinset := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      rcases hq with ⟨hq_prime, hq_dvd, _⟩
      rw [List.mem_toFinset]
      by_cases hq_pref : q ∣ ctx.prefixProd
      · rcases (hctx.prefix_prime_dvd q hq_prime).mp hq_pref with ⟨e, he⟩
        rw [List.all_eq_true] at hex_in
        exact memNat_iff.mp (hex_in (q, e) he)
      · have hq_odd : q % 2 = 1 := by
          rcases qpn_is_odd_square h_qpn with ⟨hodd, _⟩
          have hq_ne2 : q ≠ 2 := by
            intro h2; subst h2
            rcases hodd with ⟨k, hk⟩; rcases hq_dvd with ⟨j, hj⟩; omega
          rcases hq_prime.eq_two_or_odd with h2 | h1
          · exact absurd h2 hq_ne2
          · exact h1
        have hq_not_ex : memNat q ctx.excluded = false := by
          cases h : memNat q ctx.excluded
          · rfl
          · exact absurd hq_dvd (hctx.excluded_not_dvd q (memNat_iff.mp h))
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
        exact allUnexcludedOddPrimesLoop_at hall_odd (Nat.zero_le q) (by omega)
          (isPrimeBool_complete hq_prime) hq_odd hq_not_ex
    have hps := baseline_component_bound_qpn h_qpn hsub
    have hcard_le : components.toFinset.card ≤ components.length := List.toFinset_card_le components
    omega
  | mod8ExpBound p e =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hleaf
    rcases hleaf with ⟨hhas, hcond⟩
    unfold BranchCtx.hasExactVal at hhas
    rw [List.any_eq_true] at hhas
    rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
    simp only [Bool.and_eq_true] at hpe
    have hp_eq : p' = p := Nat.eq_of_beq_eq_true hpe.1
    have he_eq : e' = e := Nat.eq_of_beq_eq_true hpe.2
    subst hp_eq he_eq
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
    rcases hcond with ⟨hmod3_b, hne4_b⟩ | ⟨⟨hmod5_b, hne0_b⟩, hne6_b⟩
    · have h4 := qpn_exp_mod8_3 h_qpn hp_pf (Nat.eq_of_beq_eq_true hmod3_b)
      rw [hfac_eq] at h4
      exact Nat.ne_of_beq_eq_false hne4_b h4
    · have h8 := qpn_exp_mod8_5 h_qpn hp_pf (Nat.eq_of_beq_eq_true hmod5_b)
      rw [hfac_eq] at h8
      rcases h8 with h0 | h6
      · exact Nat.ne_of_beq_eq_false hne0_b h0
      · exact Nat.ne_of_beq_eq_false hne6_b h6
  | suffixCongruence =>
    unfold checkLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      simp at hleaf
    | some z =>
      rw [hfs] at hleaf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hleaf
      rcases hleaf with ⟨hsp_pos_b, hmod_ne_b⟩
      have hsp_pos : 0 < ctx.sigmaPrefix := lt_of_blt_true hsp_pos_b
      have hmod_ne : (z * z * (2 * ctx.prefixProd) + 1) % ctx.sigmaPrefix ≠ 0 :=
        Nat.ne_of_beq_eq_false hmod_ne_b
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
      dsimp only at hleaf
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
        simp only [Nat.beq_refl, cond_true] at hleaf
        simp only [Bool.not_eq_true'] at hleaf
        have hne : ctx.sigmaPrefix ≠ 2 * (ctx.prefixProd * (1 * 1)) + 1 :=
          Nat.ne_of_beq_eq_false hleaf
        have hs1 : sigma (1 * 1) = 1 := by unfold sigma; decide
        rw [hs1, Nat.mul_one] at hsigma_mul
        rw [← hsigma_mul, ← hNz] at hne
        exact hne h_qpn.2
      · have hz_beq : Nat.beq z 1 = false := by
          cases h : Nat.beq z 1
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hz1
        simp only [hz_beq, cond_false, Bool.not_eq_true'] at hleaf
        have hne : ctx.sigmaPrefix * sigmaNat (z * z) ≠ 2 * (ctx.prefixProd * (z * z)) + 1 :=
          Nat.ne_of_beq_eq_false hleaf
        have hz_pos : 0 < z * z := by
          by_contra h0
          have : z * z = 0 := by omega
          rw [this, Nat.mul_zero] at hNz
          have := h_qpn.1
          omega
        rw [sigmaNat_eq_sigma hz_pos, ← hsigma_mul, ← hNz] at hne
        exact hne h_qpn.2
  | abundancyOverflow =>
    unfold checkLeaf at hleaf
    have hgt : 2 * ctx.prefixProd + 1 < ctx.sigmaPrefix := lt_of_blt_true hleaf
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
    have hsigma_R_ge : N / ctx.prefixProd ≤ sigma (N / ctx.prefixProd) := by
      unfold sigma
      have hmem : N / ctx.prefixProd ∈ (N / ctx.prefixProd).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    have hqpn_eq : sigma N = 2 * N + 1 := h_qpn.2
    nlinarith
  | abundancyStarvation kMax =>
    exact checkAbundancyStarvation_sound hleaf hctx hN_le h_qpn
  | abundancyTailBound kMax =>
    exact checkAbundancyStarvation_sound hleaf hctx hN_le h_qpn
  | prefixSigmaCoprime d =>
    unfold checkLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    rcases hleaf with ⟨⟨hd_gt1_b, hd_pref_b⟩, hd_sig_b⟩
    have hd_gt1 : 1 < d := lt_of_blt_true hd_gt1_b
    have hd_pref : d ∣ ctx.prefixProd := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd_pref_b)
    have hd_sig : d ∣ ctx.sigmaPrefix := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd_sig_b)
    have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
      (Nat.mul_div_cancel' hctx.prefix_dvd).symm
    have hR_pos : 0 < N / ctx.prefixProd := by
      by_contra h0
      have h0' : N / ctx.prefixProd = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.mul_zero] at hN_eq
      have := h_qpn.1
      omega
    let b : UALBF.Bipartition :=
      { N := N, N_L := ctx.prefixProd, N_R := N / ctx.prefixProd,
        h_mul := hN_eq, h_pos := ⟨hctx.prefix_pos, hR_pos⟩, h_coprime := hctx.prefix_coprime }
    have hcop : ctx.prefixProd.Coprime ctx.sigmaPrefix := by
      have h := prefix_sigma_coprime b h_qpn
      simpa [b, hctx.prefix_sigma] using h
    have hd_gcd : d ∣ Nat.gcd ctx.prefixProd ctx.sigmaPrefix := Nat.dvd_gcd hd_pref hd_sig
    rw [hcop.gcd_eq_one] at hd_gcd
    have hd_le1 : d ≤ 1 := Nat.le_of_dvd (by decide) hd_gcd
    omega
  | lastPrimeDiscriminant s =>
    unfold checkLeaf at hleaf
    dsimp only at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hhi_empty, _⟩, hm4_gt_b⟩, hnot_nl_b⟩, hno_sq⟩
    exact singlePrimeTail_sound hhi_empty (lt_of_blt_true hm4_gt_b)
      (Nat.ne_of_beq_eq_false hnot_nl_b)
      (fun q hqp hqo hqge hqnp hNeq =>
        noSinglePrimeSquareWithWit_sound hno_sq hctx hN_le h_qpn hqp hqo hqge hqnp hNeq)
      hctx hN_le h_qpn
  | singlePrimeQuadratic =>
    unfold checkLeaf at hleaf
    dsimp only at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hleaf
    rcases hleaf with ⟨⟨⟨⟨hhi_empty, _⟩, hm4_gt_b⟩, hnot_nl_b⟩, hno_sq⟩
    exact singlePrimeTail_sound hhi_empty (lt_of_blt_true hm4_gt_b)
      (Nat.ne_of_beq_eq_false hnot_nl_b)
      (fun q hqp hqo hqge hqnp hNeq =>
        noSinglePrimeSquareSolution_sound hno_sq hctx hN_le h_qpn hqp hqo hqge hqnp hNeq)
      hctx hN_le h_qpn
  | twoPrimeTerminal pMax =>
    unfold checkLeaf at hleaf
    dsimp only at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hleaf
    rcases hleaf with ⟨⟨⟨⟨⟨⟨hhi_empty, _⟩, hm6_gt_b⟩, hpmax4_gt_b⟩, hnot_nl_b⟩, hno_sq⟩, hloop⟩
    have hm6_gt : bound < ctx.prefixProd *
        (((nextOdd ctx.minPrime * nextOdd ctx.minPrime) *
          (nextOdd ctx.minPrime * nextOdd ctx.minPrime)) *
         (nextOdd ctx.minPrime * nextOdd ctx.minPrime)) := lt_of_blt_true hm6_gt_b
    have hpmax4_gt : bound < ctx.prefixProd *
        (((pMax + 1) * (pMax + 1)) * ((pMax + 1) * (pMax + 1))) := lt_of_blt_true hpmax4_gt_b
    have hnot_nl : ctx.sigmaPrefix ≠ 2 * ctx.prefixProd + 1 := Nat.ne_of_beq_eq_false hnot_nl_b
    set m := nextOdd ctx.minPrime
    have hm_odd : m % 2 = 1 := nextOdd_odd ctx.minPrime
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
        rw [this] at hz
        simp at hz
        omega
      have hz_gt1 : 1 < z := by
        by_contra hle
        have : z = 1 := by omega
        rw [this] at hz
        omega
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
        rw [this] at hu
        simp at hu
        omega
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
          rw [this] at hv
          simp at hv
          omega
        have hv1 : v = 1 := by
          by_contra hv_ne
          have hv_gt1 : 1 < v := by omega
          rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hv_gt1) with ⟨r, hr_prime, hr_dvd_v⟩
          have hr_dvd_R : r ∣ R := by rw [hR_pqv]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr_dvd_v v) _
          have hr_mem : r ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_R, Nat.ne_of_gt hR_pos⟩
          rcases hR_prime_info r hr_mem with ⟨hr_ge, _, _⟩
          have hr_le_v : r ≤ v := Nat.le_of_dvd hv_pos hr_dvd_v
          have hR_ge_m6 : ((m * m) * (m * m)) * (m * m) ≤ R := by
            rw [hR_pqv]
            have h1 : m * m ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
            have h2 : m * m ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
            have h3 : m * m ≤ v * v := Nat.mul_le_mul (le_trans hr_ge hr_le_v) (le_trans hr_ge hr_le_v)
            exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          have hN_gt : bound < N := by
            calc bound < ctx.prefixProd * (((m * m) * (m * m)) * (m * m)) := hm6_gt
              _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hR_ge_m6
              _ = N := hN_eq.symm
          omega
        subst hv1
        simp only [Nat.mul_one] at hR_pqv
        have hp_le_pMax : p ≤ pMax := by
          by_contra hgt
          have hge : pMax + 1 ≤ p := by omega
          have hp4_le_R : ((pMax + 1) * (pMax + 1)) * ((pMax + 1) * (pMax + 1)) ≤ R := by
            rw [hR_pqv]
            have h1 : (pMax + 1) * (pMax + 1) ≤ p * p := Nat.mul_le_mul hge hge
            have h2 : (pMax + 1) * (pMax + 1) ≤ q * q := Nat.mul_le_mul (le_trans hge hp_le_q) (le_trans hge hp_le_q)
            exact Nat.mul_le_mul h1 h2
          have hN_gt : bound < N := by
            calc bound < ctx.prefixProd * (((pMax + 1) * (pMax + 1)) * ((pMax + 1) * (pMax + 1))) := hpmax4_gt
              _ ≤ ctx.prefixProd * R := Nat.mul_le_mul_left _ hp4_le_R
              _ = N := hN_eq.symm
          omega
        have hblt_false : Nat.blt pMax m = false := by
          cases h : Nat.blt pMax m
          · rfl
          · have := lt_of_blt_true h; omega
        rw [hblt_false, cond_false] at hloop
        have hp_not_exact : ctx.hasExactPrime p = false := by
          cases h : ctx.hasExactPrime p
          · rfl
          · exfalso
            unfold BranchCtx.hasExactPrime at h
            rw [List.any_eq_true] at h
            rcases h with ⟨⟨p', e'⟩, hm, heq⟩
            have hp_eq : p' = p := Nat.eq_of_beq_eq_true heq
            subst hp_eq
            exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
        have hp_not_excl : memNat p ctx.excluded = false := by
          cases h : memNat p ctx.excluded
          · rfl
          · exact absurd (by rw [hN_eq]; exact dvd_mul_of_dvd_right hp_dvd_R _)
              (hctx.excluded_not_dvd p (memNat_iff.mp h))
        rcases checkTwoPrimeLoop_at hloop hp_ge hp_le_pMax (by omega) (by omega)
            (isPrimeBool_complete hp_prime) hp_odd hp_not_exact hp_not_excl with
          ⟨hok_p2q2, hok_p4⟩
        by_cases hpq : p = q
        · have hNp4 : N = ctx.prefixProd * (p * p * p * p) := by rw [hN_eq, hR_pqv, ← hpq]; ring
          rcases hok_p4 with hgt | hne
          · rw [← hNp4] at hgt; omega
          · have hcop_p4 : ctx.prefixProd.Coprime (p ^ 4) :=
              Nat.Coprime.pow_right 4 (hp_prime.coprime_iff_not_dvd.mpr hp_not_pref).symm
            have hsig_N : sigma N = ctx.sigmaPrefix * sigmaPrimePow p 4 := by
              have hNp4' : N = ctx.prefixProd * p ^ 4 := by rw [hNp4]; ring
              rw [hNp4', hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime 4]
              unfold sigma
              exact Nat.Coprime.sum_divisors_mul hcop_p4
            have hqpn_eq := h_qpn.2
            rw [hsig_N, hNp4] at hqpn_eq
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
              have hp2 := hp_prime.two_le
              have : p ^ 3 = p * p * p := by ring
              nlinarith
          have hctx_p := ctxHolds_withExact (e := 1) hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact hexact_p
          have hq_not_pref' : ¬ (q ∣ (ctx.withExact p 1).prefixProd) := by
            simp only [BranchCtx.withExact]
            intro hd
            rcases hq_prime.dvd_mul.mp hd with h1 | h2
            · exact hq_not_pref h1
            · have := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow h2)
              exact hpq this.symm
          have hN_p_q2 : N = (ctx.withExact p 1).prefixProd * (q * q) := by
            simp only [BranchCtx.withExact]
            rw [hN_eq, hR_pqv]
            ring
          exact noSinglePrimeSquareSolution_sound hok_p2q2 hctx_p hN_le h_qpn
            hq_prime hq_odd hp2_le_q hq_not_pref' hN_p_q2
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
    cases hpre : (isPrimeBool p && Nat.beq (p % 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !memNat p ctx.excluded) with
    | false =>
      rw [hpre] at hcheck; simp at hcheck
    | true =>
      rw [hpre] at hcheck
      simp only [Bool.not_true, cond_false] at hcheck
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
      rcases hpre with ⟨⟨⟨⟨hp_prime_b, hp_odd_b⟩, he1_b⟩, hp_not_exact⟩, _⟩
      have hp_prime : p.Prime := isPrimeBool_sound hp_prime_b
      have hp_odd : p % 2 = 1 := Nat.eq_of_beq_eq_true hp_odd_b
      have he1 : 1 ≤ e := Nat.le_of_ble_eq_true he1_b
      cases hhas_hi : ctx.hasHigherDiv p (2 * e) with
      | true =>
        rw [hhas_hi, cond_true] at hcheck
        simp only [Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨h_ex, h_hi⟩
        have hp2e_dvd : p ^ (2 * e) ∣ N := by
          unfold BranchCtx.hasHigherDiv at hhas_hi
          rw [List.any_eq_true] at hhas_hi
          rcases hhas_hi with ⟨⟨p', k'⟩, hmem, hpk⟩
          simp only [Bool.and_eq_true] at hpk
          have hp_eq : p' = p := Nat.eq_of_beq_eq_true hpk.1
          have hk_eq : k' = 2 * e := Nat.eq_of_beq_eq_true hpk.2
          rw [← hp_eq, ← hk_eq]
          exact (hctx.higher_valid p' k' hmem).2.2.1
        rcases qpn_prime_power_step h_qpn hp_prime hp2e_dvd with h_exact | h_higher
        · exact checkNode_sound exact (ctx.withExact p e) bound N h_ex
            (ctxHolds_withExact hctx hodd_N hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
        · exact checkNode_sound higher (ctx.withHigher p e) bound N h_hi
            (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h_higher) hN_le h_qpn
      | false =>
        rw [hhas_hi, cond_false] at hcheck
        cases heq1 : Nat.beq e 1 with
        | false =>
          rw [heq1, cond_false] at hcheck; simp at hcheck
        | true =>
          rw [heq1, cond_true] at hcheck
          have he_eq : e = 1 := Nat.eq_of_beq_eq_true heq1
          subst he_eq
          cases hany : ctx.hasAnyHigherPrime p with
          | true =>
            rw [hany, cond_true] at hcheck; simp at hcheck
          | false =>
            rw [hany, cond_false] at hcheck
            simp only [Bool.and_eq_true] at hcheck
            rcases hcheck with ⟨⟨h_nd, h_ex⟩, h_hi⟩
            rcases qpn_prime_power_trichotomy h_qpn hp_prime with h1 | h2 | h3
            · exact checkNode_sound notDiv (ctx.withExcluded p) bound N h_nd
                (ctxHolds_withExcluded hctx hodd_N hp_odd h1) hN_le h_qpn
            · exact checkNode_sound exact (ctx.withExact p 1) bound N h_ex
                (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact h2) hN_le h_qpn
            · exact checkNode_sound higher (ctx.withHigher p 1) bound N h_hi
                (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h3) hN_le h_qpn
  | .splitMinPrime pMax noMore children tail =>
    unfold checkNode at hcheck
    dsimp only at hcheck
    cases hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        Nat.blt 0 ctx.prefixProd && Nat.ble 3 (nextOdd ctx.minPrime)) with
    | false =>
      rw [hpre] at hcheck; simp at hcheck
    | true =>
      rw [hpre] at hcheck
      simp only [Bool.not_true, cond_false, Bool.and_eq_true] at hcheck
      simp only [Bool.and_eq_true] at hpre
      rcases hpre with ⟨⟨⟨hhi_empty, _⟩, _⟩, _⟩
      have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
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
        · have hblt_false : Nat.blt pMax m = false := by
            cases h : Nat.blt pMax m
            · rfl
            · have := lt_of_blt_true h; omega
          unfold allUnassignedPrimesPresent at hall_pres
          rw [hblt_false, cond_false] at hall_pres
          have hp_not_exact : ctx.hasExactPrime p = false := by
            cases h : ctx.hasExactPrime p
            · rfl
            · exfalso
              unfold BranchCtx.hasExactPrime at h
              rw [List.any_eq_true] at h
              rcases h with ⟨⟨p', e'⟩, hm, heq⟩
              have hp_eq : p' = p := Nat.eq_of_beq_eq_true heq
              subst hp_eq
              exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
          have hp_not_excl : memNat p ctx.excluded = false := by
            cases h : memNat p ctx.excluded
            · rfl
            · exact absurd hp_dvd_N (hctx.excluded_not_dvd p (memNat_iff.mp h))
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
                simp only [BranchCtx.withMinPrimeChoice, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩
              fixed_suffix := hctx.fixed_suffix }
          exact checkNode_sound child (ctx.withMinPrimeChoice p) bound N hchild_ok hctx_p hN_le h_qpn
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
                simp only [BranchCtx.withMinPrime, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩ }
          exact checkNode_sound tail (ctx.withMinPrime (pMax + 1)) bound N h_tail hctx_tail hN_le h_qpn
  | .branchNextPrime pMax noMore children tail =>
    unfold checkNode at hcheck
    dsimp only at hcheck
    cases hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        Nat.blt 0 ctx.prefixProd && Nat.ble 3 (nextOdd ctx.minPrime)) with
    | false =>
      rw [hpre] at hcheck; simp at hcheck
    | true =>
      rw [hpre] at hcheck
      simp only [Bool.not_true, cond_false, Bool.and_eq_true] at hcheck
      simp only [Bool.and_eq_true] at hpre
      rcases hpre with ⟨⟨⟨hhi_empty, _⟩, _⟩, _⟩
      have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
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
        · have hblt_false : Nat.blt pMax m = false := by
            cases h : Nat.blt pMax m
            · rfl
            · have := lt_of_blt_true h; omega
          unfold allUnassignedPrimesPresent at hall_pres
          rw [hblt_false, cond_false] at hall_pres
          have hp_not_exact : ctx.hasExactPrime p = false := by
            cases h : ctx.hasExactPrime p
            · rfl
            · exfalso
              unfold BranchCtx.hasExactPrime at h
              rw [List.any_eq_true] at h
              rcases h with ⟨⟨p', e'⟩, hm, heq⟩
              have hp_eq : p' = p := Nat.eq_of_beq_eq_true heq
              subst hp_eq
              exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
          have hp_not_excl : memNat p ctx.excluded = false := by
            cases h : memNat p ctx.excluded
            · rfl
            · exact absurd hp_dvd_N (hctx.excluded_not_dvd p (memNat_iff.mp h))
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
                simp only [BranchCtx.withMinPrimeChoice, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩
              fixed_suffix := hctx.fixed_suffix }
          exact checkNode_sound child (ctx.withMinPrimeChoice p) bound N hchild_ok hctx_p hN_le h_qpn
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
                simp only [BranchCtx.withMinPrime, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩ }
          exact checkNode_sound tail (ctx.withMinPrime (pMax + 1)) bound N h_tail hctx_tail hN_le h_qpn
  | .splitBipartition zMax children =>
    unfold checkNode at hcheck
    cases h0 : Nat.beq ctx.prefixProd 0 with
    | true =>
      rw [h0, cond_true] at hcheck; simp at hcheck
    | false =>
      rw [h0, cond_false] at hcheck
      simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨⟨hzmax_ok_b, hall_adm⟩, hch_ok⟩
      have hzmax_ok : bound / ctx.prefixProd < (zMax + 1) * (zMax + 1) :=
        lt_of_blt_true hzmax_ok_b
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
        by_contra h0'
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
      have hz_exact : ctx.exactVals.all (fun pe => !(Nat.beq (z % pe.1) 0)) = true := by
        rw [List.all_eq_true]
        intro ⟨p, e⟩ hmem
        simp only [Bool.not_eq_true']
        cases hm0 : Nat.beq (z % p) 0
        · rfl
        · exfalso
          have hp_dvd_z : p ∣ z := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm0)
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
      have hz_excl : ctx.excluded.all (fun p => !(Nat.beq (z % p) 0)) = true := by
        rw [List.all_eq_true]
        intro p hmem
        simp only [Bool.not_eq_true']
        cases hm0 : Nat.beq (z % p) 0
        · rfl
        · exfalso
          have hp_dvd_z : p ∣ z := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm0)
          have hp_dvd_N : p ∣ N := by
            rw [hNz]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp_dvd_z z) _
          exact hctx.excluded_not_dvd p hmem hp_dvd_N
      have hz_adm : isAdmissibleSuffixRoot ctx z = true := by
        unfold isAdmissibleSuffixRoot
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨Nat.ble_eq_true_of_le hz_pos, by simp [hz_odd]⟩, hz_exact⟩, hz_excl⟩
      have hz_le : z ≤ zMax := by
        have h1 : ctx.prefixProd * (z * z) ≤ bound := by rw [← hNz]; exact hN_le
        have h2 : z * z ≤ bound / ctx.prefixProd :=
          (Nat.le_div_iff_mul_le hctx.prefix_pos).mpr (by rw [Nat.mul_comm]; exact h1)
        by_contra hgt
        have h3 : zMax + 1 ≤ z := by omega
        have h4 : (zMax + 1) * (zMax + 1) ≤ z * z := Nat.mul_le_mul h3 h3
        omega
      unfold allAdmissiblePresent at hall_adm
      have hz_in := allAdmissiblePresentLoop_at hall_adm (Nat.zero_le z) (by omega) hz_adm
      rcases checkChildren_mem hch_ok hz_in with ⟨child, hsz, hchild_ok⟩
      have hctx_z : CtxHolds (ctx.withFixedSuffix z) N :=
        { hctx with
          fixed_suffix := by
            intro z0 hz0
            simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
            subst hz0
            exact hNz }
      exact checkNode_sound child (ctx.withFixedSuffix z) bound N hchild_ok hctx_z hN_le h_qpn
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

private lemma findShardSpec_mem {specs : List ShardSpec} {shardId : String} {spec : ShardSpec}
    (h : findShardSpec specs shardId = some spec) :
    spec ∈ specs ∧ spec.shardId = shardId := by
  unfold findShardSpec at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [beq_iff_eq] at hpred
  exact ⟨hmem, hpred⟩

private lemma checkSkeletonChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx}
    {bound z : Nat} {specs : List ShardSpec}
    (hch : checkSkeletonNode.checkChildren children ctx bound specs = true)
    (hz : z ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkSkeletonNode child (ctx.withFixedSuffix z) bound specs = true := by
  induction children with
  | nil => simp at hz
  | cons p rest ih =>
    rcases p with ⟨z', t⟩
    simp only [checkSkeletonNode.checkChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · refine ⟨t, ?_, hch.1⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

private lemma checkSkeletonMinPrimeChildren_mem {children : List (Nat × CertTree)} {ctx : BranchCtx}
    {bound m pMax p : Nat} {specs : List ShardSpec}
    (hch : checkSkeletonNode.checkMinPrimeChildren children ctx bound specs m pMax = true)
    (hp : p ∈ children.map Prod.fst) :
    ∃ child, sizeOf child < sizeOf children ∧
      checkSkeletonNode child (ctx.withMinPrimeChoice p) bound specs = true := by
  induction children with
  | nil => simp at hp
  | cons pair rest ih =>
    rcases pair with ⟨p', t⟩
    simp only [checkSkeletonNode.checkMinPrimeChildren, Bool.and_eq_true] at hch
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · refine ⟨t, ?_, hch.1.2⟩
      simp +arith
    · rcases ih hch.2 hmem with ⟨child, hsz, hok⟩
      refine ⟨child, ?_, hok⟩
      simp only [List.cons.sizeOf_spec]
      omega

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
  have hodd_N : Odd N := (qpn_is_odd_square h_qpn).1
  match tree with
  | .leaf reason =>
    exact checkLeaf_sound hskel hctx hN_le h_qpn
  | .shardRef shardId =>
    unfold checkSkeletonNode at hskel
    cases hfind : findShardSpec specs shardId with
    | none =>
      rw [hfind] at hskel
      simp at hskel
    | some spec =>
      rw [hfind] at hskel
      have hctx_eq : spec.expectedCtx = ctx := branchCtx_beq_eq hskel
      have hmem : spec ∈ specs := (findShardSpec_mem hfind).1
      rcases hshards spec hmem with ⟨shardTree, _, hshard_ok⟩
      rw [hctx_eq] at hshard_ok
      exact checkNode_sound shardTree ctx bound N hshard_ok hctx hN_le h_qpn
  | .splitPrimePower p e notDiv exact higher =>
    unfold checkSkeletonNode at hskel
    cases hpre : (isPrimeBool p && Nat.beq (p % 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !memNat p ctx.excluded) with
    | false =>
      rw [hpre] at hskel; simp at hskel
    | true =>
      rw [hpre] at hskel
      simp only [Bool.not_true, cond_false] at hskel
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
      rcases hpre with ⟨⟨⟨⟨hp_prime_b, hp_odd_b⟩, he1_b⟩, hp_not_exact⟩, _⟩
      have hp_prime : p.Prime := isPrimeBool_sound hp_prime_b
      have hp_odd : p % 2 = 1 := Nat.eq_of_beq_eq_true hp_odd_b
      have he1 : 1 ≤ e := Nat.le_of_ble_eq_true he1_b
      cases hhas_hi : ctx.hasHigherDiv p (2 * e) with
      | true =>
        rw [hhas_hi, cond_true] at hskel
        simp only [Bool.and_eq_true] at hskel
        rcases hskel with ⟨h_ex, h_hi⟩
        have hp2e_dvd : p ^ (2 * e) ∣ N := by
          unfold BranchCtx.hasHigherDiv at hhas_hi
          rw [List.any_eq_true] at hhas_hi
          rcases hhas_hi with ⟨⟨p', k'⟩, hmem, hpk⟩
          simp only [Bool.and_eq_true] at hpk
          have hp_eq : p' = p := Nat.eq_of_beq_eq_true hpk.1
          have hk_eq : k' = 2 * e := Nat.eq_of_beq_eq_true hpk.2
          rw [← hp_eq, ← hk_eq]
          exact (hctx.higher_valid p' k' hmem).2.2.1
        rcases qpn_prime_power_step h_qpn hp_prime hp2e_dvd with h_exact | h_higher
        · exact checkSkeletonNode_sound exact (ctx.withExact p e) bound N specs shards h_ex hshards
            (ctxHolds_withExact hctx hodd_N hp_prime hp_odd he1 hp_not_exact h_exact) hN_le h_qpn
        · exact checkSkeletonNode_sound higher (ctx.withHigher p e) bound N specs shards h_hi hshards
            (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h_higher) hN_le h_qpn
      | false =>
        rw [hhas_hi, cond_false] at hskel
        cases heq1 : Nat.beq e 1 with
        | false =>
          rw [heq1, cond_false] at hskel; simp at hskel
        | true =>
          rw [heq1, cond_true] at hskel
          have he_eq : e = 1 := Nat.eq_of_beq_eq_true heq1
          subst he_eq
          cases hany : ctx.hasAnyHigherPrime p with
          | true =>
            rw [hany, cond_true] at hskel; simp at hskel
          | false =>
            rw [hany, cond_false] at hskel
            simp only [Bool.and_eq_true] at hskel
            rcases hskel with ⟨⟨h_nd, h_ex⟩, h_hi⟩
            rcases qpn_prime_power_trichotomy h_qpn hp_prime with h1 | h2 | h3
            · exact checkSkeletonNode_sound notDiv (ctx.withExcluded p) bound N specs shards h_nd
                hshards (ctxHolds_withExcluded hctx hodd_N hp_odd h1) hN_le h_qpn
            · exact checkSkeletonNode_sound exact (ctx.withExact p 1) bound N specs shards h_ex
                hshards (ctxHolds_withExact hctx hodd_N hp_prime hp_odd (by decide) hp_not_exact h2)
                hN_le h_qpn
            · exact checkSkeletonNode_sound higher (ctx.withHigher p 1) bound N specs shards h_hi
                hshards (ctxHolds_withHigher hctx hodd_N hp_prime hp_odd hp_not_exact h3) hN_le h_qpn
  | .splitMinPrime pMax noMore children tail =>
    unfold checkSkeletonNode at hskel
    dsimp only at hskel
    cases hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        Nat.blt 0 ctx.prefixProd && Nat.ble 3 (nextOdd ctx.minPrime)) with
    | false =>
      rw [hpre] at hskel; simp at hskel
    | true =>
      rw [hpre] at hskel
      simp only [Bool.not_true, cond_false, Bool.and_eq_true] at hskel
      simp only [Bool.and_eq_true] at hpre
      rcases hpre with ⟨⟨⟨hhi_empty, _⟩, _⟩, _⟩
      have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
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
        exact checkSkeletonNode_sound noMore (ctx.withFixedSuffix 1) bound N specs shards h_nomore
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
        · have hblt_false : Nat.blt pMax m = false := by
            cases h : Nat.blt pMax m
            · rfl
            · have := lt_of_blt_true h; omega
          unfold allUnassignedPrimesPresent at hall_pres
          rw [hblt_false, cond_false] at hall_pres
          have hp_not_exact : ctx.hasExactPrime p = false := by
            cases h : ctx.hasExactPrime p
            · rfl
            · exfalso
              unfold BranchCtx.hasExactPrime at h
              rw [List.any_eq_true] at h
              rcases h with ⟨⟨p', e'⟩, hm, heq⟩
              have hp_eq : p' = p := Nat.eq_of_beq_eq_true heq
              subst hp_eq
              exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
          have hp_not_excl : memNat p ctx.excluded = false := by
            cases h : memNat p ctx.excluded
            · rfl
            · exact absurd hp_dvd_N (hctx.excluded_not_dvd p (memNat_iff.mp h))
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
                simp only [BranchCtx.withMinPrimeChoice, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩
              fixed_suffix := hctx.fixed_suffix }
          exact checkSkeletonNode_sound child (ctx.withMinPrimeChoice p) bound N specs shards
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
                simp only [BranchCtx.withMinPrime, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩ }
          exact checkSkeletonNode_sound tail (ctx.withMinPrime (pMax + 1)) bound N specs shards
            h_tail hshards hctx_tail hN_le h_qpn
  | .branchNextPrime pMax noMore children tail =>
    unfold checkSkeletonNode at hskel
    dsimp only at hskel
    cases hpre : (ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone &&
        Nat.blt 0 ctx.prefixProd && Nat.ble 3 (nextOdd ctx.minPrime)) with
    | false =>
      rw [hpre] at hskel; simp at hskel
    | true =>
      rw [hpre] at hskel
      simp only [Bool.not_true, cond_false, Bool.and_eq_true] at hskel
      simp only [Bool.and_eq_true] at hpre
      rcases hpre with ⟨⟨⟨hhi_empty, _⟩, _⟩, _⟩
      have hhi_nil : ctx.higherDivs = [] := List.isEmpty_iff.mp hhi_empty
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
        exact checkSkeletonNode_sound noMore (ctx.withFixedSuffix 1) bound N specs shards h_nomore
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
        · have hblt_false : Nat.blt pMax m = false := by
            cases h : Nat.blt pMax m
            · rfl
            · have := lt_of_blt_true h; omega
          unfold allUnassignedPrimesPresent at hall_pres
          rw [hblt_false, cond_false] at hall_pres
          have hp_not_exact : ctx.hasExactPrime p = false := by
            cases h : ctx.hasExactPrime p
            · rfl
            · exfalso
              unfold BranchCtx.hasExactPrime at h
              rw [List.any_eq_true] at h
              rcases h with ⟨⟨p', e'⟩, hm, heq⟩
              have hp_eq : p' = p := Nat.eq_of_beq_eq_true heq
              subst hp_eq
              exact hp_not_pref ((hctx.prefix_prime_dvd p hp_prime).mpr ⟨e', hm⟩)
          have hp_not_excl : memNat p ctx.excluded = false := by
            cases h : memNat p ctx.excluded
            · rfl
            · exact absurd hp_dvd_N (hctx.excluded_not_dvd p (memNat_iff.mp h))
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
                simp only [BranchCtx.withMinPrimeChoice, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩
              fixed_suffix := hctx.fixed_suffix }
          exact checkSkeletonNode_sound child (ctx.withMinPrimeChoice p) bound N specs shards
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
                simp only [BranchCtx.withMinPrime, cond_ble_le_iff]
                exact ⟨hq_min, by omega⟩ }
          exact checkSkeletonNode_sound tail (ctx.withMinPrime (pMax + 1)) bound N specs shards
            h_tail hshards hctx_tail hN_le h_qpn
  | .splitBipartition zMax children =>
    unfold checkSkeletonNode at hskel
    cases h0 : Nat.beq ctx.prefixProd 0 with
    | true =>
      rw [h0, cond_true] at hskel; simp at hskel
    | false =>
      rw [h0, cond_false] at hskel
      simp only [Bool.and_eq_true] at hskel
      rcases hskel with ⟨⟨hzmax_ok_b, hall_adm⟩, hch_ok⟩
      have hzmax_ok : bound / ctx.prefixProd < (zMax + 1) * (zMax + 1) :=
        lt_of_blt_true hzmax_ok_b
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
        by_contra h0'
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
      have hz_exact : ctx.exactVals.all (fun pe => !(Nat.beq (z % pe.1) 0)) = true := by
        rw [List.all_eq_true]
        intro ⟨p, e⟩ hmem
        simp only [Bool.not_eq_true']
        cases hm0 : Nat.beq (z % p) 0
        · rfl
        · exfalso
          have hp_dvd_z : p ∣ z := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm0)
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
      have hz_excl : ctx.excluded.all (fun p => !(Nat.beq (z % p) 0)) = true := by
        rw [List.all_eq_true]
        intro p hmem
        simp only [Bool.not_eq_true']
        cases hm0 : Nat.beq (z % p) 0
        · rfl
        · exfalso
          have hp_dvd_z : p ∣ z := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm0)
          have hp_dvd_N : p ∣ N := by
            rw [hNz]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp_dvd_z z) _
          exact hctx.excluded_not_dvd p hmem hp_dvd_N
      have hz_adm : isAdmissibleSuffixRoot ctx z = true := by
        unfold isAdmissibleSuffixRoot
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨Nat.ble_eq_true_of_le hz_pos, by simp [hz_odd]⟩, hz_exact⟩, hz_excl⟩
      have hz_le : z ≤ zMax := by
        have h1 : ctx.prefixProd * (z * z) ≤ bound := by rw [← hNz]; exact hN_le
        have h2 : z * z ≤ bound / ctx.prefixProd :=
          (Nat.le_div_iff_mul_le hctx.prefix_pos).mpr (by rw [Nat.mul_comm]; exact h1)
        by_contra hgt
        have h3 : zMax + 1 ≤ z := by omega
        have h4 : (zMax + 1) * (zMax + 1) ≤ z * z := Nat.mul_le_mul h3 h3
        omega
      unfold allAdmissiblePresent at hall_adm
      have hz_in := allAdmissiblePresentLoop_at hall_adm (Nat.zero_le z) (by omega) hz_adm
      rcases checkSkeletonChildren_mem hch_ok hz_in with ⟨child, hsz, hchild_ok⟩
      have hctx_z : CtxHolds (ctx.withFixedSuffix z) N :=
        { hctx with
          fixed_suffix := by
            intro z0 hz0
            simp only [BranchCtx.withFixedSuffix, Option.some.injEq] at hz0
            subst hz0
            exact hNz }
      exact checkSkeletonNode_sound child (ctx.withFixedSuffix z) bound N specs shards hchild_ok
        hshards hctx_z hN_le h_qpn
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega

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
      (.leaf (.abundancyTailBound 1))
      (.leaf (.sieveMod8 5 1 31))
      (.leaf .targetBound))
    (.leaf (.abundancyTailBound 0))
    (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.leaf (.abundancyTailBound 0))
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
        (.leaf (.abundancyTailBound 1))
        (.splitPrimePower 3 2
          (.leaf .targetBound)
          (.leaf (.abundancyTailBound 0))
          (.splitPrimePower 3 3
            (.leaf .targetBound)
            (.leaf (.abundancyTailBound 0))
            (.leaf .targetBound)))),
      (5, .splitPrimePower 5 1
        (.leaf .targetBound)
        (.leaf (.sieveMod8 5 1 31))
        (.splitPrimePower 5 2
          (.leaf .targetBound)
          (.leaf (.sieveMod8 5 2 71))
          (.leaf .targetBound))) ]
    (.leaf (.abundancyTailBound 1))

theorem sampleSplitMinPrimeTree1000_passes :
    checkCert sampleSplitMinPrimeTree1000 1000 = true := by
  decide

theorem no_qpn_le_1000 : ∀ N ≤ 1000, ¬ IsQuasiperfect N :=
  checkCert_sound sampleSplitMinPrimeTree1000 1000 sampleSplitMinPrimeTree1000_passes

/-- Positive kernel check: `singlePrimeQuadratic` works directly via `decide` using pure-`Init` `isqrtNat`. -/
theorem sampleSinglePrimeQuadratic_passes :
    checkNode (.leaf .singlePrimeQuadratic) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Positive kernel check: `lastPrimeDiscriminant` with explicit witness `s = 20` (`20^2 ≤ 409 < 21^2`). -/
theorem sampleLastPrimeDiscriminant_passes :
    checkNode (.leaf (.lastPrimeDiscriminant 20)) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Negative kernel check: `lastPrimeDiscriminant` rejects an invalid sqrt witness `s = 19`. -/
theorem negative_lastPrimeDiscriminant_bad_witness_rejected :
    checkNode (.leaf (.lastPrimeDiscriminant 19)) (BranchCtx.root.withExact 3 1) 100 = false := by
  decide

/-- Positive kernel check: `prefixSigmaCoprime` accepts `d = 7` when `7 ∣ N_L` and `7 ∣ σ(N_L)`. -/
theorem samplePrefixSigmaCoprime_passes :
    checkLeaf (.prefixSigmaCoprime 7)
      { prefixProd := 49 * 9, sigmaPrefix := 57 * 13, exactVals := [(7, 1), (3, 1)] } (10 ^ 6) = false ∧
    checkLeaf (.prefixSigmaCoprime 3)
      { prefixProd := 9 * 49, sigmaPrefix := 13 * 57, exactVals := [(3, 1), (7, 1)] } (10 ^ 6) = true := by
  decide

/-- Negative kernel check: `prefixSigmaCoprime` rejects `d = 1` (trivial divisor). -/
theorem negative_prefixSigmaCoprime_trivial_rejected :
    checkLeaf (.prefixSigmaCoprime 1)
      { prefixProd := 9, sigmaPrefix := 13, exactVals := [(3, 1)] } 1000 = false := by
  decide

/-- Positive kernel check: `abundancyOverflow` accepts `σ(N_L) > 2*N_L + 1`. -/
theorem sampleAbundancyOverflow_passes :
    checkLeaf .abundancyOverflow
      { prefixProd := 9, sigmaPrefix := 20 } 1000 = true := by
  decide

/-- Negative kernel check: `abundancyOverflow` rejects `σ(N_L) = 2*N_L + 1`. -/
theorem negative_abundancyOverflow_boundary_rejected :
    checkLeaf .abundancyOverflow
      { prefixProd := 9, sigmaPrefix := 19 } 1000 = false := by
  decide

/-- Positive kernel check: `abundancyStarvation` and `branchNextPrime` for `N ≤ 1000`. -/
private def sampleBranchNextPrimeTree1000 : CertTree :=
  .branchNextPrime 5
    (.leaf .directCheck)
    [ (3, .splitPrimePower 3 1
        (.leaf .targetBound)
        (.leaf (.abundancyStarvation 1))
        (.splitPrimePower 3 2
          (.leaf .targetBound)
          (.leaf (.abundancyStarvation 0))
          (.splitPrimePower 3 3
            (.leaf .targetBound)
            (.leaf (.abundancyStarvation 0))
            (.leaf .targetBound)))),
      (5, .splitPrimePower 5 1
        (.leaf .targetBound)
        (.leaf (.sieveMod8 5 1 31))
        (.splitPrimePower 5 2
          (.leaf .targetBound)
          (.leaf (.sieveMod8 5 2 71))
          (.leaf .targetBound))) ]
    (.leaf (.abundancyStarvation 1))

theorem sampleBranchNextPrimeTree1000_passes :
    checkCert sampleBranchNextPrimeTree1000 1000 = true := by
  decide

/-- Negative test: `abundancyStarvation` with insufficient `kMax` is rejected. -/
theorem negative_abundancy_starvation_insufficient_kmax_rejected :
    checkCert (.leaf (.abundancyStarvation 0)) 100 = false := by
  decide

/-- Negative test: `abundancyTailBound` with insufficient `kMax` is rejected. -/
theorem negative_abundancy_tail_insufficient_kmax_rejected :
    checkCert (.leaf (.abundancyTailBound 0)) 100 = false := by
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

/-! ## Sharded Certificate Kernel Self-Tests (Positive & Negative) -/

private def sampleShardedSkeleton100 : CertTree :=
  .splitPrimePower 3 1
    (.shardRef "shard_0000")
    (.leaf (.abundancyTailBound 0))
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
      (.leaf (.abundancyTailBound 1))
      (.leaf (.sieveMod8 5 1 31))
      (.leaf .targetBound))
  | "shard_0001" =>
    some (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.leaf (.abundancyTailBound 0))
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

end UALBF.Certificate.Soundness
