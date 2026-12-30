import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.Kernel.Div15Omega20Core
/-!
# Soundness of `Div15Omega20` Arithmetic, Quadratic Bracket, and Mod-24 Sweeps

Proves soundness of the arithmetic helpers, quadratic bracket refutation
(`checkQuadNoRoot`), upper-bound checks (`checkP2UpperBound`, `checkP3UpperBound`,
`checkP4UpperBound`), and mod-24 sweep checkers in
`Quasiperfect/Kernel/Div15Omega20Core.lean`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega20

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 1: Helper Arithmetic and QPN Structural Lemmas -/

lemma sigma_prime_pow_eq_sum {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]

lemma sigma_prime_sq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 2) = p * p + p + 1 := by
  rw [sigma_prime_pow_eq_sum hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
  ring

lemma sigma_3_pow_4 : sigma (3 ^ 4) = 121 := by
  rw [sigma_prime_pow_eq_sum (by decide : Nat.Prime 3)]
  decide

lemma sigma_5_pow_6 : sigma (5 ^ 6) = 19531 := by
  rw [sigma_prime_pow_eq_sum (by decide : Nat.Prime 5)]
  decide

lemma sigma_17_pow_2 : sigma (17 ^ 2) = 307 := by
  rw [sigma_prime_pow_eq_sum (by decide : Nat.Prime 17)]
  decide

lemma quad_ratio_decreasing {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) := by
  have h1 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  have h2 : y * x * x ≤ x * y * y := by
    calc y * x * x = (x * y) * x := by ring
      _ ≤ (x * y) * y := Nat.mul_le_mul_left (x * y) hxy
      _ = x * y * y := by ring
  nlinarith

lemma hasFloorGe4_sound {p : ℕ} :
    ∀ table : List PrimeFloorEntry, hasFloorGe4 p table = true →
      ∃ e ∈ table, e.p = p ∧ 4 ≤ e.floor
  | [], h => by simp [hasFloorGe4] at h
  | hd :: tl, h => by
    unfold hasFloorGe4 at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true,
      Nat.beq_eq, Nat.ble_eq] at h
    split at h
    · rename_i hmatch
      exact ⟨hd, by simp, hmatch.1, hmatch.2⟩
    · obtain ⟨e, hmem, hep, hef⟩ := hasFloorGe4_sound tl h
      exact ⟨e, by simp [hmem], hep, hef⟩

lemma isTableExcluded_false_of_val_eq_2
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2) :
    isTableExcluded p = false := by
  by_contra h
  have htrue : isTableExcluded p = true := by
    cases hval : isTableExcluded p with
    | false => exact absurd hval h
    | true => rfl
  obtain ⟨e, hmem, hep, hfloor⟩ := hasFloorGe4_sound improvedPrimeFloorTable htrue
  have hge := checkFloorTable_sound improvedPrimeFloorTable h_floor e hmem h_qpn (hep.symm ▸ hp)
  rw [hep, hv] at hge
  omega

lemma memNatList_iff {x : ℕ} :
    ∀ xs : List ℕ, memNatList x xs = true ↔ x ∈ xs
  | [] => by simp [memNatList]
  | y :: ys => by
    unfold memNatList
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.beq_eq]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, memNatList_iff ys]

lemma memTripleList_iff {p2 p3 : ℕ} :
    ∀ xs : List (ℕ × ℕ × ℕ), memTripleList p2 p3 xs = true ↔ ∃ hi, (p2, p3, hi) ∈ xs
  | [] => by simp [memTripleList]
  | (a, b, hi) :: rest => by
    unfold memTripleList
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq]
    by_cases hab : a = p2 ∧ b = p3
    · rcases hab with ⟨rfl, rfl⟩
      simp
    · simp only [hab, ↓reduceIte, memTripleList_iff rest, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨h, hmem⟩
        exact ⟨h, Or.inr hmem⟩
      · rintro ⟨h, ⟨rfl, rfl, rfl⟩ | hmem⟩
        · exact absurd ⟨rfl, rfl⟩ hab
        · exact ⟨h, hmem⟩

lemma qpn_admissible_of_val_eq_2
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p ∈ N.primeFactors) (hp3 : p ≠ 3) (hv : N.factorization p = 2) :
    p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ isTableExcluded p = false := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp
  have h_not_mod8_3 : p % 8 ≠ 3 := fun hm => by
    have := qpn_exp_ge_four_of_mod h_qpn h3 hp (Or.inl hm); omega
  have h_not_mod8_5 : p % 8 ≠ 5 := fun hm => by
    have := qpn_exp_ge_four_of_mod h_qpn h3 hp (Or.inr (Or.inl hm)); omega
  have h_not_mod3_1 : p % 3 ≠ 1 := fun hm => by
    have := qpn_exp_ge_four_of_mod h_qpn h3 hp (Or.inr (Or.inr hm)); omega
  have h_not_mod3_0 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).mp h3dvd
    exact hp3 this.symm
  have hmod24 : p % 24 = 17 ∨ p % 24 = 23 := by omega
  exact ⟨hp_prime, hmod24, isTableExcluded_false_of_val_eq_2 h_floor h_qpn hp hv⟩

lemma overflow_contra {N M R : ℕ} (h_qpn : IsQuasiperfect N)
    (hN : N = M * R) (hcop : Nat.Coprime M R) (hM : 1 ≤ M) (hR : 2 ≤ R)
    (hge : 2 * M ≤ sigma M) : False := by
  have hsig_mul : sigma N = sigma M * sigma R := by
    rw [hN]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  have hsig_R : R + 1 ≤ sigma R := by
    have h1_mem : 1 ∈ R.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hR_mem : R ∈ R.divisors := Nat.mem_divisors.mpr ⟨dvd_refl R, by omega⟩
    have hsub : ({1, R} : Finset ℕ) ⊆ R.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : ∑ d ∈ ({1, R} : Finset ℕ), d ≤ ∑ d ∈ R.divisors, d :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ R)] at hsum
    change R + 1 ≤ ∑ d ∈ R.divisors, d
    omega
  have h1 : 2 * M * (R + 1) ≤ sigma M * sigma R := Nat.mul_le_mul hge hsig_R
  rw [← hsig_mul, h_qpn.2, hN] at h1
  nlinarith

/-! ### Part 2: Soundness of Quadratic Bracket Refutation and Upper Bounds -/

lemma checkQuadNoRoot_sound {N6 S6 p5 : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hp5 : 2 ≤ p5)
    (heq : S6 * (p5 * p5 + p5 + 1) = 2 * (N6 * (p5 * p5)) + 1)
    (hchk : checkQuadNoRoot N6 S6 = true) : False := by
  unfold checkQuadNoRoot at hchk
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_sub_eq,
    nat_div_eq, nat_add_eq, Nat.ble_eq, Nat.beq_eq] at hchk
  by_cases hov : 2 * N6 ≤ S6
  · have : 2 * N6 * (p5 * p5 + p5 + 1) ≤ S6 * (p5 * p5 + p5 + 1) :=
      Nat.mul_le_mul_right _ hov
    nlinarith
  · simp only [hov, ↓reduceIte] at hchk
    set A := 2 * N6 - S6
    set C := S6 - 1
    set k := S6 / A
    have hA_pos : 1 ≤ A := by omega
    have hA_eq : A + S6 = 2 * N6 := by omega
    have hC_pos : 1 ≤ C := by omega
    have hC_eq : C + 1 = S6 := by omega
    have hquad : A * (p5 * p5) = S6 * p5 + C := by
      nlinarith
    by_cases h1 : A * ((k + 1) * (k + 1)) = S6 * (k + 1) + C
    · simp [h1] at hchk
    · simp only [h1, ↓reduceIte, Nat.blt_eq] at hchk
      by_cases hle : p5 ≤ k
      · have hAk : A * k ≤ S6 := Nat.mul_div_le S6 A
        have hAp5 : A * p5 ≤ S6 := le_trans (Nat.mul_le_mul_left A hle) hAk
        have hAp5sq : A * (p5 * p5) ≤ S6 * p5 := by
          calc A * (p5 * p5) = (A * p5) * p5 := by ring
            _ ≤ S6 * p5 := Nat.mul_le_mul_right p5 hAp5
        omega
      · by_cases heq1 : p5 = k + 1
        · subst heq1; exact h1 hquad
        · have hge2 : k + 2 ≤ p5 := by omega
          have hS6_lt : S6 < A * (k + 1) := Nat.lt_mul_div_succ S6 (by omega : 0 < A)
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge2
          have hstep : d * S6 ≤ d * (A * (2 * (k + 2) + d)) :=
            Nat.mul_le_mul_left d (by nlinarith)
          have hident :
              A * ((k + 2 + d) * (k + 2 + d)) + d * S6 =
                A * ((k + 2) * (k + 2)) + d * (A * (2 * (k + 2) + d)) + d * S6 := by
            ring
          have hrhs : S6 * (k + 2 + d) + C = (S6 * (k + 2) + C) + d * S6 := by ring
          omega

lemma checkP4UpperBound_sound {N5 S5 p4 p5 hi : ℕ}
    (h45 : p4 < p5)
    (heq : S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N5 * (p4 * p4) * (p5 * p5)) + 1)
    (hchk : checkP4UpperBound N5 S5 hi = true) : p4 ≤ hi := by
  by_contra hgt
  have hu4 : hi + 1 ≤ p4 := by omega
  have hu5 : hi + 1 ≤ p5 := by omega
  unfold checkP4UpperBound at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  set u := hi + 1
  have hu_pos : 0 < u * u * (u * u) := by positivity
  have hdec4 := quad_ratio_decreasing hu4
  have hdec5 := quad_ratio_decreasing hu5
  have hprod :
      S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (u * u * (u * u)) ≤
        2 * (N5 * (p4 * p4) * (p5 * p5)) * (u * u * (u * u)) := by
    calc S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (u * u * (u * u))
        = S5 * ((p4 * p4 + p4 + 1) * (u * u)) * ((p5 * p5 + p5 + 1) * (u * u)) := by ring
      _ ≤ S5 * ((u * u + u + 1) * (p4 * p4)) * ((u * u + u + 1) * (p5 * p5)) := by
          gcongr
      _ = (S5 * ((u * u + u + 1) * (u * u + u + 1))) * (p4 * p4 * (p5 * p5)) := by ring
      _ ≤ (2 * N5 * (u * u * (u * u))) * (p4 * p4 * (p5 * p5)) :=
          Nat.mul_le_mul_right _ hchk
      _ = 2 * (N5 * (p4 * p4) * (p5 * p5)) * (u * u * (u * u)) := by ring
  rw [heq] at hprod
  nlinarith

lemma checkP3UpperBound_sound {N4 S4 p3 p4 p5 hi : ℕ}
    (h34 : p3 < p4) (h45 : p4 < p5)
    (heq : S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1)
    (hchk : checkP3UpperBound N4 S4 hi = true) : p3 ≤ hi := by
  by_contra hgt
  have hu3 : hi + 1 ≤ p3 := by omega
  have hu4 : hi + 1 ≤ p4 := by omega
  have hu5 : hi + 1 ≤ p5 := by omega
  unfold checkP3UpperBound at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  set u := hi + 1
  have hu_pos : 0 < u * u * (u * u) * (u * u) := by positivity
  have hdec3 := quad_ratio_decreasing hu3
  have hdec4 := quad_ratio_decreasing hu4
  have hdec5 := quad_ratio_decreasing hu5
  have hprod :
      S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) *
          (u * u * (u * u) * (u * u)) ≤
        2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) * (u * u * (u * u) * (u * u)) := by
    calc S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) *
            (u * u * (u * u) * (u * u))
        = S4 * ((p3 * p3 + p3 + 1) * (u * u)) * ((p4 * p4 + p4 + 1) * (u * u)) *
            ((p5 * p5 + p5 + 1) * (u * u)) := by ring
      _ ≤ S4 * ((u * u + u + 1) * (p3 * p3)) * ((u * u + u + 1) * (p4 * p4)) *
            ((u * u + u + 1) * (p5 * p5)) := by
          gcongr
      _ = (S4 * ((u * u + u + 1) * (u * u + u + 1) * (u * u + u + 1))) *
            (p3 * p3 * (p4 * p4) * (p5 * p5)) := by ring
      _ ≤ (2 * N4 * (u * u * (u * u) * (u * u))) * (p3 * p3 * (p4 * p4) * (p5 * p5)) :=
          Nat.mul_le_mul_right _ hchk
      _ = 2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) * (u * u * (u * u) * (u * u)) := by ring
  rw [heq] at hprod
  nlinarith

lemma checkP2UpperBound_sound {p2 p3 p4 p5 hi : ℕ}
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (heq : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
        (p5 * p5 + p5 + 1) =
      2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1)
    (hchk : checkP2UpperBound hi = true) : p2 ≤ hi := by
  by_contra hgt
  have hu2 : hi + 1 ≤ p2 := by omega
  have hu3 : hi + 1 ≤ p3 := by omega
  have hu4 : hi + 1 ≤ p4 := by omega
  have hu5 : hi + 1 ≤ p5 := by omega
  unfold checkP2UpperBound at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  set u := hi + 1
  have hu_pos : 0 < (u * u * (u * u)) * (u * u * (u * u)) := by positivity
  have hdec2 := quad_ratio_decreasing hu2
  have hdec3 := quad_ratio_decreasing hu3
  have hdec4 := quad_ratio_decreasing hu4
  have hdec5 := quad_ratio_decreasing hu5
  have hprod :
      S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
          (p5 * p5 + p5 + 1) * ((u * u * (u * u)) * (u * u * (u * u))) ≤
        2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) *
          ((u * u * (u * u)) * (u * u * (u * u))) := by
    calc S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
            (p5 * p5 + p5 + 1) * ((u * u * (u * u)) * (u * u * (u * u)))
        = S3 * ((p2 * p2 + p2 + 1) * (u * u)) * ((p3 * p3 + p3 + 1) * (u * u)) *
            ((p4 * p4 + p4 + 1) * (u * u)) * ((p5 * p5 + p5 + 1) * (u * u)) := by ring
      _ ≤ S3 * ((u * u + u + 1) * (p2 * p2)) * ((u * u + u + 1) * (p3 * p3)) *
            ((u * u + u + 1) * (p4 * p4)) * ((u * u + u + 1) * (p5 * p5)) := by
          gcongr
      _ = (S3 * (((u * u + u + 1) * (u * u + u + 1)) * ((u * u + u + 1) * (u * u + u + 1)))) *
            (p2 * p2 * (p3 * p3) * (p4 * p4) * (p5 * p5)) := by ring
      _ ≤ (2 * N3 * ((u * u * (u * u)) * (u * u * (u * u)))) *
            (p2 * p2 * (p3 * p3) * (p4 * p4) * (p5 * p5)) :=
          Nat.mul_le_mul_right _ hchk
      _ = 2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) *
            ((u * u * (u * u)) * (u * u * (u * u))) := by ring
  rw [heq] at hprod
  nlinarith

/-! ### Part 3: Soundness of Mod-24 Sweeps -/

lemma checkP4Mod24Step_sound {N5 S5 p3 hi m p4 : ℕ}
    (hstep : checkP4Mod24Step N5 S5 p3 hi m = true)
    (hlo : p3 < p4) (hhi : p4 ≤ hi)
    (hmod : p4 = 24 * m + 17 ∨ p4 = 24 * m + 23) :
    checkP4Val N5 S5 p4 = true := by
  unfold checkP4Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl
  · split_ifs at hstep <;> omega
  · split_ifs at hstep <;> omega

lemma checkP4Tree_sound {N5 S5 p3 hi : ℕ} :
    ∀ depth m0, checkP4Tree N5 S5 p3 hi depth m0 = true →
      ∀ m, m0 ≤ m → m < m0 + 2 ^ depth → 24 * m + 17 ≤ hi →
        checkP4Mod24Step N5 S5 p3 hi m = true
  | 0, m0, h, m, hm1, hm2, _ => by
    have hm : m = m0 := by omega
    subst hm
    exact h
  | depth + 1, m0, h, m, hm1, hm2, hhi => by
    unfold checkP4Tree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.blt_eq] at h
    have hm0_le : 24 * m0 + 17 ≤ hi := by omega
    have hnot : ¬ (hi < 24 * m0 + 17) := by omega
    simp only [hnot, ↓reduceIte] at h
    split at h
    · rename_i hleft
      by_cases hlt : m < m0 + 2 ^ depth
      · exact checkP4Tree_sound depth m0 hleft m hm1 hlt hhi
      · have hsh : Nat.shiftLeft 1 depth = 2 ^ depth := by
          change 1 <<< depth = 2 ^ depth
          rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh] at h
        exact checkP4Tree_sound depth (m0 + 2 ^ depth) h m (by omega)
          (by rw [pow_succ] at hm2; omega) hhi
    · simp at h

lemma checkP2Range_sound {allowed : List ℕ} {hi : ℕ} :
    ∀ steps m0, checkP2Range allowed hi steps m0 = true →
      ∀ m, m0 ≤ m → m < m0 + steps → checkP2Mod24Step allowed hi m = true
  | 0, _, _, _, hm1, hm2 => by omega
  | steps + 1, m0, h, m, hm1, hm2 => by
    unfold checkP2Range at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at h
    split at h
    · rename_i hstep
      by_cases heq : m = m0
      · subst heq; exact hstep
      · exact checkP2Range_sound steps (m0 + 1) h m (by omega) (by omega)
    · simp at h

lemma checkP2Mod24Step_sound {allowed : List ℕ} {hi m p2 : ℕ}
    (hstep : checkP2Mod24Step allowed hi m = true)
    (hlo : 17 < p2) (hhi : p2 ≤ hi)
    (hmod : p2 = 24 * m + 17 ∨ p2 = 24 * m + 23) :
    checkP2Cand allowed p2 = true := by
  unfold checkP2Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl
  · split_ifs at hstep <;> omega
  · split_ifs at hstep <;> omega

lemma checkP3Range_sound {N4 S4 p2 hi : ℕ} {allowed : List ℕ} :
    ∀ steps m0, checkP3Range N4 S4 p2 hi allowed steps m0 = true →
      ∀ m, m0 ≤ m → m < m0 + steps → checkP3Mod24Step N4 S4 p2 hi allowed m = true
  | 0, _, _, _, hm1, hm2 => by omega
  | steps + 1, m0, h, m, hm1, hm2 => by
    unfold checkP3Range at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at h
    split at h
    · rename_i hstep
      by_cases heq : m = m0
      · subst heq; exact hstep
      · exact checkP3Range_sound steps (m0 + 1) h m (by omega) (by omega)
    · simp at h

lemma checkP3Mod24Step_sound {N4 S4 p2 hi m p3 : ℕ} {allowed : List ℕ}
    (hstep : checkP3Mod24Step N4 S4 p2 hi allowed m = true)
    (hlo : p2 < p3) (hhi : p3 ≤ hi)
    (hmod : p3 = 24 * m + 17 ∨ p3 = 24 * m + 23) :
    checkP3Cand N4 S4 allowed p3 = true := by
  unfold checkP3Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl
  · split_ifs at hstep <;> omega
  · split_ifs at hstep <;> omega

lemma checkP3SpecsAll_sound :
    ∀ specs : List (ℕ × ℕ × List ℕ), checkP3SpecsAll specs = true →
      ∀ e ∈ specs, checkP3SpecEntry e = true
  | [], _, _, hmem => by simp at hmem
  | hd :: tl, h, e, hmem => by
    unfold checkP3SpecsAll at h
    rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hhd
      · exact checkP3SpecsAll_sound tl h e htl
    · simp at h

lemma checkP3CoverageList_sound {p2 : ℕ} :
    ∀ p3s : List ℕ, checkP3CoverageList p2 p3s = true →
      ∀ p3 ∈ p3s, (p2 = 167 ∧ p3 = 449) ∨ ∃ hi, (p2, p3, hi) ∈ otherPairs
  | [], _, _, hmem => by simp at hmem
  | hd :: tl, h, p3, hmem => by
    unfold checkP3CoverageList at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.or_eq_true,
      Bool.and_eq_true, Nat.beq_eq] at h
    split at h
    · rename_i hcov
      rcases List.mem_cons.mp hmem with rfl | htl
      · rcases hcov with h167 | hother
        · exact Or.inl h167
        · exact Or.inr ((memTripleList_iff otherPairs).mp hother)
      · exact checkP3CoverageList_sound tl h p3 htl
    · simp at h

lemma checkP3SpecsCover_sound :
    ∀ specs : List (ℕ × ℕ × List ℕ), checkP3SpecsCover specs = true →
      ∀ p2 hi p3s, (p2, hi, p3s) ∈ specs →
        ∀ p3 ∈ p3s, (p2 = 167 ∧ p3 = 449) ∨ ∃ p4hi, (p2, p3, p4hi) ∈ otherPairs
  | [], _, _, _, _, hmem => by simp at hmem
  | (a, b, ps) :: tl, h, p2, hi, p3s, hmem => by
    unfold checkP3SpecsCover at h
    rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq
        exact checkP3CoverageList_sound ps hhd
      · exact checkP3SpecsCover_sound tl h p2 hi p3s htl
    · simp at h

lemma checkPairsList_sound :
    ∀ pairs : List (ℕ × ℕ × ℕ), checkPairsList pairs = true →
      ∀ e ∈ pairs, checkPairFull e = true
  | [], _, _, hmem => by simp at hmem
  | hd :: tl, h, e, hmem => by
    unfold checkPairsList at h
    rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hhd
      · exact checkPairsList_sound tl h e htl
    · simp at h

end UALBF.QPN.Div15Omega20
