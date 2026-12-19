import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import NumberTheory.EulerProduct
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.ValuationOrderCert
import Quasiperfect.Kernel.Div15Omega20Core
/-!
# Soundness of Pure-Kernel Mod-24 Reflective Quadratic Refutation (`15 ∣ N`, `Ω(N) = 20`)

Proves soundness of the zero-Mathlib checker `Quasiperfect.Kernel.Div15Omega20Core`
and refutes the sole residual `15 ∣ N` configuration with `Ω(N) = 20`:
`N = 3^4 * 5^6 * p_1^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega20

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.EulerProduct
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 1: Helper Arithmetic and QPN Structural Lemmas -/

private lemma sigma_prime_pow_eq_sum {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]

private lemma sigma_prime_sq {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 2) = p * p + p + 1 := by
  rw [sigma_prime_pow_eq_sum hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma sigma_3_pow_4 : sigma (3 ^ 4) = 121 := by
  rw [sigma_prime_pow_eq_sum (by decide : Nat.Prime 3)]
  decide

private lemma sigma_5_pow_6 : sigma (5 ^ 6) = 19531 := by
  rw [sigma_prime_pow_eq_sum (by decide : Nat.Prime 5)]
  decide

private lemma sigma_17_pow_2 : sigma (17 ^ 2) = 307 := by
  rw [sigma_prime_pow_eq_sum (by decide : Nat.Prime 17)]
  decide

private lemma quad_ratio_decreasing {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) := by
  have h1 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  have h2 : y * x * x ≤ x * y * y := by
    calc y * x * x = (x * y) * x := by ring
      _ ≤ (x * y) * y := Nat.mul_le_mul_left (x * y) hxy
      _ = x * y * y := by ring
  nlinarith

private lemma hasFloorGe4_sound {p : ℕ} :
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

private lemma isTableExcluded_false_of_val_eq_2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2) :
    isTableExcluded p = false := by
  by_contra h
  have htrue : isTableExcluded p = true := by
    cases hval : isTableExcluded p with
    | false => exact absurd hval h
    | true => rfl
  obtain ⟨e, hmem, hep, hfloor⟩ := hasFloorGe4_sound improvedPrimeFloorTable htrue
  have hge := improvedPrimeFloorTable_sound e hmem h_qpn (hep.symm ▸ hp)
  rw [hep, hv] at hge
  omega

private lemma memNatList_iff {x : ℕ} :
    ∀ xs : List ℕ, memNatList x xs = true ↔ x ∈ xs
  | [] => by simp [memNatList]
  | y :: ys => by
    unfold memNatList
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.beq_eq]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, memNatList_iff ys]

private lemma memTripleList_iff {p2 p3 : ℕ} :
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

private lemma qpn_admissible_of_val_eq_2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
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
  exact ⟨hp_prime, hmod24, isTableExcluded_false_of_val_eq_2 h_qpn hp hv⟩

private lemma overflow_contra {N M R : ℕ} (h_qpn : IsQuasiperfect N)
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

private lemma checkQuadNoRoot_sound {N6 S6 p5 : ℕ}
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

private lemma checkP4UpperBound_sound {N5 S5 p4 p5 hi : ℕ}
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

private lemma checkP3UpperBound_sound {N4 S4 p3 p4 p5 hi : ℕ}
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

private lemma checkP2UpperBound_sound {p2 p3 p4 p5 hi : ℕ}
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

private lemma checkP4Mod24Step_sound {N5 S5 p3 hi m p4 : ℕ}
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

private lemma checkP4Tree_sound {N5 S5 p3 hi : ℕ} :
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

private lemma checkP2Range_sound {allowed : List ℕ} {hi : ℕ} :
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

private lemma checkP2Mod24Step_sound {allowed : List ℕ} {hi m p2 : ℕ}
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

private lemma checkP3Range_sound {N4 S4 p2 hi : ℕ} {allowed : List ℕ} :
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

private lemma checkP3Mod24Step_sound {N4 S4 p2 hi m p3 : ℕ} {allowed : List ℕ}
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

private lemma checkP3SpecsAll_sound :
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

private lemma checkP3CoverageList_sound {p2 : ℕ} :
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

private lemma checkP3SpecsCover_sound :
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

private lemma checkPairsList_sound :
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

/-! ### Part 4: Excluding `p_1 > 17` via Exact Euler Product Bound -/

/-- The 5 smallest admissible primes `> 17` with `p % 24 ∈ {17, 23}` not in
    `improvedPrimeFloorTable`. -/
private def gt17AdmissibleSet : Finset ℕ :=
  {41, 71, 89, 167, 239}

private lemma gt17AdmissibleSet_card : gt17AdmissibleSet.card = 5 := by decide

private lemma gt17AdmissibleSet_bounds :
    ∀ q ∈ gt17AdmissibleSet, 2 ≤ q ∧ q ≤ 239 := by decide

private lemma gt17_admissible_small {p : ℕ} (hp_lt : p < 240) (hp_gt17 : 17 < p)
    (hp_prime : p.Prime) (hmod : p % 24 = 17 ∨ p % 24 = 23)
    (htab : isTableExcluded p = false) :
    p ∈ gt17AdmissibleSet := by
  have hcases :
      p = 23 ∨ p = 41 ∨ p = 47 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨
      p = 113 ∨ p = 119 ∨ p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 ∨
      p = 185 ∨ p = 191 ∨ p = 209 ∨ p = 215 ∨ p = 233 ∨ p = 239 := by
    omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd htab (by decide)
  · decide
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · decide
  · decide
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · exact absurd hp_prime (by norm_num)
  · decide
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · decide

private lemma gt17_euler_prod_le {S : Finset ℕ} (hcard : S.card ≤ 5)
    (hS : ∀ p ∈ S, p.Prime ∧ 17 < p ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
      isTableExcluded p = false) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ gt17AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
  set T := gt17AdmissibleSet
  set I := S ∩ T
  set S_out := S \ I
  set T_rem := T \ I
  have hI_sub_S : I ⊆ S := Finset.inter_subset_left
  have hI_sub_T : I ⊆ T := Finset.inter_subset_right
  have h_prod_S :
      (∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_S
  have h_prod_T :
      (∏ p ∈ T_rem, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_T
  have h_card_le : S_out.card ≤ T_rem.card := by
    have h1 : S_out.card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hI_sub_S
    have h2 : T_rem.card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_sub_T
    have hT5 : T.card = 5 := gt17AdmissibleSet_card
    omega
  have h_pivot_ge_1 : (1 : ℚ) ≤ (239 : ℚ) / ((239 : ℚ) - 1) := by norm_num
  have h_S_out_le :
      ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((239 : ℚ) / ((239 : ℚ) - 1)) ^ S_out.card := by
    calc ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ S_out, ((239 : ℚ) / ((239 : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp_notI : p ∉ I := (Finset.mem_sdiff.mp hp).2
            have hp_notT : p ∉ T := fun hT => hp_notI (Finset.mem_inter.mpr ⟨hpS, hT⟩)
            obtain ⟨hp_prime, hgt17, hmod, htab⟩ := hS p hpS
            have hp_ge_240 : 240 ≤ p := by
              by_contra hlt
              exact hp_notT (gt17_admissible_small (by omega) hgt17 hp_prime hmod htab)
            exact euler_factor_le_of_le (b := 239) (by decide) (by omega)
      _ = ((239 : ℚ) / ((239 : ℚ) - 1)) ^ S_out.card := by rw [Finset.prod_const]
  have h_pow_le :
      ((239 : ℚ) / ((239 : ℚ) - 1)) ^ S_out.card ≤
        ((239 : ℚ) / ((239 : ℚ) - 1)) ^ T_rem.card :=
    pow_le_pow_right₀ h_pivot_ge_1 h_card_le
  have h_T_rem_ge :
      ((239 : ℚ) / ((239 : ℚ) - 1)) ^ T_rem.card ≤
        ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
    calc ((239 : ℚ) / ((239 : ℚ) - 1)) ^ T_rem.card
        = ∏ _q ∈ T_rem, ((239 : ℚ) / ((239 : ℚ) - 1)) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro q hq
            have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
            obtain ⟨hq2, hq239⟩ := gt17AdmissibleSet_bounds q hqT
            exact euler_factor_le_of_le hq2 hq239
  have h_I_nonneg : (0 : ℚ) ≤ ∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S := hI_sub_S hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  rw [← h_prod_S, ← h_prod_T]
  exact mul_le_mul_of_nonneg_right (le_trans (le_trans h_S_out_le h_pow_le) h_T_rem_ge) h_I_nonneg

/-- Exact Euler product upper bound `31021860381 / 15575633920 < 2` over
    `{3, 5, 41, 71, 89, 167, 239}`. -/
private lemma gt17_euler_bound_lt_two :
    ((3 : ℚ) / ((3 : ℚ) - 1)) * ((5 : ℚ) / ((5 : ℚ) - 1)) *
      ∏ p ∈ gt17AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  unfold gt17AdmissibleSet
  norm_num

private lemma sigma_prime_pow_mul_pred_lt {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) * (p - 1) < p * p ^ k := by
  rw [sigma_prime_pow_eq_sum hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    induction k with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one]
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm (p ^ (k + 1) * (p - 1)) 1,
          ← add_assoc, ih]
      have h1 : p ^ (k + 1) + p ^ (k + 1) * (p - 1) = p ^ (k + 1) * p := by
        calc p ^ (k + 1) + p ^ (k + 1) * (p - 1)
            = p ^ (k + 1) * (1 + (p - 1)) := by ring
          _ = p ^ (k + 1) * p := by congr 1; omega
      rw [h1, ← pow_succ]
  rw [_root_.pow_succ'] at hgeom
  omega

private lemma prod_ratio_gt_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (2 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast h_qpn.1
  have h_sig_prod :
      sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) := by
    classical
    have h_sub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
        sigma (∏ p ∈ T, p ^ (N.factorization p)) =
          ∏ p ∈ T, sigma (p ^ (N.factorization p)) := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp [sigma]
      | @insert p s hps ih =>
        intro hs_sub
        have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
        have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hcop : Nat.Coprime (p ^ (N.factorization p))
            (∏ q ∈ s, q ^ (N.factorization q)) := by
          apply Nat.Coprime.prod_right
          intro q hq
          apply Nat.Coprime.pow
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun heq => hps (heq ▸ hq))
        rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs_mem]
        exact Nat.Coprime.sum_divisors_mul hcop
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN_ne]
    exact h_sub N.primeFactors (Subset.refl _)
  have h_le :
      (sigma N : ℚ) / (N : ℚ) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have hN_prod_nat : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hN_ne).symm
    have hN_prod_q : (N : ℚ) = ∏ p ∈ N.primeFactors, ((p : ℚ) ^ (N.factorization p)) := by
      conv_lhs => rw [hN_prod_nat]
      push_cast
      rfl
    rw [h_sig_prod, hN_prod_q, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      have hpk_pos : (0 : ℚ) < (p : ℚ) ^ (N.factorization p) := by positivity
      rw [div_le_div_iff₀ hpk_pos (by linarith)]
      have hlt := sigma_prime_pow_mul_pred_lt (k := N.factorization p) hp_prime
      have hlt_q : (sigma (p ^ N.factorization p) : ℚ) * ((p - 1 : ℕ) : ℚ) <
          (p : ℚ) * (p : ℚ) ^ N.factorization p := by exact_mod_cast hlt
      rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hlt_q
      linarith
  have h_gt : (2 : ℚ) < (sigma N : ℚ) / (N : ℚ) := by
    rw [h_qpn.2, lt_div_iff₀ hN_pos]
    push_cast
    linarith
  linarith

private lemma div15_omega20_has_17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∈ N.primeFactors) (h5 : 5 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 7)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    17 ∈ (N.primeFactors.erase 3).erase 5 := by
  by_contra h17_not
  have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors h3
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : R.card = 5 := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3]
    omega
  have hR_adm : ∀ p ∈ R, p.Prime ∧ 17 < p ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
      isTableExcluded p = false := by
    intro p hp
    have hp_e3 : p ∈ N.primeFactors.erase 3 := Finset.mem_of_mem_erase hp
    have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp_e3).1
    have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp_e3).2
    obtain ⟨hp_prime, hmod24, htab⟩ :=
      qpn_admissible_of_val_eq_2 h_qpn h3_dvd hp_mem hp_ne3 (hv_rest p hp)
    have hp_ne17 : p ≠ 17 := fun h => h17_not (h ▸ hp)
    have hgt17 : 17 < p := by omega
    exact ⟨hp_prime, hgt17, hmod24, htab⟩
  have h_prod_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ((5 : ℚ) / ((5 : ℚ) - 1)) *
          ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.mul_prod_erase N.primeFactors (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h3,
        ← Finset.mul_prod_erase (N.primeFactors.erase 3)
            (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h5_mem_erase,
        mul_assoc]
    simp only [Nat.cast_ofNat]
    rfl
  have h_le :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ((5 : ℚ) / ((5 : ℚ) - 1)) *
          ∏ p ∈ gt17AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [h_prod_split]
    exact mul_le_mul_of_nonneg_left (gt17_euler_prod_le (by omega) hR_adm) (by norm_num)
  have h_gt2 := prod_ratio_gt_two h_qpn
  linarith [gt17_euler_bound_lt_two]

/-! ### Part 5: Pure-Kernel `decide` Certifications (Zero `native_decide`) -/

private theorem p2_all_valid : checkP2All = true := by decide
private theorem p3_specs_all_valid : checkP3SpecsAll p3Specs = true := by decide
private theorem p3_specs_cover_valid : checkP3SpecsCover p3Specs = true := by decide
private theorem other_pairs_valid : checkPairsList otherPairs = true := by decide
private theorem pair_167_449_ub_valid :
    checkP4UpperBound N5_167_449 S5_167_449 107960 = true := by decide
private theorem pair_167_449_chunk0 : check167_449_Chunk 18 = true := by decide
private theorem pair_167_449_chunk1 : check167_449_Chunk 530 = true := by decide
private theorem pair_167_449_chunk2 : check167_449_Chunk 1042 = true := by decide
private theorem pair_167_449_chunk3 : check167_449_Chunk 1554 = true := by decide
private theorem pair_167_449_chunk4 : check167_449_Chunk 2066 = true := by decide
private theorem pair_167_449_chunk5 : check167_449_Chunk 2578 = true := by decide
private theorem pair_167_449_chunk6 : check167_449_Chunk 3090 = true := by decide
private theorem pair_167_449_chunk7 : check167_449_Chunk 3602 = true := by decide
private theorem pair_167_449_chunk8 : check167_449_Chunk 4114 = true := by decide

private lemma pair_167_449_refuted {p4 p5 : ℕ}
    (hp4_gt : 449 < p4) (h45 : p4 < p5)
    (hmod4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (heq : S5_167_449 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N5_167_449 * (p4 * p4) * (p5 * p5)) + 1) : False := by
  have hp4_le : p4 ≤ 107960 :=
    checkP4UpperBound_sound h45 heq pair_167_449_ub_valid
  set m := p4 / 24
  have hm_lo : 18 ≤ m := by omega
  have hm_hi : m ≤ 4498 := by omega
  have hm_24 : 24 * m + 17 ≤ 107960 := by omega
  have hmod_m : p4 = 24 * m + 17 ∨ p4 = 24 * m + 23 := by omega
  have hstep : checkP4Mod24Step N5_167_449 S5_167_449 449 107960 m = true := by
    by_cases h0 : m < 530
    · exact checkP4Tree_sound 9 18 pair_167_449_chunk0 m hm_lo (by omega) hm_24
    · by_cases h1 : m < 1042
      · exact checkP4Tree_sound 9 530 pair_167_449_chunk1 m (by omega) (by omega) hm_24
      · by_cases h2 : m < 1554
        · exact checkP4Tree_sound 9 1042 pair_167_449_chunk2 m (by omega) (by omega) hm_24
        · by_cases h3 : m < 2066
          · exact checkP4Tree_sound 9 1554 pair_167_449_chunk3 m (by omega) (by omega) hm_24
          · by_cases h4 : m < 2578
            · exact checkP4Tree_sound 9 2066 pair_167_449_chunk4 m (by omega) (by omega) hm_24
            · by_cases h5 : m < 3090
              · exact checkP4Tree_sound 9 2578 pair_167_449_chunk5 m (by omega) (by omega) hm_24
              · by_cases h6 : m < 3602
                · exact checkP4Tree_sound 9 3090 pair_167_449_chunk6 m (by omega) (by omega) hm_24
                · by_cases h7 : m < 4114
                  · exact checkP4Tree_sound 9 3602 pair_167_449_chunk7 m (by omega) (by omega) hm_24
                  · exact checkP4Tree_sound 9 4114 pair_167_449_chunk8 m (by omega) (by omega) hm_24
  have hval : checkP4Val N5_167_449 S5_167_449 p4 = true :=
    checkP4Mod24Step_sound hstep hp4_gt hp4_le hmod_m
  unfold checkP4Val at hval
  simp only [nat_mul_eq, nat_add_eq] at hval
  have hN6_pos : 1 ≤ N5_167_449 * (p4 * p4) := by
    have : 1 ≤ N5_167_449 := by decide
    nlinarith
  have hS6_ge2 : 2 ≤ S5_167_449 * (p4 * p4 + p4 + 1) := by
    have : 2 ≤ S5_167_449 := by decide
    nlinarith
  have heq' : (S5_167_449 * (p4 * p4 + p4 + 1)) * (p5 * p5 + p5 + 1) =
      2 * ((N5_167_449 * (p4 * p4)) * (p5 * p5)) + 1 := by
    linarith
  exact checkQuadNoRoot_sound hN6_pos hS6_ge2 (by omega) heq' hval

private lemma other_pair_refuted {p2 p3 p4 p5 hi : ℕ}
    (hmem : (p2, p3, hi) ∈ otherPairs)
    (hp2 : 1 ≤ p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hmod4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (heq : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
        (p5 * p5 + p5 + 1) =
      2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1) : False := by
  have hfull := checkPairsList_sound otherPairs other_pairs_valid (p2, p3, hi) hmem
  unfold checkPairFull at hfull
  simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq] at hfull
  obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
  set N5 := N3 * (p2 * p2) * (p3 * p3)
  set S5 := S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)
  have hp4_le : p4 ≤ hi := checkP4UpperBound_sound h45 heq hub
  set m := p4 / 24
  have hm_lo : p3 / 24 ≤ m := by omega
  have hm_hi : m < p3 / 24 + 2 ^ 10 := by omega
  have hm_24 : 24 * m + 17 ≤ hi := by omega
  have hmod_m : p4 = 24 * m + 17 ∨ p4 = 24 * m + 23 := by omega
  have hstep := checkP4Tree_sound 10 (p3 / 24) htree m hm_lo hm_hi hm_24
  have hval := checkP4Mod24Step_sound hstep h34 hp4_le hmod_m
  unfold checkP4Val at hval
  simp only [nat_mul_eq, nat_add_eq] at hval
  have hN3_pos : 0 < N3 := by decide
  have hS3_ge2 : 2 ≤ S3 := by decide
  have hN5_pos : 0 < N5 :=
    Nat.mul_pos (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega)))
      (Nat.mul_pos (by omega) (by omega))
  have hS5_ge2 : 2 ≤ S5 := by
    have h1 : 1 ≤ p2 * p2 + p2 + 1 := by omega
    have h2 : 1 ≤ p3 * p3 + p3 + 1 := by omega
    calc 2 ≤ S3 := hS3_ge2
      _ = S3 * 1 * 1 := by ring
      _ ≤ S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) := by gcongr
  have hN6_pos : 1 ≤ N5 * (p4 * p4) :=
    Nat.mul_pos hN5_pos (Nat.mul_pos (by omega) (by omega))
  have hS6_ge2 : 2 ≤ S5 * (p4 * p4 + p4 + 1) := by
    have h3 : 1 ≤ p4 * p4 + p4 + 1 := by omega
    calc 2 ≤ S5 := hS5_ge2
      _ = S5 * 1 := by ring
      _ ≤ S5 * (p4 * p4 + p4 + 1) := Nat.mul_le_mul_left S5 h3
  have heq' : (S5 * (p4 * p4 + p4 + 1)) * (p5 * p5 + p5 + 1) =
      2 * ((N5 * (p4 * p4)) * (p5 * p5)) + 1 := heq
  exact checkQuadNoRoot_sound hN6_pos hS6_ge2 (by omega) heq' hval

/-! ### Part 6: Master Refutation Theorem -/

/-- Exact factorization and divisor-sum identity for a 7-prime quasiperfect number
    with `N = 3^4 * 5^6 * 17^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2`. -/
private lemma div15_omega20_exact_decomp {N p2 p3 p4 p5 : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hset : N.primeFactors = {3, 5, 17, p2, p3, p4, p5})
    (h17_2 : 17 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv17 : N.factorization 17 = 2) (hv2 : N.factorization p2 = 2)
    (hv3' : N.factorization p3 = 2) (hv4 : N.factorization p4 = 2)
    (hv5' : N.factorization p5 = 2) :
    N = N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) ∧
    sigma N = S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
      (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by
  have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hp5 : p5.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
    (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
  have hN_eq : N = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2 * p5 ^ 2 := by
    rw [hN_prod, hset]
    rw [Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_singleton,
        hv3, hv5, hv17, hv2, hv3', hv4, hv5']
    ring
  have hN_eq' : N = N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) := by
    rw [hN_eq]
    change 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2 * p5 ^ 2 =
      365765625 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)
    ring
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ∀ i j, Nat.Coprime (a ^ i) (b ^ j) :=
    fun a b ha hb hne i j => ((Nat.coprime_primes ha hb).mpr hne).pow i j
  have hcop_all :
      sigma (3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2 * p5 ^ 2) =
        sigma (3 ^ 4) * sigma (5 ^ 6) * sigma (17 ^ 2) *
          sigma (p2 ^ 2) * sigma (p3 ^ 2) * sigma (p4 ^ 2) * sigma (p5 ^ 2) := by
    have h3p : Nat.Prime 3 := by decide
    have h5p : Nat.Prime 5 := by decide
    have h17p : Nat.Prime 17 := by decide
    have hmul : ∀ a b : ℕ, Nat.Coprime a b → sigma (a * b) = sigma a * sigma b :=
      fun a b hc => Nat.Coprime.sum_divisors_mul hc
    rw [hmul _ (p5 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp4 hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp3 hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp2 hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp5 (by omega) 4 2)
            (hcop _ _ h5p hp5 (by omega) 6 2)),
        hmul _ (p4 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp3 hp4 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp2 hp4 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp4 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp4 (by omega) 4 2)
            (hcop _ _ h5p hp4 (by omega) 6 2)),
        hmul _ (p3 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp2 hp3 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp3 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp3 (by omega) 4 2)
            (hcop _ _ h5p hp3 (by omega) 6 2)),
        hmul _ (p2 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp2 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp2 (by omega) 4 2)
            (hcop _ _ h5p hp2 (by omega) 6 2)),
        hmul _ (17 ^ 2) (by
          exact Nat.Coprime.mul_left (hcop _ _ h3p h17p (by decide) 4 2)
            (hcop _ _ h5p h17p (by decide) 6 2)),
        hmul (3 ^ 4) (5 ^ 6) (hcop _ _ h3p h5p (by decide) 4 6)]
  have hsig_eq :
      sigma N = S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by
    rw [hN_eq, hcop_all, sigma_3_pow_4, sigma_5_pow_6, sigma_17_pow_2,
        sigma_prime_sq hp2, sigma_prime_sq hp3, sigma_prime_sq hp4, sigma_prime_sq hp5]
    change 121 * 19531 * 307 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      725518057 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)
    ring
  exact ⟨hN_eq', hsig_eq⟩

/-- Pure-kernel refutation of the sole residual `15 ∣ N` configuration with `Ω(N) = 20`:
    no quasiperfect number has `3 ∣ N`, `5 ∣ N`, `ω(N) = 7`, `v_3(N) = 4`, `v_5(N) = 6`,
    and `v_p(N) = 2` for all five remaining prime factors. -/
@[ualbf_core_theorem]
theorem qpn_div15_omega20_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∈ N.primeFactors) (h5 : 5 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False := by
  have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors h3
  have h17_mem_R : 17 ∈ (N.primeFactors.erase 3).erase 5 :=
    div15_omega20_has_17 h_qpn h3 h5 hcard hv_rest
  have h5_mem_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  set Q := ((N.primeFactors.erase 3).erase 5).erase 17
  have hQ_card : Q.card = 4 := by
    rw [Finset.card_erase_of_mem h17_mem_R,
        Finset.card_erase_of_mem h5_mem_e3,
        Finset.card_erase_of_mem h3]
    omega
  set L := Q.sort (· ≤ ·)
  have hL_len : L.length = 4 := by rw [Finset.length_sort, hQ_card]
  have hL_sorted : L.Pairwise (· ≤ ·) := Q.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := Q.sort_nodup (· ≤ ·)
  match hL_eq : L with
  | [p2, p3, p4, p5] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hL_sorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nodup
    obtain ⟨⟨h23_le, _, _⟩, ⟨h34_le, _⟩, h45_le, _⟩ := hL_sorted
    obtain ⟨⟨h23_ne, _, _⟩, ⟨h34_ne, _⟩, h45_ne, _⟩ := hL_nodup
    have h23 : p2 < p3 := lt_of_le_of_ne h23_le h23_ne
    have h34 : p3 < p4 := lt_of_le_of_ne h34_le h34_ne
    have h45 : p4 < p5 := lt_of_le_of_ne h45_le h45_ne
    have hmem_Q : ∀ x, x ∈ Q ↔ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5 := by
      intro x
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      change x ∈ L ↔ _
      rw [hL_eq]
      simp
    have hQ_eq : Q = {p2, p3, p4, p5} := by
      ext x; rw [hmem_Q]; simp
    have hset : N.primeFactors = {3, 5, 17, p2, p3, p4, p5} := by
      ext x
      have hxQ := hmem_Q x
      simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hxQ ⊢
      constructor
      · intro hx
        by_cases hx3 : x = 3
        · exact Or.inl hx3
        · by_cases hx5 : x = 5
          · exact Or.inr (Or.inl hx5)
          · by_cases hx17 : x = 17
            · exact Or.inr (Or.inr (Or.inl hx17))
            · exact Or.inr (Or.inr (Or.inr (hxQ.mp ⟨hx17, hx5, hx3, hx⟩)))
      · rintro (rfl | rfl | rfl | hrest)
        · exact h3
        · exact h5
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h17_mem_R)
        · exact (hxQ.mpr hrest).2.2.2
    have hmem_R : ∀ x ∈ ({p2, p3, p4, p5} : Finset ℕ), x ∈ (N.primeFactors.erase 3).erase 5 := by
      intro x hx
      have hxQ : x ∈ Q := hQ_eq.symm ▸ hx
      exact Finset.mem_of_mem_erase hxQ
    have hp2_R := hmem_R p2 (by simp)
    have hp3_R := hmem_R p3 (by simp)
    have hp4_R := hmem_R p4 (by simp)
    have hp5_R := hmem_R p5 (by simp)
    have hp2_pf : p2 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2_R)
    have hp3_pf : p3 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3_R)
    have hp4_pf : p4 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp4_R)
    have hp5_pf : p5 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp5_R)
    have hp2_ne3 : p2 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp2_R)).1
    have hp3_ne3 : p3 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp3_R)).1
    have hp4_ne3 : p4 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp4_R)).1
    have hp2_ne17 : p2 ≠ 17 := (Finset.mem_erase.mp (hQ_eq.symm ▸ (by simp : p2 ∈ ({p2, p3, p4, p5} : Finset ℕ)))).1
    obtain ⟨hp2_prime, hmod2, htab2⟩ :=
      qpn_admissible_of_val_eq_2 h_qpn h3_dvd hp2_pf hp2_ne3 (hv_rest p2 hp2_R)
    obtain ⟨hp3_prime, hmod3, htab3⟩ :=
      qpn_admissible_of_val_eq_2 h_qpn h3_dvd hp3_pf hp3_ne3 (hv_rest p3 hp3_R)
    obtain ⟨_, hmod4, _⟩ :=
      qpn_admissible_of_val_eq_2 h_qpn h3_dvd hp4_pf hp4_ne3 (hv_rest p4 hp4_R)
    have h17_2 : 17 < p2 := by omega
    obtain ⟨hN_eq, hsig_eq⟩ := div15_omega20_exact_decomp h_qpn hset h17_2 h23 h34 h45
      hv3 hv5 (hv_rest 17 h17_mem_R) (hv_rest p2 hp2_R) (hv_rest p3 hp3_R)
      (hv_rest p4 hp4_R) (hv_rest p5 hp5_R)
    have hmain_eq :
        S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
            (p5 * p5 + p5 + 1) =
          2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1 := by
      rw [← hsig_eq, h_qpn.2, hN_eq]
    -- Step 1: Bound and filter `p2`
    have hp2_chk := p2_all_valid
    unfold checkP2All at hp2_chk
    simp only [Bool.and_eq_true] at hp2_chk
    have hp2_le : p2 ≤ 485 :=
      checkP2UpperBound_sound h23 h34 h45 hmain_eq hp2_chk.1
    set m2 := p2 / 24
    have hstep2 := checkP2Range_sound 21 0 hp2_chk.2 m2 (by omega) (by omega)
    have hcand2 := checkP2Mod24Step_sound hstep2 h17_2 hp2_le (by omega)
    unfold checkP2Cand at hcand2
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.ble_eq] at hcand2
    have hnot_comp2 : isComposite p2 = false := by
      cases hc : isComposite p2 with
      | false => rfl
      | true => exact absurd hp2_prime (not_prime_of_isComposite hc)
    simp only [hnot_comp2, htab2, Bool.false_eq_true, ↓reduceIte] at hcand2
    by_cases hov2 : 2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)
    · have hM_eq : N3 * (p2 * p2) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 := by
        change 365765625 * (p2 * p2) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2; ring
      have hcop4 : Nat.Coprime (N3 * (p2 * p2)) ((p3 * p3) * (p4 * p4) * (p5 * p5)) := by
        rw [hM_eq]
        have hcop_one : ∀ q : ℕ, q.Prime → 17 < q → q ≠ p2 →
            Nat.Coprime (3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2) (q * q) := by
          intro q hq hq17 hqp2
          have hqsq : q * q = q ^ 2 := by ring
          rw [hqsq]
          refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp2_prime hq).mpr hqp2.symm).pow 2 2)
          refine Nat.Coprime.mul_left ?_
            (((Nat.coprime_primes (by decide : Nat.Prime 17) hq).mpr (by omega)).pow 2 2)
          refine Nat.Coprime.mul_left
            (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow 4 2)
            (((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr (by omega)).pow 6 2)
        have hp4_prime : p4.Prime := Nat.prime_of_mem_primeFactors hp4_pf
        have hp5_prime : p5.Prime := Nat.prime_of_mem_primeFactors hp5_pf
        exact Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (hcop_one p3 hp3_prime (by omega) (by omega))
            (hcop_one p4 hp4_prime (by omega) (by omega)))
          (hcop_one p5 hp5_prime (by omega) (by omega))
      have hsig_M : sigma (N3 * (p2 * p2)) = S3 * (p2 * p2 + p2 + 1) := by
        rw [hM_eq]
        have hmul : ∀ a b : ℕ, Nat.Coprime a b → sigma (a * b) = sigma a * sigma b :=
          fun a b hc => Nat.Coprime.sum_divisors_mul hc
        have h3p : Nat.Prime 3 := by decide
        have h5p : Nat.Prime 5 := by decide
        have h17p : Nat.Prime 17 := by decide
        rw [hmul _ (p2 ^ 2) (by
              refine Nat.Coprime.mul_left ?_
                (((Nat.coprime_primes h17p hp2_prime).mpr (by omega)).pow 2 2)
              exact Nat.Coprime.mul_left
                (((Nat.coprime_primes h3p hp2_prime).mpr (by omega)).pow 4 2)
                (((Nat.coprime_primes h5p hp2_prime).mpr (by omega)).pow 6 2)),
            hmul _ (17 ^ 2) (Nat.Coprime.mul_left
              (((Nat.coprime_primes h3p h17p).mpr (by decide)).pow 4 2)
              (((Nat.coprime_primes h5p h17p).mpr (by decide)).pow 6 2)),
            hmul (3 ^ 4) (5 ^ 6) (((Nat.coprime_primes h3p h5p).mpr (by decide)).pow 4 6)]
        rw [sigma_3_pow_4, sigma_5_pow_6, sigma_17_pow_2, sigma_prime_sq hp2_prime]
        change 121 * 19531 * 307 * (p2 * p2 + p2 + 1) = 725518057 * (p2 * p2 + p2 + 1)
        ring
      have hN_split : N = (N3 * (p2 * p2)) * ((p3 * p3) * (p4 * p4) * (p5 * p5)) := by
        rw [hN_eq]; ring
      have hM_pos : 1 ≤ N3 * (p2 * p2) :=
        Nat.mul_pos (by decide : 0 < N3) (Nat.mul_pos (by omega) (by omega))
      have hR_ge2 : 2 ≤ p3 * p3 * (p4 * p4) * (p5 * p5) := by
        have h1 : 2 ≤ p3 := by omega
        have h2 : 1 ≤ p3 * (p4 * p4) * (p5 * p5) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_pos (by omega) (by omega))
        calc 2 ≤ p3 := h1
          _ = p3 * 1 := by ring
          _ ≤ p3 * (p3 * (p4 * p4) * (p5 * p5)) := Nat.mul_le_mul_left p3 h2
          _ = p3 * p3 * (p4 * p4) * (p5 * p5) := by ring
      exact overflow_contra h_qpn hN_split hcop4 hM_pos hR_ge2 (hsig_M.symm ▸ hov2)
    · simp only [hov2, ↓reduceIte] at hcand2
      have hp2_mem : p2 ∈ p2Candidates := (memNatList_iff p2Candidates).mp hcand2
      -- Step 2: Find the matching `(p2, p3_hi, allowed)` entry in `p3Specs`
      have hspec_exists : ∃ hi allowed, (p2, hi, allowed) ∈ p3Specs := by
        have hall : ∀ q ∈ p2Candidates, ∃ hi allowed, (q, hi, allowed) ∈ p3Specs := by
          intro q hq
          have hmem : q ∈ p3Specs.map Prod.fst := by
            have hsub : ∀ x ∈ p2Candidates, x ∈ p3Specs.map Prod.fst := by decide
            exact hsub q hq
          rcases List.mem_map.mp hmem with ⟨⟨a, hi, allowed⟩, hmem', rfl⟩
          exact ⟨hi, allowed, hmem'⟩
        exact hall p2 hp2_mem
      obtain ⟨p3_hi, allowed, hspec_mem⟩ := hspec_exists
      have hspec_ok := checkP3SpecsAll_sound p3Specs p3_specs_all_valid (p2, p3_hi, allowed) hspec_mem
      unfold checkP3SpecEntry at hspec_ok
      simp only [nat_mul_eq, nat_add_eq, nat_div_eq, nat_sub_eq, Bool.and_eq_true] at hspec_ok
      set N4 := N3 * (p2 * p2)
      set S4 := S3 * (p2 * p2 + p2 + 1)
      have hp3_le : p3 ≤ p3_hi :=
        checkP3UpperBound_sound h34 h45 hmain_eq hspec_ok.1
      set m3 := p3 / 24
      have hstep3 := checkP3Range_sound (p3_hi / 24 - p2 / 24 + 1) (p2 / 24) hspec_ok.2
        m3 (by omega) (by omega)
      have hcand3 := checkP3Mod24Step_sound hstep3 h23 hp3_le (by omega)
      unfold checkP3Cand at hcand3
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
        Nat.ble_eq] at hcand3
      have hnot_comp3 : isComposite p3 = false := by
        cases hc : isComposite p3 with
        | false => rfl
        | true => exact absurd hp3_prime (not_prime_of_isComposite hc)
      simp only [hnot_comp3, htab3, Bool.false_eq_true, ↓reduceIte] at hcand3
      by_cases hov3 : 2 * (N4 * (p3 * p3)) ≤ S4 * (p3 * p3 + p3 + 1)
      · have hM_eq : N4 * (p3 * p3) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 := by
          change 365765625 * (p2 * p2) * (p3 * p3) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2
          ring
        have hcop5 : Nat.Coprime (N4 * (p3 * p3)) ((p4 * p4) * (p5 * p5)) := by
          rw [hM_eq]
          have hcop_one : ∀ q : ℕ, q.Prime → 17 < q → q ≠ p2 → q ≠ p3 →
              Nat.Coprime (3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2) (q * q) := by
            intro q hq hq17 hqp2 hqp3
            have hqsq : q * q = q ^ 2 := by ring
            rw [hqsq]
            refine Nat.Coprime.mul_left ?_
              (((Nat.coprime_primes hp3_prime hq).mpr hqp3.symm).pow 2 2)
            refine Nat.Coprime.mul_left ?_
              (((Nat.coprime_primes hp2_prime hq).mpr hqp2.symm).pow 2 2)
            refine Nat.Coprime.mul_left ?_
              (((Nat.coprime_primes (by decide : Nat.Prime 17) hq).mpr (by omega)).pow 2 2)
            refine Nat.Coprime.mul_left
              (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow 4 2)
              (((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr (by omega)).pow 6 2)
          have hp4_prime : p4.Prime := Nat.prime_of_mem_primeFactors hp4_pf
          have hp5_prime : p5.Prime := Nat.prime_of_mem_primeFactors hp5_pf
          exact Nat.Coprime.mul_right
            (hcop_one p4 hp4_prime (by omega) (by omega) (by omega))
            (hcop_one p5 hp5_prime (by omega) (by omega) (by omega))
        have hsig_M : sigma (N4 * (p3 * p3)) = S4 * (p3 * p3 + p3 + 1) := by
          rw [hM_eq]
          have hmul : ∀ a b : ℕ, Nat.Coprime a b → sigma (a * b) = sigma a * sigma b :=
            fun a b hc => Nat.Coprime.sum_divisors_mul hc
          have h3p : Nat.Prime 3 := by decide
          have h5p : Nat.Prime 5 := by decide
          have h17p : Nat.Prime 17 := by decide
          rw [hmul _ (p3 ^ 2) (by
                refine Nat.Coprime.mul_left ?_
                  (((Nat.coprime_primes hp2_prime hp3_prime).mpr (by omega)).pow 2 2)
                refine Nat.Coprime.mul_left ?_
                  (((Nat.coprime_primes h17p hp3_prime).mpr (by omega)).pow 2 2)
                exact Nat.Coprime.mul_left
                  (((Nat.coprime_primes h3p hp3_prime).mpr (by omega)).pow 4 2)
                  (((Nat.coprime_primes h5p hp3_prime).mpr (by omega)).pow 6 2)),
              hmul _ (p2 ^ 2) (by
                refine Nat.Coprime.mul_left ?_
                  (((Nat.coprime_primes h17p hp2_prime).mpr (by omega)).pow 2 2)
                exact Nat.Coprime.mul_left
                  (((Nat.coprime_primes h3p hp2_prime).mpr (by omega)).pow 4 2)
                  (((Nat.coprime_primes h5p hp2_prime).mpr (by omega)).pow 6 2)),
              hmul _ (17 ^ 2) (Nat.Coprime.mul_left
                (((Nat.coprime_primes h3p h17p).mpr (by decide)).pow 4 2)
                (((Nat.coprime_primes h5p h17p).mpr (by decide)).pow 6 2)),
              hmul (3 ^ 4) (5 ^ 6) (((Nat.coprime_primes h3p h5p).mpr (by decide)).pow 4 6)]
          rw [sigma_3_pow_4, sigma_5_pow_6, sigma_17_pow_2, sigma_prime_sq hp2_prime, sigma_prime_sq hp3_prime]
          change 121 * 19531 * 307 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) =
            725518057 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)
          ring
        have hN_split : N = (N4 * (p3 * p3)) * ((p4 * p4) * (p5 * p5)) := by
          rw [hN_eq]; ring
        have hM_pos : 1 ≤ N4 * (p3 * p3) :=
          Nat.mul_pos
            (Nat.mul_pos (by decide : 0 < N3) (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_pos (by omega) (by omega))
        have hR_ge2 : 2 ≤ p4 * p4 * (p5 * p5) := by
          have h1 : 2 ≤ p4 := by omega
          have h2 : 1 ≤ p4 * (p5 * p5) :=
            Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
          calc 2 ≤ p4 := h1
            _ = p4 * 1 := by ring
            _ ≤ p4 * (p4 * (p5 * p5)) := Nat.mul_le_mul_left p4 h2
            _ = p4 * p4 * (p5 * p5) := by ring
        exact overflow_contra h_qpn hN_split hcop5 hM_pos hR_ge2 (hsig_M.symm ▸ hov3)
      · simp only [hov3, ↓reduceIte] at hcand3
        have hp3_mem : p3 ∈ allowed := (memNatList_iff allowed).mp hcand3
        have hcov := checkP3SpecsCover_sound p3Specs p3_specs_cover_valid
          p2 p3_hi allowed hspec_mem p3 hp3_mem
        rcases hcov with ⟨rfl, rfl⟩ | ⟨p4_hi, hpair_mem⟩
        · exact pair_167_449_refuted h34 h45 hmod4 hmain_eq
        · exact other_pair_refuted hpair_mem (by omega) h23 h34 h45 hmod4 hmain_eq
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hL_len

end UALBF.QPN.Div15Omega20
