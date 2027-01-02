import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.Kernel.Soundness.Context
import NumberTheory.EulerProduct
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gap-Preserving Prefix Bounds and `m = 1` Base Case

Defines the gap-preserving prefix ceiling `omegaUpperBoundAux m A sigA`, the uniform
all-`k` Nielsen bound `omegaUpperBound k = 2 ^ (4 ^ k)` (for `k ≥ 1`), monotonicity
lemmas, and the tightened `m = 1` base case `qpn_prefix_base_case`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-- Single Nielsen–Sylvester gap-preserving squaring step `M ↦ C * M ^ 2`. -/
def omegaStepBound (C M : ℕ) : ℕ :=
  C * M ^ 2

/-- Gap-preserving doubly exponential prefix upper bound `F(m, A, σ(A))` on any
    quasiperfect number `N` with already-fixed unitary prefix product `A`,
    `sigA = σ(A)`, and `m` remaining distinct prime factors:
    - `m = 0 ↦ A`
    - `m = 1 ↦ 2 * A^2 + A * ((2 * A - 1) / g)` where `g = max 1 (2 * A - sigA)`
    - `m = 2 ↦ 2 * M^2 + M * qMax` where `d = clamp(sigA, 1, 2 * A - 1)`,
      `qMax = (2 * A * (d + 1) - 1) / g`, and `M = 2 * A * d * qMax` (`O(A^8 / g^2)`)
    - `m ≥ 3 ↦ ⌈4 * C * A^2 / g⌉ ^ (2 ^ (2 * m - 1))` where `C = 1` when `m ≤ sigA + 1`
      and `C = m` otherwise. -/
def omegaUpperBoundAux : ℕ → ℕ → ℕ → ℕ
  | 0, A, _ => A
  | 1, A, sigA =>
    let g := if sigA < 2 * A then 2 * A - sigA else 1
    2 * A ^ 2 + A * ((2 * A - 1) / g)
  | 2, A, sigA =>
    let g := if sigA < 2 * A then 2 * A - sigA else 1
    let d := if sigA < 2 * A then (if sigA = 0 then 1 else sigA) else 2 * A - 1
    let qMax := (2 * A * (d + 1) - 1) / g
    let M := 2 * A * d * qMax
    2 * M ^ 2 + M * qMax
  | m, A, sigA =>
    let g := if sigA < 2 * A then 2 * A - sigA else 1
    let C := if m ≤ sigA + 1 then 1 else m
    ((4 * C * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * m - 1))

/-- Unconditional Nielsen-sharp doubly exponential effective upper bound `F(ω(N))` on any
    quasiperfect number `N` with `ω(N) = k` distinct prime factors.
    Definitionally equal to the pure-`Init` kernel bound
    `UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore k`. -/
def omegaUpperBound (k : ℕ) : ℕ :=
  UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore k

lemma omegaStepBound_mono_A {C M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    omegaStepBound C M₁ ≤ omegaStepBound C M₂ :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_left hM 2)

lemma omegaUpperBoundAuxCore_eq (m A sigA : ℕ) :
    UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore m A sigA =
      omegaUpperBoundAux m A sigA := by
  match m with
  | 0 => rfl
  | 1 =>
    unfold UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore omegaUpperBoundAux
    dsimp only
    by_cases hlt : sigA < 2 * A
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = true := Nat.blt_eq.mpr hlt
      simp only [hblt, hlt, cond_true, ↓reduceIte, pow_two]
      rfl
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = false := by
        cases h : Nat.blt sigA (Nat.mul 2 A)
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      simp only [hblt, hlt, cond_false, ↓reduceIte, pow_two]
      rfl
  | 2 =>
    unfold UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore omegaUpperBoundAux
    dsimp only
    by_cases hlt : sigA < 2 * A
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = true := Nat.blt_eq.mpr hlt
      simp only [hblt, hlt, cond_true, ↓reduceIte]
      by_cases h0 : sigA = 0
      · subst h0
        simp only [↓reduceIte, pow_two]
        rfl
      · have hb0 : Nat.beq sigA 0 = false := by
          cases h : Nat.beq sigA 0
          · rfl
          · exact absurd (Nat.beq_eq.mp h) h0
        simp only [hb0, h0, cond_false, ↓reduceIte, pow_two]
        rfl
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = false := by
        cases h : Nat.blt sigA (Nat.mul 2 A)
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      simp only [hblt, hlt, cond_false, ↓reduceIte, pow_two]
      rfl
  | m' + 3 =>
    unfold UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore omegaUpperBoundAux
    dsimp only
    by_cases hlt : sigA < 2 * A <;> by_cases hle : m' + 3 ≤ sigA + 1
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = true := Nat.blt_eq.mpr hlt
      have hble : Nat.ble (m' + 3) (Nat.add sigA 1) = true := Nat.ble_eq.mpr hle
      simp only [hblt, hble, hlt, hle, cond_true, ↓reduceIte, pow_two]
      rfl
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = true := Nat.blt_eq.mpr hlt
      have hble : Nat.ble (m' + 3) (Nat.add sigA 1) = false := by
        cases h : Nat.ble (m' + 3) (Nat.add sigA 1)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hle
      simp only [hblt, hble, hlt, hle, cond_true, cond_false, ↓reduceIte, pow_two]
      rfl
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = false := by
        cases h : Nat.blt sigA (Nat.mul 2 A)
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      have hble : Nat.ble (m' + 3) (Nat.add sigA 1) = true := Nat.ble_eq.mpr hle
      simp only [hblt, hble, hlt, hle, cond_true, cond_false, ↓reduceIte, pow_two]
      rfl
    · have hblt : Nat.blt sigA (Nat.mul 2 A) = false := by
        cases h : Nat.blt sigA (Nat.mul 2 A)
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      have hble : Nat.ble (m' + 3) (Nat.add sigA 1) = false := by
        cases h : Nat.ble (m' + 3) (Nat.add sigA 1)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hle
      simp only [hblt, hble, hlt, hle, cond_false, ↓reduceIte, pow_two]
      rfl

lemma omegaUpperBoundAux_mono_m {m₁ m₂ A sigA : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) (hA : 1 ≤ A) :
    omegaUpperBoundAux m₁ A sigA ≤ omegaUpperBoundAux m₂ A sigA := by
  set g := if sigA < 2 * A then 2 * A - sigA else 1
  have hg_pos : 1 ≤ g := by dsimp only [g]; split_ifs <;> omega
  have hg_le : g ≤ 2 * A := by dsimp only [g]; split_ifs <;> omega
  match m₁, m₂ with
  | 0, _ => omega
  | 1, 1 => exact le_rfl
  | 1, 2 =>
    dsimp only [omegaUpperBoundAux]
    set d := if sigA < 2 * A then (if sigA = 0 then 1 else sigA) else 2 * A - 1
    have hd_pos : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
    set qMax := (2 * A * (d + 1) - 1) / g
    have hq_ge1 : 1 ≤ qMax := by
      dsimp only [qMax]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < g)]
      have : 4 * A ≤ 2 * A * (d + 1) := by nlinarith
      omega
    have hq_ge_div : (2 * A - 1) / g ≤ qMax := by
      apply Nat.div_le_div_right
      have : 2 * A ≤ 2 * A * (d + 1) := by nlinarith
      omega
    set M := 2 * A * d * qMax
    have hM_ge_A : A ≤ M := by
      dsimp only [M]
      have h1 : 1 ≤ 2 * d * qMax := by nlinarith
      nlinarith
    have hsq : 2 * A ^ 2 ≤ 2 * M ^ 2 := by nlinarith
    have hmul : A * ((2 * A - 1) / g) ≤ M * qMax := Nat.mul_le_mul hM_ge_A hq_ge_div
    exact Nat.add_le_add hsq hmul
  | 2, 2 => exact le_rfl
  | 1, m' + 3 =>
    dsimp only [omegaUpperBoundAux]
    set C := if m' + 3 ≤ sigA + 1 then 1 else m' + 3
    have hC1 : 1 ≤ C := by dsimp only [C]; split_ifs <;> omega
    have hdiv_le : (2 * A - 1) / g ≤ 2 * A := le_trans (Nat.div_le_self _ g) (by omega)
    have hm1_le : 2 * A ^ 2 + A * ((2 * A - 1) / g) ≤ 4 * A ^ 2 := by
      have : A * ((2 * A - 1) / g) ≤ A * (2 * A) := Nat.mul_le_mul_left A hdiv_le
      nlinarith
    have hbase_ge : 2 * A ≤ (4 * C * A ^ 2 + (g - 1)) / g := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < g)]
      have h1 : 2 * A * g ≤ 4 * A ^ 2 := by nlinarith
      have h2 : 4 * A ^ 2 ≤ 4 * C * A ^ 2 := by nlinarith
      omega
    have hexp_ge : 2 ≤ 2 ^ (2 * (m' + 3) - 1) := by
      have h1 : 1 ≤ 2 * (m' + 3) - 1 := by omega
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (2 * (m' + 3) - 1) := Nat.pow_le_pow_right (by decide) h1
    have hbase_pos : 1 ≤ (4 * C * A ^ 2 + (g - 1)) / g := by omega
    calc 2 * A ^ 2 + A * ((2 * A - 1) / g)
        ≤ 4 * A ^ 2 := hm1_le
      _ = (2 * A) ^ 2 := by ring
      _ ≤ ((4 * C * A ^ 2 + (g - 1)) / g) ^ 2 := Nat.pow_le_pow_left hbase_ge 2
      _ ≤ ((4 * C * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * (m' + 3) - 1)) :=
          Nat.pow_le_pow_right hbase_pos hexp_ge
  | 2, m' + 3 =>
    dsimp only [omegaUpperBoundAux]
    set d := if sigA < 2 * A then (if sigA = 0 then 1 else sigA) else 2 * A - 1
    have hd_pos : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
    have hd_le : d + 1 ≤ 2 * A := by dsimp only [d]; split_ifs <;> omega
    set C := if m' + 3 ≤ sigA + 1 then 1 else m' + 3
    have hC1 : 1 ≤ C := by dsimp only [C]; split_ifs <;> omega
    set B := (4 * C * A ^ 2 + (g - 1)) / g
    have hB_ge_2A : 2 * A ≤ B := by
      dsimp only [B]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < g)]
      have h1 : 2 * A * g ≤ 4 * A ^ 2 := by nlinarith
      have h2 : 4 * A ^ 2 ≤ 4 * C * A ^ 2 := by nlinarith
      omega
    have hB_ge2 : 2 ≤ B := by omega
    set qMax := (2 * A * (d + 1) - 1) / g
    have hq_le_B : qMax ≤ B := by
      apply Nat.div_le_div_right
      have h1 : 2 * A * (d + 1) ≤ 4 * A ^ 2 := by nlinarith
      have h2 : 4 * A ^ 2 ≤ 4 * C * A ^ 2 := by nlinarith
      omega
    have h2Ad_le_B2 : 2 * A * d ≤ B ^ 2 := by
      calc 2 * A * d ≤ 2 * A * (2 * A) := Nat.mul_le_mul_left (2 * A) (by omega)
        _ = (2 * A) ^ 2 := by ring
        _ ≤ B ^ 2 := Nat.pow_le_pow_left hB_ge_2A 2
    set M := 2 * A * d * qMax
    have hM_le_B3 : M ≤ B ^ 3 := by
      calc M = (2 * A * d) * qMax := rfl
        _ ≤ B ^ 2 * B := Nat.mul_le_mul h2Ad_le_B2 hq_le_B
        _ = B ^ 3 := by ring
    have hM2_le : M ^ 2 ≤ B ^ 6 := by
      calc M ^ 2 ≤ (B ^ 3) ^ 2 := Nat.pow_le_pow_left hM_le_B3 2
        _ = B ^ 6 := by ring
    have hMq_le : M * qMax ≤ B ^ 4 := by
      calc M * qMax ≤ B ^ 3 * B := Nat.mul_le_mul hM_le_B3 hq_le_B
        _ = B ^ 4 := by ring
    have hB4_le_B6 : B ^ 4 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have h4_le_B2 : 4 ≤ B ^ 2 := by nlinarith
    have hexp_ge8 : 8 ≤ 2 ^ (2 * (m' + 3) - 1) := by
      have h1 : 3 ≤ 2 * (m' + 3) - 1 := by omega
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (2 * (m' + 3) - 1) := Nat.pow_le_pow_right (by decide) h1
    calc 2 * M ^ 2 + M * qMax
        ≤ 2 * B ^ 6 + B ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left 2 hM2_le) hMq_le
      _ ≤ 2 * B ^ 6 + B ^ 6 := Nat.add_le_add_left hB4_le_B6 _
      _ ≤ 4 * B ^ 6 := by omega
      _ ≤ B ^ 2 * B ^ 6 := Nat.mul_le_mul_right (B ^ 6) h4_le_B2
      _ = B ^ 8 := by ring
      _ ≤ B ^ (2 ^ (2 * (m' + 3) - 1)) := Nat.pow_le_pow_right (by omega) hexp_ge8
  | m₁' + 3, m₂' + 3 =>
    dsimp only [omegaUpperBoundAux]
    set C₁ := if m₁' + 3 ≤ sigA + 1 then 1 else m₁' + 3
    set C₂ := if m₂' + 3 ≤ sigA + 1 then 1 else m₂' + 3
    have hC12 : C₁ ≤ C₂ := by dsimp only [C₁, C₂]; split_ifs <;> omega
    have hC1_pos : 1 ≤ C₁ := by dsimp only [C₁]; split_ifs <;> omega
    have hbase_le : (4 * C₁ * A ^ 2 + (g - 1)) / g ≤ (4 * C₂ * A ^ 2 + (g - 1)) / g := by
      apply Nat.div_le_div_right
      have hmul : 4 * C₁ * A ^ 2 ≤ 4 * C₂ * A ^ 2 :=
        Nat.mul_le_mul_right (A ^ 2) (Nat.mul_le_mul_left 4 hC12)
      omega
    have hbase2_pos : 1 ≤ (4 * C₂ * A ^ 2 + (g - 1)) / g := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < g)]
      have hA2 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by omega)
      have hC2_pos : 1 ≤ C₂ := le_trans hC1_pos hC12
      have h4 : 4 ≤ 4 * C₂ * A ^ 2 := by nlinarith
      omega
    have hexp : 2 ^ (2 * (m₁' + 3) - 1) ≤ 2 ^ (2 * (m₂' + 3) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc ((4 * C₁ * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * (m₁' + 3) - 1))
        ≤ ((4 * C₂ * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * (m₁' + 3) - 1)) :=
          Nat.pow_le_pow_left hbase_le _
      _ ≤ ((4 * C₂ * A ^ 2 + (g - 1)) / g) ^ (2 ^ (2 * (m₂' + 3) - 1)) :=
          Nat.pow_le_pow_right hbase2_pos hexp
  | m₁' + 3, 1 => omega
  | m₁' + 3, 2 => omega
  | 2, 1 => omega

/-- Uniform closed form of `omegaUpperBound`: `omegaUpperBound k = 2 ^ (4 ^ k)` for all `k ≥ 1`. -/
lemma omegaUpperBound_eq {k : ℕ} (hk1 : 1 ≤ k) :
    omegaUpperBound k = 2 ^ (4 ^ k) := by
  unfold omegaUpperBound UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore
  cases k with
  | zero => omega
  | succ _ => rfl

/-- Backward-compatible alias for `1 ≤ k ≤ 8`. -/
lemma omegaUpperBound_eq_small {k : ℕ} (hk1 : 1 ≤ k) (_hk8 : k ≤ 8) :
    omegaUpperBound k = 2 ^ (4 ^ k) :=
  omegaUpperBound_eq hk1

lemma omegaUpperBound_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    omegaUpperBound k₁ ≤ omegaUpperBound k₂ := by
  by_cases h10 : k₁ = 0
  · subst h10
    have h0 : omegaUpperBound 0 = 1 := by decide
    rw [h0]
    by_cases h20 : k₂ = 0
    · subst h20; decide
    · rw [omegaUpperBound_eq (by omega)]
      exact Nat.one_le_pow _ _ (by decide)
  · rw [omegaUpperBound_eq (by omega), omegaUpperBound_eq (by omega)]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk)

/-! ### Unitary Prefix Split & Tightened `m = 1` Base Case via `CofactorIdentity` -/

lemma unitary_split_props {N : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors) :
    let T := N.primeFactors \ S
    let A := ∏ p ∈ S, p ^ N.factorization p
    let B := ∏ p ∈ T, p ^ N.factorization p
    N = A * B ∧ Nat.Coprime A B ∧ 0 < A ∧ 0 < B ∧ Odd (sigma A) ∧
      abundancy_index A = ∏ p ∈ S, abundancy_index (p ^ N.factorization p) ∧
      abundancy_index B = ∏ p ∈ T, abundancy_index (p ^ N.factorization p) := by
  intro T A B
  have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
    (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
  have hmul : N = A * B := by
    rw [hN_prod, ← Finset.union_sdiff_of_subset hS, Finset.prod_union disjoint_sdiff]
  have hcop : Nat.Coprime A B :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS hp))
        (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq))).mpr
        (fun heq => (Finset.mem_sdiff.mp (heq ▸ hq)).2 hp)).pow _ _
  have hA_pos : 0 < A := Finset.prod_pos fun p hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos
  have hB_pos : 0 < B := Finset.prod_pos fun p hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).pos
  have hA_sq : ∃ m : ℕ, A = m ^ 2 := by
    refine ⟨∏ p ∈ S, p ^ (N.factorization p / 2), ?_⟩
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    rw [← pow_mul, hk]; congr 1; omega
  have hodd_sigA : Odd (sigma A) :=
    (odd_sigma_iff_square_or_double_square A hA_pos).mpr (Or.inl hA_sq)
  have hab_prod : ∀ U : Finset ℕ, U ⊆ N.primeFactors →
      abundancy_index (∏ p ∈ U, p ^ N.factorization p) =
        ∏ p ∈ U, abundancy_index (p ^ N.factorization p) := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, abundancy_index, sigma]; norm_num
    | @insert p U' hpU ih =>
      rw [Finset.prod_insert hpU, Finset.prod_insert hpU]
      have hcop_p : Nat.Coprime (p ^ N.factorization p) (∏ q ∈ U', q ^ N.factorization q) :=
        Nat.Coprime.prod_right fun q hq =>
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hU (Finset.mem_insert_self p U')))
            (Nat.prime_of_mem_primeFactors (hU (Finset.mem_insert_of_mem hq)))).mpr
            (fun heq => hpU (heq ▸ hq))).pow _ _
      rw [abundancy_index_mul hcop_p, ih (Finset.Subset.trans (Finset.subset_insert p U') hU)]
  exact ⟨hmul, hcop, hA_pos, hB_pos, hodd_sigA, hab_prod S hS, hab_prod T Finset.sdiff_subset⟩

lemma qpn_prime_odd_ge3 {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    Odd p ∧ 3 ≤ p := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp
  have hodd_N := (qpn_is_odd_square h_qpn).1
  rw [hc, Nat.odd_mul] at hodd_N
  obtain ⟨k, hk⟩ := hodd_N.1
  have := hp_prime.two_le
  exact ⟨⟨k, hk⟩, by omega⟩

/-- Tightened base case `m = 1` of the prefix induction: retains
    `p ≤ (2 * A - 1) / (2 * A - sigma A)` before applying `qpn_cofactor_pow_sq_bound`,
    halving the `m = 1` ceiling from `4 * A ^ 2` to
    `2 * A ^ 2 + A * ((2 * A - 1) / (2 * A - sigma A))`. -/
lemma qpn_prefix_base_case {N : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors) (hcard : (N.primeFactors \ S).card = 1) :
    let A := ∏ p ∈ S, p ^ N.factorization p
    N < 2 * A ^ 2 + A * ((2 * A - 1) / (2 * A - sigma A)) := by
  intro A
  set T := N.primeFactors \ S
  set B := ∏ p ∈ T, p ^ N.factorization p
  obtain ⟨hmul, hcop, hA_pos, _, _, _, _⟩ := unitary_split_props h_qpn hS
  change N = A * B at hmul; change Nat.Coprime A B at hcop; change 0 < A at hA_pos
  obtain ⟨p, hpT⟩ := Finset.card_eq_one.mp hcard
  have hp_mem : p ∈ N.primeFactors := Finset.sdiff_subset (hpT ▸ Finset.mem_singleton_self p)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hB_eq : B = p ^ N.factorization p := by dsimp only [B]; rw [hpT, Finset.prod_singleton]
  obtain ⟨a, ha_eq⟩ := qpn_factorization_even h_qpn p
  have h2a_ge2 := qpn_factorization_ge_two h_qpn hp_mem
  have ha_ge1 : 1 ≤ a := by omega
  have h_exact : ExactValuation p (2 * a) N := by rw [← ha_eq]; exact qpn_exact_val h_qpn hp_mem
  have hN_eq : N = p ^ (2 * a) * A := by rw [hmul, hB_eq, ha_eq, Nat.mul_comm]
  have hB_gt1 : 1 < B := by
    rw [hB_eq]
    exact lt_of_lt_of_le hp_prime.one_lt
      (by simpa using Nat.pow_le_pow_right hp_prime.pos (by omega : 1 ≤ _))
  have hsigA_lt := qpn_proper_unitary_sigma_lt_two_mul h_qpn hA_pos hB_gt1 hmul hcop
  have hp_le : p ≤ (2 * A - 1) / (2 * A - sigma A) := by
    have h2_lt : (2 : ℚ) < abundancy_index N := by
      unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
      push_cast; linarith
    have hA_ab_pos : (0 : ℚ) < abundancy_index A :=
      div_pos (by exact_mod_cast one_le_sigma hA_pos) (by exact_mod_cast hA_pos)
    have hmul_lt : (2 : ℚ) < abundancy_index A * ((p : ℚ) / ((p : ℚ) - 1)) := by
      calc (2 : ℚ) < abundancy_index A * abundancy_index B := by
            rw [← abundancy_index_mul hcop, ← hmul]; exact h2_lt
        _ < abundancy_index A * ((p : ℚ) / ((p : ℚ) - 1)) :=
          mul_lt_mul_of_pos_left (hB_eq ▸ abundancy_prime_pow_lt_euler hp_prime _) hA_ab_pos
    unfold abundancy_index at hmul_lt
    have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    have hA_q : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA_pos
    rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hA_q (by linarith))] at hmul_lt
    have hmul_nat : (2 * A - sigma A) * p < 2 * A := by
      have hq : (((2 * A - sigma A) * p : ℕ) : ℚ) < ((2 * A : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hsigA_lt)]
        push_cast; linarith
      exact_mod_cast hq
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * A - sigma A), Nat.mul_comm]
    omega
  have hsq := qpn_cofactor_pow_sq_bound h_qpn hp_prime ha_ge1 h_exact
  have hpow_ge_p : p ≤ p ^ (2 * a) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp_prime.pos (by omega)
  have hpow_pos : 0 < p ^ (2 * a) := Nat.pow_pos hp_prime.pos
  have hsub : p ≤ 2 * p ^ (2 * a) := by omega
  have hsq_z :
      (2 * (p : ℤ) ^ (2 * a) - (p : ℤ)) ^ 2 <
        (p : ℤ) ^ 2 + 8 * ((p : ℤ) ^ (2 * a) * (A : ℤ)) := by
    rw [hN_eq] at hsq
    have h := Int.ofNat_lt.mpr hsq
    push_cast [hsub] at h
    exact h
  have hpow_lt_lin_z : (p : ℤ) ^ (2 * a) < 2 * (A : ℤ) + (p : ℤ) := by
    have hpos_z : (0 : ℤ) < (p : ℤ) ^ (2 * a) := by exact_mod_cast hpow_pos
    nlinarith
  have hpow_lt : p ^ (2 * a) < 2 * A + (2 * A - 1) / (2 * A - sigma A) := by
    have hlin : p ^ (2 * a) < 2 * A + p := by exact_mod_cast hpow_lt_lin_z
    omega
  calc N = A * p ^ (2 * a) := by rw [hN_eq, Nat.mul_comm]
    _ < A * (2 * A + (2 * A - 1) / (2 * A - sigma A)) :=
        Nat.mul_lt_mul_of_pos_left hpow_lt hA_pos
    _ = 2 * A ^ 2 + A * ((2 * A - 1) / (2 * A - sigma A)) := by ring

/-! ### Layer 2 Sylvester Specializations (Target `2`, Upper Bound `3`, Factor `6`) -/

/-- Layer 2 QPN specialization of `partialEuler_ne_even` at target `k = 2`. -/
lemma partialEuler_ne_two {A t : ℕ} (hA : 0 < A) (hoddSig : Odd (sigma A))
    (f : ℕ → ℕ) (hf : ∀ i < t, Odd (f i) ∧ 3 ≤ f i) :
    abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1)) ≠ 2 := by
  simpa only [Nat.cast_ofNat] using partialEuler_ne_even (k := 2) hA even_two hoddSig f hf

/-- Layer 2 QPN specialization of `sylvester_step_of_partialEuler_lt` at target `k = 2`. -/
lemma sylvester_step_of_partialEuler_lt_two {A M t : ℕ} {f : ℕ → ℕ}
    (hA : 0 < A) (hsigA_pos : 0 < sigma A) (hsigA : sigma A < 2 * A) (ht : t < M)
    (hf3 : ∀ i < M, 3 ≤ f i) (hf_mono : ∀ s < M - t, f t + s ≤ f (t + s))
    (hPt : abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1)) < 2)
    (hPM : (2 : ℚ) < abundancy_index A * ∏ i ∈ Finset.range M, ((f i : ℚ) / ((f i : ℚ) - 1))) :
    f t ≤ (2 * M * A) * ∏ i ∈ Finset.range t, f i :=
  sylvester_step_of_partialEuler_lt (k := 2) hA hsigA_pos hsigA ht hf3 hf_mono hPt hPM

/-- Layer 2 QPN specialization of `extract_bounded_factor` at target `k = 2`, factor `D = 6`. -/
lemma extract_bounded_factor_qpn {A M r : ℕ} {f v : ℕ → ℕ}
    (hA : 0 < A) (hr_pos : 1 ≤ r) (hr_le : r ≤ M)
    (hf3 : ∀ i < r, 3 ≤ f i) (hprod_f : ∏ i ∈ Finset.range r, f i ≤ (2 * M * A) ^ (2 ^ M - 1))
    (hprod_lt : ∏ i ∈ Finset.range r, (1 - 1 / ((f i : ℚ) ^ (v i + 1))) <
      1 - 1 / (6 * ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ))) :
    ∃ i < r, (f i) ^ (v i) ≤ 6 * M * A * (2 * M * A) ^ (2 ^ M - 1) :=
  extract_bounded_factor (k := 2) (D := 6) hA (by decide) hr_pos hr_le hf3 hprod_f hprod_lt

/-- Layer 2 QPN specialization of `partialEuler_gap_lower_bound` at target `k = 2`. -/
lemma partialEuler_gap_lower_bound_two {A r : ℕ} {f : ℕ → ℕ} (hA : 0 < A)
    (hf3 : ∀ i < r, 3 ≤ f i)
    (hPr_gt : (2 : ℚ) < abundancy_index A * ∏ i ∈ Finset.range r, ((f i : ℚ) / ((f i : ℚ) - 1))) :
    1 / ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) ≤
      abundancy_index A * ∏ i ∈ Finset.range r, ((f i : ℚ) / ((f i : ℚ) - 1)) - 2 :=
  partialEuler_gap_lower_bound (k := 2) hA hf3 hPr_gt

/-- Layer 2 QPN specialization of `abundancy_gap_product_lt` at target `2`, bound `3`, factor `6`. -/
lemma abundancy_gap_product_lt_two {Pr Af : ℚ} (hPr2 : 2 < Pr) (hPr3 : Pr < 3)
    (hAf_pos : 0 < Af) (hgap : 1 / Af ≤ Pr - 2) {prodVal : ℚ}
    (hupper : Pr * prodVal < (Pr + 2) / 2) :
    prodVal < 1 - 1 / (6 * Af) :=
  abundancy_gap_product_lt (k := 2) (U := 3) (D := 6) (by norm_num) hPr2 hPr3 (by norm_num)
    hAf_pos hgap hupper

end UALBF.QPN.UpperBoundByOmega
