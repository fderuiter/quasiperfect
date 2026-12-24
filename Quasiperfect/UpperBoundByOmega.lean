import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.Kernel.Soundness.Context
import NumberTheory.EulerProduct
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unconditional Effective Upper Bound `N < F(ω(N))` for Quasiperfect Numbers

Pairs the universal `p_i`-adic cofactor identity (`Quasiperfect.CofactorIdentity`,
including `qpn_cofactor_pow_sq_bound` and `qpn_cofactor_pow_lt_sqrt_bound`) with
a gap-preserving Nielsen–Sylvester `(U, V, W)` induction
(`NumberTheory.EulerProduct.Sylvester`) to prove a Nielsen-sharp doubly exponential
unconditional upper bound `N < omegaUpperBound N.primeFactors.card` for every
quasiperfect number `N`:

- `omegaUpperBound k = 2 ^ (4 ^ k)` for `1 ≤ k ≤ 8` (4,933 decimal digits at `k = 7`,
  19,729 decimal digits at `k = 8`),
- `omegaUpperBound k = (4 * k) ^ (2 ^ (2 * k - 1))` for `k ≥ 9`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-! ### Explicit Nielsen-Sharp Doubly Exponential Upper-Bound Function `F(k)` -/

/-- Single Nielsen–Sylvester gap-preserving squaring step `M ↦ C * M ^ 2`. -/
def omegaStepBound (C M : ℕ) : ℕ :=
  C * M ^ 2

/-- Doubly exponential prefix upper bound `F(m, A)` on any quasiperfect number `N` with
    already-fixed unitary prefix product `≤ A` and `m` remaining distinct prime factors. -/
def omegaUpperBoundAux : ℕ → ℕ → ℕ
  | 0, A => A
  | 1, A => 4 * A ^ 2
  | m, A => (4 * m * A ^ 2) ^ (2 ^ (2 * m - 1))

/-- Unconditional Nielsen-sharp doubly exponential effective upper bound `F(ω(N))` on any
    quasiperfect number `N` with `ω(N) = k` distinct prime factors.
    Definitionally equal to the pure-`Init` kernel bound
    `UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore k`. -/
def omegaUpperBound (k : ℕ) : ℕ :=
  UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore k

lemma omegaStepBound_mono_A {C M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    omegaStepBound C M₁ ≤ omegaStepBound C M₂ :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_left hM 2)

lemma omegaUpperBoundAux_mono_A (m : ℕ) {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) :
    omegaUpperBoundAux m A₁ ≤ omegaUpperBoundAux m A₂ := by
  match m with
  | 0 => exact hA
  | 1 => exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hA 2)
  | m' + 2 =>
    dsimp only [omegaUpperBoundAux]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left (4 * (m' + 2)) (Nat.pow_le_pow_left hA 2)) _

lemma omegaUpperBoundAuxCore_eq (m A : ℕ) :
    UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore m A = omegaUpperBoundAux m A := by
  match m with
  | 0 => rfl
  | 1 =>
    simp [UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore, omegaUpperBoundAux, pow_two]
  | m' + 2 =>
    simp [UALBF.QPN.ReflectiveCertCore.omegaUpperBoundAuxCore, omegaUpperBoundAux, pow_two]

lemma omegaUpperBoundAux_mono_m {m₁ m₂ A : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) (hA : 1 ≤ A) :
    omegaUpperBoundAux m₁ A ≤ omegaUpperBoundAux m₂ A := by
  match m₁, m₂ with
  | 0, _ => omega
  | 1, 1 => exact le_rfl
  | 1, m' + 2 =>
    dsimp only [omegaUpperBoundAux]
    have hbase : 4 * A ^ 2 ≤ 4 * (m' + 2) * A ^ 2 := by
      have : 4 ≤ 4 * (m' + 2) := by omega
      exact Nat.mul_le_mul_right (A ^ 2) this
    have hexp : 1 ≤ 2 ^ (2 * (m' + 2) - 1) := Nat.one_le_pow _ 2 (by decide)
    have hpos : 1 ≤ 4 * (m' + 2) * A ^ 2 := by
      have hA2 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by omega)
      nlinarith
    calc 4 * A ^ 2
        ≤ 4 * (m' + 2) * A ^ 2 := hbase
      _ = (4 * (m' + 2) * A ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (m' + 2) * A ^ 2) ^ (2 ^ (2 * (m' + 2) - 1)) :=
          Nat.pow_le_pow_right (by omega) hexp
  | m₁' + 2, m₂' + 2 =>
    dsimp only [omegaUpperBoundAux]
    have hbase : 4 * (m₁' + 2) * A ^ 2 ≤ 4 * (m₂' + 2) * A ^ 2 :=
      Nat.mul_le_mul_right (A ^ 2) (Nat.mul_le_mul_left 4 hm)
    have hexp : 2 ^ (2 * (m₁' + 2) - 1) ≤ 2 ^ (2 * (m₂' + 2) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 4 * (m₁' + 2) * A ^ 2 := by
      have hA2 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by omega)
      nlinarith
    calc (4 * (m₁' + 2) * A ^ 2) ^ (2 ^ (2 * (m₁' + 2) - 1))
        ≤ (4 * (m₂' + 2) * A ^ 2) ^ (2 ^ (2 * (m₁' + 2) - 1)) :=
          Nat.pow_le_pow_left hbase _
      _ ≤ (4 * (m₂' + 2) * A ^ 2) ^ (2 ^ (2 * (m₂' + 2) - 1)) :=
          Nat.pow_le_pow_right (by omega) hexp

lemma omegaUpperBound_eq_small {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    omegaUpperBound k = 2 ^ (4 ^ k) := by
  unfold omegaUpperBound UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore
  have h0 : Nat.beq k 0 = false := by
    cases k with
    | zero => omega
    | succ _ => rfl
  have h8 : Nat.ble k 8 = true := Nat.ble_eq.mpr hk8
  simp [h0, h8]

lemma omegaUpperBound_eq_large {k : ℕ} (hk9 : 9 ≤ k) :
    omegaUpperBound k = (4 * k) ^ (2 ^ (2 * k - 1)) := by
  unfold omegaUpperBound UALBF.QPN.ReflectiveCertCore.omegaUpperBoundCore
  have h0 : Nat.beq k 0 = false := by
    cases k with
    | zero => omega
    | succ _ => rfl
  have h8 : Nat.ble k 8 = false := by
    cases h : Nat.ble k 8
    · rfl
    · have := Nat.ble_eq.mp h; omega
  simp [h0, h8]

lemma omegaUpperBound_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    omegaUpperBound k₁ ≤ omegaUpperBound k₂ := by
  by_cases h10 : k₁ = 0
  · subst h10
    have h0 : omegaUpperBound 0 = 1 := by decide
    rw [h0]
    by_cases h20 : k₂ = 0
    · subst h20; decide
    · by_cases h28 : k₂ ≤ 8
      · rw [omegaUpperBound_eq_small (by omega) h28]
        exact Nat.one_le_pow _ _ (by decide)
      · rw [omegaUpperBound_eq_large (by omega)]
        exact Nat.one_le_pow _ _ (by omega)
  · by_cases h28 : k₂ ≤ 8
    · rw [omegaUpperBound_eq_small (by omega) (le_trans hk h28),
        omegaUpperBound_eq_small (by omega) h28]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk)
    · by_cases h18 : k₁ ≤ 8
      · rw [omegaUpperBound_eq_small (by omega) h18, omegaUpperBound_eq_large (by omega)]
        have hstep1 : 2 ^ (4 ^ k₁) ≤ 2 ^ (4 ^ 8) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h18)
        have hstep2 : 2 ^ (4 ^ 8) ≤ (4 * k₂) ^ (2 ^ (2 * k₂ - 1)) := by
          have hexp : 4 ^ 8 ≤ 2 ^ (2 * k₂ - 1) := by
            have h16 : 4 ^ 8 = 2 ^ 16 := by decide
            rw [h16]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          exact le_trans (Nat.pow_le_pow_right (by decide) hexp)
            (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * k₂) _)
        exact le_trans hstep1 hstep2
      · rw [omegaUpperBound_eq_large (by omega), omegaUpperBound_eq_large (by omega)]
        exact le_trans (Nat.pow_le_pow_left (by omega : 4 * k₁ ≤ 4 * k₂) _)
          (Nat.pow_le_pow_right (by omega : 1 ≤ 4 * k₂)
            (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ### Unitary Prefix Split & Base Case via `CofactorIdentity` -/

private lemma unitary_split_props {N : ℕ} (h_qpn : IsQuasiperfect N)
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

private lemma qpn_prime_odd_ge3 {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    Odd p ∧ 3 ≤ p := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp
  have hodd_N := (qpn_is_odd_square h_qpn).1
  rw [hc, Nat.odd_mul] at hodd_N
  obtain ⟨k, hk⟩ := hodd_N.1
  have := hp_prime.two_le
  exact ⟨⟨k, hk⟩, by omega⟩

/-- Base case `m = 1` of the prefix induction: closes directly via
    `qpn_cofactor_pow_sq_bound` (`Quasiperfect.CofactorIdentity`). -/
private lemma qpn_prefix_base_case {N : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors) (hcard : (N.primeFactors \ S).card = 1) :
    N < 4 * (∏ p ∈ S, p ^ N.factorization p) ^ 2 := by
  set T := N.primeFactors \ S
  set A := ∏ p ∈ S, p ^ N.factorization p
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
  have hp_le : p ≤ 2 * A := by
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
    have hsig_le : (sigma A : ℚ) + 1 ≤ 2 * (A : ℚ) := by
      have : sigma A + 1 ≤ 2 * A := hsigA_lt; exact_mod_cast this
    have : (p : ℚ) < 2 * (A : ℚ) + 1 := by nlinarith
    have hnat : p < 2 * A + 1 := by exact_mod_cast this
    omega
  -- Apply `qpn_cofactor_pow_sq_bound` directly to bound `p^(2a)` from `N = p^(2a) * A`.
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
  have hpow_lt : p ^ (2 * a) < 4 * A := by
    have hlin : p ^ (2 * a) < 2 * A + p := by exact_mod_cast hpow_lt_lin_z
    omega
  calc N = A * p ^ (2 * a) := by rw [hN_eq, Nat.mul_comm]
    _ < A * (4 * A) := Nat.mul_lt_mul_of_pos_left hpow_lt hA_pos
    _ = 4 * A ^ 2 := by ring

/-! ### Core Gap-Preserving `(U, V, W)` Nielsen–Sylvester Induction -/

private lemma finset_abundancy_euler_eq {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) :
    abundancy_index (∏ p ∈ U ∪ V, p ^ N.factorization p) =
      (((sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ) /
        (((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1) : ℕ) : ℚ)) *
        ∏ p ∈ V, (1 - 1 / ((p : ℚ) ^ (N.factorization p + 1))) := by
  set A := ∏ p ∈ U, p ^ N.factorization p
  obtain ⟨_, _, _, _, _, habU, _⟩ := unitary_split_props h_qpn hU
  obtain ⟨_, _, _, _, _, habUV, _⟩ := unitary_split_props h_qpn (Finset.union_subset hU hV)
  have hden_eq :
      (((sigma A * ∏ p ∈ V, p : ℕ) : ℚ) / ((A * ∏ p ∈ V, (p - 1) : ℕ) : ℚ)) =
        abundancy_index A * ∏ p ∈ V, ((p : ℚ) / ((p : ℚ) - 1)) := by
    unfold abundancy_index
    rw [Finset.prod_div_distrib, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_prod (f := fun p => p), Nat.cast_prod (f := fun p => p - 1)]
    have hpred : ∏ p ∈ V, ((p : ℚ) - 1) = ∏ p ∈ V, ((p - 1 : ℕ) : ℚ) :=
      Finset.prod_congr rfl fun p hp => by
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (hV hp)).one_le
        rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hpred]
    ring
  rw [habUV, Finset.prod_union hdisj, ← habU, hden_eq, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  exact abundancy_prime_pow_eq (Nat.prime_of_mem_primeFactors (hV hp)) _

private lemma odd_prod_of_mem {N : ℕ} (h_qpn : IsQuasiperfect N)
    {V : Finset ℕ} (hV : V ⊆ N.primeFactors) :
    Odd (∏ p ∈ V, p) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Odd.mul (qpn_prime_odd_ge3 h_qpn (hV (Finset.mem_insert_self a s))).1
      (ih (Finset.Subset.trans (Finset.subset_insert a s) hV))

private lemma self_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

private lemma prod_one_sub_inv_le_one {N : ℕ} (h_qpn : IsQuasiperfect N)
    {V : Finset ℕ} (hV : V ⊆ N.primeFactors) :
    ∏ p ∈ V, (1 - 1 / ((p : ℚ) ^ (N.factorization p + 1))) ≤ 1 := by
  refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
  · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (qpn_prime_odd_ge3 h_qpn (hV hp)).2
    have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) := one_le_pow₀ (by linarith)
    have : 1 / ((p : ℚ) ^ (N.factorization p + 1)) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
    linarith
  · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (qpn_prime_odd_ge3 h_qpn (hV hp)).2
    have : (0 : ℚ) < 1 / ((p : ℚ) ^ (N.factorization p + 1)) := by positivity
    linarith

/-- Helper: if `W = ∅`, then `2 * den < num`. -/
private lemma two_den_lt_num_of_W_empty {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) (hw0 : (N.primeFactors \ (U ∪ V)).card = 0) :
    2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p := by
  set A := ∏ p ∈ U, p ^ N.factorization p
  set num := sigma A * ∏ p ∈ V, p
  set den := A * ∏ p ∈ V, (p - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hQ_pos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den :=
    Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega)
  have hUV_eq : U ∪ V = N.primeFactors := by
    have hsub := Finset.union_subset hU hV
    exact Finset.eq_of_subset_of_card_le hsub (by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega)
  have hD_eq : ∏ p ∈ U ∪ V, p ^ N.factorization p = N := by
    rw [hUV_eq]; exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
  have hD_ab := finset_abundancy_euler_eq h_qpn hU hV hdisj
  rw [hD_eq] at hD_ab
  have h2_lt_N : (2 : ℚ) < abundancy_index N := by
    unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
    push_cast; linarith
  have hprod_le1 := prod_one_sub_inv_le_one h_qpn hV
  have hX_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) :=
    div_pos (by exact_mod_cast hnum_pos) (by exact_mod_cast hden_pos)
  have h2_lt_X : (2 : ℚ) < (num : ℚ) / (den : ℚ) := by
    have : abundancy_index N ≤ (num : ℚ) / (den : ℚ) := by rw [hD_ab]; nlinarith
    linarith
  rw [lt_div_iff₀ (by exact_mod_cast hden_pos)] at h2_lt_X
  exact_mod_cast h2_lt_X

/-- Helper: if `V = ∅` and `W ≠ ∅`, then `num < 2 * den`. -/
private lemma num_lt_two_den_of_V_empty {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U : Finset ℕ} (hU : U ⊆ N.primeFactors) (hw_pos : 1 ≤ (N.primeFactors \ U).card) :
    sigma (∏ p ∈ U, p ^ N.factorization p) < 2 * (∏ p ∈ U, p ^ N.factorization p) := by
  obtain ⟨hmulU, hcopU, hA_pos, hB_pos, _, _, _⟩ := unitary_split_props h_qpn hU
  obtain ⟨q, hqU⟩ := Finset.card_pos.mp hw_pos
  have hq_mem := Finset.sdiff_subset hqU
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_v := qpn_factorization_ge_two h_qpn hq_mem
  have hB_gt1 : 1 < ∏ r ∈ N.primeFactors \ U, r ^ N.factorization r :=
    lt_of_lt_of_le (lt_of_lt_of_le hq_prime.one_lt
      (by simpa using Nat.pow_le_pow_right hq_prime.pos (by omega : 1 ≤ _)))
      (Nat.le_of_dvd hB_pos (Finset.dvd_prod_of_mem _ hqU))
  exact qpn_proper_unitary_sigma_lt_two_mul h_qpn hA_pos hB_gt1 hmulU hcopU

/-- Base case `w + v = 1` of the `(U, V, W)` induction. -/
private lemma qpn_uv_base {N C : ℕ} (h_qpn : IsQuasiperfect N) (hC : 1 ≤ C)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) (hwv1 : (N.primeFactors \ (U ∪ V)).card + V.card = 1) :
    let W := N.primeFactors \ (U ∪ V)
    let A := ∏ p ∈ U, p ^ N.factorization p
    let num := sigma A * ∏ p ∈ V, p
    let den := A * ∏ p ∈ V, (p - 1)
    (num < 2 * den →
      (N : ℚ) < ((C : ℚ) * (((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ))) ^
        (2 ^ (2 * W.card + V.card - 1))) ∧
    (2 * den < num →
      (N : ℚ) < ((C : ℚ) * (num : ℚ)) ^ (2 ^ (2 * W.card + V.card))) := by
  intro W A num den
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hC_q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have hcardU : (N.primeFactors \ U).card = 1 := by
    have hEq : N.primeFactors \ U = W ∪ V := by
      ext p; simp only [W, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hpN, hpU⟩
        by_cases hpV : p ∈ V
        · exact Or.inr hpV
        · exact Or.inl ⟨hpN, fun h => h.elim hpU hpV⟩
      · intro h
        rcases h with ⟨hpN, hpUV⟩ | hpV
        · exact ⟨hpN, fun hpU => hpUV (Or.inl hpU)⟩
        · exact ⟨hV hpV, fun hpU => (Finset.disjoint_left.mp hdisj) hpU hpV⟩
    have hWV_disj : Disjoint W V :=
      (Disjoint.mono_left Finset.subset_union_right disjoint_sdiff).symm
    rw [hEq, Finset.card_union_of_disjoint hWV_disj]
    exact hwv1
  have hbase_q : (N : ℚ) < 4 * (A : ℚ) ^ 2 := by
    exact_mod_cast qpn_prefix_base_case h_qpn hU hcardU
  have hwv1' : W.card + V.card = 1 := hwv1
  constructor
  · intro hlt
    have hw1 : W.card = 1 ∧ V.card = 0 := by
      by_cases hv0 : V.card = 0
      · exact ⟨by omega, hv0⟩
      · exfalso
        have hcontra : 2 * den < num :=
          two_den_lt_num_of_W_empty h_qpn hU hV hdisj (by change W.card = 0; omega)
        omega
    have hV_emp : V = ∅ := Finset.card_eq_zero.mp hw1.2
    have hden_eq_A : den = A := by dsimp only [den]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hnum_eq_sig : num = sigma A := by dsimp only [num]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hg_le_A : 2 * den - num ≤ A := by have := self_le_sigma hA_pos; omega
    have hg_pos : (0 : ℚ) < ((2 * den - num : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * den - num)
    have hM_ge : 4 * (A : ℚ) ≤ ((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ) := by
      rw [le_div_iff₀ hg_pos]
      have h1 : ((2 * den - num : ℕ) : ℚ) ≤ (A : ℚ) := by exact_mod_cast hg_le_A
      have h2 : ((2 * den : ℕ) : ℚ) = 2 * (A : ℚ) := by rw [hden_eq_A]; push_cast; ring
      rw [h2]; nlinarith
    rw [hw1.1, hw1.2]; norm_num
    have hA_q : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA_pos
    have hCM_ge : 4 * (A : ℚ) ≤
        (C : ℚ) * (((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ)) := by nlinarith
    have hsq : (4 * (A : ℚ)) ^ 2 ≤
        ((C : ℚ) * (((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ))) ^ 2 := by nlinarith
    have h2den : ((2 * den : ℕ) : ℚ) = 2 * (den : ℚ) := by push_cast; ring
    rw [h2den] at hsq
    nlinarith
  · intro hgt
    have hv1 : W.card = 0 ∧ V.card = 1 := by
      by_cases hw0 : W.card = 0
      · exact ⟨hw0, by omega⟩
      · exfalso
        have hV_emp : V = ∅ := Finset.card_eq_zero.mp (by omega)
        have hden_eq_A : den = A := by dsimp only [den]; rw [hV_emp, Finset.prod_empty, mul_one]
        have hnum_eq_sig : num = sigma A := by dsimp only [num]; rw [hV_emp, Finset.prod_empty, mul_one]
        have hcontra : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hU (by omega)
        omega
    obtain ⟨p, hpV⟩ := Finset.card_eq_one.mp hv1.2
    have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn (hV (hpV ▸ Finset.mem_singleton_self p))).2
    have hnum_ge : 3 * A ≤ num := by
      dsimp only [num]; rw [hpV, Finset.prod_singleton, Nat.mul_comm 3 A]
      exact Nat.mul_le_mul (self_le_sigma hA_pos) hp3
    rw [hv1.1, hv1.2]; norm_num
    have hnum_q : 3 * (A : ℚ) ≤ (num : ℚ) := by exact_mod_cast hnum_ge
    have hA_q : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA_pos
    have hCnum_ge : 3 * (A : ℚ) ≤ (C : ℚ) * (num : ℚ) := by nlinarith
    nlinarith

/-- Helper: tail Euler-product bound `(2 * den - num) * (p - 1) < w * num` for `p = min(W)`. -/
private lemma uv_tail_min_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V)
    (hw_pos : 1 ≤ (N.primeFactors \ (U ∪ V)).card)
    (hlt : sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p <
      2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1))) :
    let W := N.primeFactors \ (U ∪ V)
    let L := W.sort (· ≤ ·)
    let p := L[0]'(by dsimp only [L, W]; rw [Finset.length_sort]; omega)
    (2 * ((∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, (q - 1)) -
      sigma (∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, q) * (p - 1) <
      W.card * (sigma (∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, q) := by
  intro W L p
  set A := ∏ q ∈ U, q ^ N.factorization q
  set num := sigma A * ∏ q ∈ V, q
  set den := A * ∏ q ∈ V, (q - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hW_sub : W ⊆ N.primeFactors := Finset.sdiff_subset
  have hQ_pos : 0 < ∏ q ∈ V, q :=
    Finset.prod_pos fun q hq => by have := (qpn_prime_odd_ge3 h_qpn (hV hq)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den :=
    Nat.mul_pos hA_pos (Finset.prod_pos fun q hq => by have := (qpn_prime_odd_ge3 h_qpn (hV hq)).2; omega)
  have hL_len : L.length = W.card := Finset.length_sort (· ≤ ·)
  have hw_pos' : 1 ≤ W.card := hw_pos
  have hpW : p ∈ W := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by rw [hL_len]; omega))
  have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn (hW_sub hpW)).2
  have hW_prod_gt : (2 : ℚ) / ((num : ℚ) / (den : ℚ)) < ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) := by
    have hX_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) :=
      div_pos (by exact_mod_cast hnum_pos) (by exact_mod_cast hden_pos)
    rw [div_lt_iff₀ hX_pos]
    have h2_lt_N : (2 : ℚ) < abundancy_index N := by
      unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
      push_cast; linarith
    obtain ⟨_, _, _, _, _, habFull, _⟩ := unitary_split_props h_qpn (Finset.Subset.refl N.primeFactors)
    have hN_eq : N = ∏ q ∈ N.primeFactors, q ^ N.factorization q :=
      (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
    have hUV_sub : U ∪ V ⊆ N.primeFactors := Finset.union_subset hU hV
    have hsplit_ab :
        abundancy_index N =
          abundancy_index (∏ q ∈ U ∪ V, q ^ N.factorization q) *
            ∏ q ∈ W, abundancy_index (q ^ N.factorization q) := by
      obtain ⟨_, _, _, _, _, habUV, _⟩ := unitary_split_props h_qpn hUV_sub
      conv_lhs => rw [hN_eq]
      rw [habFull, ← Finset.union_sdiff_of_subset hUV_sub, Finset.prod_union disjoint_sdiff, ← habUV]
    have hN_ab_lt :
        abundancy_index N < ((num : ℚ) / (den : ℚ)) * ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) := by
      rw [hsplit_ab, finset_abundancy_euler_eq h_qpn hU hV hdisj, mul_assoc]
      have h1 := prod_one_sub_inv_le_one h_qpn hV
      have h2 : ∏ q ∈ W, abundancy_index (q ^ N.factorization q) <
          ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) :=
        Finset.prod_lt_prod_of_nonempty
          (fun q hq => abundancy_prime_pow_pos (Nat.prime_of_mem_primeFactors (hW_sub hq)) _)
          (fun q hq => abundancy_prime_pow_lt_euler (Nat.prime_of_mem_primeFactors (hW_sub hq)) _)
          ⟨p, hpW⟩
      have hW_ab_pos : (0 : ℚ) < ∏ q ∈ W, abundancy_index (q ^ N.factorization q) :=
        Finset.prod_pos fun q hq =>
          abundancy_prime_pow_pos (Nat.prime_of_mem_primeFactors (hW_sub hq)) _
      have hmul_lt :
          (∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1)))) *
              (∏ q ∈ W, abundancy_index (q ^ N.factorization q)) <
            ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) := by nlinarith
      exact mul_lt_mul_of_pos_left hmul_lt hX_pos
    linarith
  have hW_prod_le : ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) ≤ 1 + (W.card : ℚ) / ((p : ℚ) - 1) := by
    rw [prod_finset_eq_prod_range_sort W]
    have hle :
        ∏ s ∈ Finset.range L.length, (((L.getD s 0 : ℕ) : ℚ) / (((L.getD s 0 : ℕ) : ℚ) - 1)) ≤
          ∏ s ∈ Finset.range L.length, (((p + s : ℕ) : ℚ) / (((p + s : ℕ) : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun s hs => ?_) (fun s hs => ?_)
      · have hs_lt := Finset.mem_range.mp hs
        have hget : L.getD s 0 = L[s]'hs_lt := by simp [List.getD, List.getElem?_eq_getElem hs_lt]
        rw [hget]
        have h3 : (3 : ℚ) ≤ (L[s] : ℚ) := by
          exact_mod_cast (qpn_prime_odd_ge3 h_qpn (hW_sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hs_lt)))).2
        exact le_of_lt (div_pos (by linarith) (by linarith))
      · have hs_lt := Finset.mem_range.mp hs
        have hget : L.getD s 0 = L[s]'hs_lt := by simp [List.getD, List.getElem?_eq_getElem hs_lt]
        rw [hget]
        have hstep := sorted_getElem_add_le (Finset.pairwise_sort W (· ≤ ·))
          (Finset.sort_nodup W (· ≤ ·)) (Nat.zero_le s) hs_lt
        simp only [Nat.sub_zero] at hstep
        exact euler_factor_le_of_le (by omega) hstep
    rw [telescoping_euler_prod p L.length (by omega)] at hle
    have hp_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    have heq : (((p + L.length : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) = 1 + (W.card : ℚ) / ((p : ℚ) - 1) := by
      rw [hL_len]; push_cast; field_simp [show (p : ℚ) - 1 ≠ 0 by linarith]; ring
    exact heq ▸ hle
  have hcmp : (2 : ℚ) / ((num : ℚ) / (den : ℚ)) < 1 + (W.card : ℚ) / ((p : ℚ) - 1) :=
    lt_of_lt_of_le hW_prod_gt hW_prod_le
  have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
  have hp_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have hsub_q : (2 : ℚ) / ((num : ℚ) / (den : ℚ)) - 1 =
      ((2 * den - num : ℕ) : ℚ) / (num : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hlt)]
    have h2den : ((2 * den : ℕ) : ℚ) = 2 * (den : ℚ) := by push_cast; ring
    rw [h2den]
    field_simp [ne_of_gt hnum_q, ne_of_gt hden_q]
  have hdiv_lt : ((2 * den - num : ℕ) : ℚ) / (num : ℚ) < (W.card : ℚ) / ((p : ℚ) - 1) := by
    linarith
  rw [div_lt_div_iff₀ hnum_q (by linarith)] at hdiv_lt
  have hq_nat : (((2 * den - num) * (p - 1) : ℕ) : ℚ) < ((W.card * num : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_mul]
    exact hdiv_lt
  exact_mod_cast hq_nat

/-- Helper: when `2 * den < num`, extracts `p ∈ V` with `2 * p^(v_p) < num * (p - 1)`. -/
private lemma uv_extract_gt {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) (hv_pos : 1 ≤ V.card)
    (hgt : 2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p) :
    ∃ p ∈ V, 2 * p ^ N.factorization p <
      (sigma (∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, q) * (p - 1) := by
  set W := N.primeFactors \ (U ∪ V)
  set A := ∏ q ∈ U, q ^ N.factorization q
  set num := sigma A * ∏ q ∈ V, q
  set den := A * ∏ q ∈ V, (q - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hV_odd : ∀ p ∈ V, Odd p ∧ 3 ≤ p := fun p hp => qpn_prime_odd_ge3 h_qpn (hV hp)
  have hQ_pos : 0 < ∏ q ∈ V, q := Finset.prod_pos fun q hq => by have := (hV_odd q hq).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den := Nat.mul_pos hA_pos (Finset.prod_pos fun q hq => by have := (hV_odd q hq).2; omega)
  have hD_ab := finset_abundancy_euler_eq h_qpn hU hV hdisj
  have hX_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) :=
    div_pos (by exact_mod_cast hnum_pos) (by exact_mod_cast hden_pos)
  have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
  have hgap1 : (1 : ℚ) ≤ (num : ℚ) - 2 * (den : ℚ) := by
    have : ((2 * den + 1 : ℕ) : ℚ) ≤ (num : ℚ) := by exact_mod_cast (by omega : 2 * den + 1 ≤ num)
    push_cast at this; linarith
  have hprod_lt :
      ∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1))) < 1 - (2 : ℚ) / (3 * (num : ℚ)) := by
    by_cases hw0 : W.card = 0
    · have hUV_eq : U ∪ V = N.primeFactors := by
        have hsub := Finset.union_subset hU hV
        have hw0' : (N.primeFactors \ (U ∪ V)).card = 0 := hw0
        exact Finset.eq_of_subset_of_card_le hsub (by
          have := Finset.card_sdiff_add_card_eq_card hsub; omega)
      have hD_eq : ∏ q ∈ U ∪ V, q ^ N.factorization q = N := by
        rw [hUV_eq]; exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
      have hN_eq_UV : N = A * ∏ q ∈ V, q ^ N.factorization q := by
        conv_lhs => rw [← hD_eq]
        exact Finset.prod_union hdisj
      obtain ⟨q0, hq0V⟩ := Finset.card_pos.mp hv_pos
      have h3den_lt_N : 3 * den < N := by
        have hprod_ge : 3 * ∏ q ∈ V, (q - 1) < ∏ q ∈ V, q ^ N.factorization q := by
          have hq0_lt : 3 * (q0 - 1) < q0 ^ N.factorization q0 := by
            have hq0_3 := (hV_odd q0 hq0V).2
            have hq0_v := qpn_factorization_ge_two h_qpn (hV hq0V)
            have hsq : q0 ^ 2 ≤ q0 ^ N.factorization q0 := Nat.pow_le_pow_right (by omega) hq0_v
            have hsub : 3 * (q0 - 1) + 3 = 3 * q0 := by omega
            nlinarith
          have hrest_le : ∏ q ∈ V.erase q0, (q - 1) ≤ ∏ q ∈ V.erase q0, q ^ N.factorization q := by
            refine Finset.prod_le_prod' fun q hq => ?_
            have hq_mem := hV (Finset.mem_of_mem_erase hq)
            have hq3 := (hV_odd q (Finset.mem_of_mem_erase hq)).2
            have hqv := qpn_factorization_ge_two h_qpn hq_mem
            calc q - 1 ≤ q := Nat.sub_le q 1
              _ = q ^ 1 := (pow_one q).symm
              _ ≤ q ^ N.factorization q := Nat.pow_le_pow_right (by omega) (by omega)
          have hrest_pos : 0 < ∏ q ∈ V.erase q0, q ^ N.factorization q :=
            Finset.prod_pos fun q hq =>
              Nat.pow_pos (Nat.prime_of_mem_primeFactors (hV (Finset.mem_of_mem_erase hq))).pos
          rw [← Finset.mul_prod_erase V _ hq0V, ← Finset.mul_prod_erase V _ hq0V]
          calc 3 * ((q0 - 1) * ∏ q ∈ V.erase q0, (q - 1))
              = (3 * (q0 - 1)) * ∏ q ∈ V.erase q0, (q - 1) := by ring
            _ ≤ (3 * (q0 - 1)) * ∏ q ∈ V.erase q0, q ^ N.factorization q := Nat.mul_le_mul_left _ hrest_le
            _ < q0 ^ N.factorization q0 * ∏ q ∈ V.erase q0, q ^ N.factorization q :=
                Nat.mul_lt_mul_of_pos_right hq0_lt hrest_pos
        rw [hN_eq_UV]
        calc 3 * den = A * (3 * ∏ q ∈ V, (q - 1)) := by dsimp only [den]; ring
          _ < A * ∏ q ∈ V, q ^ N.factorization q := Nat.mul_lt_mul_of_pos_left hprod_ge hA_pos
      have hD_ab_eq : abundancy_index (∏ q ∈ U ∪ V, q ^ N.factorization q) = 2 + 1 / (N : ℚ) := by
        rw [hD_eq]; unfold abundancy_index; rw [h_qpn.2]
        have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h_qpn.1.ne'
        push_cast; field_simp [hN_ne]
      have hden_div_N : (den : ℚ) / (N : ℚ) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by exact_mod_cast h_qpn.1) (by norm_num)]
        have : ((3 * den : ℕ) : ℚ) < (N : ℚ) := by exact_mod_cast h3den_lt_N
        push_cast at this; linarith
      have hprod_eq :
          ∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1))) =
            (2 + 1 / (N : ℚ)) / ((num : ℚ) / (den : ℚ)) := by
        rw [eq_div_iff (ne_of_gt hX_pos), mul_comm, ← hD_ab, hD_ab_eq]
      rw [hprod_eq]
      have h1 : (2 + 1 / (N : ℚ)) / ((num : ℚ) / (den : ℚ)) =
          (2 * (den : ℚ) + (den : ℚ) / (N : ℚ)) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q, ne_of_gt hden_q,
          show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr h_qpn.1.ne']
      have h2 : 1 - (2 : ℚ) / (3 * (num : ℚ)) = ((num : ℚ) - 2 / 3) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q]
      rw [h1, h2, div_lt_div_iff_of_pos_right hnum_q]; linarith
    · obtain ⟨q, hqW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      obtain ⟨hmulD, hcopD, hD_pos, hE_pos, _, _, _⟩ :=
        unitary_split_props h_qpn (Finset.union_subset hU hV)
      have hq_prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hqW)
      have hq_v := qpn_factorization_ge_two h_qpn (Finset.sdiff_subset hqW)
      have hE_gt1 : 1 < ∏ r ∈ W, r ^ N.factorization r :=
        lt_of_lt_of_le (lt_of_lt_of_le hq_prime.one_lt
          (by simpa using Nat.pow_le_pow_right hq_prime.pos (by omega : 1 ≤ _)))
          (Nat.le_of_dvd hE_pos (Finset.dvd_prod_of_mem _ hqW))
      have hD_ab_lt : abundancy_index (∏ r ∈ U ∪ V, r ^ N.factorization r) < 2 := by
        unfold abundancy_index; rw [div_lt_iff₀ (by exact_mod_cast hD_pos)]
        exact_mod_cast qpn_proper_unitary_sigma_lt_two_mul h_qpn hD_pos hE_gt1 hmulD hcopD
      have hprod_lt2 :
          ∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1))) <
            2 / ((num : ℚ) / (den : ℚ)) := by
        rw [lt_div_iff₀ hX_pos, mul_comm, ← hD_ab]; exact hD_ab_lt
      have h2_eq : 2 / ((num : ℚ) / (den : ℚ)) = (2 * (den : ℚ)) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q, ne_of_gt hden_q]
      have h3_eq : 1 - (2 : ℚ) / (3 * (num : ℚ)) = ((num : ℚ) - 2 / 3) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q]
      rw [h2_eq] at hprod_lt2; rw [h3_eq]
      have hle : (2 * (den : ℚ)) / (num : ℚ) ≤ ((num : ℚ) - 2 / 3) / (num : ℚ) := by
        rw [div_le_div_iff_of_pos_right hnum_q]; linarith
      linarith
  exact extract_weighted_cofactor_pow hnum_pos hV_odd hprod_lt

/-- Pure-arithmetic helper for Subcase 1a (`X < 2, X' < 2`) of the `(U, V, W)` induction. -/
private lemma uv_subcase1a_step {C w num b g p b' g' : ℕ}
    (hC : 1 ≤ C) (hw_pos : 1 ≤ w) (hnum_pos : 0 < num) (hb_ge : num + 1 ≤ b)
    (hg_pos : 1 ≤ g) (hg'_pos : 1 ≤ g')
    (hscale : w ≤ num + 1 ∨ w ≤ C)
    (htail : g * (p - 1) < w * num)
    (hb'_eq : b' = b * (p - 1))
    (hgp_eq : g * (p - 1) = num + g') :
    (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ 2 := by
  have hg'_lt_wnum : g' < w * num := by omega
  have hgap_step : (num + g') ^ 2 ≤ C * g' * b ^ 2 := by
    rcases hscale with hs | hs
    · have hg'_le : g' ≤ num ^ 2 := by
        have h1 : g' < (w - 1) * num := by
          have hw_eq : w = (w - 1) + 1 := by omega
          nlinarith
        have h2 : (w - 1) * num ≤ num * num := Nat.mul_le_mul_right num (by omega)
        nlinarith
      exact sylvester_gap_step_le (w := w) hnum_pos hb_ge hg'_pos hC (Or.inl hg'_le)
    · exact sylvester_gap_step_le hnum_pos hb_ge hg'_pos hC (Or.inr ⟨hw_pos, hs, hg'_lt_wnum⟩)
  have hg_q : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg_pos
  have hg'_q : (0 : ℚ) < (g' : ℚ) := by exact_mod_cast hg'_pos
  have hstep_q : ((num + g' : ℕ) : ℚ) ^ 2 ≤ (C : ℚ) * (g' : ℚ) * (b : ℚ) ^ 2 := by
    exact_mod_cast hgap_step
  have hb'_g : (g : ℚ) * (b' : ℚ) = (b : ℚ) * ((num + g' : ℕ) : ℚ) := by
    have : g * b' = b * (num + g') := by rw [hb'_eq, ← hgp_eq]; ring
    exact_mod_cast this
  rw [mul_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ hg'_q (pow_pos hg_q 2)]
  have h1 : (C : ℚ) * (b' : ℚ) ^ 2 * (g : ℚ) ^ 2 = (C : ℚ) * ((g : ℚ) * (b' : ℚ)) ^ 2 := by ring
  have h2 : (C : ℚ) * ((b : ℚ) * ((num + g' : ℕ) : ℚ)) ^ 2 =
      (C : ℚ) * (b : ℚ) ^ 2 * ((num + g' : ℕ) : ℚ) ^ 2 := by ring
  rw [h1, hb'_g, h2]
  have h3 : (C : ℚ) * (b : ℚ) ^ 2 * ((num + g' : ℕ) : ℚ) ^ 2 ≤
      (C : ℚ) * (b : ℚ) ^ 2 * ((C : ℚ) * (g' : ℚ) * (b : ℚ) ^ 2) :=
    mul_le_mul_of_nonneg_left hstep_q (by positivity)
  linarith

/-- Pure-arithmetic helper for Subcase 1b (`X < 2, X' > 2`) of the `(U, V, W)` induction. -/
private lemma uv_subcase1b_step {C num b g p num' : ℕ}
    (hlt : num < b) (hp1 : 1 ≤ p) (hg_eq : g = b - num) (hnum'_eq : num' = num * p)
    (h1 : b * (p - 1) < num * p) :
    (C : ℚ) * (num' : ℚ) ≤ (C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ)) := by
  have hg_pos : 1 ≤ g := by omega
  have hgp_lt_b : g * p < b := by
    rw [hg_eq]
    zify [hp1, le_of_lt hlt] at h1 ⊢
    nlinarith
  have hg_num'_lt : g * num' < b ^ 2 := by
    rw [hnum'_eq]
    calc g * (num * p) = num * (g * p) := by ring
      _ < b * b := Nat.mul_lt_mul_of_lt_of_lt hlt hgp_lt_b
      _ = b ^ 2 := by ring
  have hg_q : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg_pos
  have hlt_q : (num' : ℚ) < (b : ℚ) ^ 2 / (g : ℚ) := by
    rw [lt_div_iff₀ hg_q]
    have : ((g * num' : ℕ) : ℚ) < ((b ^ 2 : ℕ) : ℚ) := by exact_mod_cast hg_num'_lt
    push_cast at this; linarith
  exact mul_le_mul_of_nonneg_left (le_of_lt hlt_q) (by positivity)

/-- Pure-arithmetic helper for Subcase 2b (`X > 2, X' < 2`) of the `(U, V, W)` induction. -/
private lemma uv_subcase2b_step {C num b' g' : ℕ}
    (hC : 1 ≤ C) (hg'_pos : 1 ≤ g') (hb'_lt : b' < num ^ 2) :
    (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * (num : ℚ)) ^ 4 := by
  have hC_q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have hg'_q : (1 : ℚ) ≤ (g' : ℚ) := by exact_mod_cast hg'_pos
  have hb'_q : (b' : ℚ) < (num : ℚ) ^ 2 := by exact_mod_cast hb'_lt
  have h1 : (b' : ℚ) ^ 2 / (g' : ℚ) ≤ (b' : ℚ) ^ 2 := div_le_self (by positivity) hg'_q
  have h2 : (b' : ℚ) ^ 2 ≤ ((num : ℚ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_of_lt hb'_q) 2
  have h3 : (C : ℚ) ≤ (C : ℚ) ^ 4 := by
    calc (C : ℚ) = (C : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (C : ℚ) ^ 4 := pow_le_pow_right₀ hC_q (by decide)
  calc (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ))
      ≤ (C : ℚ) * (b' : ℚ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (C : ℚ) * ((num : ℚ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (C : ℚ) * (num : ℚ) ^ 4 := by ring
    _ ≤ (C : ℚ) ^ 4 * (num : ℚ) ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = ((C : ℚ) * (num : ℚ)) ^ 4 := by ring

/-- Pure-arithmetic helper for Subcase 2a (`X > 2, X' > 2`) of the `(U, V, W)` induction. -/
private lemma uv_subcase2a_step {C num num' : ℕ}
    (hC : 1 ≤ C) (hnum'_le : num' ≤ num ^ 2) :
    (C : ℚ) * (num' : ℚ) ≤ ((C : ℚ) * (num : ℚ)) ^ 2 := by
  have hC_q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have h1 : (num' : ℚ) ≤ (num : ℚ) ^ 2 := by exact_mod_cast hnum'_le
  have h2 : (C : ℚ) ≤ (C : ℚ) ^ 2 := by nlinarith
  calc (C : ℚ) * (num' : ℚ)
      ≤ (C : ℚ) * (num : ℚ) ^ 2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg C)
    _ ≤ (C : ℚ) ^ 2 * (num : ℚ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = ((C : ℚ) * (num : ℚ)) ^ 2 := by ring

/-- Statement of the gap-preserving `(U, V, W)` bound for a given `(U, V)` partition. -/
private def uvBoundProp (N C : ℕ) (U V : Finset ℕ) : Prop :=
  (sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p <
      2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) →
    (N : ℚ) <
      ((C : ℚ) *
        (((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) : ℕ) : ℚ) ^ 2 /
          ((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) -
            sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ))) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card - 1))) ∧
  (2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p →
    (N : ℚ) <
      ((C : ℚ) * ((sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ)) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card)))

/-- Case 1 (`num < 2 * den`, moving `p = min(W)` from `W` to `V`) of the `(U, V, W)` induction. -/
private lemma qpn_uv_case1 {N C : ℕ} (h_qpn : IsQuasiperfect N) (hC : 1 ≤ C)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors) (hdisj : Disjoint U V)
    (hwv : 1 ≤ (N.primeFactors \ (U ∪ V)).card + V.card)
    (hscale : (N.primeFactors \ (U ∪ V)).card ≤
        sigma (∏ p ∈ U, p ^ N.factorization p) * (∏ p ∈ V, p) + 1 ∨
      (N.primeFactors \ (U ∪ V)).card ≤ C)
    (ih : ∀ m < 2 * (N.primeFactors \ (U ∪ V)).card + V.card,
      ∀ (U₁ V₁ : Finset ℕ),
        U₁ ⊆ N.primeFactors → V₁ ⊆ N.primeFactors → Disjoint U₁ V₁ →
        2 * (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card = m →
        1 ≤ (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card →
        ((N.primeFactors \ (U₁ ∪ V₁)).card ≤
            sigma (∏ p ∈ U₁, p ^ N.factorization p) * (∏ p ∈ V₁, p) + 1 ∨
          (N.primeFactors \ (U₁ ∪ V₁)).card ≤ C) →
        uvBoundProp N C U₁ V₁)
    (hlt : sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p <
      2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1))) :
    (N : ℚ) <
      ((C : ℚ) *
        (((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) : ℕ) : ℚ) ^ 2 /
          ((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) -
            sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ))) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card - 1)) := by
  set W := N.primeFactors \ (U ∪ V)
  set w := W.card
  set v := V.card
  set A := ∏ p ∈ U, p ^ N.factorization p
  set num := sigma A * ∏ p ∈ V, p
  set den := A * ∏ p ∈ V, (p - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hoddSigA : Odd (sigma A) := (unitary_split_props h_qpn hU).2.2.2.2.1
  have hQ_pos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hw_pos : 1 ≤ w := by
    by_contra h0
    have hcontra : 2 * den < num :=
      two_den_lt_num_of_W_empty h_qpn hU hV hdisj (by change w = 0; omega)
    omega
  set L := W.sort (· ≤ ·)
  have hL_len : L.length = w := Finset.length_sort (· ≤ ·)
  set p := L[0]'(by rw [hL_len]; omega)
  have hpW : p ∈ W := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by rw [hL_len]; omega))
  have hpN : p ∈ N.primeFactors := Finset.sdiff_subset hpW
  have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn hpN).2
  have hp_not_U : p ∉ U := fun h => (Finset.mem_sdiff.mp hpW).2 (Finset.mem_union_left V h)
  have hp_not_V : p ∉ V := fun h => (Finset.mem_sdiff.mp hpW).2 (Finset.mem_union_right U h)
  have htail_bound : (2 * den - num) * (p - 1) < w * num :=
    uv_tail_min_bound h_qpn hU hV hdisj hw_pos hlt
  set V' := insert p V
  have hV'_sub : V' ⊆ N.primeFactors := Finset.insert_subset hpN hV
  have hdisj' : Disjoint U V' := Finset.disjoint_insert_right.mpr ⟨hp_not_U, hdisj⟩
  have hW'_eq : N.primeFactors \ (U ∪ V') = W.erase p := by
    ext q; simp only [W, V', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase]; tauto
  have hw' : (N.primeFactors \ (U ∪ V')).card = w - 1 := by
    rw [hW'_eq, Finset.card_erase_of_mem hpW]
  have hv' : V'.card = v + 1 := Finset.card_insert_of_notMem hp_not_V
  set num' := sigma A * ∏ q ∈ V', q
  set den' := A * ∏ q ∈ V', (q - 1)
  have hnum'_eq : num' = num * p := by
    dsimp only [num', num, V']; rw [Finset.prod_insert hp_not_V]; ring
  have hden'_eq : den' = den * (p - 1) := by
    dsimp only [den', den, V']; rw [Finset.prod_insert hp_not_V]; ring
  have hscale' : (N.primeFactors \ (U ∪ V')).card ≤ num' + 1 ∨
      (N.primeFactors \ (U ∪ V')).card ≤ C := by
    rcases hscale with hs | hs
    · left; have : num ≤ num' := by rw [hnum'_eq]; exact Nat.le_mul_of_pos_right num (by omega)
      omega
    · right; omega
  have hih := ih (2 * (N.primeFactors \ (U ∪ V')).card + V'.card) (by omega)
    U V' hU hV'_sub hdisj' rfl (by omega) hscale'
  have hnum'_odd : Odd num' := Odd.mul hoddSigA (odd_prod_of_mem h_qpn hV'_sub)
  have hne' : num' ≠ 2 * den' := by obtain ⟨k, hk⟩ := hnum'_odd; omega
  set b := 2 * den
  set g := 2 * den - num
  have hg_pos : 1 ≤ g := by omega
  have hb_ge : num + 1 ≤ b := by omega
  rcases lt_or_gt_of_ne hne' with hlt' | hgt'
  · -- Subcase 1a: `X' < 2`
    have hN_lt := hih.1 hlt'
    set b' := 2 * den'
    set g' := 2 * den' - num'
    have hb'_eq : b' = b * (p - 1) := by dsimp only [b', b]; rw [hden'_eq]; ring
    have hg'_pos : 1 ≤ g' := by omega
    have hgp_eq : g * (p - 1) = num + g' := by
      have hp1 : 1 ≤ p := by omega
      have : b' = g' + num' := by omega
      have : b = g + num := by omega
      zify [hp1] at hb'_eq ⊢; nlinarith
    have hM'_le :
        (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ 2 :=
      uv_subcase1a_step hC hw_pos hnum_pos hb_ge hg_pos hg'_pos hscale htail_bound hb'_eq hgp_eq
    have hexp_eq : 2 * (2 ^ (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1)) =
        2 ^ (2 * w + v - 1) := by
      have : 2 * w + v - 1 = (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1) + 1 := by omega
      rw [this, pow_succ']
    calc (N : ℚ)
        < ((C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ))) ^
            (2 ^ (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1)) := hN_lt
      _ ≤ (((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ 2) ^
            (2 ^ (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1)) :=
          pow_le_pow_left₀
            (mul_nonneg (Nat.cast_nonneg C) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
            hM'_le _
      _ = ((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ (2 ^ (2 * w + v - 1)) := by
          rw [← pow_mul, hexp_eq]
  · -- Subcase 1b: `X' > 2`
    have hN_lt := hih.2 hgt'
    have h1 : b * (p - 1) < num * p := by
      rw [← hnum'_eq]; dsimp only [b]; rw [mul_assoc, ← hden'_eq]; exact hgt'
    have hK'_le : (C : ℚ) * (num' : ℚ) ≤ (C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ)) :=
      uv_subcase1b_step hlt (by omega) rfl hnum'_eq h1
    have hexp_eq : 2 * (N.primeFactors \ (U ∪ V')).card + V'.card = 2 * w + v - 1 := by omega
    rw [hexp_eq] at hN_lt
    exact lt_of_lt_of_le hN_lt
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg _)) hK'_le _)

/-- Case 2 (`2 * den < num`, moving a weighted-pigeonhole prime `p ∈ V` to `U`) of the `(U, V, W)` induction. -/
private lemma qpn_uv_case2 {N C : ℕ} (h_qpn : IsQuasiperfect N) (hC : 1 ≤ C)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors) (hdisj : Disjoint U V)
    (hwv : 1 ≤ (N.primeFactors \ (U ∪ V)).card + V.card)
    (hwv1 : (N.primeFactors \ (U ∪ V)).card + V.card ≠ 1)
    (hscale : (N.primeFactors \ (U ∪ V)).card ≤
        sigma (∏ p ∈ U, p ^ N.factorization p) * (∏ p ∈ V, p) + 1 ∨
      (N.primeFactors \ (U ∪ V)).card ≤ C)
    (ih : ∀ m < 2 * (N.primeFactors \ (U ∪ V)).card + V.card,
      ∀ (U₁ V₁ : Finset ℕ),
        U₁ ⊆ N.primeFactors → V₁ ⊆ N.primeFactors → Disjoint U₁ V₁ →
        2 * (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card = m →
        1 ≤ (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card →
        ((N.primeFactors \ (U₁ ∪ V₁)).card ≤
            sigma (∏ p ∈ U₁, p ^ N.factorization p) * (∏ p ∈ V₁, p) + 1 ∨
          (N.primeFactors \ (U₁ ∪ V₁)).card ≤ C) →
        uvBoundProp N C U₁ V₁)
    (hgt : 2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p) :
    (N : ℚ) <
      ((C : ℚ) * ((sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ)) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card)) := by
  set W := N.primeFactors \ (U ∪ V)
  set w := W.card
  set v := V.card
  set A := ∏ p ∈ U, p ^ N.factorization p
  set num := sigma A * ∏ p ∈ V, p
  set den := A * ∏ p ∈ V, (p - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hQ_pos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den :=
    Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega)
  have hv_pos : 1 ≤ v := by
    by_contra h0
    have hV_emp : V = ∅ := Finset.card_eq_zero.mp (by omega)
    have hden_eq_A : den = A := by dsimp only [den]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hnum_eq_sig : num = sigma A := by dsimp only [num]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hw_U : 1 ≤ (N.primeFactors \ U).card := by
      have hW_eq_U : W = N.primeFactors \ U := by dsimp only [W]; rw [hV_emp, Finset.union_empty]
      rw [← hW_eq_U]; change 1 ≤ w; omega
    have hcontra : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hU hw_U
    omega
  obtain ⟨p, hpV, hpow_lt⟩ := uv_extract_gt h_qpn hU hV hdisj hv_pos hgt
  have hpN : p ∈ N.primeFactors := hV hpV
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpN
  have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn hpN).2
  have hp_not_U : p ∉ U := fun h => (Finset.disjoint_left.mp hdisj) h hpV
  set U' := insert p U
  set V' := V.erase p
  have hU'_sub : U' ⊆ N.primeFactors := Finset.insert_subset hpN hU
  have hV'_sub : V' ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset p V) hV
  have hdisj' : Disjoint U' V' :=
    Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase p V,
      Disjoint.mono_right (Finset.erase_subset p V) hdisj⟩
  have hUV'_eq : U' ∪ V' = U ∪ V := by
    ext q; simp only [U', V', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hqp : q = p
    · subst hqp; simp [hpV]
    · simp [hqp]
  have hw' : (N.primeFactors \ (U' ∪ V')).card = w := by rw [hUV'_eq]
  have hv' : V'.card = v - 1 := Finset.card_erase_of_mem hpV
  set A' := ∏ q ∈ U', q ^ N.factorization q
  set num' := sigma A' * ∏ q ∈ V', q
  set den' := A' * ∏ q ∈ V', (q - 1)
  have hA'_eq : A' = A * p ^ N.factorization p := by
    dsimp only [A', A, U']; rw [Finset.prod_insert hp_not_U, Nat.mul_comm]
  have hcop_Ap : Nat.Coprime A (p ^ N.factorization p) :=
    Nat.Coprime.prod_left fun q hq =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hU hq)) hp_prime).mpr
        (fun heq => hp_not_U (heq ▸ hq))).pow _ _
  have hsigA'_eq : sigma A' = sigma A * sigma (p ^ N.factorization p) := by
    rw [hA'_eq]; unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop_Ap
  have hQ_eq : ∏ q ∈ V, q = p * ∏ q ∈ V', q := (Finset.mul_prod_erase V _ hpV).symm
  have hpred_eq : ∏ q ∈ V, (q - 1) = (p - 1) * ∏ q ∈ V', (q - 1) :=
    (Finset.mul_prod_erase V _ hpV).symm
  have hnum_le_num' : num ≤ num' := by
    have hp_lt_sig : p ≤ sigma (p ^ N.factorization p) := by
      have hv2 := qpn_factorization_ge_two h_qpn hpN
      exact le_trans (by calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ N.factorization p := Nat.pow_le_pow_right hp_prime.pos (by omega))
        (self_le_sigma (Nat.pow_pos hp_prime.pos))
    calc num = sigma A * (p * ∏ q ∈ V', q) := by dsimp only [num]; rw [hQ_eq]
      _ ≤ sigma A * (sigma (p ^ N.factorization p) * ∏ q ∈ V', q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp_lt_sig)
      _ = num' := by dsimp only [num']; rw [hsigA'_eq]; ring
  have hscale' : (N.primeFactors \ (U' ∪ V')).card ≤ num' + 1 ∨
      (N.primeFactors \ (U' ∪ V')).card ≤ C := by
    rcases hscale with hs | hs
    · left; omega
    · right; omega
  have hih := ih (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card) (by omega)
    U' V' hU'_sub hV'_sub hdisj' rfl (by omega) hscale'
  have h2num'_lt : 2 * num' < num ^ 2 := by
    have hgeom := pred_mul_sigma_prime_pow_add_one hp_prime (N.factorization p)
    have hsig_lt : (p - 1) * sigma (p ^ N.factorization p) < p * p ^ N.factorization p := by
      rw [pow_succ'] at hgeom; omega
    have hmul_lt : p * (p - 1) * (2 * num') < p * (p - 1) * num ^ 2 := by
      have h1 : p * (p - 1) * (2 * num') =
          2 * num * ((p - 1) * sigma (p ^ N.factorization p)) := by
        dsimp only [num', num]; rw [hsigA'_eq, hQ_eq]; ring
      rw [h1]
      calc 2 * num * ((p - 1) * sigma (p ^ N.factorization p))
          < 2 * num * (p * p ^ N.factorization p) := Nat.mul_lt_mul_of_pos_left hsig_lt (by omega)
        _ = p * num * (2 * p ^ N.factorization p) := by ring
        _ < p * num * (num * (p - 1)) :=
            Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.mul_pos hp_prime.pos hnum_pos)
        _ = p * (p - 1) * num ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have h4den'_lt : 2 * (2 * den') < num ^ 2 := by
    have hrel : (p - 1) * den' = p ^ N.factorization p * den := by
      dsimp only [den', den]; rw [hA'_eq, hpred_eq]; ring
    have h2den'_lt : 2 * den' < num * den := by
      have hmul : (p - 1) * (2 * den') < (p - 1) * (num * den) := by
        calc (p - 1) * (2 * den') = 2 * ((p - 1) * den') := by ring
          _ = (2 * p ^ N.factorization p) * den := by rw [hrel]; ring
          _ < (num * (p - 1)) * den := Nat.mul_lt_mul_of_pos_right hpow_lt hden_pos
          _ = (p - 1) * (num * den) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    calc 2 * (2 * den') < 2 * (num * den) := Nat.mul_lt_mul_of_pos_left h2den'_lt (by decide)
      _ = num * (2 * den) := by ring
      _ < num * num := Nat.mul_lt_mul_of_pos_left hgt hnum_pos
      _ = num ^ 2 := by ring
  have hoddSigA' : Odd (sigma A') := (unitary_split_props h_qpn hU'_sub).2.2.2.2.1
  have hnum'_odd : Odd num' := Odd.mul hoddSigA' (odd_prod_of_mem h_qpn hV'_sub)
  have hne' : num' ≠ 2 * den' := by obtain ⟨k, hk⟩ := hnum'_odd; omega
  rcases lt_or_gt_of_ne hne' with hlt' | hgt'
  · -- Subcase 2b: `X' < 2`
    have hN_lt := hih.1 hlt'
    set b' := 2 * den'
    set g' := 2 * den' - num'
    have hM'_le : (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * (num : ℚ)) ^ 4 :=
      uv_subcase2b_step hC (by omega) (by omega)
    have hexp_eq : 4 * (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1)) =
        2 ^ (2 * w + v) := by
      have h1 : 4 = 2 ^ 2 := by decide
      have h2 : 2 + (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1) = 2 * w + v := by omega
      rw [h1, ← pow_add, h2]
    calc (N : ℚ)
        < ((C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ))) ^
            (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1)) := hN_lt
      _ ≤ (((C : ℚ) * (num : ℚ)) ^ 4) ^
            (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1)) :=
          pow_le_pow_left₀
            (mul_nonneg (Nat.cast_nonneg C) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
            hM'_le _
      _ = ((C : ℚ) * (num : ℚ)) ^ (2 ^ (2 * w + v)) := by rw [← pow_mul, hexp_eq]
  · -- Subcase 2a: `X' > 2`
    have hN_lt := hih.2 hgt'
    have hnum'_le : (C : ℚ) * (num' : ℚ) ≤ ((C : ℚ) * (num : ℚ)) ^ 2 :=
      uv_subcase2a_step hC (by omega)
    have hexp_eq : 2 * (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card)) =
        2 ^ (2 * w + v) := by
      have : 2 * w + v = (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card) + 1 := by omega
      rw [this, pow_succ']
    calc (N : ℚ)
        < ((C : ℚ) * (num' : ℚ)) ^ (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card)) := hN_lt
      _ ≤ (((C : ℚ) * (num : ℚ)) ^ 2) ^
            (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card)) :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg _)) hnum'_le _
      _ = ((C : ℚ) * (num : ℚ)) ^ (2 ^ (2 * w + v)) := by rw [← pow_mul, hexp_eq]

/-- **Gap-Preserving `(U, V, W)` Nielsen–Sylvester Induction**:
    for any disjoint `U, V ⊆ N.primeFactors` with `W = N.primeFactors \ (U ∪ V)`,
    `w = W.card`, `v = V.card`, `w + v ≥ 1`, and scale `C ≥ 1` satisfying either
    `w ≤ num + 1` (sharp `C = 1` regime) or `w ≤ C` (general regime):
    - when `num < 2 * den`, `(N : ℚ) < (C * ((2 * den)^2 / (2 * den - num))) ^ (2 ^ (2 * w + v - 1))`;
    - when `2 * den < num`, `(N : ℚ) < (C * num) ^ (2 ^ (2 * w + v))`. -/
private theorem qpn_uv_upper_bound {N : ℕ} (h_qpn : IsQuasiperfect N) (C : ℕ) (hC : 1 ≤ C) :
    ∀ (phi : ℕ) (U V : Finset ℕ),
      U ⊆ N.primeFactors → V ⊆ N.primeFactors → Disjoint U V →
      2 * (N.primeFactors \ (U ∪ V)).card + V.card = phi →
      1 ≤ (N.primeFactors \ (U ∪ V)).card + V.card →
      ((N.primeFactors \ (U ∪ V)).card ≤
          sigma (∏ p ∈ U, p ^ N.factorization p) * (∏ p ∈ V, p) + 1 ∨
        (N.primeFactors \ (U ∪ V)).card ≤ C) →
      uvBoundProp N C U V := by
  intro phi
  induction phi using Nat.strong_induction_on with
  | h phi ih =>
    intro U V hU hV hdisj hphi hwv hscale
    by_cases hwv1 : (N.primeFactors \ (U ∪ V)).card + V.card = 1
    · exact qpn_uv_base h_qpn hC hU hV hdisj hwv1
    · have ih' : ∀ m < 2 * (N.primeFactors \ (U ∪ V)).card + V.card,
          ∀ (U₁ V₁ : Finset ℕ),
            U₁ ⊆ N.primeFactors → V₁ ⊆ N.primeFactors → Disjoint U₁ V₁ →
            2 * (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card = m →
            1 ≤ (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card →
            ((N.primeFactors \ (U₁ ∪ V₁)).card ≤
                sigma (∏ p ∈ U₁, p ^ N.factorization p) * (∏ p ∈ V₁, p) + 1 ∨
              (N.primeFactors \ (U₁ ∪ V₁)).card ≤ C) →
            uvBoundProp N C U₁ V₁ := by
        intro m hm; exact ih m (hphi ▸ hm)
      exact ⟨qpn_uv_case1 h_qpn hC hU hV hdisj hwv hscale ih',
        qpn_uv_case2 h_qpn hC hU hV hdisj hwv hwv1 hscale ih'⟩

/-! ### Prefix-Aware Upper Bound & Sharp `k ≤ 8` Nielsen Bound `2^(4^k)` -/

/-- **Prefix-Aware Upper Bound**: for any quasiperfect `N` and `S ⊆ N.primeFactors`
    with `m = (N.primeFactors \ S).card ≥ 1`, `N < omegaUpperBoundAux m A`. -/
theorem qpn_prefix_upper_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (S : Finset ℕ), S ⊆ N.primeFactors →
      (N.primeFactors \ S).card = m →
      N < omegaUpperBoundAux m (∏ p ∈ S, p ^ N.factorization p) := by
  intro m hm S hS hcard
  match m with
  | 0 => omega
  | 1 => exact qpn_prefix_base_case h_qpn hS hcard
  | m' + 2 =>
    set M := m' + 2
    set A := ∏ p ∈ S, p ^ N.factorization p
    have hUV := qpn_uv_upper_bound h_qpn M (by omega) (2 * M) S ∅ hS (Finset.empty_subset _)
      (Finset.disjoint_empty_right S) (by simp [hcard]) (by simp [hcard]; omega)
      (Or.inr (by simp [hcard]))
    have hsigA_lt : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hS (by omega)
    have hN_q := hUV.1 (by simpa only [Finset.prod_empty, mul_one] using hsigA_lt)
    simp only [Finset.prod_empty, mul_one, Finset.union_empty, Finset.card_empty,
      add_zero, hcard] at hN_q
    have hg_ge1 : (1 : ℚ) ≤ ((2 * A - sigma A : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * A - sigma A)
    have hle :
        (M : ℚ) * (((2 * A : ℕ) : ℚ) ^ 2 / ((2 * A - sigma A : ℕ) : ℚ)) ≤
          ((4 * M * A ^ 2 : ℕ) : ℚ) := by
      have h1 : ((2 * A : ℕ) : ℚ) ^ 2 / ((2 * A - sigma A : ℕ) : ℚ) ≤ ((2 * A : ℕ) : ℚ) ^ 2 :=
        div_le_self (by positivity) hg_ge1
      calc (M : ℚ) * (((2 * A : ℕ) : ℚ) ^ 2 / ((2 * A - sigma A : ℕ) : ℚ))
          ≤ (M : ℚ) * ((2 * A : ℕ) : ℚ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((4 * M * A ^ 2 : ℕ) : ℚ) := by push_cast; ring
    have hlt_q : (N : ℚ) < (((4 * M * A ^ 2) ^ (2 ^ (2 * M - 1)) : ℕ) : ℚ) := by
      rw [Nat.cast_pow]
      exact lt_of_lt_of_le hN_q (pow_le_pow_left₀ (by positivity) hle _)
    dsimp only [omegaUpperBoundAux]
    exact_mod_cast hlt_q

/-- **Monotone Prefix-Aware Upper Bound**: for any quasiperfect `N`, `S ⊆ N.primeFactors`,
    and `m ≥ 1` with `(N.primeFactors \ S).card ≤ m`, `N < omegaUpperBoundAux m A`. -/
@[ualbf_core_theorem]
theorem qpn_prefix_upper_bound_le {N m : ℕ} (h_qpn : IsQuasiperfect N)
    (hm : 1 ≤ m) {S : Finset ℕ} (hS : S ⊆ N.primeFactors)
    (hcard : (N.primeFactors \ S).card ≤ m) :
    N < omegaUpperBoundAux m (∏ p ∈ S, p ^ N.factorization p) := by
  set A := ∏ p ∈ S, p ^ N.factorization p
  have hA_pos : 1 ≤ A :=
    Finset.one_le_prod' fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS hp)).pos
  by_cases h0 : (N.primeFactors \ S).card = 0
  · have hdiff : N.primeFactors \ S = ∅ := Finset.card_eq_zero.mp h0
    have hSeq : S = N.primeFactors := by
      ext p
      constructor
      · exact fun hp => hS hp
      · intro hp
        by_contra hnot
        exact Finset.notMem_empty p (hdiff ▸ Finset.mem_sdiff.mpr ⟨hp, hnot⟩)
    have hAN : A = N := by
      dsimp only [A]
      rw [hSeq]
      exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
    have hlt1 : N < omegaUpperBoundAux 1 A := by
      rw [hAN]
      dsimp only [omegaUpperBoundAux]
      have hN1 : 1 ≤ N := h_qpn.1
      nlinarith
    exact lt_of_lt_of_le hlt1 (omegaUpperBoundAux_mono_m (by decide) hm hA_pos)
  · have hcard1 : 1 ≤ (N.primeFactors \ S).card := by omega
    have hlt := qpn_prefix_upper_bound h_qpn (N.primeFactors \ S).card hcard1 S hS rfl
    exact lt_of_lt_of_le hlt (omegaUpperBoundAux_mono_m hcard1 hcard hA_pos)

private lemma prod_range_le_of_one_le {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ)
    (hf : ∀ i < b, 1 ≤ f i) :
    ∏ i ∈ Finset.range a, f i ≤ ∏ i ∈ Finset.range b, f i := by
  induction hab with
  | refl => exact le_rfl
  | @step k hk ih =>
    rw [Finset.prod_range_succ]
    have hpos : 0 ≤ ∏ i ∈ Finset.range k, f i :=
      Finset.prod_nonneg fun i hi => by have := hf i (by have := Finset.mem_range.mp hi; omega); linarith
    have hfk : 1 ≤ f k := hf k (Nat.lt_succ_self k)
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    nlinarith

/-- Helper: if `3 ∣ N` and `ω(N) ≤ 8`, then `N` has a prime factor `p₁ ∈ {5, 7, 11, 13}`. -/
private lemma exists_second_prime_le_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∈ N.primeFactors) (hk8 : N.primeFactors.card ≤ 8) :
    ∃ p₁ ∈ N.primeFactors, p₁ ≠ 3 ∧ p₁ ≤ 13 := by
  by_contra h_none
  push Not at h_none
  set T1 := N.primeFactors.erase 3
  have hT1_card : T1.card ≤ 7 := by rw [Finset.card_erase_of_mem h3]; omega
  have hT1_ge17 : ∀ q ∈ T1, q.Prime ∧ 17 ≤ q := by
    intro q hq
    have hq_ne : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_gt13 : 13 < q := h_none q hq_mem hq_ne
    have hq_ge17 : 17 ≤ q := by
      by_contra hlt17
      have : q = 14 ∨ q = 15 ∨ q = 16 := by omega
      rcases this with rfl | rfl | rfl <;> exact absurd hq_prime (by decide)
    exact ⟨hq_prime, hq_ge17⟩
  set L := T1.sort (· ≤ ·)
  have hL_len : L.length ≤ 7 := by dsimp only [L]; rw [Finset.length_sort]; exact hT1_card
  let P : List ℕ := [17, 19, 23, 29, 31, 37, 41]
  have hL_ge_P : ∀ i (hi : i < L.length), P.getD i 0 ≤ L[i] := by
    have hpair := Finset.pairwise_sort T1 (· ≤ ·)
    have hnodup := Finset.sort_nodup T1 (· ≤ ·)
    have hstrict : ∀ a b (ha : a < L.length) (hb : b < L.length), a < b → L[a] < L[b] := by
      intro a b ha hb hab
      have hle := List.pairwise_iff_getElem.mp hpair a b ha hb hab
      have hne : L[a] ≠ L[b] := fun h =>
        absurd ((List.Nodup.getElem_inj_iff hnodup).mp h) (by omega)
      change L[a] ≤ L[b] at hle; omega
    have hprime_i : ∀ i (hi : i < L.length), (L[i]).Prime ∧ 17 ≤ L[i] := fun i hi =>
      hT1_ge17 L[i] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have hstep_prime : ∀ (x y : ℕ), y.Prime → x < y →
        (x = 17 → 19 ≤ y) ∧ (x = 19 → 23 ≤ y) ∧ (x = 23 → 29 ≤ y) ∧
        (x = 29 → 31 ≤ y) ∧ (x = 31 → 37 ≤ y) ∧ (x = 37 → 41 ≤ y) := by
      intro x y hy hxy
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hx <;> subst hx <;> by_contra hlt <;>
        (interval_cases y <;> exact absurd hy (by decide))
    intro i hi
    induction i with
    | zero => exact (hprime_i 0 hi).2
    | succ j ih =>
      have hj : j < L.length := by omega
      have hprev := ih hj
      have hlt_j : L[j] < L[j + 1] := hstrict j (j + 1) hj hi (by omega)
      have hpr := (hprime_i (j + 1) hi).1
      have hj6 : j < 6 := by omega
      interval_cases j
      · exact (hstep_prime 17 L[1] hpr (lt_of_le_of_lt hprev hlt_j)).1 rfl
      · exact (hstep_prime 19 L[2] hpr (lt_of_le_of_lt hprev hlt_j)).2.1 rfl
      · exact (hstep_prime 23 L[3] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.1 rfl
      · exact (hstep_prime 29 L[4] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.1 rfl
      · exact (hstep_prime 31 L[5] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.1 rfl
      · exact (hstep_prime 37 L[6] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2 rfl
  have hT1_euler_le :
      ∏ q ∈ T1, ((q : ℚ) / ((q : ℚ) - 1)) ≤
        ∏ i ∈ Finset.range 7, (((P.getD i 0 : ℕ) : ℚ) / (((P.getD i 0 : ℕ) : ℚ) - 1)) := by
    rw [prod_finset_eq_prod_range_sort T1]
    have h1 :
        ∏ i ∈ Finset.range L.length,
            (((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1)) ≤
          ∏ i ∈ Finset.range L.length,
            (((P.getD i 0 : ℕ) : ℚ) / (((P.getD i 0 : ℕ) : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
      · have hi_lt := Finset.mem_range.mp hi
        have hget : L.getD i 0 = L[i]'hi_lt := by simp [List.getD, List.getElem?_eq_getElem hi_lt]
        rw [hget]
        have h17 : (17 : ℚ) ≤ (L[i] : ℚ) := by
          exact_mod_cast (hT1_ge17 L[i] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_lt))).2
        exact le_of_lt (div_pos (by linarith) (by linarith))
      · have hi_lt := Finset.mem_range.mp hi
        have hget : L.getD i 0 = L[i]'hi_lt := by simp [List.getD, List.getElem?_eq_getElem hi_lt]
        rw [hget]
        have hP2 : 2 ≤ P.getD i 0 := by
          have : i < 7 := by omega
          dsimp only [P]; interval_cases i <;> decide
        exact euler_factor_le_of_le hP2 (hL_ge_P i hi_lt)
    have h2 := prod_range_le_of_one_le hL_len
      (fun i => ((P.getD i 0 : ℕ) : ℚ) / (((P.getD i 0 : ℕ) : ℚ) - 1))
      (fun i hi => by
        have hP2 : (2 : ℚ) ≤ ((P.getD i 0 : ℕ) : ℚ) := by interval_cases i <;> norm_num [P]
        rw [one_le_div (by linarith)]; linarith)
    exact le_trans h1 h2
  have hP_lt :
      ((3 : ℚ) / 2) *
        ∏ i ∈ Finset.range 7, (((P.getD i 0 : ℕ) : ℚ) / (((P.getD i 0 : ℕ) : ℚ) - 1)) < 2 := by
    norm_num [Finset.prod_range_succ, P]
  have h2_lt_N : (2 : ℚ) < abundancy_index N := by
    unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
    push_cast; linarith
  obtain ⟨_, _, _, _, _, habFull, _⟩ := unitary_split_props h_qpn (Finset.Subset.refl N.primeFactors)
  have hN_eq : N = ∏ q ∈ N.primeFactors, q ^ N.factorization q :=
    (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
  have hN_ab_lt :
      abundancy_index N < ((3 : ℚ) / 2) * ∏ q ∈ T1, ((q : ℚ) / ((q : ℚ) - 1)) := by
    conv_lhs => rw [hN_eq]
    rw [habFull, ← Finset.mul_prod_erase N.primeFactors _ h3]
    have h3_lt : abundancy_index (3 ^ N.factorization 3) < (3 : ℚ) / 2 := by
      have := abundancy_prime_pow_lt_euler (by decide : Nat.Prime 3) (N.factorization 3)
      norm_num at this; exact this
    have h3_pos : (0 : ℚ) < abundancy_index (3 ^ N.factorization 3) :=
      abundancy_prime_pow_pos (by decide : Nat.Prime 3) (N.factorization 3)
    have hT1_le :
        ∏ q ∈ T1, abundancy_index (q ^ N.factorization q) ≤
          ∏ q ∈ T1, ((q : ℚ) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun q hq => le_of_lt (abundancy_prime_pow_pos (hT1_ge17 q hq).1 _))
        (fun q hq => le_of_lt (abundancy_prime_pow_lt_euler (hT1_ge17 q hq).1 _))
    have hT1_pos : (0 : ℚ) < ∏ q ∈ T1, ((q : ℚ) / ((q : ℚ) - 1)) :=
      Finset.prod_pos fun q hq => by
        have h17 : (17 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hT1_ge17 q hq).2
        exact div_pos (by linarith) (by linarith)
    nlinarith
  nlinarith

/-- Helper: if `3 ∉ N.primeFactors` and `ω(N) ≤ 8`, then `{5, 7, 11} ⊆ N.primeFactors`. -/
private lemma coprime3_has_5_7_11 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hnot3 : 3 ∉ N.primeFactors) (hk8 : N.primeFactors.card ≤ 8) :
    5 ∈ N.primeFactors ∧ 7 ∈ N.primeFactors ∧ 11 ∈ N.primeFactors := by
  have hall_ge5 : ∀ q ∈ N.primeFactors, q.Prime ∧ 5 ≤ q := fun q hq => by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hodd3 := qpn_prime_odd_ge3 h_qpn hq
    have hne3 : q ≠ 3 := fun h => hnot3 (h ▸ hq)
    obtain ⟨k, hk⟩ := hodd3.1
    exact ⟨hp, by omega⟩
  have h2_lt_N : (2 : ℚ) < abundancy_index N := by
    unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
    push_cast; linarith
  have hN_euler_gt : (2 : ℚ) < ∏ q ∈ N.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) := by
    obtain ⟨_, _, _, _, _, habFull, _⟩ := unitary_split_props h_qpn (Finset.Subset.refl N.primeFactors)
    have hN_eq : N = ∏ q ∈ N.primeFactors, q ^ N.factorization q :=
      (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
    have hne : N.primeFactors.Nonempty := by
      have hN1 : N ≠ 1 := by
        intro h1; have := h_qpn.2; rw [h1] at this; revert this; unfold sigma; decide
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hN1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, h_qpn.1.ne'⟩⟩
    have hlt : abundancy_index N < ∏ q ∈ N.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) := by
      conv_lhs => rw [hN_eq]
      rw [habFull]
      exact Finset.prod_lt_prod_of_nonempty
        (fun q hq => abundancy_prime_pow_pos (hall_ge5 q hq).1 _)
        (fun q hq => abundancy_prime_pow_lt_euler (hall_ge5 q hq).1 _)
        hne
    linarith
  set L := N.primeFactors.sort (· ≤ ·)
  have hL_len : L.length ≤ 8 := by dsimp only [L]; rw [Finset.length_sort]; exact hk8
  have hcontra_of_list : ∀ (P : List ℕ),
      (∀ i < 8, 2 ≤ P.getD i 0) →
      (∀ i (hi : i < L.length), P.getD i 0 ≤ L[i]'hi) →
      ∏ i ∈ Finset.range 8, (((P.getD i 0 : ℕ) : ℚ) / (((P.getD i 0 : ℕ) : ℚ) - 1)) < 2 →
      False := by
    intro P hP2 hdom hPlt
    have h1 :
        ∏ q ∈ N.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) ≤
          ∏ i ∈ Finset.range L.length,
            (((P.getD i 0 : ℕ) : ℚ) / (((P.getD i 0 : ℕ) : ℚ) - 1)) := by
      rw [prod_finset_eq_prod_range_sort N.primeFactors]
      refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
      · have hi_lt : i < L.length := Finset.mem_range.mp hi
        have hget : L.getD i 0 = L[i]'hi_lt := by simp [List.getD, List.getElem?_eq_getElem hi_lt]
        change ((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1) ≥ 0
        rw [hget]
        have h5 : (5 : ℚ) ≤ (L[i] : ℚ) := by
          exact_mod_cast (hall_ge5 L[i] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_lt))).2
        exact le_of_lt (div_pos (by linarith) (by linarith))
      · have hi_lt : i < L.length := Finset.mem_range.mp hi
        have hget : L.getD i 0 = L[i]'hi_lt := by simp [List.getD, List.getElem?_eq_getElem hi_lt]
        change ((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1) ≤ _
        rw [hget]
        exact euler_factor_le_of_le (hP2 i (by omega)) (hdom i hi_lt)
    have h2 := prod_range_le_of_one_le hL_len
      (fun i => ((P.getD i 0 : ℕ) : ℚ) / (((P.getD i 0 : ℕ) : ℚ) - 1))
      (fun i hi => by
        have hq2 : (2 : ℚ) ≤ ((P.getD i 0 : ℕ) : ℚ) := by exact_mod_cast hP2 i hi
        rw [one_le_div (by linarith)]; linarith)
    linarith
  have hpair := Finset.pairwise_sort N.primeFactors (· ≤ ·)
  have hnodup := Finset.sort_nodup N.primeFactors (· ≤ ·)
  have hstrict : ∀ a b (ha : a < L.length) (hb : b < L.length), a < b → L[a] < L[b] := by
    intro a b ha hb hab
    have hle := List.pairwise_iff_getElem.mp hpair a b ha hb hab
    have hne : L[a] ≠ L[b] := fun h =>
      absurd ((List.Nodup.getElem_inj_iff hnodup).mp h) (by omega)
    change L[a] ≤ L[b] at hle; omega
  have hprime_i : ∀ i (hi : i < L.length), (L[i]).Prime ∧ 5 ≤ L[i] := fun i hi =>
    hall_ge5 L[i] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
  have hnext_prime : ∀ (x y : ℕ), y.Prime → x < y →
      (x = 5 → 7 ≤ y) ∧ (x = 7 → 11 ≤ y) ∧ (x = 11 → 13 ≤ y) ∧ (x = 13 → 17 ≤ y) ∧
      (x = 17 → 19 ≤ y) ∧ (x = 19 → 23 ≤ y) ∧ (x = 23 → 29 ≤ y) ∧ (x = 29 → 31 ≤ y) := by
    intro x y hy hxy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hx <;> subst hx <;> by_contra hlt <;>
      (interval_cases y <;> exact absurd hy (by decide))
  refine ⟨?_, ?_, ?_⟩
  · by_contra hnot5
    let P : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31]
    refine hcontra_of_list P (fun i hi => by interval_cases i <;> decide) ?_
      (by norm_num [Finset.prod_range_succ, P])
    intro i hi
    induction i with
    | zero =>
      have hpr := hprime_i 0 hi
      have hne5 : L[0] ≠ 5 := fun h => hnot5 (h ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
      by_contra hlt
      change ¬ (7 ≤ L[0]) at hlt
      have h5 := hpr.2
      have : L[0] = 6 := by omega
      exact absurd (this ▸ hpr.1) (by decide)
    | succ j ih =>
      have hj : j < L.length := by omega
      have hprev := ih hj
      have hlt_j : L[j] < L[j + 1] := hstrict j (j + 1) hj hi (by omega)
      have hpr := (hprime_i (j + 1) hi).1
      have hj7 : j < 7 := by omega
      interval_cases j
      · exact (hnext_prime 7 L[1] hpr (lt_of_le_of_lt hprev hlt_j)).2.1 rfl
      · exact (hnext_prime 11 L[2] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.1 rfl
      · exact (hnext_prime 13 L[3] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.1 rfl
      · exact (hnext_prime 17 L[4] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.1 rfl
      · exact (hnext_prime 19 L[5] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.1 rfl
      · exact (hnext_prime 23 L[6] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.2.1 rfl
      · exact (hnext_prime 29 L[7] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.2.2 rfl
  · by_contra hnot7
    let P : List ℕ := [5, 11, 13, 17, 19, 23, 29, 31]
    refine hcontra_of_list P (fun i hi => by interval_cases i <;> decide) ?_
      (by norm_num [Finset.prod_range_succ, P])
    intro i hi
    induction i with
    | zero => exact (hprime_i 0 hi).2
    | succ j ih =>
      have hj : j < L.length := by omega
      have hprev := ih hj
      have hlt_j : L[j] < L[j + 1] := hstrict j (j + 1) hj hi (by omega)
      have hpr := (hprime_i (j + 1) hi).1
      have hj7 : j < 7 := by omega
      interval_cases j
      · have hne7 : L[1] ≠ 7 := fun h => hnot7 (h ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
        have hgt5 : 5 < L[1] := lt_of_le_of_lt hprev hlt_j
        by_contra hlt
        change ¬ (11 ≤ L[1]) at hlt
        have : L[1] = 6 ∨ L[1] = 8 ∨ L[1] = 9 ∨ L[1] = 10 := by omega
        rcases this with h | h | h | h <;> exact absurd (h ▸ hpr) (by decide)
      · exact (hnext_prime 11 L[2] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.1 rfl
      · exact (hnext_prime 13 L[3] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.1 rfl
      · exact (hnext_prime 17 L[4] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.1 rfl
      · exact (hnext_prime 19 L[5] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.1 rfl
      · exact (hnext_prime 23 L[6] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.2.1 rfl
      · exact (hnext_prime 29 L[7] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.2.2 rfl
  · by_contra hnot11
    let P : List ℕ := [5, 7, 13, 17, 19, 23, 29, 31]
    refine hcontra_of_list P (fun i hi => by interval_cases i <;> decide) ?_
      (by norm_num [Finset.prod_range_succ, P])
    intro i hi
    induction i with
    | zero => exact (hprime_i 0 hi).2
    | succ j ih =>
      have hj : j < L.length := by omega
      have hprev := ih hj
      have hlt_j : L[j] < L[j + 1] := hstrict j (j + 1) hj hi (by omega)
      have hpr := (hprime_i (j + 1) hi).1
      have hj7 : j < 7 := by omega
      interval_cases j
      · exact (hnext_prime 5 L[1] hpr (lt_of_le_of_lt hprev hlt_j)).1 rfl
      · have hne11 : L[2] ≠ 11 := fun h => hnot11 (h ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
        have hgt7 : 7 < L[2] := lt_of_le_of_lt hprev hlt_j
        by_contra hlt
        change ¬ (13 ≤ L[2]) at hlt
        have : L[2] = 8 ∨ L[2] = 9 ∨ L[2] = 10 ∨ L[2] = 12 := by omega
        rcases this with h | h | h | h <;> exact absurd (h ▸ hpr) (by decide)
      · exact (hnext_prime 13 L[3] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.1 rfl
      · exact (hnext_prime 17 L[4] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.1 rfl
      · exact (hnext_prime 19 L[5] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.1 rfl
      · exact (hnext_prime 23 L[6] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.2.1 rfl
      · exact (hnext_prime 29 L[7] hpr (lt_of_le_of_lt hprev hlt_j)).2.2.2.2.2.2.2 rfl

/-- Sharp Nielsen `2^(4^k)` bound for all `1 ≤ k ≤ 8`, completely self-contained. -/
private theorem qpn_upper_bound_le_eight {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hk1 : 1 ≤ N.primeFactors.card) (hk8 : N.primeFactors.card ≤ 8) :
    N < 2 ^ (4 ^ N.primeFactors.card) := by
  by_cases hk1_eq : N.primeFactors.card = 1
  · have hbase := qpn_prefix_base_case h_qpn (Finset.empty_subset N.primeFactors) (by simpa)
    simp only [Finset.prod_empty, one_pow, mul_one] at hbase
    rw [hk1_eq]; omega
  · by_cases h3_mem : 3 ∈ N.primeFactors
    · obtain ⟨p₁, hp1_mem, hp1_ne3, hp1_le13⟩ := exists_second_prime_le_13 h_qpn h3_mem hk8
      have hp1_odd3 := qpn_prime_odd_ge3 h_qpn hp1_mem
      have hp1_prime := Nat.prime_of_mem_primeFactors hp1_mem
      have hp1_cases : p₁ = 5 ∨ p₁ = 7 ∨ p₁ = 11 ∨ p₁ = 13 := by
        obtain ⟨k, hk⟩ := hp1_odd3.1
        have : p₁ = 5 ∨ p₁ = 7 ∨ p₁ = 9 ∨ p₁ = 11 ∨ p₁ = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hp1_prime (by decide)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      set V : Finset ℕ := {3, p₁}
      have hV_sub : V ⊆ N.primeFactors := by
        intro q hq
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact h3_mem
        · exact hp1_mem
      have hV_card : V.card = 2 := Finset.card_pair hp1_ne3.symm
      have hW_card : (N.primeFactors \ (∅ ∪ V)).card = N.primeFactors.card - 2 := by
        rw [Finset.empty_union, Finset.card_sdiff_of_subset hV_sub, hV_card]
      have hQ_eq : ∏ q ∈ V, q = 3 * p₁ := Finset.prod_pair hp1_ne3.symm
      have hpred_eq : ∏ q ∈ V, (q - 1) = 2 * (p₁ - 1) := Finset.prod_pair hp1_ne3.symm
      have hsig1 : sigma 1 = 1 := by unfold sigma; decide
      have hscale : (N.primeFactors \ (∅ ∪ V)).card ≤
          sigma (∏ p ∈ (∅ : Finset ℕ), p ^ N.factorization p) * (∏ q ∈ V, q) + 1 := by
        rw [hW_card, Finset.prod_empty, hsig1, one_mul, hQ_eq]; omega
      have hUV := qpn_uv_upper_bound h_qpn 1 le_rfl (2 * (N.primeFactors.card - 2) + 2)
        ∅ V (Finset.empty_subset _) hV_sub (Finset.disjoint_empty_left V)
        (by rw [hW_card, hV_card]) (by rw [hW_card, hV_card]; omega) (Or.inl hscale)
      have hlt_2den :
          sigma (∏ p ∈ (∅ : Finset ℕ), p ^ N.factorization p) * (∏ q ∈ V, q) <
            2 * ((∏ p ∈ (∅ : Finset ℕ), p ^ N.factorization p) * ∏ q ∈ V, (q - 1)) := by
        rw [Finset.prod_empty, hsig1, one_mul, one_mul, hQ_eq, hpred_eq]; omega
      have hN_q := hUV.1 hlt_2den
      rw [Finset.prod_empty, hsig1, one_mul, one_mul, hQ_eq, hpred_eq, hW_card, hV_card] at hN_q
      have hM_le_256 :
          ((1 : ℕ) : ℚ) * (((2 * (2 * (p₁ - 1)) : ℕ) : ℚ) ^ 2 /
            ((2 * (2 * (p₁ - 1)) - 3 * p₁ : ℕ) : ℚ)) ≤ 256 := by
        rcases hp1_cases with rfl | rfl | rfl | rfl <;> norm_num
      have hpow_eq : (256 : ℚ) ^ (2 ^ (2 * (N.primeFactors.card - 2) + 2 - 1)) =
          ((2 ^ (4 ^ N.primeFactors.card) : ℕ) : ℚ) := by
        rw [show (256 : ℚ) = (2 : ℚ) ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        have h8 : 8 = 2 ^ 3 := by decide
        have h4 : 4 ^ N.primeFactors.card = 2 ^ (2 * N.primeFactors.card) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        rw [h8, ← pow_add, h4]; congr 1; omega
      have hlt_final : (N : ℚ) < ((2 ^ (4 ^ N.primeFactors.card) : ℕ) : ℚ) := by
        rw [← hpow_eq]
        exact lt_of_lt_of_le hN_q (pow_le_pow_left₀ (by positivity) hM_le_256 _)
      exact_mod_cast hlt_final
    · obtain ⟨h5_mem, h7_mem, h11_mem⟩ := coprime3_has_5_7_11 h_qpn h3_mem hk8
      set V : Finset ℕ := {5, 7, 11}
      have hV_sub : V ⊆ N.primeFactors := by
        intro q hq
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact h5_mem
        · exact h7_mem
        · exact h11_mem
      have hV_card : V.card = 3 := by decide
      have hk3 : 3 ≤ N.primeFactors.card := by
        rw [← hV_card]; exact Finset.card_le_card hV_sub
      have hW_card : (N.primeFactors \ (∅ ∪ V)).card = N.primeFactors.card - 3 := by
        rw [Finset.empty_union, Finset.card_sdiff_of_subset hV_sub, hV_card]
      have hQ_eq : ∏ q ∈ V, q = 385 := by decide
      have hpred_eq : ∏ q ∈ V, (q - 1) = 240 := by decide
      have hsig1 : sigma 1 = 1 := by unfold sigma; decide
      have hscale : (N.primeFactors \ (∅ ∪ V)).card ≤
          sigma (∏ p ∈ (∅ : Finset ℕ), p ^ N.factorization p) * (∏ q ∈ V, q) + 1 := by
        rw [hW_card, Finset.prod_empty, hsig1, one_mul, hQ_eq]; omega
      have hUV := qpn_uv_upper_bound h_qpn 1 le_rfl (2 * (N.primeFactors.card - 3) + 3)
        ∅ V (Finset.empty_subset _) hV_sub (Finset.disjoint_empty_left V)
        (by rw [hW_card, hV_card]) (by rw [hW_card, hV_card]; omega) (Or.inl hscale)
      have hlt_2den :
          sigma (∏ p ∈ (∅ : Finset ℕ), p ^ N.factorization p) * (∏ q ∈ V, q) <
            2 * ((∏ p ∈ (∅ : Finset ℕ), p ^ N.factorization p) * ∏ q ∈ V, (q - 1)) := by
        rw [Finset.prod_empty, hsig1, one_mul, one_mul, hQ_eq, hpred_eq]; omega
      have hN_q := hUV.1 hlt_2den
      rw [Finset.prod_empty, hsig1, one_mul, one_mul, hQ_eq, hpred_eq, hW_card, hV_card] at hN_q
      have hM_le :
          ((1 : ℕ) : ℚ) * (((2 * 240 : ℕ) : ℚ) ^ 2 / ((2 * 240 - 385 : ℕ) : ℚ)) ≤ 4096 := by
        norm_num
      have hpow_le : (4096 : ℚ) ^ (2 ^ (2 * (N.primeFactors.card - 3) + 3 - 1)) ≤
          ((2 ^ (4 ^ N.primeFactors.card) : ℕ) : ℚ) := by
        rw [show (4096 : ℚ) = (2 : ℚ) ^ 12 by norm_num, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have h12 : 12 ≤ 2 ^ 4 := by decide
        have h4 : 4 ^ N.primeFactors.card = 2 ^ (2 * N.primeFactors.card) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        calc 12 * 2 ^ (2 * (N.primeFactors.card - 3) + 3 - 1)
            ≤ 2 ^ 4 * 2 ^ (2 * (N.primeFactors.card - 3) + 3 - 1) := Nat.mul_le_mul_right _ h12
          _ = 2 ^ (4 + (2 * (N.primeFactors.card - 3) + 3 - 1)) := (pow_add 2 _ _).symm
          _ = 2 ^ (2 * N.primeFactors.card) := by congr 1; omega
          _ = 4 ^ N.primeFactors.card := h4.symm
      have hlt_final : (N : ℚ) < ((2 ^ (4 ^ N.primeFactors.card) : ℕ) : ℚ) :=
        lt_of_lt_of_le (lt_of_lt_of_le hN_q (pow_le_pow_left₀ (by positivity) hM_le _)) hpow_le
      exact_mod_cast hlt_final

/-! ### Unconditional Main Theorems & Branch-Closing Rules -/

/-- **Unconditional Effective Upper Bound by `ω(N)`**:
    every quasiperfect number `N` satisfies `N < omegaUpperBound N.primeFactors.card`. -/
@[ualbf_core_theorem]
theorem qpn_upper_bound_by_omega {N : ℕ} (h_qpn : IsQuasiperfect N) :
    N < omegaUpperBound N.primeFactors.card := by
  have hN_gt1 : 1 < N := by
    by_contra hle
    have hN1 : N = 1 := by have := h_qpn.1; omega
    have hsig := h_qpn.2; rw [hN1] at hsig; revert hsig; unfold sigma; decide
  have hk1 : 1 ≤ N.primeFactors.card := by
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, h_qpn.1.ne'⟩⟩
  by_cases hk8 : N.primeFactors.card ≤ 8
  · rw [omegaUpperBound_eq_small hk1 hk8]
    exact qpn_upper_bound_le_eight h_qpn hk1 hk8
  · rw [omegaUpperBound_eq_large (by omega)]
    have hpref := qpn_prefix_upper_bound h_qpn N.primeFactors.card hk1 ∅
      (Finset.empty_subset _) (by simp)
    simp only [Finset.prod_empty] at hpref
    have hk2 : N.primeFactors.card = (N.primeFactors.card - 2) + 2 := by omega
    rw [hk2] at hpref ⊢
    simpa only [omegaUpperBoundAux, one_pow, mul_one] using hpref

/-- **Monotone `ω(N)` Ceiling**: `IsQuasiperfect N → ω(N) ≤ k → N < omegaUpperBound k`. -/
@[ualbf_core_theorem]
theorem qpn_upper_bound_of_omega_le {N k : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k) :
    N < omegaUpperBound k :=
  lt_of_lt_of_le (qpn_upper_bound_by_omega h_qpn) (omegaUpperBound_mono h_omega)

/-- **Terminal Real Square-Root Prime-Power Ceiling**: combines
    `qpn_cofactor_pow_lt_sqrt_bound` with `qpn_upper_bound_of_omega_le` to bound
    every exact prime-power divisor `p^(2a) ‖ N` unconditionally by `omegaUpperBound k`. -/
theorem qpn_cofactor_pow_lt_sqrt_omega_bound {N k p a : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k)
    (hp : p.Prime) (ha : 1 ≤ a) (h_exact : ExactValuation p (2 * a) N) :
    ((p ^ (2 * a) : ℕ) : ℝ) <
      ((p : ℝ) + Real.sqrt ((p : ℝ) ^ 2 + 8 * (omegaUpperBound k : ℝ))) / 2 := by
  have hsqrt := qpn_cofactor_pow_lt_sqrt_bound h_qpn hp ha h_exact
  have hN_lt : (N : ℝ) < (omegaUpperBound k : ℝ) := by
    exact_mod_cast qpn_upper_bound_of_omega_le h_qpn h_omega
  have hrad_le : (p : ℝ) ^ 2 + 8 * (N : ℝ) ≤ (p : ℝ) ^ 2 + 8 * (omegaUpperBound k : ℝ) := by
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hrad_le
  linarith

/-- **Unconditional Finiteness for Bounded `ω(N)`**: unconditional counterpart to
    `ABCBridge.qpn_abc_powerful_finiteness`. -/
@[ualbf_core_theorem]
theorem qpn_finite_of_omega_le (k : ℕ) :
    Set.Finite {N : ℕ | IsQuasiperfect N ∧ N.primeFactors.card ≤ k} := by
  apply (Set.finite_Iic (omegaUpperBound k)).subset
  intro N ⟨h_qpn, h_omega⟩
  exact Nat.le_of_lt (qpn_upper_bound_of_omega_le h_qpn h_omega)

/-- **Branch-Closing Pruning Theorem**: any branch with `ω(N) ≤ k` and a proven
    lower bound `L ≤ N` closes immediately whenever `omegaUpperBound k ≤ L`. -/
@[ualbf_core_theorem]
theorem qpn_omega_branch_close {N k L : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k)
    (h_lower : L ≤ N) (h_ceil : omegaUpperBound k ≤ L) :
    False := by
  have := qpn_upper_bound_of_omega_le h_qpn h_omega
  omega

/-- **Kernel `BranchCtx` Branch-Closing Theorem**: wired into
    `UALBF.Certificate.Soundness.CtxHolds`; any certificate branch whose forced
    divisor `ctx.forcedDiv` meets or exceeds `omegaUpperBound k` with `ω(N) ≤ k`
    closes immediately. -/
@[ualbf_core_theorem]
theorem qpn_ctx_omega_branch_close {ctx : UALBF.Certificate.BranchCtx} {N k : ℕ}
    (hctx : UALBF.Certificate.Soundness.CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k)
    (h_ceil : omegaUpperBound k ≤ ctx.forcedDiv) :
    False :=
  qpn_omega_branch_close h_qpn h_omega
    (Nat.le_of_dvd h_qpn.1 (UALBF.Certificate.Soundness.forcedDiv_dvd hctx)) h_ceil

end UALBF.QPN.UpperBoundByOmega
