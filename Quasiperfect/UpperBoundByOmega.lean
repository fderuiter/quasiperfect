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

Pairs the universal `p_i`-adic cofactor identity (`Quasiperfect.CofactorIdentity`)
with Sylvester-sequence / Nielsen–Yamada abundancy-gap bounding (`NumberTheory.EulerProduct`)
to prove an unconditional effective upper bound `N < omegaUpperBound N.primeFactors.card`
for every quasiperfect number `N`, complementing the conditional ABC bounds in
`Quasiperfect.ABCBridge`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-! ### Explicit Effective Upper-Bound Function `F(k)` -/

/-- Single Sylvester-sequence abundancy-gap step bound on the updated prefix product `A'`. -/
def omegaStepBound (m A : ℕ) : ℕ :=
  6 * m * A ^ 2 * (2 * m * A) ^ (2 ^ m - 1)

/-- Recursive effective upper bound `F(m, A)` on any quasiperfect number `N` with
    already-fixed unitary prefix product `≤ A` and `m` remaining distinct prime factors. -/
def omegaUpperBoundAux : ℕ → ℕ → ℕ
  | 0, A => A
  | 1, A => 4 * A ^ 2
  | m + 2, A => omegaUpperBoundAux (m + 1) (omegaStepBound (m + 2) A)

/-- Unconditional effective upper bound `F(ω(N))` on any quasiperfect number `N`
    with `ω(N) = k` distinct prime factors. -/
def omegaUpperBound (k : ℕ) : ℕ :=
  omegaUpperBoundAux k 1

lemma omegaStepBound_mono_A {m A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) :
    omegaStepBound m A₁ ≤ omegaStepBound m A₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul_left (6 * m) (Nat.pow_le_pow_left hA 2))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2 * m) hA) _)

lemma omegaStepBound_mono_m {m₁ m₂ A : ℕ} (hm : m₁ ≤ m₂) (hA : 1 ≤ A) :
    omegaStepBound m₁ A ≤ omegaStepBound m₂ A := by
  unfold omegaStepBound
  by_cases hm1 : m₁ = 0
  · subst hm1; simp
  · have hm2 : 1 ≤ m₂ := by omega
    have hpow : (2 * m₁ * A) ^ (2 ^ m₁ - 1) ≤ (2 * m₂ * A) ^ (2 ^ m₂ - 1) :=
      le_trans (Nat.pow_le_pow_left (by nlinarith) _)
        (Nat.pow_le_pow_right (by nlinarith)
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hm) 1))
    exact Nat.mul_le_mul (Nat.mul_le_mul_right (A ^ 2) (Nat.mul_le_mul_left 6 hm)) hpow

lemma omegaUpperBoundAux_mono_A (m : ℕ) {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) :
    omegaUpperBoundAux m A₁ ≤ omegaUpperBoundAux m A₂ := by
  induction m generalizing A₁ A₂ with
  | zero => exact hA
  | succ m ih =>
    cases m with
    | zero => exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hA 2)
    | succ m' => exact ih (omegaStepBound_mono_A hA)

lemma lt_omegaUpperBoundAux_of_pos {m A : ℕ} (hm : 1 ≤ m) (hA : 1 ≤ A) :
    A < omegaUpperBoundAux m A := by
  induction m generalizing A with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => dsimp only [omegaUpperBoundAux]; nlinarith
    | succ m' =>
      dsimp only [omegaUpperBoundAux]
      have h1 : 1 ≤ (2 * (m' + 2) * A) ^ (2 ^ (m' + 2) - 1) :=
        Nat.one_le_pow _ _ (by nlinarith)
      have hstep : A < omegaStepBound (m' + 2) A := by
        unfold omegaStepBound
        have h2 := Nat.le_mul_of_pos_right (6 * (m' + 2) * A ^ 2) h1
        nlinarith
      exact lt_trans hstep (ih (by omega) (by omega))

lemma omegaUpperBoundAux_mono_m {m₁ m₂ A : ℕ} (hm : m₁ ≤ m₂) (hA : 1 ≤ A) :
    omegaUpperBoundAux m₁ A ≤ omegaUpperBoundAux m₂ A := by
  suffices hsucc : ∀ m A, 1 ≤ A → omegaUpperBoundAux m A ≤ omegaUpperBoundAux (m + 1) A by
    induction hm with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (hsucc k A hA)
  intro m
  induction m with
  | zero => intro A hA; dsimp only [omegaUpperBoundAux]; nlinarith
  | succ m ih =>
    cases m with
    | zero =>
      intro A hA; dsimp only [omegaUpperBoundAux]
      have h1 : 1 ≤ (2 * 2 * A) ^ (2 ^ 2 - 1) := Nat.one_le_pow _ _ (by nlinarith)
      have hA_le : A ≤ omegaStepBound 2 A := by
        unfold omegaStepBound
        have h2 := Nat.le_mul_of_pos_right (6 * 2 * A ^ 2) h1
        nlinarith
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hA_le 2)
    | succ m' =>
      intro A hA; dsimp only [omegaUpperBoundAux]
      have h1 : 1 ≤ (2 * (m' + 2) * A) ^ (2 ^ (m' + 2) - 1) :=
        Nat.one_le_pow _ _ (by nlinarith)
      have hstep_pos : 1 ≤ omegaStepBound (m' + 2) A := by
        unfold omegaStepBound; exact Nat.mul_pos (by nlinarith) h1
      exact le_trans (ih (omegaStepBound (m' + 2) A) hstep_pos)
        (omegaUpperBoundAux_mono_A (m' + 2) (omegaStepBound_mono_m (by omega) hA))

lemma omegaUpperBound_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    omegaUpperBound k₁ ≤ omegaUpperBound k₂ :=
  omegaUpperBoundAux_mono_m hk le_rfl

/-! ### Unitary Prefix Split & Base Case -/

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

/-- Base case `m = 1` of the prefix induction: closes directly via `CofactorIdentity`. -/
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
  have hcof := qpn_cofactor_pow_lt_two_mul_cofactor_add_prime h_qpn hp_prime ha_ge1 h_exact
  have hr_eq : N / p ^ (2 * a) = A := by
    rw [hN_eq, Nat.mul_div_cancel_left A (Nat.pow_pos hp_prime.pos)]
  rw [hr_eq] at hcof
  have hpow_lt : p ^ (2 * a) < 4 * A := by have := lt_of_le_of_lt hcof.1 hcof.2; omega
  calc N = A * p ^ (2 * a) := by rw [hN_eq, Nat.mul_comm]
    _ < A * (4 * A) := Nat.mul_lt_mul_of_pos_left hpow_lt hA_pos
    _ = 4 * A ^ 2 := by ring

/-! ### Core Sylvester–Cofactor Prefix Induction -/

/-- **Prefix-Aware Upper Bound**: for any quasiperfect `N` and `S ⊆ N.primeFactors`
    with `m = (N.primeFactors \ S).card ≥ 1`, `N < omegaUpperBoundAux m A`. -/
theorem qpn_prefix_upper_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (S : Finset ℕ), S ⊆ N.primeFactors →
      (N.primeFactors \ S).card = m →
      N < omegaUpperBoundAux m (∏ p ∈ S, p ^ N.factorization p) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => intro S hS hcard; exact qpn_prefix_base_case h_qpn hS hcard
    | succ m' =>
      intro S hS hcard
      set M := m' + 2
      set T := N.primeFactors \ S
      set A := ∏ p ∈ S, p ^ N.factorization p
      set B := ∏ p ∈ T, p ^ N.factorization p
      obtain ⟨hmul, hcop, hA_pos, hB_pos, hoddSigA, habA, habB⟩ := unitary_split_props h_qpn hS
      change N = A * B at hmul; change Nat.Coprime A B at hcop
      change 0 < A at hA_pos; change 0 < B at hB_pos; change Odd (sigma A) at hoddSigA
      set L := T.sort (· ≤ ·)
      have hL_len : L.length = M := by dsimp only [L]; rw [Finset.length_sort]; exact hcard
      set f : ℕ → ℕ := fun i => L.getD i 0
      have hf_eq : ∀ i (hi : i < M), f i = L[i]'(by rw [hL_len]; exact hi) := fun i hi => by
        dsimp only [f, List.getD]; simp [List.getElem?_eq_getElem (by rw [hL_len]; exact hi)]
      have hf_mem : ∀ i < M, f i ∈ T := fun i hi => by
        rw [hf_eq i hi]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by rw [hL_len]; exact hi))
      have hf_prime : ∀ i < M, (f i).Prime := fun i hi =>
        Nat.prime_of_mem_primeFactors (Finset.sdiff_subset (hf_mem i hi))
      have hf_odd : ∀ i < M, Odd (f i) := fun i hi => by
        obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors (Finset.sdiff_subset (hf_mem i hi))
        have hodd_N := (qpn_is_odd_square h_qpn).1
        rw [hc, Nat.odd_mul] at hodd_N; exact hodd_N.1
      have hf_ge3 : ∀ i < M, 3 ≤ f i := fun i hi => by
        have := (hf_prime i hi).two_le; obtain ⟨k, hk⟩ := hf_odd i hi; omega
      set P : ℕ → ℚ := fun t =>
        abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1))
      have hB_gt1 : 1 < B := by
        have h0 := hf_mem 0 (by omega); have hp0 := hf_prime 0 (by omega)
        have hv0 := qpn_factorization_ge_two h_qpn (Finset.sdiff_subset h0)
        have h1 : 1 < (f 0) ^ N.factorization (f 0) :=
          lt_of_lt_of_le hp0.one_lt (by simpa using Nat.pow_le_pow_right hp0.pos (by omega : 1 ≤ _))
        exact lt_of_lt_of_le h1 (Nat.le_of_dvd hB_pos (Finset.dvd_prod_of_mem _ h0))
      have hsigA_lt := qpn_proper_unitary_sigma_lt_two_mul h_qpn hA_pos hB_gt1 hmul hcop
      have hP0_lt : P 0 < 2 := by
        dsimp only [P]; rw [Finset.range_zero, Finset.prod_empty, mul_one]
        unfold abundancy_index; rw [div_lt_iff₀ (by exact_mod_cast hA_pos)]
        exact_mod_cast hsigA_lt
      have h2_lt_PM : (2 : ℚ) < P M := by
        have hB_lt : abundancy_index B < ∏ i ∈ Finset.range M, ((f i : ℚ) / ((f i : ℚ) - 1)) := by
          rw [habB, prod_finset_eq_prod_range_sort T, hL_len]
          exact Finset.prod_lt_prod_of_nonempty
            (fun i hi => abundancy_prime_pow_pos (hf_prime i (Finset.mem_range.mp hi)) _)
            (fun i hi => abundancy_prime_pow_lt_euler (hf_prime i (Finset.mem_range.mp hi)) _)
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        have h2_lt_N : (2 : ℚ) < abundancy_index N := by
          unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
          push_cast; linarith
        have hA_ab_pos : (0 : ℚ) < abundancy_index A :=
          div_pos (by exact_mod_cast one_le_sigma hA_pos) (by exact_mod_cast hA_pos)
        calc (2 : ℚ) < abundancy_index A * abundancy_index B := by
              rw [← abundancy_index_mul hcop, ← hmul]; exact h2_lt_N
          _ < P M := mul_lt_mul_of_pos_left hB_lt hA_ab_pos
      have hex : ∃ t, t ≤ M ∧ (2 : ℚ) < P t := ⟨M, le_rfl, h2_lt_PM⟩
      classical
      set r := Nat.find hex
      have hr_le : r ≤ M := (Nat.find_spec hex).1
      have hPr_gt : (2 : ℚ) < P r := (Nat.find_spec hex).2
      have hr_pos : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0] at hPr_gt; linarith [hP0_lt]
      have hPt_lt : ∀ t < r, P t < 2 := fun t ht => by
        have hle : P t ≤ 2 := by
          by_contra hgt; exact Nat.find_min hex ht ⟨by omega, lt_of_not_ge hgt⟩
        exact lt_of_le_of_ne hle (partialEuler_ne_two hA_pos hoddSigA f
          (fun i hi => ⟨hf_odd i (by omega), hf_ge3 i (by omega)⟩))
      have hprod_f_le : ∏ i ∈ Finset.range r, f i ≤ (2 * M * A) ^ (2 ^ M - 1) := by
        have h1 := sylvester_prod_bound f fun t ht =>
          sylvester_step_of_partialEuler_lt_two hA_pos (one_le_sigma hA_pos) hsigA_lt
            (by omega) hf_ge3
            (fun s hs => by
              rw [hf_eq t (by omega), hf_eq (t + s) (by omega)]
              simpa [Nat.add_sub_cancel_left] using
                sorted_getElem_add_le (Finset.pairwise_sort T (· ≤ ·))
                  (Finset.sort_nodup T (· ≤ ·)) (Nat.le_add_right t s) (by rw [hL_len]; omega))
            (hPt_lt t ht) h2_lt_PM
        exact le_trans h1 (Nat.pow_le_pow_right (by dsimp only [M]; nlinarith)
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hr_le) 1))
      have hPr_lt_3 : P r < 3 := by
        have hprev := hPt_lt (r - 1) (by omega)
        have hprev_pos : (0 : ℚ) < P (r - 1) :=
          mul_pos (div_pos (by exact_mod_cast one_le_sigma hA_pos) (by exact_mod_cast hA_pos))
            (Finset.prod_pos fun i hi => by
              have : (3 : ℚ) ≤ (f i : ℚ) := by
                exact_mod_cast hf_ge3 i (by have := Finset.mem_range.mp hi; omega)
              exact div_pos (by linarith) (by linarith))
        have hstep : P r = P (r - 1) * ((f (r - 1) : ℚ) / ((f (r - 1) : ℚ) - 1)) := by
          dsimp only [P]; conv_lhs => rw [show r = (r - 1) + 1 by omega]
          rw [Finset.prod_range_succ, mul_assoc]
        have hfac : (f (r - 1) : ℚ) / ((f (r - 1) : ℚ) - 1) ≤ 3 / 2 := by
          have : (3 : ℚ) ≤ (f (r - 1) : ℚ) := by exact_mod_cast hf_ge3 (r - 1) (by omega)
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        rw [hstep]; nlinarith
      have hAf_pos : (0 : ℚ) < ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hA_pos (Finset.prod_pos fun i hi =>
          (hf_prime i (by have := Finset.mem_range.mp hi; omega)).pos))
      have hPr_gap : 1 / ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) ≤ P r - 2 :=
        partialEuler_gap_lower_bound hA_pos (fun i hi => hf_ge3 i (by omega)) hPr_gt
      set Rset : Finset ℕ := (Finset.range r).image f
      have hf_inj : Set.InjOn f (Finset.range r) := fun i hi j hj heq => by
        rw [hf_eq i (by have := Finset.mem_range.mp hi; omega),
          hf_eq j (by have := Finset.mem_range.mp hj; omega)] at heq
        exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup T (· ≤ ·))).mp heq
      have hR_sub_T : Rset ⊆ T := fun p hp => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact hf_mem i (by have := Finset.mem_range.mp hi; omega)
      have hSR_sub : S ∪ Rset ⊆ N.primeFactors :=
        Finset.union_subset hS (Finset.Subset.trans hR_sub_T Finset.sdiff_subset)
      have hSR_disj : Disjoint S Rset := Disjoint.mono_right hR_sub_T disjoint_sdiff
      set D := ∏ p ∈ S ∪ Rset, p ^ N.factorization p
      have hD_ab : abundancy_index D =
          P r * ∏ i ∈ Finset.range r, (1 - 1 / ((f i : ℚ) ^ (N.factorization (f i) + 1))) := by
        obtain ⟨_, _, _, _, _, habD, _⟩ := unitary_split_props h_qpn hSR_sub
        rw [habD, Finset.prod_union hSR_disj, ← habA, Finset.prod_image (fun i hi j hj => hf_inj hi hj)]
        dsimp only [P]; rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i hi => ?_
        exact abundancy_prime_pow_eq (hf_prime i (by have := Finset.mem_range.mp hi; omega)) _
      have hbranch : N < omegaUpperBoundAux (m' + 1) (omegaStepBound M A) ∨
          ∏ i ∈ Finset.range r, (1 - 1 / ((f i : ℚ) ^ (N.factorization (f i) + 1))) <
            1 - 1 / (6 * ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ)) := by
        by_cases hrm : r < M
        · right
          obtain ⟨hmulD, hcopD, hD_pos, hE_pos, _, _, _⟩ := unitary_split_props h_qpn hSR_sub
          have hcard_lt : (S ∪ Rset).card < N.primeFactors.card := by
            rw [Finset.card_union_of_disjoint hSR_disj, Finset.card_image_of_injOn hf_inj,
              Finset.card_range]
            have hT_c : N.primeFactors.card - S.card = M := by
              rw [← Finset.card_sdiff_of_subset hS]; exact hcard
            have := Finset.card_le_card hS; omega
          obtain ⟨q, hqE⟩ := Finset.sdiff_nonempty.mpr (fun hsub =>
            not_le_of_gt hcard_lt (Finset.card_le_card hsub))
          have hq_mem := Finset.sdiff_subset hqE
          have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
          have hq_gt1 : 1 < q ^ N.factorization q :=
            lt_of_lt_of_le hq_prime.one_lt (by
              have := qpn_factorization_ge_two h_qpn hq_mem
              simpa using Nat.pow_le_pow_right hq_prime.pos (by omega : 1 ≤ _))
          have hE_gt1 : 1 < ∏ p ∈ N.primeFactors \ (S ∪ Rset), p ^ N.factorization p :=
            lt_of_lt_of_le hq_gt1 (Nat.le_of_dvd hE_pos (Finset.dvd_prod_of_mem _ hqE))
          have hD_ab_lt : abundancy_index D < 2 := by
            unfold abundancy_index; rw [div_lt_iff₀ (by exact_mod_cast hD_pos)]
            exact_mod_cast qpn_proper_unitary_sigma_lt_two_mul h_qpn hD_pos hE_gt1 hmulD hcopD
          exact abundancy_gap_product_lt hPr_gt hPr_lt_3 hAf_pos hPr_gap (by rw [← hD_ab]; linarith)
        · have hr_eq_M : r = M := by omega
          have hD_eq_N : D = N := by
            have hR_eq_T : Rset = T := Finset.eq_of_subset_of_card_le hR_sub_T (by
              rw [Finset.card_image_of_injOn hf_inj, Finset.card_range, hr_eq_M, hcard])
            dsimp only [D]; rw [hR_eq_T, Finset.union_sdiff_of_subset hS]
            exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
          by_cases hearly : (P r - 2) / 2 ≤ 1 / (N : ℚ)
          · left
            have hN_le : N ≤ 2 * (A * ∏ i ∈ Finset.range r, f i) := by
              have h1 : 1 / (2 * ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ)) ≤ 1 / (N : ℚ) := by
                have : 1 / (2 * ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ)) =
                    (1 / ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ)) / 2 := by ring
                linarith
              rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast h_qpn.1)] at h1
              exact_mod_cast (by linarith : (N : ℚ) ≤ 2 * ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ))
            have hN_lt_step : N < omegaStepBound M A := by
              unfold omegaStepBound
              have h1 : 2 * (A * ∏ i ∈ Finset.range r, f i) ≤ 2 * A * (2 * M * A) ^ (2 ^ M - 1) := by
                calc 2 * (A * ∏ i ∈ Finset.range r, f i) = 2 * A * ∏ i ∈ Finset.range r, f i := by ring
                  _ ≤ 2 * A * (2 * M * A) ^ (2 ^ M - 1) := Nat.mul_le_mul_left _ hprod_f_le
              have h2A : 2 * A < 6 * M * A ^ 2 := by dsimp only [M]; nlinarith
              have hpos : 0 < 2 * M * A := by dsimp only [M]; nlinarith
              exact lt_of_le_of_lt (le_trans hN_le h1)
                (Nat.mul_lt_mul_of_pos_right h2A (Nat.pow_pos hpos))
            exact lt_trans hN_lt_step (lt_omegaUpperBoundAux_of_pos (by omega) (by omega))
          · right
            have hN_inv_lt : 1 / (N : ℚ) < (P r - 2) / 2 := lt_of_not_ge hearly
            have hD_ab_eq : abundancy_index D = 2 + 1 / (N : ℚ) := by
              rw [hD_eq_N]; unfold abundancy_index; rw [h_qpn.2]
              have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h_qpn.1.ne'
              push_cast; field_simp [hN_ne]
            exact abundancy_gap_product_lt hPr_gt hPr_lt_3 hAf_pos hPr_gap
              (by rw [← hD_ab, hD_ab_eq]; linarith)
      rcases hbranch with hdone | hprod_lt
      · exact hdone
      · obtain ⟨i, hi_lt, hpow_le⟩ := extract_bounded_factor hA_pos hr_pos hr_le
          (fun j hj => hf_ge3 j (by omega)) hprod_f_le hprod_lt
        set p := f i
        have hp_T := hf_mem i (by omega)
        have hS'_sub := Finset.insert_subset (Finset.sdiff_subset hp_T) hS
        have hT'_card : (N.primeFactors \ insert p S).card = m' + 1 := by
          have hEq : N.primeFactors \ insert p S = T.erase p := by
            ext q; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [hEq, Finset.card_erase_of_mem hp_T, hcard]; omega
        have hA'_le : ∏ q ∈ insert p S, q ^ N.factorization q ≤ omegaStepBound M A := by
          rw [Finset.prod_insert (Finset.mem_sdiff.mp hp_T).2]; unfold omegaStepBound
          calc p ^ N.factorization p * A
              ≤ (6 * M * A * (2 * M * A) ^ (2 ^ M - 1)) * A := Nat.mul_le_mul_right A hpow_le
            _ = 6 * M * A ^ 2 * (2 * M * A) ^ (2 ^ M - 1) := by ring
        exact lt_of_lt_of_le (ih (by omega) (insert p S) hS'_sub hT'_card)
          (omegaUpperBoundAux_mono_A (m' + 1) hA'_le)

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
  have hcard_pos : 1 ≤ N.primeFactors.card := by
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, h_qpn.1.ne'⟩⟩
  simpa only [Finset.prod_empty, omegaUpperBound] using
    qpn_prefix_upper_bound h_qpn N.primeFactors.card hcard_pos ∅ (Finset.empty_subset _) (by simp)

/-- **Monotone `ω(N)` Ceiling**: `IsQuasiperfect N → ω(N) ≤ k → N < omegaUpperBound k`. -/
@[ualbf_core_theorem]
theorem qpn_upper_bound_of_omega_le {N k : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k) :
    N < omegaUpperBound k :=
  lt_of_lt_of_le (qpn_upper_bound_by_omega h_qpn) (omegaUpperBound_mono h_omega)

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
