import NumberTheory.Basic
import NumberTheory.DivisorSum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Interval.Finset.Nat

/-!
# Pure Euler Product Identities

Algebraic decomposition of the Euler totient ratio `N / φ(N)` into abundancy
index times correction factor product, plus telescoping odd Euler product bounds.
-/

namespace NumberTheory.EulerProduct

open Nat
open Finset
open UALBF.Pure.DivisorSum

/--
  Local prime-power identity: p/(p-1) = sigma(p^v)/p^v * p^{v+1}/(p^{v+1}-1).
  This decomposes each Euler factor into an abundancy contribution times a
  correction factor, and is the algebraic backbone of `totient_ratio_decomp`.
-/
lemma euler_factor_decomp (p v : ℕ) (hp : p.Prime) (hv : v ≥ 1) :
    (p : ℚ) / (p - 1) =
    (∑ k ∈ Finset.range (v + 1), (p : ℚ) ^ k) / (p : ℚ) ^ v *
    ((p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1)) := by
  have _hp2 : (p : ℕ) ≥ 2 := hp.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hp_ne_one : (p : ℚ) ≠ 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
    linarith
  have _hp_sub_ne : (p : ℚ) - 1 ≠ 0 := sub_ne_zero_of_ne hp_ne_one
  have _hp_pow_v_ne : (p : ℚ) ^ v ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
  have _hp_pow_v1_sub_ne : (p : ℚ) ^ (v + 1) - 1 ≠ 0 := by
    have _h1 : (1 : ℚ) < (p : ℚ) ^ (v + 1) := by
      have hp_gt_one : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
      calc (1 : ℚ) = 1 ^ (v + 1) := (one_pow _).symm
        _ < (p : ℚ) ^ (v + 1) :=
          pow_lt_pow_left₀ hp_gt_one (by linarith) (by omega)
    linarith
  have h_geom : ∑ k ∈ Finset.range (v + 1), (p : ℚ) ^ k =
      ((p : ℚ) ^ (v + 1) - 1) / ((p : ℚ) - 1) := by
    rw [geom_sum_eq hp_ne_one]
  rw [h_geom]
  field_simp
  ring

/--
  Euler-product identity for the totient ratio:
  `N / φ(N) = ∏_{p ∣ N} p / (p - 1)` for every positive integer `N > 0`.
-/
lemma totient_ratio_eq_prod_primeFactors {N : ℕ} (hN : 0 < N) :
    (N : ℚ) / (N.totient : ℚ) =
    ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hT_pos : (0 : ℚ) < (N.totient : ℚ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hN)
  have hT_ne_zero : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
  have h_id := Nat.totient_mul_prod_primeFactors N
  have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
      (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_prime := (Nat.mem_primeFactors.mp hp).1
      have hp_ge : 1 ≤ p := by have := hp_prime.two_le; omega
      rw [Nat.cast_sub hp_ge, Nat.cast_one]
    have h_cast_id : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
        (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by
      exact_mod_cast h_id
    rw [Nat.cast_mul, Nat.cast_prod] at h_cast_id
    rw [Nat.cast_mul, h_cast_pred] at h_cast_id
    exact h_cast_id
  have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    linarith
  rw [Finset.prod_div_distrib]
  rw [div_eq_div_iff hT_ne_zero h_prod_pred_ne]
  linarith [h_id_q]

/--
  Global multiplicative identity: N/phi(N) = H(N) * prod p^{v+1}/(p^{v+1}-1).
  Decomposes the Euler totient ratio into the abundancy index times a
  correction factor product over all prime factors.
-/
lemma totient_ratio_decomp {N : ℕ} (hN : N > 1) :
    (N : ℚ) / (N.totient : ℚ) =
    abundancy_index N * ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
  have hN_ne : N ≠ 0 := by omega
  have h_supp : N.factorization.support = N.primeFactors := rfl
  have h_sigma : sigma N = (∏ p ∈ N.primeFactors,
      ∑ k ∈ Finset.range (N.factorization p + 1), p ^ k) := by
    rw [sigma_eq_prod_primeFactors hN_ne]
    exact Finset.prod_congr rfl fun p hp =>
      sigma_pp_eq_geom (Nat.prime_of_mem_primeFactors hp)
  have H_N_eq : N = (∏ p ∈ N.primeFactors, p ^ N.factorization p) := by
    have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
    calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
      _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by rw [h_supp]
  have h_rhs : abundancy_index N * ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    unfold abundancy_index
    rw [h_sigma]
    push_cast
    conv_lhs => rw [show (N : ℚ) = ↑(∏ p ∈ N.primeFactors, p ^ N.factorization p) from by
      exact_mod_cast H_N_eq]
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have h_vp_ge1 : N.factorization p ≥ 1 :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    exact (euler_factor_decomp p (N.factorization p) hp_prime h_vp_ge1).symm
  have h_lhs : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
    totient_ratio_eq_prod_primeFactors (by omega)
  rw [h_lhs, h_rhs]

/-- Monotonicity of the Euler factor `x / (x - 1)`: larger integers give smaller factors. -/
lemma euler_factor_le_of_le {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    (a : ℚ) / ((a : ℚ) - 1) ≤ (b : ℚ) / ((b : ℚ) - 1) := by
  have ha_q : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (show 2 ≤ a by omega)
  have hb_q : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hab_q : (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Local squaring bound: `(m / (m - 1))^2 < m / (m - 2)` for every `m ≥ 3`. -/
lemma euler_factor_sq_lt_sub_two {m : ℕ} (hm : 3 ≤ m) :
    ((m : ℚ) / ((m : ℚ) - 1)) ^ 2 < (m : ℚ) / ((m : ℚ) - 2) := by
  have hm_q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have h1 : (0 : ℚ) < (m : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (m : ℚ) - 2 := by linarith
  rw [div_pow, div_lt_div_iff₀ (pow_pos h1 2) h2]
  nlinarith

/-- Auxiliary cardinality induction for `odd_euler_prod_sq_lt`. -/
private lemma odd_euler_prod_sq_lt_aux :
    ∀ k : ℕ, 1 ≤ k → ∀ (S : Finset ℕ) (m : ℕ), 3 ≤ m → S.card = k →
      (∀ p ∈ S, p % 2 = 1) → (∀ p ∈ S, m ≤ p) →
      (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 <
        ((m : ℚ) + 2 * (k : ℚ) - 2) / ((m : ℚ) - 2) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ S m hm hcard h_odd h_ge
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p0 := S.min' hne
    have hp0_mem : p0 ∈ S := Finset.min'_mem S hne
    have hp0_ge : m ≤ p0 := h_ge p0 hp0_mem
    have hp0_odd : p0 % 2 = 1 := h_odd p0 hp0_mem
    have h_factor_pos : (0 : ℚ) < (p0 : ℚ) / ((p0 : ℚ) - 1) := by
      have : (3 : ℚ) ≤ (p0 : ℚ) := by exact_mod_cast (show 3 ≤ p0 by omega)
      exact div_pos (by linarith) (by linarith)
    have h_factor_le : (p0 : ℚ) / ((p0 : ℚ) - 1) ≤ (m : ℚ) / ((m : ℚ) - 1) :=
      euler_factor_le_of_le (by omega) hp0_ge
    have h_p0_sq_lt : ((p0 : ℚ) / ((p0 : ℚ) - 1)) ^ 2 < (m : ℚ) / ((m : ℚ) - 2) := by
      calc ((p0 : ℚ) / ((p0 : ℚ) - 1)) ^ 2
          ≤ ((m : ℚ) / ((m : ℚ) - 1)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt h_factor_pos) h_factor_le 2
        _ < (m : ℚ) / ((m : ℚ) - 2) := euler_factor_sq_lt_sub_two hm
    set S' := S.erase p0
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hp0_mem, hcard]
      omega
    have h_prod_split : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((p0 : ℚ) / ((p0 : ℚ) - 1)) * ∏ p ∈ S', ((p : ℚ) / ((p : ℚ) - 1)) :=
      (Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) hp0_mem).symm
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hS'_empty : S' = ∅ := Finset.card_eq_zero.mp hS'_card
      rw [h_prod_split, hS'_empty, Finset.prod_empty, mul_one]
      have h_rhs : ((m : ℚ) + 2 * ((0 + 1 : ℕ) : ℚ) - 2) / ((m : ℚ) - 2) =
          (m : ℚ) / ((m : ℚ) - 2) := by
        push_cast
        ring
      rw [h_rhs]
      exact h_p0_sq_lt
    · have hS'_odd : ∀ p ∈ S', p % 2 = 1 :=
        fun p hp => h_odd p (Finset.mem_of_mem_erase hp)
      have hS'_ge : ∀ p ∈ S', m + 2 ≤ p := by
        intro p hp
        have hp_ne : p ≠ p0 := (Finset.mem_erase.mp hp).1
        have hp_mem : p ∈ S := (Finset.mem_erase.mp hp).2
        have hp_ge_p0 : p0 ≤ p := Finset.min'_le S p hp_mem
        have hp_odd := h_odd p hp_mem
        omega
      have h_ih := ih hk_pos S' (m + 2) (by omega) hS'_card hS'_odd hS'_ge
      have h_S'_nonneg : (0 : ℚ) ≤ (∏ p ∈ S', ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 :=
        sq_nonneg _
      have hm_q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have h_m_div_pos : (0 : ℚ) < (m : ℚ) / ((m : ℚ) - 2) :=
        div_pos (by linarith) (by linarith)
      have h_tel : (m : ℚ) / ((m : ℚ) - 2) *
          ((((m + 2 : ℕ) : ℚ) + 2 * (k : ℚ) - 2) / (((m + 2 : ℕ) : ℚ) - 2)) =
          ((m : ℚ) + 2 * ((k + 1 : ℕ) : ℚ) - 2) / ((m : ℚ) - 2) := by
        push_cast
        have hm_sub : ((m : ℚ) + 2) - 2 = (m : ℚ) := by ring
        rw [hm_sub]
        have hm_ne : (m : ℚ) ≠ 0 := by linarith
        have hm2_ne : (m : ℚ) - 2 ≠ 0 := by linarith
        field_simp
        ring
      rw [h_prod_split, mul_pow]
      calc ((p0 : ℚ) / ((p0 : ℚ) - 1)) ^ 2 * (∏ p ∈ S', ((p : ℚ) / ((p : ℚ) - 1))) ^ 2
          ≤ ((m : ℚ) / ((m : ℚ) - 2)) * (∏ p ∈ S', ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_of_lt h_p0_sq_lt) h_S'_nonneg
        _ < ((m : ℚ) / ((m : ℚ) - 2)) *
              ((((m + 2 : ℕ) : ℚ) + 2 * (k : ℚ) - 2) / (((m + 2 : ℕ) : ℚ) - 2)) :=
            mul_lt_mul_of_pos_left h_ih h_m_div_pos
        _ = ((m : ℚ) + 2 * ((k + 1 : ℕ) : ℚ) - 2) / ((m : ℚ) - 2) := h_tel

/-- Pure odd-integer telescoping bound: for any nonempty finite set `S` of odd integers
    `≥ m ≥ 3` of cardinality `k = S.card ≥ 1`,
    `(∏ p ∈ S, p / (p - 1)) ^ 2 < (m + 2 * k - 2) / (m - 2)`. -/
@[ualbf_core_theorem]
theorem odd_euler_prod_sq_lt (S : Finset ℕ) (m : ℕ) (hm : 3 ≤ m)
    (h_ne : S.Nonempty) (h_odd : ∀ p ∈ S, p % 2 = 1) (h_ge : ∀ p ∈ S, m ≤ p) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 <
      ((m : ℚ) + 2 * (S.card : ℚ) - 2) / ((m : ℚ) - 2) :=
  odd_euler_prod_sq_lt_aux S.card (Finset.card_pos.mpr h_ne) S m hm rfl h_odd h_ge

/-- Exact telescoping Euler product:
    `∏_{s=0}^{n-1} (a + s) / (a + s - 1) = (a + n - 1) / (a - 1)` for `a ≥ 2`. -/
lemma telescoping_euler_prod (a n : ℕ) (ha : 2 ≤ a) :
    ∏ s ∈ Finset.range n, (((a + s : ℕ) : ℚ) / (((a + s : ℕ) : ℚ) - 1)) =
      (((a + n : ℕ) : ℚ) - 1) / ((a : ℚ) - 1) := by
  have ha_q : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.add_zero]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (a : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (((a + n : ℕ) : ℚ) - 1) ≠ 0 := by
      have : (a : ℚ) ≤ ((a + n : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right a n
      linarith
    have hcast : (((a + (n + 1) : ℕ) : ℚ) - 1) = ((a + n : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    field_simp [h1, h2]

/-- Top-elements Euler-product comparison: if `S` has at most as many elements as `T`,
    all elements of `T` lie in `[2, M]`, and every element of `S` is `≥ 2` with all
    elements `≤ M` contained in `T`, then `∏_{p ∈ S} p/(p-1) ≤ ∏_{q ∈ T} q/(q-1)`. -/
lemma euler_prod_le_of_top {S T : Finset ℕ} {M : ℕ}
    (hcard : S.card ≤ T.card) (hM2 : 2 ≤ M) (hT : ∀ q ∈ T, 2 ≤ q ∧ q ≤ M)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ (p ≤ M → p ∈ T)) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) := by
  set I := S ∩ T; set S_out := S \ I; set T_rem := T \ I
  have hI_S : I ⊆ S := Finset.inter_subset_left
  have hI_T : I ⊆ T := Finset.inter_subset_right
  have h_card : S_out.card ≤ T_rem.card := by
    have h1 : S_out.card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hI_S
    have h2 : T_rem.card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_T; omega
  have hM2q : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM2
  have h_piv : (1 : ℚ) ≤ (M : ℚ) / ((M : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h_S_out : ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((M : ℚ) / ((M : ℚ) - 1)) ^ S_out.card := by
    calc ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ S_out, ((M : ℚ) / ((M : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (Finset.mem_sdiff.mp hp).1).1
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpS := (Finset.mem_sdiff.mp hp).1
            have hpT : p ∉ T := fun hT => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨hpS, hT⟩)
            have hMp : M ≤ p := by by_contra hlt; exact hpT ((hS p hpS).2 (by omega))
            exact euler_factor_le_of_le hM2 hMp
      _ = ((M : ℚ) / ((M : ℚ) - 1)) ^ S_out.card := by rw [Finset.prod_const]
  have h_T_rem : ((M : ℚ) / ((M : ℚ) - 1)) ^ T_rem.card ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
    calc ((M : ℚ) / ((M : ℚ) - 1)) ^ T_rem.card
        = ∏ _q ∈ T_rem, ((M : ℚ) / ((M : ℚ) - 1)) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro q hq
            obtain ⟨hq2, hqM⟩ := hT q (Finset.mem_sdiff.mp hq).1
            exact euler_factor_le_of_le hq2 hqM
  have h_I_nn : (0 : ℚ) ≤ ∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg; intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (hI_S hp)).1
    exact div_nonneg (by linarith) (by linarith)
  rw [← Finset.prod_sdiff hI_S, ← Finset.prod_sdiff hI_T]
  exact mul_le_mul_of_nonneg_right
    (le_trans (le_trans h_S_out (pow_le_pow_right₀ h_piv h_card)) h_T_rem) h_I_nn

/-! ### Pure Correction Factor & Abundancy Index Euler-Product Bounds -/

/-- Each correction factor `p^(v+1) / (p^(v+1) - 1)` is positive for prime `p`. -/
lemma correction_factor_pos {p v : ℕ} (hp : Nat.Prime p) :
    (0 : ℚ) < (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have h_pow_pos : (0 : ℚ) < (p : ℚ) ^ (v + 1) := pow_pos hp_pos _
  have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (v + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (v + 1) := pow_le_pow_right₀ hp_ge1 (by omega)
  exact div_pos h_pow_pos (by linarith)

/-- General monotonicity bound for a single prime correction factor:
    if `v ≥ k` and `p` is prime, then `p^(v+1)/(p^(v+1)-1) ≤ p^(k+1)/(p^(k+1)-1)`. -/
lemma correction_factor_le_pow_factor {p v k : ℕ} (hp : Nat.Prime p) (hv : v ≥ k) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤
      (p : ℚ) ^ (k + 1) / ((p : ℚ) ^ (k + 1) - 1) := by
  have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have h_gt1 : (1 : ℚ) < (p : ℚ) ^ (k + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by linarith
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_le : (p : ℚ) ^ (k + 1) ≤ (p : ℚ) ^ (v + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For `p ≥ 7` and `v ≥ 2`: `p^(v+1)/(p^(v+1)-1) ≤ p^3/(p^3-1)`. -/
lemma correction_factor_le_cube_factor {p v : ℕ} (hp : p ≥ 7) (hv : v ≥ 2) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤ (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) := by
  have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
    calc (1 : ℚ) < (7 : ℚ) ^ 3 := by norm_num
      _ ≤ (p : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) 3
  have h_le : (p : ℚ) ^ 3 ≤ (p : ℚ) ^ (v + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `p^3 / (p^3 - 1)` is positive for prime `p`. -/
lemma cube_factor_pos (p : ℕ) (hp : Nat.Prime p) :
    (0 : ℚ) < (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp3 : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
  have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
    calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (p : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) 3
  exact div_pos hp3 (by linarith)

/-- `p^3 / (p^3 - 1) ≥ 1` for prime `p`. -/
lemma cube_factor_ge_one (p : ℕ) (hp : Nat.Prime p) :
    (1 : ℚ) ≤ (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) := by
  have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
    calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (p : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) 3
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- For any positive integer `N`, `abundancy_index N ≤ ∏ p ∈ N.primeFactors, p / (p - 1)`. -/
theorem abundancy_index_le_euler_prod {N : ℕ} (hN : N > 0) :
    abundancy_index N ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  by_cases h1 : N = 1
  · subst h1
    simp [abundancy_index, sigma]
  · have hN_gt1 : N > 1 := by omega
    have h_decomp := totient_ratio_decomp hN_gt1
    have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      totient_ratio_eq_prod_primeFactors hN
    have h_corr_ge1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
      have h_one : (1 : ℚ) = ∏ _p ∈ N.primeFactors, (1 : ℚ) := Finset.prod_const_one.symm
      rw [h_one]
      apply Finset.prod_le_prod
      · intro _ _; norm_num
      · intro p hp
        have hp_prime := (Nat.mem_primeFactors.mp hp).1
        have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
        have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
          calc (1 : ℚ) < (p : ℚ) := by linarith
            _ = (p : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℚ) ^ (N.factorization p + 1) :=
              pow_le_pow_right₀ (by linarith) (by omega)
        rw [le_div_iff₀ (by linarith)]
        linarith
    have h_ab_nn : (0 : ℚ) ≤ abundancy_index N := by
      unfold abundancy_index
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc abundancy_index N
        = abundancy_index N * 1 := (mul_one _).symm
      _ ≤ abundancy_index N * ∏ p ∈ N.primeFactors,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
          mul_le_mul_of_nonneg_left h_corr_ge1 h_ab_nn
      _ = (N : ℚ) / (N.totient : ℚ) := h_decomp.symm
      _ = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_tot_eq

end NumberTheory.EulerProduct
