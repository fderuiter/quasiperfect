import Mathlib.Data.Nat.Factorization.Basic
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import Quasiperfect.Bipartition
import Quasiperfect.Obstruction
/-!
# QPN: Sieve Soundness

Exact valuation theorems proving modular and raycast sieve soundness for
quasiperfect numbers. `ExactValuation` and `exact_val_sigma_dvd` live in
`NumberTheory/Basic.lean`.
-/

namespace UALBF.QPN.SieveSoundness

open UALBF UALBF.QPN.Obstruction UALBF.QPN.Bipartition

/--
  The ModularSieve typeclass provides a generic framework for proving
  that certain modular congruences of sigma(p^(2e)) are forbidden
  because they would imply a forbidden divisibility of sigma(N).
-/
@[ualbf_core_theorem]
class ModularSieve (m : ℕ) where
  cond : ℕ → Prop
  ForbiddenComponent : ℕ → ℕ → Prop
  forbidden_implies_dvd : ∀ (p e : ℕ), ForbiddenComponent p e → m ∣ sigma (p^(2*e))
  obstruction : ∀ (N : ℕ), IsQuasiperfect N → cond N → ¬ (m ∣ sigma N)

/--
  Generic soundness theorem for any instantiation of ModularSieve.
-/
theorem sieve_soundness_generic (m : ℕ) [S : ModularSieve m] {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (h_cond : S.cond N)
  (hp_prime : p.Prime)
  (h_bad : S.ForbiddenComponent p e) :
  ¬ ExactValuation p (2*e) N := by
  intro h_exact
  have h_dvd := exact_val_sigma_dvd hp_prime h_exact
  have h_m_dvd_sigma_p := S.forbidden_implies_dvd p e h_bad
  have h_m_dvd_sigma_N := dvd_trans h_m_dvd_sigma_p h_dvd
  exact S.obstruction N h_qpn h_cond h_m_dvd_sigma_N

/--
  Soundness of the Valuation Sieve.
  If sigma(p^(2e)) contains a prime factor q ≡ 5 or 7 (mod 8),
  then p^(2e) CANNOT exactly divide a Quasiperfect Number N.
-/
@[ualbf_core_theorem]
theorem sieve_soundness {N p e q : ℕ}
  (h_qpn : IsQuasiperfect N)
  (hp_prime : p.Prime)
  (hq_prime : q.Prime)
  (hq_odd : q ≠ 2)
  (h_bad_mod : q % 8 = 5 ∨ q % 8 = 7)
  (h_q_div : q ∣ sigma (p^(2*e))) :
  ¬ ExactValuation p (2*e) N := by
  intro h_exact
  have h_sigma_dvd := exact_val_sigma_dvd hp_prime h_exact
  have h_q_div_sigma_N := dvd_trans h_q_div h_sigma_dvd
  have _h_obstruction := legendre_cattaneo_obstruction h_qpn hq_prime hq_odd h_q_div_sigma_N
  omega

instance : ModularSieve 3 where
  cond N := N % 3 = 0
  ForbiddenComponent p e := sigma (p^(2*e)) % 3 = 0
  forbidden_implies_dvd _p _e h := Nat.dvd_of_mod_eq_zero h
  obstruction N h_qpn h_cond := by
    intro h_dvd
    have _h_mod_zero : sigma N % 3 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    have _h_eq := qpn_mod_3_eq_1 h_qpn (Nat.dvd_of_mod_eq_zero h_cond)
    omega

/--
  Soundness of the Modulo-3 Sieve.
-/
@[ualbf_core_theorem]
theorem sieve_soundness_mod_3 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (h_mod3 : N % 3 = 0)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p^(2*e)) % 3 = 0) :
  ¬ ExactValuation p (2*e) N :=
  sieve_soundness_generic 3 h_qpn h_mod3 hp_prime h_bad_mod

instance ModularSieve9 : ModularSieve 3 where
  cond N := N % 9 = 0
  ForbiddenComponent p e := sigma (p^(2*e)) % 9 = 0 ∨ sigma (p^(2*e)) % 9 = 3 ∨ sigma (p^(2*e)) % 9 = 6
  forbidden_implies_dvd _p _e h := by omega
  obstruction N h_qpn h_cond := by
    intro h_dvd
    have h_9_dvd_N : 9 ∣ N := Nat.dvd_of_mod_eq_zero h_cond
    have _h_mod_3 : sigma N % 3 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    have _h_eq := qpn_mod_9_eq_1 h_qpn h_9_dvd_N
    omega

/--
  Soundness of the Modulo-9 Sieve.
-/
@[ualbf_core_theorem]
theorem sieve_soundness_mod_9 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (h_mod9 : N % 9 = 0)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p^(2*e)) % 9 = 0 ∨ sigma (p^(2*e)) % 9 = 3 ∨ sigma (p^(2*e)) % 9 = 6) :
  ¬ ExactValuation p (2*e) N :=
  sieve_soundness_generic 3 (S := ModularSieve9) h_qpn h_mod9 hp_prime h_bad_mod

instance ModularSieve5 : ModularSieve 5 where
  cond _ := True
  ForbiddenComponent p e := sigma (p^(2*e)) % 5 = 0
  forbidden_implies_dvd _p _e h := Nat.dvd_of_mod_eq_zero h
  obstruction N h_qpn _h_cond := by
    intro h_dvd
    have h_mod_zero : sigma N % 5 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    exact (qpn_mod_5_neq h_qpn).1 h_mod_zero

/--
  Soundness of the Modulo-5 Sieve.
-/
@[ualbf_core_theorem]
theorem sieve_soundness_mod_5 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p^(2*e)) % 5 = 0) :
  ¬ ExactValuation p (2*e) N :=
  sieve_soundness_generic 5 (S := ModularSieve5) h_qpn True.intro hp_prime h_bad_mod

instance ModularSieve7 : ModularSieve 7 where
  cond _ := True
  ForbiddenComponent p e := sigma (p ^ (2 * e)) % 7 = 0
  forbidden_implies_dvd _p _e h := Nat.dvd_of_mod_eq_zero h
  obstruction N h_qpn _h_cond := by
    intro h_dvd
    have h_mod_zero : sigma N % 7 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    exact (qpn_mod_7_neq h_qpn).1 h_mod_zero

/--
  Soundness of the Modulo-7 Sieve.
-/
@[ualbf_core_theorem]
theorem sieve_soundness_mod_7 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p ^ (2 * e)) % 7 = 0) :
  ¬ ExactValuation p (2 * e) N :=
  sieve_soundness_generic 7 (S := ModularSieve7) h_qpn True.intro hp_prime h_bad_mod

instance ModularSieve13 : ModularSieve 13 where
  cond _ := True
  ForbiddenComponent p e := sigma (p ^ (2 * e)) % 13 = 0
  forbidden_implies_dvd _p _e h := Nat.dvd_of_mod_eq_zero h
  obstruction N h_qpn _h_cond := by
    intro h_dvd
    have h_mod_zero : sigma N % 13 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    exact (qpn_mod_13_neq h_qpn).1 h_mod_zero

/--
  Soundness of the Modulo-13 Sieve.
-/
@[ualbf_core_theorem]
theorem sieve_soundness_mod_13 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p ^ (2 * e)) % 13 = 0) :
  ¬ ExactValuation p (2 * e) N :=
  sieve_soundness_generic 13 (S := ModularSieve13) h_qpn True.intro hp_prime h_bad_mod

@[ualbf_core_theorem]
theorem passes_raycast_sieve_spec (z pe pe1 : ℕ) (_hpe : 0 < pe) (_hpe1 : 0 < pe1) :
    ¬ (z % pe = 0 ∧ z % pe1 ≠ 0) ↔ (z % pe ≠ 0 ∨ z % pe1 = 0) := by
  tauto

@[ualbf_core_theorem]
theorem verified_passes_raycast_sieve (z pe pe1 : ℕ) (hpe : 0 < pe) (hpe1 : 0 < pe1) :
    ¬ (z % pe = 0 ∧ z % pe1 ≠ 0) ↔ (z % pe ≠ 0 ∨ z % pe1 = 0) :=
  passes_raycast_sieve_spec z pe pe1 hpe hpe1

/-- Along a progression `z_k = z_0 + k * m * s_l`, the remainder of `2 * n_l * z_k^2 + 1`
    modulo `s_l` is invariant in `k`. -/
theorem raycast_numerator_mod_invariant (n_l s_l z_0 m k : ℕ) :
    (2 * n_l * (z_0 + k * m * s_l) ^ 2 + 1) % s_l = (2 * n_l * z_0 ^ 2 + 1) % s_l := by
  have h_expand :
      2 * n_l * (z_0 + k * m * s_l) ^ 2 + 1 =
        (2 * n_l * z_0 ^ 2 + 1) + s_l * (4 * n_l * m * z_0 * k + 2 * n_l * m ^ 2 * s_l * k ^ 2) := by
    ring
  rw [h_expand, Nat.add_mul_mod_self_left]

/-- Exact closed-form quadratic formula for the quotient `(2 * n_l * (z_0 + k * m * s_l)^2 + 1) / s_l`. -/
theorem raycast_quotient_closed_form (n_l s_l z_0 m k : ℕ) (hs : 0 < s_l) :
    (2 * n_l * (z_0 + k * m * s_l) ^ 2 + 1) / s_l =
      (2 * n_l * z_0 ^ 2 + 1) / s_l + 4 * n_l * m * z_0 * k + 2 * n_l * m ^ 2 * s_l * k ^ 2 := by
  have h_expand :
      2 * n_l * (z_0 + k * m * s_l) ^ 2 + 1 =
        (2 * n_l * z_0 ^ 2 + 1) + s_l * (4 * n_l * m * z_0 * k + 2 * n_l * m ^ 2 * s_l * k ^ 2) := by
    ring
  rw [h_expand, Nat.add_mul_div_left _ _ hs]
  ring

/-- Exact one-step finite-difference recurrence for the quotient `(2 * n_l * (z_0 + k * m * s_l)^2 + 1) / s_l`. -/
theorem raycast_quotient_step (n_l s_l z_0 m k : ℕ) (hs : 0 < s_l) :
    (2 * n_l * (z_0 + (k + 1) * m * s_l) ^ 2 + 1) / s_l =
      (2 * n_l * (z_0 + k * m * s_l) ^ 2 + 1) / s_l +
        (4 * n_l * m * z_0 + 2 * n_l * m ^ 2 * s_l + 4 * n_l * m ^ 2 * s_l * k) := by
  rw [raycast_quotient_closed_form n_l s_l z_0 m (k + 1) hs,
    raycast_quotient_closed_form n_l s_l z_0 m k hs]
  ring

/-- Recursive finite-difference step for Phase 4 quotient evaluation along `z_k = z_0 + k * m * s_l`. -/
def raycastQuotientState (n_l s_l z_0 m : ℕ) : ℕ → ℕ × ℕ
  | 0 => ((2 * n_l * z_0 ^ 2 + 1) / s_l, 4 * n_l * m * z_0 + 2 * n_l * m ^ 2 * s_l)
  | k + 1 =>
    let (q, d) := raycastQuotientState n_l s_l z_0 m k
    (q + d, d + 4 * n_l * m ^ 2 * s_l)

/-- Soundness of root/chunk-level remainder pruning: if `2 * n_l * z_0^2 + 1` is not divisible by `s_l`,
    then no offset `k` along `z_k = z_0 + k * m * s_l` yields an exact quotient. -/
theorem raycast_remainder_invariant_sound (n_l s_l z_0 m k : ℕ)
    (h_ne : (2 * n_l * z_0 ^ 2 + 1) % s_l ≠ 0) :
    (2 * n_l * (z_0 + k * m * s_l) ^ 2 + 1) % s_l ≠ 0 := by
  rw [raycast_numerator_mod_invariant n_l s_l z_0 m k]
  exact h_ne

/-- Soundness of the Phase 4 finite-difference recurrence: at every offset `k`, the first component
    of `raycastQuotientState` equals `(2 * n_l * (z_0 + k * m * s_l)^2 + 1) / s_l` and the second
    component equals the exact forward difference `4 * n_l * m * z_0 + 2 * n_l * m^2 * s_l + 4 * n_l * m^2 * s_l * k`. -/
theorem raycast_quotient_recurrence_sound (n_l s_l z_0 m k : ℕ) (hs : 0 < s_l) :
    (raycastQuotientState n_l s_l z_0 m k).1 = (2 * n_l * (z_0 + k * m * s_l) ^ 2 + 1) / s_l ∧
      (raycastQuotientState n_l s_l z_0 m k).2 =
        4 * n_l * m * z_0 + 2 * n_l * m ^ 2 * s_l + 4 * n_l * m ^ 2 * s_l * k := by
  induction k with
  | zero =>
    simp [raycastQuotientState]
  | succ k ih =>
    rcases ih with ⟨hq, hd⟩
    simp only [raycastQuotientState]
    constructor
    · rw [hq, hd, raycast_quotient_step n_l s_l z_0 m k hs]
    · rw [hd]
      ring

/-- Soundness of the Phase 4 `z^2 + z + 1` lower bound: if `N = n_l * z^2` is quasiperfect with
    `Nat.Coprime n_l (z^2)`, `s_l = sigma n_l > 0`, and `z > 1`, then the required quotient
    `(2 * n_l * z^2 + 1) / s_l` is at least `z^2 + z + 1`. -/
theorem raycast_sigma_sq_lower_bound_sound {n_l z : ℕ}
    (h_qpn : IsQuasiperfect (n_l * z ^ 2))
    (h_cop : Nat.Coprime n_l (z ^ 2))
    (hz : 1 < z)
    (hs_pos : 0 < sigma n_l) :
    z ^ 2 + z + 1 ≤ (2 * n_l * z ^ 2 + 1) / sigma n_l := by
  have h_sigma_mul : sigma (n_l * z ^ 2) = sigma n_l * sigma (z ^ 2) := by
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul h_cop
  have h_eq : sigma n_l * sigma (z ^ 2) = 2 * n_l * z ^ 2 + 1 := by
    have h_def : sigma (n_l * z ^ 2) = 2 * (n_l * z ^ 2) + 1 := h_qpn.2
    rw [h_sigma_mul] at h_def
    linarith
  have h_div : (2 * n_l * z ^ 2 + 1) / sigma n_l = sigma (z ^ 2) := by
    rw [← h_eq, Nat.mul_div_cancel_left _ hs_pos]
  rw [h_div]
  exact NumberTheory.Arithmetic.sigma_sq_ge_sq_add_self_add_one z hz

/-- Soundness of the Phase 4 prime fast-path: for `z > 1`, when `required_s_r = z^2 + z + 1`,
    the exact candidate check `sigma (z^2) = required_s_r` is equivalent to `Nat.Prime z`. -/
theorem raycast_prime_fast_path_sound {z required_s_r : ℕ}
    (hz : 1 < z)
    (h_req : required_s_r = z ^ 2 + z + 1) :
    sigma (z ^ 2) = required_s_r ↔ Nat.Prime z := by
  rw [h_req]
  exact NumberTheory.Arithmetic.sigma_sq_eq_sq_add_self_add_one_iff_prime z hz


end UALBF.QPN.SieveSoundness
