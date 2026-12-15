import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Universal p_i-adic Cofactor Identity for Quasiperfect Numbers

For every quasiperfect number `N` (`σ(N) = 2N + 1`) and every prime power
`p^(2a) ‖ N` with cofactor `r = N / p^(2a)`:

1. **Universal exact cofactor identity** (`qpn_cofactor_identity_exact`,
   `qpn_cofactor_identity`):
   `(σ(r) * p - 2 * r * (p - 1)) * p^(2a) = σ(r) + p - 1`
   together with `2 * r * (p - 1) < σ(r) * p`.
2. **Prime-power divisibility** (`qpn_cofactor_pow_dvd`):
   `p^(2a) ∣ (σ(r) + p - 1)`.
3. **Linear cofactor bounds** (`qpn_cofactor_pow_le_sigma_add_pred`,
   `qpn_cofactor_pow_lt_two_mul_cofactor_add_prime`):
   `p^(2a) ≤ σ(r) + p - 1 < 2 * r + p`.
4. **Quadratic & square-root bounds** (`qpn_cofactor_pow_sq_bound`,
   `qpn_cofactor_pow_lt_sqrt_bound`):
   `(2 * p^(2a) - p)^2 < p^2 + 8 * N` and
   `p^(2a) < (p + √(p^2 + 8 * N)) / 2`.
-/

namespace UALBF.QPN.CofactorIdentity

open UALBF UALBF.QPN.BasicProperties

/-! ### Auxiliary Arithmetic Lemmas -/

/-- Exact geometric-series identity `(p - 1) * σ(p^k) + 1 = p^(k + 1)` for prime `p`. -/
lemma pred_mul_sigma_prime_pow_add_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : sigma (p ^ k) = ∑ x ∈ Finset.range (k + 1), p ^ x := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  rw [hsum]
  clear hsum
  induction k with
  | zero =>
    simp
    omega
  | succ k' ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hstep : (p - 1) * p ^ (k' + 1) + p ^ (k' + 1) = p * p ^ (k' + 1) := by
      calc (p - 1) * p ^ (k' + 1) + p ^ (k' + 1)
          = ((p - 1) + 1) * p ^ (k' + 1) := by ring
        _ = p * p ^ (k' + 1) := by rw [Nat.sub_add_cancel (by omega)]
    calc (p - 1) * (∑ x ∈ Finset.range (k' + 1), p ^ x) + (p - 1) * p ^ (k' + 1) + 1
        = ((p - 1) * (∑ x ∈ Finset.range (k' + 1), p ^ x) + 1) + (p - 1) * p ^ (k' + 1) := by
            ring
      _ = p ^ (k' + 1) + (p - 1) * p ^ (k' + 1) := by rw [ih]
      _ = (p - 1) * p ^ (k' + 1) + p ^ (k' + 1) := by ring
      _ = p * p ^ (k' + 1) := hstep
      _ = p ^ (k' + 1 + 1) := by rw [pow_succ]; ring

/-- For every `n > 1`, `n + 1 ≤ σ(n)` since `1` and `n` are distinct divisors of `n`. -/
lemma add_one_le_sigma {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma n := by
  unfold sigma
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hne : (1 : ℕ) ≠ n := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact hn_mem
  have hsum : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hsum
  omega

/-- Every positive integer `n` satisfies `1 ≤ σ(n)` since `1 ∣ n`. -/
lemma one_le_sigma {n : ℕ} (hn : 0 < n) : 1 ≤ sigma n := by
  unfold sigma
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1

/-- For any proper unitary factorization `N = d * r` of a quasiperfect number `N`
    with `d > 0`, `r > 1`, and `Nat.Coprime d r`, the divisor `d` is strictly
    deficient: `σ(d) < 2 * d`. -/
@[ualbf_core_theorem]
theorem qpn_proper_unitary_sigma_lt_two_mul {N d r : ℕ}
    (h_qpn : IsQuasiperfect N) (hd : 0 < d) (hr : 1 < r)
    (h_mul : N = d * r) (h_cop : Nat.Coprime d r) :
    sigma d < 2 * d := by
  have h_sigma_mul : sigma N = sigma d * sigma r := by
    rw [h_mul]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul h_cop
  have h_sr : r + 1 ≤ sigma r := add_one_le_sigma hr
  by_contra h_ge
  have h_ge' : 2 * d ≤ sigma d := Nat.le_of_not_lt h_ge
  have h_prod : (2 * d) * (r + 1) ≤ sigma d * sigma r :=
    Nat.mul_le_mul h_ge' h_sr
  have h_eq : sigma d * sigma r = 2 * (d * r) + 1 := by
    rw [← h_sigma_mul, h_qpn.2, h_mul]
  nlinarith

/-- Coprimality and exact factorization `N = p^(2a) * r` for `p^(2a) ‖ N` with `r = N / p^(2a)`. -/
private lemma exact_val_cofactor_decomp {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (h_exact : ExactValuation p (2 * a) N) :
    let r := N / p ^ (2 * a)
    0 < r ∧ N = p ^ (2 * a) * r ∧ Nat.Coprime (p ^ (2 * a)) r := by
  intro r
  have hdvd : p ^ (2 * a) ∣ N := h_exact.1
  have hmul : N = p ^ (2 * a) * r := (Nat.mul_div_cancel' hdvd).symm
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
    rw [hr0', Nat.mul_zero] at hmul
    have := h_qpn.1
    omega
  have hp_not_dvd_r : ¬ (p ∣ r) := by
    intro hpr
    obtain ⟨m, hm⟩ := hpr
    have hnext : p ^ (2 * a + 1) ∣ N := by
      rw [hmul, hm, pow_succ]
      exact ⟨m, by ring⟩
    exact h_exact.2 hnext
  have hcop : Nat.Coprime (p ^ (2 * a)) r :=
    Nat.Coprime.pow_left (2 * a) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hp_not_dvd_r)
  exact ⟨hr_pos, hmul, hcop⟩

/-! ### Universal Exact p_i-adic Cofactor Identity -/

/-- Exact integer form of the universal `p`-adic cofactor identity:
    `((σ(r) : ℤ) * p - 2 * r * (p - 1)) * p^(2a) = σ(r) + p - 1`. -/
private lemma qpn_cofactor_identity_int {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (h_exact : ExactValuation p (2 * a) N) :
    let r := N / p ^ (2 * a)
    (((sigma r : ℤ) * (p : ℤ) - 2 * (r : ℤ) * ((p : ℤ) - 1)) * ((p ^ (2 * a) : ℕ) : ℤ)) =
      (sigma r : ℤ) + (p : ℤ) - 1 := by
  intro r
  obtain ⟨_hr_pos, hmul, hcop⟩ := exact_val_cofactor_decomp h_qpn hp h_exact
  have h_sigma_mul : sigma N = sigma (p ^ (2 * a)) * sigma r := by
    rw [hmul]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  have h_qpn_eq : sigma (p ^ (2 * a)) * sigma r = 2 * (p ^ (2 * a) * r) + 1 := by
    rw [← h_sigma_mul, h_qpn.2, hmul]
  have h_geom : (p - 1) * sigma (p ^ (2 * a)) + 1 = p ^ (2 * a + 1) :=
    pred_mul_sigma_prime_pow_add_one hp (2 * a)
  have hp1 : 1 ≤ p := hp.one_le
  have h_qpn_z :
      (sigma (p ^ (2 * a)) : ℤ) * (sigma r : ℤ) =
        2 * ((p ^ (2 * a) : ℕ) : ℤ) * (r : ℤ) + 1 := by
    have h : ((sigma (p ^ (2 * a)) * sigma r : ℕ) : ℤ) =
        ((2 * (p ^ (2 * a) * r) + 1 : ℕ) : ℤ) := congrArg (fun x : ℕ => (x : ℤ)) h_qpn_eq
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    linarith
  have h_geom_z :
      ((p : ℤ) - 1) * (sigma (p ^ (2 * a)) : ℤ) =
        (p : ℤ) * ((p ^ (2 * a) : ℕ) : ℤ) - 1 := by
    have h : (((p - 1) * sigma (p ^ (2 * a)) + 1 : ℕ) : ℤ) =
        ((p ^ (2 * a + 1) : ℕ) : ℤ) := congrArg (fun x : ℕ => (x : ℤ)) h_geom
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one,
      pow_succ, Nat.cast_mul] at h
    linarith
  have h_step :
      ((p : ℤ) * ((p ^ (2 * a) : ℕ) : ℤ) - 1) * (sigma r : ℤ) =
        ((p : ℤ) - 1) * (2 * ((p ^ (2 * a) : ℕ) : ℤ) * (r : ℤ) + 1) := by
    calc ((p : ℤ) * ((p ^ (2 * a) : ℕ) : ℤ) - 1) * (sigma r : ℤ)
        = (((p : ℤ) - 1) * (sigma (p ^ (2 * a)) : ℤ)) * (sigma r : ℤ) := by
            rw [← h_geom_z]
      _ = ((p : ℤ) - 1) * ((sigma (p ^ (2 * a)) : ℤ) * (sigma r : ℤ)) := by ring
      _ = ((p : ℤ) - 1) * (2 * ((p ^ (2 * a) : ℕ) : ℤ) * (r : ℤ) + 1) := by
            rw [h_qpn_z]
  linarith

/-- Strict positivity of the cofactor multiplier `σ(r) * p - 2 * r * (p - 1)`:
    for every `p^(2a) ‖ N` with `r = N / p^(2a)`, we have `2 * r * (p - 1) < σ(r) * p`. -/
lemma qpn_cofactor_multiplier_pos {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (h_exact : ExactValuation p (2 * a) N) :
    let r := N / p ^ (2 * a)
    2 * r * (p - 1) < sigma r * p := by
  intro r
  obtain ⟨hr_pos, _, _⟩ := exact_val_cofactor_decomp h_qpn hp h_exact
  have hid := qpn_cofactor_identity_int h_qpn hp h_exact
  dsimp only at hid
  have hp1 : 1 ≤ p := hp.one_le
  have hsr_pos : (1 : ℤ) ≤ (sigma r : ℤ) := by exact_mod_cast one_le_sigma hr_pos
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpow_pos : (0 : ℤ) < ((p ^ (2 * a) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_pos hp.pos (n := 2 * a)
  have hrhs_pos : (0 : ℤ) < (sigma r : ℤ) + (p : ℤ) - 1 := by linarith
  have hmul_pos : (0 : ℤ) < (sigma r : ℤ) * (p : ℤ) - 2 * (r : ℤ) * ((p : ℤ) - 1) := by
    nlinarith
  have hlt_z : (2 * r * (p - 1) : ℤ) < (sigma r * p : ℤ) := by
    have : ((2 * r * (p - 1) : ℕ) : ℤ) = 2 * (r : ℤ) * ((p : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1]
      push_cast
      ring
    have : ((sigma r * p : ℕ) : ℤ) = (sigma r : ℤ) * (p : ℤ) := by push_cast; ring
    linarith
  exact_mod_cast hlt_z

/-- **Universal Exact `p_i`-adic Cofactor Identity** (exact-valuation form):
    for every quasiperfect number `N` and every prime power `p^(2a) ‖ N` with
    cofactor `r = N / p^(2a)`,
    `(σ(r) * p - 2 * r * (p - 1)) * p^(2a) = σ(r) + p - 1`. -/
@[ualbf_core_theorem]
theorem qpn_cofactor_identity_exact {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (h_exact : ExactValuation p (2 * a) N) :
    let r := N / p ^ (2 * a)
    (sigma r * p - 2 * r * (p - 1)) * p ^ (2 * a) = sigma r + p - 1 := by
  intro r
  have hpos := qpn_cofactor_multiplier_pos h_qpn hp h_exact
  dsimp only at hpos
  have hid := qpn_cofactor_identity_int h_qpn hp h_exact
  dsimp only at hid
  have hp1 : 1 ≤ p := hp.one_le
  have hle1 : 2 * r * (p - 1) ≤ sigma r * p := Nat.le_of_lt hpos
  have hle2 : 1 ≤ sigma r + p := by omega
  zify [hle1, hp1, hle2]
  exact hid

/-- **Universal Exact `p_i`-adic Cofactor Identity** (prime-factor form):
    for every prime `p ∈ N.primeFactors`, letting `a = N.factorization p / 2`
    and `r = N / p^(2a)`, `(σ(r) * p - 2 * r * (p - 1)) * p^(2a) = σ(r) + p - 1`. -/
@[ualbf_core_theorem]
theorem qpn_cofactor_identity {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    let a := N.factorization p / 2
    let r := N / p ^ (2 * a)
    (sigma r * p - 2 * r * (p - 1)) * p ^ (2 * a) = sigma r + p - 1 := by
  intro a r
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have h2a : 2 * a = N.factorization p := by omega
  have h_exact : ExactValuation p (2 * a) N := by
    rw [h2a]
    exact qpn_exact_val h_qpn hp
  exact qpn_cofactor_identity_exact h_qpn hp_prime h_exact

/-! ### Divisibility, Linear, Quadratic, and Square-Root Bounds -/

/-- **Cofactor Divisibility Theorem**: for every prime `p ∈ N.primeFactors` with
    `2a = v_p(N)` and cofactor `r = N / p^(2a)`, `p^(2a) ∣ (σ(r) + p - 1)`. -/
@[ualbf_core_theorem]
theorem qpn_cofactor_pow_dvd {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    let a := N.factorization p / 2
    let r := N / p ^ (2 * a)
    p ^ (2 * a) ∣ sigma r + p - 1 := by
  intro a r
  have hid := qpn_cofactor_identity h_qpn hp
  exact ⟨sigma r * p - 2 * r * (p - 1), by linarith⟩

/-- **Cofactor Lower-Upper Chain**: for every `p^(2a) ‖ N` with `a ≥ 1` and
    cofactor `r = N / p^(2a)`, we have
    `p^(2a) ≤ σ(r) + p - 1` and `σ(r) + p - 1 < 2 * r + p`. -/
@[ualbf_core_theorem]
theorem qpn_cofactor_pow_le_sigma_add_pred {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (h_exact : ExactValuation p (2 * a) N) :
    let r := N / p ^ (2 * a)
    p ^ (2 * a) ≤ sigma r + p - 1 := by
  intro r
  have hid := qpn_cofactor_identity_exact h_qpn hp h_exact
  have hpos := qpn_cofactor_multiplier_pos h_qpn hp h_exact
  change (sigma r * p - 2 * r * (p - 1)) * p ^ (2 * a) = sigma r + p - 1 at hid
  change 2 * r * (p - 1) < sigma r * p at hpos
  have hge1 : 1 ≤ sigma r * p - 2 * r * (p - 1) := by omega
  calc p ^ (2 * a) = 1 * p ^ (2 * a) := (Nat.one_mul _).symm
    _ ≤ (sigma r * p - 2 * r * (p - 1)) * p ^ (2 * a) := Nat.mul_le_mul_right _ hge1
    _ = sigma r + p - 1 := hid

/-- **Linear Cofactor Upper Bound**: for every `p^(2a) ‖ N` with `1 ≤ a` and
    cofactor `r = N / p^(2a)`, we have
    `p^(2a) ≤ σ(r) + p - 1 < 2 * r + p`. -/
@[ualbf_core_theorem]
theorem qpn_cofactor_pow_lt_two_mul_cofactor_add_prime {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (ha : 1 ≤ a)
    (h_exact : ExactValuation p (2 * a) N) :
    let r := N / p ^ (2 * a)
    p ^ (2 * a) ≤ sigma r + p - 1 ∧ sigma r + p - 1 < 2 * r + p := by
  intro r
  obtain ⟨hr_pos, hmul, hcop⟩ := exact_val_cofactor_decomp h_qpn hp h_exact
  have hpow_gt1 : 1 < p ^ (2 * a) := by
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
  have hsr_lt : sigma r < 2 * r :=
    qpn_proper_unitary_sigma_lt_two_mul h_qpn hr_pos hpow_gt1
      (by rw [hmul, Nat.mul_comm]) hcop.symm
  have hle := qpn_cofactor_pow_le_sigma_add_pred h_qpn hp h_exact
  have hp1 : 1 ≤ p := hp.one_le
  exact ⟨hle, by omega⟩

/-- **Exact Integer Quadratic Bound**: for every `p^(2a) ‖ N` with `1 ≤ a`,
    `(2 * p^(2a) - p)^2 < p^2 + 8 * N`. -/
@[ualbf_core_theorem]
theorem qpn_cofactor_pow_sq_bound {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (ha : 1 ≤ a)
    (h_exact : ExactValuation p (2 * a) N) :
    (2 * p ^ (2 * a) - p) ^ 2 < p ^ 2 + 8 * N := by
  set r := N / p ^ (2 * a)
  obtain ⟨_, hmul, _⟩ := exact_val_cofactor_decomp h_qpn hp h_exact
  have hlin := qpn_cofactor_pow_lt_two_mul_cofactor_add_prime h_qpn hp ha h_exact
  have hlt : p ^ (2 * a) < 2 * r + p := lt_of_le_of_lt hlin.1 hlin.2
  have hpow_ge_p : p ≤ p ^ (2 * a) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
  have hpow_pos : 0 < p ^ (2 * a) := Nat.pow_pos hp.pos
  have hmul_lt : p ^ (2 * a) * p ^ (2 * a) < (2 * r + p) * p ^ (2 * a) :=
    Nat.mul_lt_mul_of_pos_right hlt hpow_pos
  have hN_eq : r * p ^ (2 * a) = N := by rw [Nat.mul_comm, ← hmul]
  have hquad : p ^ (2 * a) * p ^ (2 * a) < 2 * N + p * p ^ (2 * a) := by
    nlinarith
  have hsub : p ≤ 2 * p ^ (2 * a) := by omega
  zify [hsub]
  have hquad_z :
      ((p ^ (2 * a) : ℕ) : ℤ) * ((p ^ (2 * a) : ℕ) : ℤ) <
        2 * (N : ℤ) + (p : ℤ) * ((p ^ (2 * a) : ℕ) : ℤ) := by
    exact_mod_cast hquad
  nlinarith

/-- **Real Square-Root Prime-Power Upper Bound**: for every `p^(2a) ‖ N` with `1 ≤ a`,
    `p^(2a) < (p + √(p^2 + 8 * N)) / 2`. -/
@[ualbf_core_theorem]
theorem qpn_cofactor_pow_lt_sqrt_bound {N p a : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (ha : 1 ≤ a)
    (h_exact : ExactValuation p (2 * a) N) :
    ((p ^ (2 * a) : ℕ) : ℝ) < ((p : ℝ) + Real.sqrt ((p : ℝ) ^ 2 + 8 * (N : ℝ))) / 2 := by
  have hsq_nat := qpn_cofactor_pow_sq_bound h_qpn hp ha h_exact
  have hpow_ge_p : p ≤ p ^ (2 * a) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
  have hsub : p ≤ 2 * p ^ (2 * a) := by omega
  have hsq_real :
      (2 * ((p ^ (2 * a) : ℕ) : ℝ) - (p : ℝ)) ^ 2 < (p : ℝ) ^ 2 + 8 * (N : ℝ) := by
    have h : (((2 * p ^ (2 * a) - p) ^ 2 : ℕ) : ℝ) < ((p ^ 2 + 8 * N : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hsq_nat
    rw [Nat.cast_pow, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    rw [Nat.cast_pow]
    exact h
  have hrad_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ 2 + 8 * (N : ℝ) := by positivity
  have hsqrt_sq : (Real.sqrt ((p : ℝ) ^ 2 + 8 * (N : ℝ))) ^ 2 = (p : ℝ) ^ 2 + 8 * (N : ℝ) :=
    Real.sq_sqrt hrad_nonneg
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2 + 8 * (N : ℝ)) := Real.sqrt_nonneg _
  have hlt_sqrt :
      2 * ((p ^ (2 * a) : ℕ) : ℝ) - (p : ℝ) < Real.sqrt ((p : ℝ) ^ 2 + 8 * (N : ℝ)) := by
    nlinarith
  linarith

end UALBF.QPN.CofactorIdentity
