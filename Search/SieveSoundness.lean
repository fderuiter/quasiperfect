import Mathlib.Data.Nat.Factorization.Basic
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import Search.Bipartition
import Quasiperfect.Obstruction
/-!
# Engine: Sieve Soundness

Exact valuation theorems that prove the Rust engine's valuation sieve
is mathematically sound. The ExactValuation definition lives in Basic.lean.
-/

namespace UALBF.Engine.SieveSoundness

open UALBF UALBF.QPN.Obstruction UALBF.Engine.Bipartition

/--
  Exact Divisibility implies Sigma Divisibility.
-/
lemma exact_val_sigma_dvd {n p e : ℕ}
  (hp_prime : p.Prime)
  (h_exact : ExactValuation p (2*e) n) :
  sigma (p^(2*e)) ∣ sigma n := by
  have h_dvd : p^(2*e) ∣ n := h_exact.1
  rcases h_dvd with ⟨k, hk⟩

  have hk_not_dvd : ¬ (p ∣ k) := by
    intro h_p_dvd_k
    rcases h_p_dvd_k with ⟨m, hm⟩
    have h_contra : p^(2*e+1) ∣ n := by
      rw [hk, hm, pow_add, pow_one]
      exact ⟨m, by rw [Nat.mul_assoc]⟩
    exact h_exact.2 h_contra

  have h_coprime_p_k : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr hk_not_dvd
  have h_coprime : Nat.Coprime (p^(2*e)) k := Nat.Coprime.pow_left (2*e) h_coprime_p_k

  have h_sigma_mul : sigma n = sigma (p^(2*e)) * sigma k := by
    rw [hk]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul h_coprime

  rw [h_sigma_mul]
  exact dvd_mul_right (sigma (p ^ (2 * e))) (sigma k)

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
theorem rust_sieve_soundness_generic (m : ℕ) [S : ModularSieve m] {N p e : ℕ}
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
  Soundness of the Rust Engine's Valuation Sieve.
  If sigma(p^(2e)) contains a prime factor q ≡ 5 or 7 (mod 8),
  then p^(2e) CANNOT exactly divide a Quasiperfect Number N.
-/
@[ualbf_core_theorem]
theorem rust_sieve_soundness {N p e q : ℕ}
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
  Soundness of the Rust Engine's Modulo-3 Sieve.
-/
@[ualbf_core_theorem]
theorem rust_sieve_soundness_mod_3 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (h_mod3 : N % 3 = 0)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p^(2*e)) % 3 = 0) :
  ¬ ExactValuation p (2*e) N :=
  rust_sieve_soundness_generic 3 h_qpn h_mod3 hp_prime h_bad_mod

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
  Soundness of the Rust Engine's Modulo-9 Sieve.
-/
@[ualbf_core_theorem]
theorem rust_sieve_soundness_mod_9 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (h_mod9 : N % 9 = 0)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p^(2*e)) % 9 = 0 ∨ sigma (p^(2*e)) % 9 = 3 ∨ sigma (p^(2*e)) % 9 = 6) :
  ¬ ExactValuation p (2*e) N :=
  rust_sieve_soundness_generic 3 (S := ModularSieve9) h_qpn h_mod9 hp_prime h_bad_mod

instance ModularSieve5 : ModularSieve 5 where
  cond _ := True
  ForbiddenComponent p e := sigma (p^(2*e)) % 5 = 0
  forbidden_implies_dvd _p _e h := Nat.dvd_of_mod_eq_zero h
  obstruction N h_qpn _h_cond := by
    intro h_dvd
    have h_mod_zero : sigma N % 5 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    exact (qpn_mod_5_neq h_qpn).1 h_mod_zero

/--
  Soundness of the Rust Engine's Modulo-5 Sieve.
-/
@[ualbf_core_theorem]
theorem rust_sieve_soundness_mod_5 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p^(2*e)) % 5 = 0) :
  ¬ ExactValuation p (2*e) N :=
  rust_sieve_soundness_generic 5 (S := ModularSieve5) h_qpn True.intro hp_prime h_bad_mod

instance ModularSieve7 : ModularSieve 7 where
  cond _ := True
  ForbiddenComponent p e := sigma (p ^ (2 * e)) % 7 = 0
  forbidden_implies_dvd _p _e h := Nat.dvd_of_mod_eq_zero h
  obstruction N h_qpn _h_cond := by
    intro h_dvd
    have h_mod_zero : sigma N % 7 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    exact (qpn_mod_7_neq h_qpn).1 h_mod_zero

/--
  Soundness of the Rust Engine's Modulo-7 Sieve.
-/
@[ualbf_core_theorem]
theorem rust_sieve_soundness_mod_7 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p ^ (2 * e)) % 7 = 0) :
  ¬ ExactValuation p (2 * e) N :=
  rust_sieve_soundness_generic 7 (S := ModularSieve7) h_qpn True.intro hp_prime h_bad_mod

instance ModularSieve13 : ModularSieve 13 where
  cond _ := True
  ForbiddenComponent p e := sigma (p ^ (2 * e)) % 13 = 0
  forbidden_implies_dvd _p _e h := Nat.dvd_of_mod_eq_zero h
  obstruction N h_qpn _h_cond := by
    intro h_dvd
    have h_mod_zero : sigma N % 13 = 0 := Nat.mod_eq_zero_of_dvd h_dvd
    exact (qpn_mod_13_neq h_qpn).1 h_mod_zero

/--
  Soundness of the Rust Engine's Modulo-13 Sieve.
-/
@[ualbf_core_theorem]
theorem rust_sieve_soundness_mod_13 {N p e : ℕ}
  (h_qpn : IsQuasiperfect N)
  (hp_prime : p.Prime)
  (h_bad_mod : sigma (p ^ (2 * e)) % 13 = 0) :
  ¬ ExactValuation p (2 * e) N :=
  rust_sieve_soundness_generic 13 (S := ModularSieve13) h_qpn True.intro hp_prime h_bad_mod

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

/-!
## Persistent Stride Cursor, Tile-Drain, and Narrow-Width Soundness

Kernel-verified soundness lemmas for Phase 4 persistent per-chunk stride cursors,
per-tile survivor draining, and narrow-width direct valuation rejection.
-/

/-- Branchless modular addition used to advance valuation quotient residues `a` by `delta_a`
    modulo `q` without division. -/
def addMod (q a delta_a : ℕ) : ℕ :=
  if a ≥ q - delta_a then a - (q - delta_a) else a + delta_a

/-- Equivalence of `addMod` with `(a + delta_a) % q` whenever `a < q` and `delta_a < q`. -/
theorem addMod_eq_mod {q a delta_a : ℕ} (ha : a < q) (hd : delta_a < q) :
    addMod q a delta_a = (a + delta_a) % q := by
  unfold addMod
  split_ifs with h
  · have hsum : a + delta_a = q + (a - (q - delta_a)) := by omega
    have hlt : a - (q - delta_a) < q := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · have hlt : a + delta_a < q := by omega
    exact (Nat.mod_eq_of_lt hlt).symm

/-- Predicate stating that `off` is the smallest non-negative offset from tile start `t`
    at which `m ∣ (z_0 + (t + off) * s)`. -/
def IsNextHitOffset (z_0 s m t off : ℕ) : Prop :=
  m ∣ (z_0 + (t + off) * s) ∧ ∀ u < off, ¬ (m ∣ (z_0 + (t + u) * s))

/-- Exact step period for divisibility along `z + k * s`: when `m > 0`, `g = gcd s m`,
    and `stride = m / g`, any hit `m ∣ z` repeats at `z + stride * s` and never occurs
    at any strictly intermediate offset `0 < u < stride`. -/
theorem prime_stride_dvd_step {z s m : ℕ} (hm : 0 < m) (hz : m ∣ z) :
    m ∣ (z + (m / Nat.gcd s m) * s) ∧
      ∀ u, 0 < u → u < m / Nat.gcd s m → ¬ (m ∣ (z + u * s)) := by
  set g := Nat.gcd s m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s hm
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_left s m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right s m
  constructor
  · apply dvd_add hz
    rcases hg_dvd_s with ⟨s', hs'⟩
    have hm_eq : m = (m / g) * g := (Nat.div_mul_cancel hg_dvd_m).symm
    refine ⟨s', ?_⟩
    calc (m / g) * s = (m / g) * (g * s') := by rw [hs']
      _ = ((m / g) * g) * s' := by ring
      _ = m * s' := by rw [← hm_eq]
  · intro u hu_pos hu_lt h_dvd_sum
    have h_dvd_us : m ∣ u * s := (Nat.dvd_add_right hz).mp h_dvd_sum
    rcases hg_dvd_s with ⟨s', hs'⟩
    have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' hg_dvd_m).symm
    have h_cop : Nat.Coprime (m / g) s' := by
      have hcop_raw : Nat.Coprime (s / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hs'_eq : s / g = s' := by
        rw [hs', Nat.mul_div_cancel_left s' hg_pos]
      rw [hs'_eq] at hcop_raw
      exact hcop_raw.symm
    have h_stride_dvd_us' : (m / g) ∣ u * s' := by
      rcases h_dvd_us with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul : g * (u * s') = g * ((m / g) * k) := by
        calc g * (u * s') = u * (g * s') := by ring
          _ = u * s := by rw [← hs']
          _ = m * k := hk
          _ = g * (m / g) * k := by rw [← hm_eq]
          _ = g * ((m / g) * k) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have h_stride_dvd_u : (m / g) ∣ u := h_cop.dvd_of_dvd_mul_right h_stride_dvd_us'
    have h_le : m / g ≤ u := Nat.le_of_dvd hu_pos h_stride_dvd_u
    omega

/-- Persistent prime-stride cursor advancement on a tile miss (`off ≥ tile_len`):
    no offset in `[t, t + tile_len)` is divisible by `m`, and `off - tile_len` is the
    exact next hit offset for tile `t + tile_len`. -/
theorem prime_cursor_miss_advance {z_0 s m t tile_len off : ℕ}
    (h_next : IsNextHitOffset z_0 s m t off)
    (h_miss : tile_len ≤ off) :
    (∀ u < tile_len, ¬ (m ∣ (z_0 + (t + u) * s))) ∧
      IsNextHitOffset z_0 s m (t + tile_len) (off - tile_len) := by
  refine ⟨fun u hu => h_next.2 u (Nat.lt_of_lt_of_le hu h_miss), ?_, ?_⟩
  · have h_idx : t + tile_len + (off - tile_len) = t + off := by omega
    rw [h_idx]
    exact h_next.1
  · intro u hu
    have h_idx : t + tile_len + u = t + (tile_len + u) := by omega
    rw [h_idx]
    exact h_next.2 (tile_len + u) (by omega)

/-- Stepping a persistent cursor by `j * stride` preserves divisibility and skips no hits. -/
theorem prime_stride_iter_hits {z_0 s m t off : ℕ}
    (hm : 0 < m)
    (h_next : IsNextHitOffset z_0 s m t off) :
    ∀ j : ℕ,
      m ∣ (z_0 + (t + (off + j * (m / Nat.gcd s m))) * s) ∧
        ∀ u, off + j * (m / Nat.gcd s m) < u →
          u < off + (j + 1) * (m / Nat.gcd s m) →
          ¬ (m ∣ (z_0 + (t + u) * s)) := by
  set stride := m / Nat.gcd s m
  intro j
  induction j with
  | zero =>
    have h0 : m ∣ (z_0 + (t + (off + 0 * stride)) * s) := by
      simpa using h_next.1
    refine ⟨h0, ?_⟩
    intro u hu_gt hu_lt
    have hstep := (prime_stride_dvd_step (s := s) hm h_next.1).2 (u - off) (by omega) (by omega)
    have h_eq : z_0 + (t + u) * s = z_0 + (t + off) * s + (u - off) * s := by
      have htu : t + u = (t + off) + (u - off) := by omega
      rw [htu]
      ring
    rw [h_eq]
    exact hstep
  | succ j ih =>
    have h_cur : m ∣ (z_0 + (t + (off + (j + 1) * stride)) * s) := by
      have hstep := (prime_stride_dvd_step (s := s) hm ih.1).1
      have h_eq :
          z_0 + (t + (off + (j + 1) * stride)) * s =
            z_0 + (t + (off + j * stride)) * s + stride * s := by
        ring
      rw [h_eq]
      exact hstep
    refine ⟨h_cur, ?_⟩
    intro u hu_gt hu_lt
    have h_next_mul : (j + 1 + 1) * stride = (j + 1) * stride + stride := by ring
    have hstep := (prime_stride_dvd_step (s := s) hm h_cur).2
      (u - (off + (j + 1) * stride)) (by omega) (by omega)
    have h_eq :
        z_0 + (t + u) * s =
          z_0 + (t + (off + (j + 1) * stride)) * s + (u - (off + (j + 1) * stride)) * s := by
      have htu : t + u = (t + (off + (j + 1) * stride)) + (u - (off + (j + 1) * stride)) := by
        omega
      rw [htu]
      ring
    rw [h_eq]
    exact hstep

/-- Persistent prime-stride cursor advancement on a tile hit (`off < tile_len`):
    stepping `m_steps` times by `stride = m / gcd s m` until `off + m_steps * stride ≥ tile_len`
    (with the last visited hit `off + (m_steps - 1) * stride < tile_len`) marks the exact set of
    divisible offsets in `[t, t + tile_len)` and produces the exact next hit offset
    `(off + m_steps * stride) - tile_len` for tile `t + tile_len`. -/
theorem prime_cursor_hit_advance {z_0 s m t tile_len off m_steps : ℕ}
    (hm : 0 < m)
    (h_next : IsNextHitOffset z_0 s m t off)
    (h_reach : tile_len ≤ off + m_steps * (m / Nat.gcd s m))
    (h_min : ∀ j < m_steps, off + j * (m / Nat.gcd s m) < tile_len) :
    (∀ u < tile_len,
        (m ∣ (z_0 + (t + u) * s)) ↔
          ∃ j < m_steps, u = off + j * (m / Nat.gcd s m)) ∧
      IsNextHitOffset z_0 s m (t + tile_len)
        (off + m_steps * (m / Nat.gcd s m) - tile_len) := by
  have h_stride_pos : 0 < m / Nat.gcd s m := by
    have hg_le : Nat.gcd s m ≤ m := Nat.gcd_le_right s hm
    exact Nat.div_pos hg_le (Nat.gcd_pos_of_pos_right s hm)
  have h_iter := prime_stride_iter_hits hm h_next
  constructor
  · intro u hu_tile
    constructor
    · intro h_dvd
      have h_ge_off : off ≤ u := by
        by_contra hlt
        exact h_next.2 u (by omega) h_dvd
      let j := (u - off) / (m / Nat.gcd s m)
      have hj_mul_le : off + j * (m / Nat.gcd s m) ≤ u := by
        have h1 : j * (m / Nat.gcd s m) ≤ u - off := Nat.div_mul_le_self (u - off) (m / Nat.gcd s m)
        omega
      have hu_lt_next : u < off + (j + 1) * (m / Nat.gcd s m) := by
        have hdiv : u - off < (j + 1) * (m / Nat.gcd s m) := by
          have h1 := Nat.lt_div_mul_add (a := u - off) h_stride_pos
          rw [Nat.add_mul, Nat.one_mul]
          exact h1
        omega
      have hu_eq : u = off + j * (m / Nat.gcd s m) := by
        by_contra hne
        exact (h_iter j).2 u (by omega) hu_lt_next h_dvd
      have hj_lt : j < m_steps := by
        by_contra hge
        have hge' : m_steps ≤ j := by omega
        have hmul : m_steps * (m / Nat.gcd s m) ≤ j * (m / Nat.gcd s m) :=
          Nat.mul_le_mul_right (m / Nat.gcd s m) hge'
        omega
      exact ⟨j, hj_lt, hu_eq⟩
    · rintro ⟨j, _hj, rfl⟩
      exact (h_iter j).1
  · constructor
    · have h_idx :
          t + tile_len + (off + m_steps * (m / Nat.gcd s m) - tile_len) =
            t + (off + m_steps * (m / Nat.gcd s m)) := by
        omega
      rw [h_idx]
      exact (h_iter m_steps).1
    · intro u hu_lt
      have h_idx : t + tile_len + u = t + (tile_len + u) := by omega
      rw [h_idx]
      by_cases h_lt_off : tile_len + u < off
      · exact h_next.2 (tile_len + u) h_lt_off
      · have h_pos_steps : 0 < m_steps := by
          by_contra h0
          have hm0 : m_steps = 0 := by omega
          rw [hm0, Nat.zero_mul, Nat.add_zero] at h_reach hu_lt
          omega
        have h_prev_lt : off + (m_steps - 1) * (m / Nat.gcd s m) < tile_len :=
          h_min (m_steps - 1) (by omega)
        have h_eq_succ : (m_steps - 1) + 1 = m_steps := by omega
        have h_gap := (h_iter (m_steps - 1)).2 (tile_len + u) (by omega) (by rw [h_eq_succ]; omega)
        exact h_gap

/-- Valuation rejection `(z % pe = 0 ∧ z % (pe * q) ≠ 0)` is equivalent to
    `pe ∣ z` together with non-zero quotient residue `(z / pe) % q ≠ 0`. -/
theorem valuation_reject_iff_quotient_mod_ne_zero {z pe q : ℕ}
    (hpe : 0 < pe) :
    (z % pe = 0 ∧ z % (pe * q) ≠ 0) ↔ (pe ∣ z ∧ (z / pe) % q ≠ 0) := by
  constructor
  · rintro ⟨hmod_pe, hmod_peq⟩
    have hdvd : pe ∣ z := Nat.dvd_of_mod_eq_zero hmod_pe
    refine ⟨hdvd, ?_⟩
    intro hq0
    apply hmod_peq
    have hq_dvd : q ∣ z / pe := Nat.dvd_of_mod_eq_zero hq0
    rcases hq_dvd with ⟨k, hk⟩
    have hz : z = pe * q * k := by
      have h1 : pe * (z / pe) = z := Nat.mul_div_cancel' hdvd
      calc z = pe * (z / pe) := h1.symm
        _ = pe * (q * k) := by rw [hk]
        _ = pe * q * k := by ring
    rw [hz, Nat.mul_mod_right]
  · rintro ⟨hdvd, hq_ne⟩
    refine ⟨Nat.mod_eq_zero_of_dvd hdvd, ?_⟩
    intro hmod_peq
    apply hq_ne
    have hpeq_dvd : pe * q ∣ z := Nat.dvd_of_mod_eq_zero hmod_peq
    rcases hpeq_dvd with ⟨k, hk⟩
    have hdiv : z / pe = q * k := by
      rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpe]
    rw [hdiv, Nat.mul_mod_right]

/-- Reducing `step_z` modulo `pe * q` before dividing by `g = gcd(step_z, pe)` preserves
    the quotient-residue increment `delta_a` modulo `q`. -/
theorem valuation_delta_a_mod_eq {s pe q : ℕ} (hpe : 0 < pe) :
    ((s % (pe * q)) / Nat.gcd s pe) % q = (s / Nat.gcd s pe) % q := by
  set g := Nat.gcd s pe
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s hpe
  have hg_dvd_pe : g ∣ pe := Nat.gcd_dvd_right s pe
  have hg_dvd_peq : g ∣ pe * q := dvd_mul_of_dvd_left hg_dvd_pe q
  have hs_decomp : s = (pe * q) * (s / (pe * q)) + s % (pe * q) :=
    (Nat.div_add_mod s (pe * q)).symm
  have hpe_eq : pe = g * (pe / g) := (Nat.mul_div_cancel' hg_dvd_pe).symm
  have hdiv_eq : s / g = (pe / g) * q * (s / (pe * q)) + (s % (pe * q)) / g := by
    have hmul : (pe * q) * (s / (pe * q)) = g * ((pe / g) * q * (s / (pe * q))) := by
      calc (pe * q) * (s / (pe * q)) = (g * (pe / g) * q) * (s / (pe * q)) := by rw [← hpe_eq]
        _ = g * ((pe / g) * q * (s / (pe * q))) := by ring
    conv_lhs => rw [hs_decomp, hmul]
    rw [Nat.mul_add_div hg_pos]
  rw [hdiv_eq]
  have hq_mul : (pe / g) * q * (s / (pe * q)) = q * ((pe / g) * (s / (pe * q))) := by ring
  rw [hq_mul, Nat.mul_add_mod]

/-- Advancing a valuation cursor by one stride `stride = pe / gcd(s, pe)` adds
    `delta_a = (s / gcd(s, pe)) % q` modulo `q` to the quotient residue `(z / pe) % q`. -/
theorem valuation_quotient_step {z s pe q : ℕ} (hpe : 0 < pe) (hz : pe ∣ z) :
    ((z + (pe / Nat.gcd s pe) * s) / pe) % q =
      ((z / pe) % q + (s / Nat.gcd s pe) % q) % q := by
  set g := Nat.gcd s pe
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_left s pe
  have hg_dvd_pe : g ∣ pe := Nat.gcd_dvd_right s pe
  have hstep_mul : (pe / g) * s = pe * (s / g) := by
    have hs_eq : s = g * (s / g) := (Nat.mul_div_cancel' hg_dvd_s).symm
    have hpe_eq : pe = (pe / g) * g := (Nat.div_mul_cancel hg_dvd_pe).symm
    calc (pe / g) * s = (pe / g) * (g * (s / g)) := by conv_lhs => arg 2; rw [hs_eq]
      _ = ((pe / g) * g) * (s / g) := by ring
      _ = pe * (s / g) := by rw [← hpe_eq]
  have hz_eq : z = pe * (z / pe) := (Nat.mul_div_cancel' hz).symm
  have hdiv : (z + (pe / g) * s) / pe = z / pe + s / g := by
    rw [hstep_mul]
    conv_lhs => rw [hz_eq]
    rw [← Nat.mul_add, Nat.mul_div_cancel_left _ hpe]
  rw [hdiv, Nat.add_mod]

/-- Iterated quotient-residue advancement: after `j` strides from a hit `z`, the quotient residue
    equals `((z / pe) % q + j * ((s / gcd(s, pe)) % q)) % q`. -/
theorem valuation_quotient_iter {z s pe q : ℕ} (hpe : 0 < pe) (hz : pe ∣ z) (j : ℕ) :
    ((z + j * (pe / Nat.gcd s pe) * s) / pe) % q =
      ((z / pe) % q + j * ((s / Nat.gcd s pe) % q)) % q := by
  set stride := pe / Nat.gcd s pe
  set delta_a := (s / Nat.gcd s pe) % q
  induction j with
  | zero => simp
  | succ j ih =>
    have h_dvd_j : pe ∣ (z + j * stride * s) := by
      have h_next : IsNextHitOffset z s pe 0 0 := ⟨by simpa using hz, fun _ hu => by omega⟩
      have h_iter := (prime_stride_iter_hits hpe h_next j).1
      simpa [stride, Nat.mul_assoc] using h_iter
    have h_step := valuation_quotient_step (s := s) (q := q) hpe h_dvd_j
    have h_eq : z + (j + 1) * stride * s = (z + j * stride * s) + stride * s := by ring
    rw [h_eq, h_step, ih]
    have h_mod :
        (((z / pe) % q + j * delta_a) % q + delta_a) % q =
          ((z / pe) % q + (j + 1) * delta_a) % q := by
      rw [Nat.mod_add_mod]
      congr 1
      ring
    exact h_mod

/-- Persistent valuation-stride cursor advancement on a tile miss (`off ≥ tile_len`):
    no offset in `[t, t + tile_len)` is rejected by `(pe, pe * q)`, and `(off - tile_len, a)`
    remains the exact cursor state for tile `t + tile_len`. -/
theorem valuation_cursor_miss_advance {z_0 s pe q t tile_len off a : ℕ}
    (hpe : 0 < pe)
    (h_next : IsNextHitOffset z_0 s pe t off)
    (ha : a = ((z_0 + (t + off) * s) / pe) % q)
    (h_miss : tile_len ≤ off) :
    (∀ u < tile_len, ¬ ((z_0 + (t + u) * s) % pe = 0 ∧ (z_0 + (t + u) * s) % (pe * q) ≠ 0)) ∧
      IsNextHitOffset z_0 s pe (t + tile_len) (off - tile_len) ∧
      a = ((z_0 + (t + tile_len + (off - tile_len)) * s) / pe) % q := by
  have hpm := prime_cursor_miss_advance h_next h_miss
  refine ⟨?_, hpm.2, ?_⟩
  · intro u hu hrej
    exact hpm.1 u hu ((valuation_reject_iff_quotient_mod_ne_zero hpe).mp hrej).1
  · have h_idx : t + tile_len + (off - tile_len) = t + off := by omega
    rw [h_idx]
    exact ha

/-- Persistent valuation-stride cursor advancement on a tile hit (`off < tile_len`):
    stepping `m_steps` times by `stride = pe / gcd(s, pe)` and advancing `a` by
    `delta_a = (s / gcd(s, pe)) % q` modulo `q` rejects the exact set of illegal offsets in
    `[t, t + tile_len)` and leaves `(off + m_steps * stride - tile_len, (a + m_steps * delta_a) % q)`
    as the exact cursor state for tile `t + tile_len`. -/
theorem valuation_cursor_hit_advance {z_0 s pe q t tile_len off a m_steps : ℕ}
    (hpe : 0 < pe)
    (h_next : IsNextHitOffset z_0 s pe t off)
    (ha : a = ((z_0 + (t + off) * s) / pe) % q)
    (h_reach : tile_len ≤ off + m_steps * (pe / Nat.gcd s pe))
    (h_min : ∀ j < m_steps, off + j * (pe / Nat.gcd s pe) < tile_len) :
    (∀ u < tile_len,
        ((z_0 + (t + u) * s) % pe = 0 ∧ (z_0 + (t + u) * s) % (pe * q) ≠ 0) ↔
          ∃ j < m_steps,
            u = off + j * (pe / Nat.gcd s pe) ∧
              (a + j * ((s / Nat.gcd s pe) % q)) % q ≠ 0) ∧
      IsNextHitOffset z_0 s pe (t + tile_len)
        (off + m_steps * (pe / Nat.gcd s pe) - tile_len) ∧
      (a + m_steps * ((s / Nat.gcd s pe) % q)) % q =
        ((z_0 + (t + tile_len + (off + m_steps * (pe / Nat.gcd s pe) - tile_len)) * s) / pe) % q := by
  set stride := pe / Nat.gcd s pe
  set delta_a := (s / Nat.gcd s pe) % q
  have hph := prime_cursor_hit_advance hpe h_next h_reach h_min
  refine ⟨?_, hph.2, ?_⟩
  · intro u hu_tile
    rw [valuation_reject_iff_quotient_mod_ne_zero hpe]
    constructor
    · rintro ⟨hdvd, hq_ne⟩
      rcases (hph.1 u hu_tile).mp hdvd with ⟨j, hj, rfl⟩
      refine ⟨j, hj, rfl, ?_⟩
      have h_eq :
          z_0 + (t + (off + j * stride)) * s =
            (z_0 + (t + off) * s) + j * stride * s := by
        ring
      have h_iter := valuation_quotient_iter (s := s) (q := q) hpe h_next.1 j
      rw [h_eq, h_iter, ← ha] at hq_ne
      exact hq_ne
    · rintro ⟨j, hj, rfl, ha_ne⟩
      refine ⟨(hph.1 _ hu_tile).mpr ⟨j, hj, rfl⟩, ?_⟩
      have h_eq :
          z_0 + (t + (off + j * stride)) * s =
            (z_0 + (t + off) * s) + j * stride * s := by
        ring
      have h_iter := valuation_quotient_iter (s := s) (q := q) hpe h_next.1 j
      rw [h_eq, h_iter, ← ha]
      exact ha_ne
  · have h_idx :
        t + tile_len + (off + m_steps * stride - tile_len) =
          t + (off + m_steps * stride) := by
      omega
    rw [h_idx]
    have h_eq :
        z_0 + (t + (off + m_steps * stride)) * s =
          (z_0 + (t + off) * s) + m_steps * stride * s := by
      ring
    rw [h_eq, valuation_quotient_iter (s := s) (q := q) hpe h_next.1 m_steps, ← ha]

/-- Disjoint tile-partition coverage: splitting `[0, n)` at `L ≤ n` partitions every index
    into either `[0, L)` or `{L + u | u < n - L}`, with the two halves disjoint. -/
theorem tile_partition_disjoint_cover {n L k : ℕ} (hL : L ≤ n) :
    (k < n ↔ k < L ∨ ∃ u < n - L, k = L + u) ∧
      ¬ (k < L ∧ ∃ u < n - L, k = L + u) := by
  constructor
  · constructor
    · intro hk
      by_cases hlt : k < L
      · exact Or.inl hlt
      · exact Or.inr ⟨k - L, by omega, by omega⟩
    · rintro (hlt | ⟨u, hu, rfl⟩)
      · omega
      · omega
  · rintro ⟨hlt, u, _hu, rfl⟩
    omega

/-- Range concatenation for contiguous tiles: `List.range (a + b)` equals
    `List.range a ++ (List.range b).map (a + ·)`. -/
lemma list_range_add_eq (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
      List.map_singleton, ← List.append_assoc, ih]

/-- Build the list of tile index ranges starting at `base` for a list of tile lengths. -/
def tileRanges : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | base, len :: rest => (List.range len).map (base + ·) :: tileRanges (base + len) rest

/-- Flattening contiguous tile ranges reproduces the exact full-chunk index list in order. -/
theorem tileRanges_flatten_eq (base : ℕ) (lens : List ℕ) :
    (tileRanges base lens).flatten = (List.range lens.sum).map (base + ·) := by
  induction lens generalizing base with
  | nil => simp [tileRanges]
  | cons len rest ih =>
    simp only [tileRanges, List.flatten_cons, List.sum_cons]
    rw [ih (base + len), list_range_add_eq len rest.sum, List.map_append]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_apply]
    omega

/-- Per-tile survivor drain equivalence: filtering survivors within each disjoint tile and
    concatenating the per-tile drains produces the exact same ordered survivor list as
    filtering the entire chunk in a single pass. -/
theorem tile_drain_filter_eq (p : ℕ → Bool) (lens : List ℕ) :
    ((tileRanges 0 lens).map (List.filter p)).flatten = (List.range lens.sum).filter p := by
  rw [← List.filter_flatten, tileRanges_flatten_eq 0 lens]
  simp

/-- Per-tile pruned-count equivalence: summing per-tile pruned counts across disjoint tiles
    equals the chunk-wide pruned count. -/
theorem tile_drain_count_eq (p : ℕ → Bool) (lens : List ℕ) :
    ((tileRanges 0 lens).map (List.countP p)).sum = (List.range lens.sum).countP p := by
  have h_sum_countP :
      ∀ ls : List (List ℕ), (ls.map (List.countP p)).sum = ls.flatten.countP p := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls' ih_ls =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.countP_append, ih_ls]
  rw [h_sum_countP, tileRanges_flatten_eq 0 lens]
  simp

/-- Narrow-width direct valuation rejection equivalence: for any unsigned bit-width bound `B`
    (such as `2^64` or `2^128`), when `z < B`, `pe < B`, and `pe1 < B`, reducing the operands
    modulo `B` yields the exact same direct rejection predicate as unbounded arithmetic. -/
theorem narrow_width_direct_reject_equiv {B z pe pe1 : ℕ}
    (hz : z < B) (hpe : pe < B) (hpe1 : pe1 < B) :
    (((z % B) % (pe1 % B)) % (pe % B) = 0 ∧ (z % B) % (pe1 % B) ≠ 0) ↔
      ((z % pe1) % pe = 0 ∧ z % pe1 ≠ 0) := by
  rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hpe, Nat.mod_eq_of_lt hpe1]

/-- Exact `UInt64` fast-path soundness for `is_rejected_direct`: when `z`, `pe`, and `pe1`
    fit in `UInt64`, native `UInt64` modular checks are equivalent to unbounded `ℕ` checks. -/
theorem uint64_direct_reject_equiv (z pe pe1 : UInt64) :
    ((z % pe1) % pe == 0 && (z % pe1) != 0) = true ↔
      ((z.toNat % pe1.toNat) % pe.toNat = 0 ∧ z.toNat % pe1.toNat ≠ 0) := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := congrArg UInt64.toNat h1
      simpa [UInt64.toNat_mod] using h1'
    · intro h0
      apply h2
      apply UInt64.ext
      simpa [UInt64.toNat_mod] using h0
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · apply UInt64.ext
      simpa [UInt64.toNat_mod] using h1
    · intro h0
      apply h2
      have h0' := congrArg UInt64.toNat h0
      simpa [UInt64.toNat_mod] using h0'

end UALBF.Engine.SieveSoundness
