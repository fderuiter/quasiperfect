import Quasiperfect.Valuation.Core

/-!
# Valuation Obstructions: Multiplicative Order, Arithmetic Progressions, and Periodic Rules
-/

namespace UALBF.QPN.Valuation

open UALBF
open NumberTheory.Cyclotomic
open NumberTheory.MultiplicativeOrder
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.SieveSoundness

/-! ### Part 4: Universal Multiplicative-Order Obstructions -/

private lemma qpn_sigma_pp_dvd_sigma {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    sigma (p ^ N.factorization p) ∣ sigma N := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hexact : ExactValuation p (2 * k) N := by
    rw [← hk]
    exact qpn_exact_val h_qpn hp
  have hdvd : sigma (p ^ (2 * k)) ∣ sigma N := exact_val_sigma_dvd hp_prime hexact
  rwa [← hk] at hdvd

/-- Universal multiplicative-order obstruction for mod-8 forbidden primes:
    if `q` is a prime with `q ≡ 5` or `7 (mod 8)`, `q ≠ p`, and `q ∤ (p - 1)`, then
    `orderOf (p : ZMod q) ∤ (v_p(N) + 1)` for every quasiperfect `N` with `p ∈ N.primeFactors`. -/
@[ualbf_core_theorem]
theorem qpn_not_orderOf_dvd_val_succ {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1)) :
    ¬ (orderOf (p : ZMod q) ∣ N.factorization p + 1) := by
  intro hord
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp_prime hq hne hndvd).mpr hord
  have hq_dvd_N : q ∣ sigma N := dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)
  have hq_ne2 : q ≠ 2 := by omega
  have hgood := legendre_cattaneo_obstruction h_qpn hq hq_ne2 hq_dvd_N
  omega

/-- Universal `q ∣ (p - 1)` obstruction for mod-8 forbidden primes:
    if `q` is a prime with `q ≡ 5` or `7 (mod 8)` and `q ∣ (p - 1)`, then
    `q ∤ (v_p(N) + 1)` for every quasiperfect `N` with `p ∈ N.primeFactors`. -/
@[ualbf_core_theorem]
theorem qpn_not_prime_dvd_val_succ_of_dvd_sub_one {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hdvd : q ∣ p - 1) :
    ¬ (q ∣ N.factorization p + 1) := by
  intro hqdvd
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq hdvd).mpr hqdvd
  have hq_dvd_N : q ∣ sigma N := dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)
  have hq_ne2 : q ≠ 2 := by omega
  have hgood := legendre_cattaneo_obstruction h_qpn hq hq_ne2 hq_dvd_N
  omega

/-- Universal multiplicative-order obstruction for prime divisors `q ∣ N`:
    since `gcd(N, σ(N)) = 1`, if `q ∣ N` with `q ≠ p` and `q ∤ (p - 1)`, then
    `orderOf (p : ZMod q) ∤ (v_p(N) + 1)`. -/
@[ualbf_core_theorem]
theorem qpn_not_orderOf_dvd_val_succ_of_dvd_N {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_dvd_N : q ∣ N)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1)) :
    ¬ (orderOf (p : ZMod q) ∣ N.factorization p + 1) := by
  intro hord
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp_prime hq hne hndvd).mpr hord
  exact qpn_dvd_sigma_not_dvd h_qpn hq (dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)) hq_dvd_N

/-- Universal `q ∣ (p - 1)` obstruction for prime divisors `q ∣ N`, generalizing
    `qpn_exp_mod3_rule` to every prime `q ∣ N`. -/
@[ualbf_core_theorem]
theorem qpn_not_prime_dvd_val_succ_of_dvd_sub_one_of_dvd_N {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_dvd_N : q ∣ N)
    (hdvd : q ∣ p - 1) :
    ¬ (q ∣ N.factorization p + 1) := by
  intro hqdvd
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq hdvd).mpr hqdvd
  exact qpn_dvd_sigma_not_dvd h_qpn hq (dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)) hq_dvd_N

/-- Parametric periodic order-obstruction helper via a mod-8 forbidden prime witness `q`:
    if `q` is prime with `q ≡ 5` or `7 (mod 8)`, `q ≠ p`, `q ∤ (p - 1)`, and `p ^ d % q = 1`,
    then `orderOf (p : ZMod q) ∣ d` and hence `(v_p(N) + 1) % d ≠ 0`. -/
@[ualbf_core_theorem]
theorem qpn_not_dvd_val_succ_of_mod_pow_eq_one {N p d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1))
    (hpow : p ^ d % q = 1) :
    (N.factorization p + 1) % d ≠ 0 := by
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn hp hq hq_bad hne hndvd
  have hord : orderOf (p : ZMod q) ∣ d := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : ((p ^ d : ℕ) : ZMod q) = ((p ^ d % q : ℕ) : ZMod q) :=
      (ZMod.natCast_mod (p ^ d) q).symm
    rw [hpow] at h1
    simpa [Nat.cast_pow] using h1
  intro h0
  exact hnot_ord (dvd_trans hord (Nat.dvd_of_mod_eq_zero h0))

/-- Parametric periodic `q ∣ (p - 1)` obstruction helper in remainder form:
    if `q` is prime with `q ≡ 5` or `7 (mod 8)` and `q ∣ (p - 1)`, then
    `(v_p(N) + 1) % q ≠ 0`. -/
@[ualbf_core_theorem]
theorem qpn_not_dvd_val_succ_of_dvd_sub_one_mod {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hdvd : q ∣ p - 1) :
    (N.factorization p + 1) % q ≠ 0 := by
  have hnot := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp hq hq_bad hdvd
  intro h0
  exact hnot (Nat.dvd_of_mod_eq_zero h0)

/-- Parametric relational periodic order-obstruction helper via a prime divisor `q ∣ N`:
    if `q` is prime with `q ∣ N`, `q ≠ p`, `q ∤ (p - 1)`, and `p ^ d % q = 1`,
    then `(v_p(N) + 1) % d ≠ 0`. -/
@[ualbf_core_theorem]
theorem qpn_not_dvd_val_succ_of_dvd_N_mod_pow_eq_one {N p d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_dvd_N : q ∣ N)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1))
    (hpow : p ^ d % q = 1) :
    (N.factorization p + 1) % d ≠ 0 := by
  have hnot_ord := qpn_not_orderOf_dvd_val_succ_of_dvd_N h_qpn hp hq hq_dvd_N hne hndvd
  have hord : orderOf (p : ZMod q) ∣ d := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : ((p ^ d : ℕ) : ZMod q) = ((p ^ d % q : ℕ) : ZMod q) :=
      (ZMod.natCast_mod (p ^ d) q).symm
    rw [hpow] at h1
    simpa [Nat.cast_pow] using h1
  intro h0
  exact hnot_ord (dvd_trans hord (Nat.dvd_of_mod_eq_zero h0))

/-! ### Part 5: Infinite Arithmetic-Progression Valuation Families -/

/-- Infinite family via `q = 7 ≡ 7 (mod 8)`: if `p ∈ N.primeFactors` with `p ≡ 2` or `4 (mod 7)`,
    then `orderOf (p : ZMod 7) ∣ 3`, ruling out `v_p(N) = 2` and yielding `v_p(N) ≥ 4`
    (the first unconditional valuation floor covering primes `p ≡ 7 (mod 8)` such as `p = 23`). -/
@[ualbf_core_theorem]
theorem val_ge_4_of_mod7_2_or_4 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 7 = 2 ∨ p % 7 = 4) :
    N.factorization p ≥ 4 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hne : (7 : ℕ) ≠ p := by omega
  have hndvd : ¬ (7 ∣ p - 1) := by
    have _ := hp_prime.one_le
    omega
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn hp (by norm_num) (by decide) hne hndvd
  have hord3 : orderOf (p : ZMod 7) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hcast : (p : ZMod 7) = ((p % 7 : ℕ) : ZMod 7) := (ZMod.natCast_mod p 7).symm
    rw [hcast]
    rcases hmod with h2 | h4
    · rw [h2]; decide
    · rw [h4]; decide
  have hne2 : N.factorization p ≠ 2 := by
    intro h2
    apply hnot_ord
    rw [h2]
    exact hord3
  omega

/-- Infinite family via `q = 13 ≡ 5 (mod 8)`: if `p ∈ N.primeFactors` with `p ≡ 3` or `9 (mod 13)`,
    then `orderOf (p : ZMod 13) ∣ 3`, ruling out `v_p(N) = 2` and yielding `v_p(N) ≥ 4`. -/
@[ualbf_core_theorem]
theorem val_ge_4_of_mod13_3_or_9 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 13 = 3 ∨ p % 13 = 9) :
    N.factorization p ≥ 4 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hne : (13 : ℕ) ≠ p := by omega
  have hndvd : ¬ (13 ∣ p - 1) := by
    have _ := hp_prime.one_le
    omega
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn hp (by norm_num) (by decide) hne hndvd
  have hord3 : orderOf (p : ZMod 13) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hcast : (p : ZMod 13) = ((p % 13 : ℕ) : ZMod 13) := (ZMod.natCast_mod p 13).symm
    rw [hcast]
    rcases hmod with h3 | h9
    · rw [h3]; decide
    · rw [h9]; decide
  have hne2 : N.factorization p ≠ 2 := by
    intro h2
    apply hnot_ord
    rw [h2]
    exact hord3
  omega

/-- Infinite family via Cattaneo `p ≡ 3 (mod 8)` and `q = 5 ∣ (p - 1)`:
    if `p ∈ N.primeFactors` with `p ≡ 11 (mod 40)`, then `4 ∣ v_p(N)` and `5 ∤ (v_p(N) + 1)`,
    ruling out `v_p(N) = 4` and yielding `v_p(N) ≥ 8`. -/
@[ualbf_core_theorem]
theorem val_ge_8_of_mod40_11 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 40 = 11) :
    N.factorization p ≥ 8 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  have h4 := qpn_exp_mod8_3 h_qpn hp (by omega)
  have h5_dvd : 5 ∣ p - 1 := by
    have _ := hp_prime.one_le
    omega
  have hnot5 := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp (by norm_num) (by decide) h5_dvd
  have hne4 : N.factorization p ≠ 4 := by
    intro h4eq
    apply hnot5
    rw [h4eq]
  omega

/-- Infinite family via Cattaneo `p ≡ 5 (mod 8)` and `q = 7 ∣ (p - 1)`:
    if `p ∈ N.primeFactors` with `p ≡ 29 (mod 56)`, then `v_p(N) % 8 ∈ {0, 6}` and
    `7 ∤ (v_p(N) + 1)`, ruling out `v_p(N) = 6` and yielding `v_p(N) ≥ 8`. -/
@[ualbf_core_theorem]
theorem val_ge_8_of_mod56_29 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 56 = 29) :
    N.factorization p ≥ 8 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  have h8 := qpn_exp_mod8_5 h_qpn hp (by omega)
  have h7_dvd : 7 ∣ p - 1 := by
    have _ := hp_prime.one_le
    omega
  have hnot7 := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp (by norm_num) (by decide) h7_dvd
  have hne6 : N.factorization p ≠ 6 := by
    intro h6eq
    apply hnot7
    rw [h6eq]
  omega

/-! ### Part 6: Periodic Congruence Rules for `v_3(N)` and `v_5(N)` -/

/-- Periodic congruence rule for `p = 3`: combining `4 ∣ v_3(N)` with `orderOf (3 : ZMod 13) = 3`
    (`13 ≡ 5 (mod 8)`) rules out `3 ∣ (v_3(N) + 1)`, leaving `v_3(N) ≡ 0` or `4 (mod 12)`. -/
@[ualbf_core_theorem]
theorem val_3_mod_12 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 % 12 = 0 ∨ N.factorization 3 % 12 = 4 := by
  have h4 := qpn_exp_mod8_3 h_qpn h_3 (by decide)
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn h_3
    (q := 13) (by norm_num) (by decide) (by decide) (by decide)
  have hord3 : orderOf (3 : ZMod 13) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  have hnot3 : (N.factorization 3 + 1) % 3 ≠ 0 := by
    intro h0
    exact hnot_ord (dvd_trans hord3 (Nat.dvd_of_mod_eq_zero h0))
  omega

/-- Periodic congruence rule for `p = 5`: combining `v_5(N) % 8 ∈ {0, 6}` with
    `orderOf (5 : ZMod 31) = 3` (`31 ≡ 7 (mod 8)`) and `orderOf (5 : ZMod 71) = 5`
    (`71 ≡ 7 (mod 8)`) leaves exactly 16 surviving residue classes modulo 120. -/
@[ualbf_core_theorem]
theorem val_5_mod_120 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors) :
    N.factorization 5 % 120 ∈
      ({0, 6, 16, 22, 30, 40, 46, 48, 70, 72, 78, 88, 96, 102, 112, 118} : Finset ℕ) := by
  have h8 := qpn_exp_mod8_5 h_qpn h_5 (by decide)
  have hnot_ord31 := qpn_not_orderOf_dvd_val_succ h_qpn h_5
    (q := 31) (by norm_num) (by decide) (by decide) (by decide)
  have hord3 : orderOf (5 : ZMod 31) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  have hnot3 : (N.factorization 5 + 1) % 3 ≠ 0 := by
    intro h0
    exact hnot_ord31 (dvd_trans hord3 (Nat.dvd_of_mod_eq_zero h0))
  have hnot_ord71 := qpn_not_orderOf_dvd_val_succ h_qpn h_5
    (q := 71) (by norm_num) (by decide) (by decide) (by decide)
  have hord5 : orderOf (5 : ZMod 71) ∣ 5 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  have hnot5 : (N.factorization 5 + 1) % 5 ≠ 0 := by
    intro h0
    exact hnot_ord71 (dvd_trans hord5 (Nat.dvd_of_mod_eq_zero h0))
  have hdec :
      ∀ r : Fin 120, (r.val % 8 = 0 ∨ r.val % 8 = 6) → (r.val + 1) % 3 ≠ 0 → (r.val + 1) % 5 ≠ 0 →
        r.val ∈ ([0, 6, 16, 22, 30, 40, 46, 48, 70, 72, 78, 88, 96, 102, 112, 118] : List ℕ) := by
    decide
  have hmem := hdec ⟨N.factorization 5 % 120, Nat.mod_lt _ (by decide)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  simpa using hmem

/-- If `3 ∣ N` and `v_3(N) ≠ 4`, then `v_3(N) ≥ 12` (direct consequence of `val_3_ge_4`
    and `val_3_mod_12`). -/
@[ualbf_core_theorem]
theorem val_3_ne_4_imp_ge_12 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors)
    (hne : N.factorization 3 ≠ 4) : 12 ≤ N.factorization 3 := by
  have h4 := val_3_ge_4 h_qpn h_3
  have h12 := val_3_mod_12 h_qpn h_3
  omega

/-- If `5 ∣ N` and `v_5(N) ≠ 6`, then `v_5(N) ≥ 16` (direct consequence of `val_5_ge_6`
    and `val_5_mod_120`). -/
@[ualbf_core_theorem]
theorem val_5_ne_6_imp_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors)
    (hne : N.factorization 5 ≠ 6) : 16 ≤ N.factorization 5 := by
  have h6 := val_5_ge_6 h_qpn h_5
  have h120 := val_5_mod_120 h_qpn h_5
  simp only [Finset.mem_insert, Finset.mem_singleton] at h120
  omega

/-- Pure-kernel Cattaneo witness excluding `v_3(N) = 16`:
    `1871` is prime with `1871 ≡ 7 (mod 8)` and `orderOf (3 : ZMod 1871) ∣ 17`, so `1871 ∣ σ(3^16)`. -/
@[ualbf_core_theorem]
theorem val_3_ne_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 ≠ 16 := by
  intro h16
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn h_3
    (q := 1871) (by norm_num) (by decide) (by decide) (by decide)
  have hord17 : orderOf (3 : ZMod 1871) ∣ 17 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  rw [h16] at hnot_ord
  exact hnot_ord hord17

/-- Pure-kernel Cattaneo witness excluding `v_3(N) = 24`:
    `8951` is prime with `8951 ≡ 7 (mod 8)` and `orderOf (3 : ZMod 8951) ∣ 25`, so `8951 ∣ σ(3^24)`. -/
@[ualbf_core_theorem]
theorem val_3_ne_24 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 ≠ 24 := by
  intro h24
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn h_3
    (q := 8951) (by norm_num) (by decide) (by decide) (by decide)
  have hord25 : orderOf (3 : ZMod 8951) ∣ 25 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  rw [h24] at hnot_ord
  exact hnot_ord hord25

/-- If `3 ∣ N` and `v_3(N) ∉ {4, 12}`, then `v_3(N) ≥ 28` (giving `τ(N) ≥ 49,329`),
    combining `val_3_ge_4`, `val_3_mod_12`, `val_3_ne_16`, and `val_3_ne_24`. -/
@[ualbf_core_theorem]
theorem val_3_ne_4_ne_12_imp_ge_28 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors)
    (hne4 : N.factorization 3 ≠ 4) (hne12 : N.factorization 3 ≠ 12) :
    28 ≤ N.factorization 3 := by
  have h4 := val_3_ge_4 h_qpn h_3
  have h12 := val_3_mod_12 h_qpn h_3
  have hne16 := val_3_ne_16 h_qpn h_3
  have hne24 := val_3_ne_24 h_qpn h_3
  omega

/-- If `5 ∣ N` and `v_5(N) ∉ {6, 16}`, then `v_5(N) ≥ 22` (giving `τ(N) ≥ 27,945`),
    directly from `val_5_ge_6` and `val_5_mod_120`. -/
@[ualbf_core_theorem]
theorem val_5_ne_6_ne_16_imp_ge_22 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors)
    (hne6 : N.factorization 5 ≠ 6) (hne16 : N.factorization 5 ≠ 16) :
    22 ≤ N.factorization 5 := by
  have h6 := val_5_ge_6 h_qpn h_5
  have h120 := val_5_mod_120 h_qpn h_5
  simp only [Finset.mem_insert, Finset.mem_singleton] at h120
  omega

end UALBF.QPN.Valuation
