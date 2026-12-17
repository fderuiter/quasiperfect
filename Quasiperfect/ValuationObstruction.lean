import NumberTheory.QuadraticObstruction
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
/-!
# Layered Valuation–Obstruction Bridge for QPNs

Bridges the proven valuation floors in `UALBF.QPN.Valuation` (`val_3_ge_4`, `val_5_ge_6`)
with the prime-power modular congruences in `UALBF.QPN.Obstruction` without introducing
circular imports (since `Valuation.lean` imports `Obstruction.lean`).

Main results:
- `qpn_sigma_mod_1296_of_3_dvd`: `3 ∣ N → sigma N % 1296 = 163`
- `qpn_sigma_mod_250000_of_5_dvd`: `5 ∣ N → sigma N % 250000 = 31251`
- `qpn_sigma_mod_81_survival`: unconditional survival set of 28 of 81 classes mod 81
- `qpn_sigma_mod_25_survival`: unconditional survival set of 11 of 25 classes mod 25
-/

namespace UALBF.QPN.ValuationObstruction

open UALBF
open NumberTheory.QuadraticObstruction
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation

/-- If `3 ∣ N` for a QPN `N`, then `81 ∣ N` (from `val_3_ge_4`). -/
theorem qpn_81_dvd_of_3_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∣ N) :
    81 ∣ N := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h_3, h_qpn.1.ne'⟩
  have h_val : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have h_pow : 3 ^ 4 ∣ N :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h_qpn.1.ne').mpr h_val
  simpa using h_pow

/-- If `3 ∣ N` for a QPN `N`, then `σ(N) ≡ 163 (mod 1296)`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_1296_of_3_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∣ N) :
    sigma N % 1296 = 163 :=
  qpn_sigma_mod_1296_of_81_dvd h_qpn (qpn_81_dvd_of_3_dvd h_qpn h_3)

/-- If `5 ∣ N` for a QPN `N`, then `15625 ∣ N` (from `val_5_ge_6`). -/
theorem qpn_15625_dvd_of_5_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∣ N) :
    15625 ∣ N := by
  have h5_prime : Nat.Prime 5 := by decide
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h5_prime, h_5, h_qpn.1.ne'⟩
  have h_val : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have h_pow : 5 ^ 6 ∣ N :=
    (Nat.Prime.pow_dvd_iff_le_factorization h5_prime h_qpn.1.ne').mpr h_val
  simpa using h_pow

/-- If `5 ∣ N` for a QPN `N`, then `σ(N) ≡ 31251 (mod 250000)`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_250000_of_5_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∣ N) :
    sigma N % 250000 = 31251 :=
  qpn_sigma_mod_250000_of_15625_dvd h_qpn (qpn_15625_dvd_of_5_dvd h_qpn h_5)

/-- Unconditional mod-81 survival set for `σ(N)`: either `σ(N) ≡ 1 (mod 81)` (when `3 ∣ N`)
    or `σ(N) ≡ 0 (mod 3)` (when `3 ∤ N`), leaving 28 of 81 residue classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_81_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 81 = 1 ∨ sigma N % 3 = 0 := by
  by_cases h_3 : 3 ∣ N
  · left
    exact qpn_mod_81_eq_1 h_qpn (qpn_81_dvd_of_3_dvd h_qpn h_3)
  · right
    have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
    have h_not_3_m : ¬ (3 ∣ m) := by
      intro h3m
      apply h_3
      rw [hm_sq, pow_two]
      exact dvd_mul_of_dvd_left h3m m
    have h_m_mod : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
    rw [h_sigma]
    rcases h_m_mod with h1 | h2
    · have _hm : (m ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, h1]
      omega
    · have _hm : (m ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, h2]
      omega

/-- Exact count of surviving residue classes modulo 81 (28 of 81). -/
theorem qpn_sigma_mod_81_survival_card :
    (Finset.filter (fun r => r = 1 ∨ r % 3 = 0) (Finset.range 81)).card = 28 := by
  decide

/-- Unconditional mod-25 survival set for `σ(N)`: either `σ(N) ≡ 1 (mod 25)` (when `5 ∣ N`)
    or `σ(N) ≡ 3` or `4 (mod 5)` (when `5 ∤ N`), leaving 11 of 25 residue classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_25_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 25 = 1 ∨ sigma N % 5 = 3 ∨ sigma N % 5 = 4 := by
  by_cases h_5 : 5 ∣ N
  · left
    have h_15625 := qpn_15625_dvd_of_5_dvd h_qpn h_5
    have _h_mod := qpn_mod_15625_eq_1 h_qpn h_15625
    omega
  · right
    have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
    have h_not_5_m : ¬ (5 ∣ m) := by
      intro h5m
      apply h_5
      rw [hm_sq, pow_two]
      exact dvd_mul_of_dvd_left h5m m
    have h_m_mod : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
    rw [h_sigma]
    rcases h_m_mod with h1 | h2 | h3 | h4
    · have _hm : (m ^ 2) % 5 = 1 := by rw [pow_two, Nat.mul_mod, h1]
      omega
    · have _hm : (m ^ 2) % 5 = 4 := by rw [pow_two, Nat.mul_mod, h2]
      omega
    · have _hm : (m ^ 2) % 5 = 4 := by rw [pow_two, Nat.mul_mod, h3]
      omega
    · have _hm : (m ^ 2) % 5 = 1 := by rw [pow_two, Nat.mul_mod, h4]
      omega

/-- Exact count of surviving residue classes modulo 25 (11 of 25). -/
theorem qpn_sigma_mod_25_survival_card :
    (Finset.filter (fun r => r = 1 ∨ r % 5 = 3 ∨ r % 5 = 4) (Finset.range 25)).card = 11 := by
  decide

/-! ### Parametric Valuation-Power Survival Bridge -/

/-- Parametric bridge lifting any proven valuation floor `p ∣ N → e ≤ N.factorization p`
    into an unconditional mod-`p^e` survival theorem:
    either `σ(N) ≡ 1 (mod p^e)` (when `p ∣ N`) or `σ(N) % p ∈ quadResiduesNonzero p`
    (when `p ∤ N`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_prime_pow_survival {N p e : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (he : 1 ≤ e)
    (hfloor : p ∣ N → e ≤ N.factorization p) :
    sigma N % p ^ e = 1 ∨ sigma N % p ∈ quadResiduesNonzero p := by
  by_cases hp_dvd : p ∣ N
  · left
    have h_val : e ≤ N.factorization p := hfloor hp_dvd
    have h_pow : p ^ e ∣ N :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp_prime h_qpn.1.ne').mpr h_val
    have h1lt : 1 < p ^ e := one_lt_pow₀ hp_prime.one_lt (by omega)
    rcases h_pow with ⟨k, hk⟩
    rw [h_qpn.2, hk, show 2 * (p ^ e * k) + 1 = p ^ e * (2 * k) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
  · right
    have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
    have h_not_p_m : ¬ (p ∣ m) := by
      intro hpm
      apply hp_dvd
      rw [hm_sq, pow_two]
      exact dvd_mul_of_dvd_left hpm m
    rw [h_qpn.2, hm_sq]
    exact two_mul_sq_add_one_mod_mem_quadResiduesNonzero hp_prime.pos h_not_p_m

private lemma qpn_floor_ge_2_of_odd_square {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp_prime : p.Prime) (hp_dvd : p ∣ N) :
    2 ≤ N.factorization p :=
  qpn_factorization_ge_two h_qpn (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, h_qpn.1.ne'⟩)

private lemma qpn_floor_ge_4_of_mod8_3 {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp_prime : p.Prime) (hmod : p % 8 = 3) (hp_dvd : p ∣ N) :
    4 ≤ N.factorization p := by
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, h_qpn.1.ne'⟩
  have hge2 := qpn_factorization_ge_two h_qpn hp_mem
  have h4 := qpn_exp_mod8_3 h_qpn hp_mem hmod
  omega

private lemma qpn_floor_ge_6_of_mod8_5 {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp_prime : p.Prime) (hmod : p % 8 = 5) (hp_dvd : p ∣ N) :
    6 ≤ N.factorization p :=
  val_ge_6_of_mod8_5 h_qpn (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, h_qpn.1.ne'⟩) hmod

/-! ### Un-truncated `5^6 = 15625`, `11^4 = 14641`, `13^6 = 4826809`, and Joint `3^4 * 7^4 = 194481` -/

/-- Un-truncated mod-15625 (`5^6`) survival set from `val_5_ge_6`:
    6251 of 15625 residue classes survive. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_15625_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 15625 = 1 ∨ sigma N % 5 ∈ quadResiduesNonzero 5 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 5) (e := 6)
    (by norm_num) (by decide)
    (fun h5 => val_5_ge_6 h_qpn (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, h_qpn.1.ne'⟩))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_15625_survival_card :
    ((Finset.range 15625).filter
      (fun r => r = 1 ∨ r % 5 ∈ quadResiduesNonzero 5)).card = 6251 := by
  have h := card_lifted_prime_pow_survival (p := 5) (e := 6) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-14641 (`11^4`) survival set from `val_11_ge_4`:
    6656 of 14641 residue classes survive. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_14641_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 14641 = 1 ∨ sigma N % 11 ∈ quadResiduesNonzero 11 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 11) (e := 4)
    (by norm_num) (by decide)
    (fun h11 => val_11_ge_4 h_qpn (Nat.mem_primeFactors.mpr ⟨by norm_num, h11, h_qpn.1.ne'⟩))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_14641_survival_card :
    ((Finset.range 14641).filter
      (fun r => r = 1 ∨ r % 11 ∈ quadResiduesNonzero 11)).card = 6656 := by
  have h := card_lifted_prime_pow_survival (p := 11) (e := 4) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-4826809 (`13^6`) survival set from `val_13_ge_6`:
    2227759 of 4826809 residue classes survive. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_4826809_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 4826809 = 1 ∨ sigma N % 13 ∈ quadResiduesNonzero 13 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 13) (e := 6)
    (by norm_num) (by decide)
    (fun h13 => val_13_ge_6 h_qpn (Nat.mem_primeFactors.mpr ⟨by norm_num, h13, h_qpn.1.ne'⟩))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_4826809_survival_card :
    ((Finset.range 4826809).filter
      (fun r => r = 1 ∨ r % 13 ∈ quadResiduesNonzero 13)).card = 2227759 := by
  have h := card_lifted_prime_pow_survival (p := 13) (e := 6) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Joint mod-194481 (`3^4 * 7^4`) survival set combining `val_3_ge_4`, `val_7_ge_4`
    (when `3 ∣ N`), and odd-square floor `7^2` (when `3 ∤ N`):
    30136 of 194481 residue classes survive. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_194481_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (sigma N % 81 = 1 ∧ (sigma N % 2401 = 1 ∨ sigma N % 7 ∈ quadResiduesNonzero 7)) ∨
      (sigma N % 3 = 0 ∧ (sigma N % 49 = 1 ∨ sigma N % 7 ∈ quadResiduesNonzero 7)) := by
  by_cases h3 : 3 ∣ N
  · left
    refine ⟨qpn_mod_81_eq_1 h_qpn (qpn_81_dvd_of_3_dvd h_qpn h3), ?_⟩
    have h7 := qpn_sigma_mod_prime_pow_survival h_qpn (p := 7) (e := 4)
      (by norm_num) (by decide)
      (fun h7 => val_7_ge_4 h_qpn h3 (Nat.mem_primeFactors.mpr ⟨by norm_num, h7, h_qpn.1.ne'⟩))
    simpa using h7
  · right
    refine ⟨?_, ?_⟩
    · have h3s := qpn_sigma_mod_81_survival h_qpn
      rcases h3s with h81 | h0
      · exfalso
        have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
        have h_not_3_m : ¬ (3 ∣ m) := by
          intro h3m
          apply h3
          rw [hm_sq, pow_two]
          exact dvd_mul_of_dvd_left h3m m
        have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
        have h_m_mod : m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases h_m_mod with hm1 | hm2
        · have _hm : (m ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hm1]
          omega
        · have _hm : (m ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hm2]
          omega
      · exact h0
    · have h7 := qpn_sigma_mod_prime_pow_survival h_qpn (p := 7) (e := 2)
        (by norm_num) (by decide)
        (qpn_floor_ge_2_of_odd_square h_qpn (by norm_num))
      simpa using h7

@[ualbf_core_theorem]
theorem qpn_sigma_mod_194481_survival_card :
    ((Finset.range 194481).filter (fun r =>
      (r % 81 = 1 ∧ (r % 2401 = 1 ∨ r % 7 ∈ quadResiduesNonzero 7)) ∨
        (r % 3 = 0 ∧ (r % 49 = 1 ∨ r % 7 ∈ quadResiduesNonzero 7)))).card = 30136 := by
  have hcrt := card_crt_disjoint_union_survival (a := 81) (b := 2401)
    (by decide) (by decide) (by decide)
    (fun x => x = 1)
    (fun x => x % 3 = 0)
    (fun y => y = 1 ∨ y % 7 ∈ quadResiduesNonzero 7)
    (fun y => y % 49 = 1 ∨ y % 7 ∈ quadResiduesNonzero 7)
    (by intro x _; omega)
  have hfilt :
      (Finset.range 194481).filter (fun r =>
        (r % 81 = 1 ∧ (r % 2401 = 1 ∨ r % 7 ∈ quadResiduesNonzero 7)) ∨
          (r % 3 = 0 ∧ (r % 49 = 1 ∨ r % 7 ∈ quadResiduesNonzero 7))) =
      (Finset.range (81 * 2401)).filter (fun r =>
        (r % 81 = 1 ∧ (r % 2401 = 1 ∨ (r % 2401) % 7 ∈ quadResiduesNonzero 7)) ∨
          ((r % 81) % 3 = 0 ∧ ((r % 2401) % 49 = 1 ∨ (r % 2401) % 7 ∈ quadResiduesNonzero 7))) := by
    have hmul : (194481 : ℕ) = 81 * 2401 := by norm_num
    rw [hmul]
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    have h3 : (r % 81) % 3 = r % 3 := Nat.mod_mod_of_dvd r (by decide)
    have h7 : (r % 2401) % 7 = r % 7 := Nat.mod_mod_of_dvd r (by decide)
    have h49 : (r % 2401) % 49 = r % 49 := Nat.mod_mod_of_dvd r (by decide)
    rw [h3, h7, h49]
  rw [hfilt, hcrt]
  have h1 : ((Finset.range 81).filter (fun x => x = 1)).card = 1 := by decide
  have h2 : ((Finset.range 81).filter (fun x => x % 3 = 0)).card = 27 := by decide
  have h3 : ((Finset.range 2401).filter
      (fun y => y = 1 ∨ y % 7 ∈ quadResiduesNonzero 7)).card = 1030 := by
    have h := card_lifted_prime_pow_survival (p := 7) (e := 4)
      (by norm_num) (by decide) (by decide)
    norm_num at h
    exact h
  have h4 : ((Finset.range 2401).filter
      (fun y => y % 49 = 1 ∨ y % 7 ∈ quadResiduesNonzero 7)).card = 1078 := by
    have h := card_lifted_prime_pow_survival_gen (p := 7) (e := 4) (f := 2)
      (by norm_num) (by decide) (by decide) (by decide)
    norm_num at h
    exact h
  rw [h1, h2, h3, h4]

/-! ### Lifted Prime-Power Survival Theorems for `q ∈ {17, 19, 23, 29, 31, 37, 41, 43}` -/

/-- Mod-289 (`17^2`) survival set via `qpn_is_odd_square`: 137 of 289 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_289_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 289 = 1 ∨ sigma N % 17 ∈ quadResiduesNonzero 17 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 17) (e := 2)
    (by norm_num) (by decide) (qpn_floor_ge_2_of_odd_square h_qpn (by norm_num))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_289_survival_card :
    ((Finset.range 289).filter
      (fun r => r = 1 ∨ r % 17 ∈ quadResiduesNonzero 17)).card = 137 := by
  have h := card_lifted_prime_pow_survival (p := 17) (e := 2) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-130321 (`19^4`) survival set via `qpn_exp_mod8_3`: 61732 of 130321 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_130321_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 130321 = 1 ∨ sigma N % 19 ∈ quadResiduesNonzero 19 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 19) (e := 4)
    (by norm_num) (by decide) (qpn_floor_ge_4_of_mod8_3 h_qpn (by norm_num) (by decide))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_130321_survival_card :
    ((Finset.range 130321).filter
      (fun r => r = 1 ∨ r % 19 ∈ quadResiduesNonzero 19)).card = 61732 := by
  have h := card_lifted_prime_pow_survival (p := 19) (e := 4) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-529 (`23^2`) survival set via `qpn_is_odd_square`: 254 of 529 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_529_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 529 = 1 ∨ sigma N % 23 ∈ quadResiduesNonzero 23 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 23) (e := 2)
    (by norm_num) (by decide) (qpn_floor_ge_2_of_odd_square h_qpn (by norm_num))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_529_survival_card :
    ((Finset.range 529).filter
      (fun r => r = 1 ∨ r % 23 ∈ quadResiduesNonzero 23)).card = 254 := by
  have h := card_lifted_prime_pow_survival (p := 23) (e := 2) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-594823321 (`29^6`) survival set via `val_ge_6_of_mod8_5`: 287156087 of 594823321 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_594823321_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 594823321 = 1 ∨ sigma N % 29 ∈ quadResiduesNonzero 29 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 29) (e := 6)
    (by norm_num) (by decide) (qpn_floor_ge_6_of_mod8_5 h_qpn (by norm_num) (by decide))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_594823321_survival_card :
    ((Finset.range 594823321).filter
      (fun r => r = 1 ∨ r % 29 ∈ quadResiduesNonzero 29)).card = 287156087 := by
  have h := card_lifted_prime_pow_survival (p := 29) (e := 6) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-961 (`31^2`) survival set via `qpn_is_odd_square`: 466 of 961 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_961_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 961 = 1 ∨ sigma N % 31 ∈ quadResiduesNonzero 31 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 31) (e := 2)
    (by norm_num) (by decide) (qpn_floor_ge_2_of_odd_square h_qpn (by norm_num))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_961_survival_card :
    ((Finset.range 961).filter
      (fun r => r = 1 ∨ r % 31 ∈ quadResiduesNonzero 31)).card = 466 := by
  have h := card_lifted_prime_pow_survival (p := 31) (e := 2) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-2565726409 (`37^6`) survival set via `val_ge_6_of_mod8_5`:
    1248191227 of 2565726409 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_2565726409_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 2565726409 = 1 ∨ sigma N % 37 ∈ quadResiduesNonzero 37 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 37) (e := 6)
    (by norm_num) (by decide) (qpn_floor_ge_6_of_mod8_5 h_qpn (by norm_num) (by decide))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_2565726409_survival_card :
    ((Finset.range 2565726409).filter
      (fun r => r = 1 ∨ r % 37 ∈ quadResiduesNonzero 37)).card = 1248191227 := by
  have h := card_lifted_prime_pow_survival (p := 37) (e := 6) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-1681 (`41^2`) survival set via `qpn_is_odd_square`: 821 of 1681 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_1681_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 1681 = 1 ∨ sigma N % 41 ∈ quadResiduesNonzero 41 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 41) (e := 2)
    (by norm_num) (by decide) (qpn_floor_ge_2_of_odd_square h_qpn (by norm_num))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_1681_survival_card :
    ((Finset.range 1681).filter
      (fun r => r = 1 ∨ r % 41 ∈ quadResiduesNonzero 41)).card = 821 := by
  have h := card_lifted_prime_pow_survival (p := 41) (e := 2) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

/-- Mod-3418801 (`43^4`) survival set via `qpn_exp_mod8_3`: 1669648 of 3418801 classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_3418801_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 3418801 = 1 ∨ sigma N % 43 ∈ quadResiduesNonzero 43 := by
  have h := qpn_sigma_mod_prime_pow_survival h_qpn (p := 43) (e := 4)
    (by norm_num) (by decide) (qpn_floor_ge_4_of_mod8_3 h_qpn (by norm_num) (by decide))
  simpa using h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_3418801_survival_card :
    ((Finset.range 3418801).filter
      (fun r => r = 1 ∨ r % 43 ∈ quadResiduesNonzero 43)).card = 1669648 := by
  have h := card_lifted_prime_pow_survival (p := 43) (e := 4) (by norm_num) (by decide) (by decide)
  norm_num at h
  exact h

end UALBF.QPN.ValuationObstruction
