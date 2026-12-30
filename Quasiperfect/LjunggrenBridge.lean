import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.Ljunggren.HigherPower
import NumberTheory.Ljunggren.OddExponent
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha

/-!
# QPN Bridge: Ljunggren Per-Component Non-Squareness and Higher-Power Obstructions

Layer 2 theorems connecting the unconditional Layer 1 Ljunggren results in
`NumberTheory.Ljunggren.OddExponent` and `NumberTheory.Ljunggren.HigherPower`
to prime-power components `p ^ v_p(N)` of every quasiperfect number `N`:

- `qpn_sigma_prime_pow_isSquare_iff`:
  for `p ∈ N.primeFactors`, `IsSquare (sigma (p ^ N.factorization p)) ↔ p = 3 ∧ N.factorization p = 4`.
- `qpn_sigma_prime_pow_exists_odd_val_cattaneo_prime`:
  every prime-power component `(p, v_p(N)) ≠ (3, 4)` emits a prime `q ∣ sigma (p ^ v_p(N))`
  dividing `2 * N + 1` with odd valuation in `sigma (p ^ v_p(N))` and `q % 8 ∈ {1, 3}`.
- `qpn_card_odd_val_cattaneo_components_ge` and `qpn_card_odd_val_cattaneo_components_ge_six`:
  at least `ω(N) - 1` (and unconditionally at least `6`, via Hagis-Cohen `ω(N) ≥ 7`)
  prime-power components of `N` emit an odd-multiplicity Cattaneo prime.
- `qpn_sigma_sq_not_perfect_power_of_mod3_eq_one`:
  if `p ∈ N.primeFactors`, `p % 3 = 1`, `N.factorization p = 2`, and `2 ≤ k`,
  then `sigma (p ^ 2) ≠ y ^ k`.
-/

namespace UALBF.QPN.LjunggrenBridge

open UALBF
open NumberTheory.Ljunggren
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha

private lemma sigma_prime_pow_dvd_sigma {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) :
    sigma (p ^ (N.factorization p)) ∣ sigma N := by
  have hmul : N = p ^ (N.factorization p) * (N / p ^ (N.factorization p)) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd N p)).symm
  have hcop : Nat.Coprime (p ^ (N.factorization p)) (N / p ^ (N.factorization p)) :=
    (Nat.coprime_ordCompl hp hN).pow_left (N.factorization p)
  have hsig : sigma N = sigma (p ^ (N.factorization p)) * sigma (N / p ^ (N.factorization p)) := by
    conv_lhs => rw [hmul]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  exact ⟨sigma (N / p ^ (N.factorization p)), hsig⟩

/-- For any prime factor `p` of a quasiperfect number `N`, `σ(p ^ v_p(N))` is a
    perfect square if and only if `p = 3` and `v_p(N) = 4`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_prime_pow_isSquare_iff {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    IsSquare (sigma (p ^ (N.factorization p))) ↔ p = 3 ∧ N.factorization p = 4 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have ha1 : 1 ≤ a := by omega
  rw [ha]
  rw [ljunggren_sigma_prime_pow_isSquare_iff hp_prime ha1]
  constructor
  · rintro ⟨hp3, ha2⟩
    exact ⟨hp3, by omega⟩
  · rintro ⟨hp3, h2a4⟩
    exact ⟨hp3, by omega⟩

/-- Every prime-power component `p ^ v_p(N)` of a quasiperfect number `N` with
    `(p, v_p(N)) ≠ (3, 4)` admits an odd-valuation Cattaneo prime `q`:
    `q ∣ σ(p ^ v_p(N))`, `q ∣ 2 * N + 1`, `Odd (v_q(σ(p ^ v_p(N))))`, and `q % 8 ∈ {1, 3}`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_prime_pow_exists_odd_val_cattaneo_prime {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hne : ¬ (p = 3 ∧ N.factorization p = 4)) :
    ∃ q : ℕ, q.Prime ∧
      q ∣ sigma (p ^ (N.factorization p)) ∧
      q ∣ 2 * N + 1 ∧
      Odd ((sigma (p ^ (N.factorization p))).factorization q) ∧
      (q % 8 = 1 ∨ q % 8 = 3) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have ha1 : 1 ≤ a := by omega
  have hne_a : ¬ (p = 3 ∧ a = 2) := by
    rintro ⟨hp3, ha2⟩
    exact hne ⟨hp3, by omega⟩
  obtain ⟨q, hq_prime, hq_dvd_pp, hq_val_mod⟩ :=
    ljunggren_sigma_prime_pow_exists_odd_val_prime hp_prime ha1 hne_a
  rw [← ha] at hq_dvd_pp hq_val_mod
  have hsig_dvd : sigma (p ^ (N.factorization p)) ∣ sigma N :=
    sigma_prime_pow_dvd_sigma h_qpn.1.ne' hp_prime
  have hq_dvd_sigma : q ∣ sigma N := dvd_trans hq_dvd_pp hsig_dvd
  have hq_dvd_2N1 : q ∣ 2 * N + 1 := by
    rwa [h_qpn.2] at hq_dvd_sigma
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := qpn_sigma_odd h_qpn
    obtain ⟨c, hc⟩ := hq_dvd_sigma
    omega
  have hq_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne2 hq_dvd_sigma
  have hq_odd_val : Odd ((sigma (p ^ (N.factorization p))).factorization q) :=
    Nat.odd_iff.mpr hq_val_mod
  exact ⟨q, hq_prime, hq_dvd_pp, hq_dvd_2N1, hq_odd_val, hq_mod8⟩

/-- At least `ω(N) - 1` prime-power components of any quasiperfect number `N` emit
    an odd-multiplicity Cattaneo prime. -/
@[ualbf_core_theorem]
theorem qpn_card_odd_val_cattaneo_components_ge {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ S : Finset ℕ, S ⊆ N.primeFactors ∧ N.primeFactors.card - 1 ≤ S.card ∧
      ∀ p ∈ S, ∃ q : ℕ, q.Prime ∧
        q ∣ sigma (p ^ (N.factorization p)) ∧
        q ∣ 2 * N + 1 ∧
        Odd ((sigma (p ^ (N.factorization p))).factorization q) ∧
        (q % 8 = 1 ∨ q % 8 = 3) := by
  refine ⟨N.primeFactors.erase 3, Finset.erase_subset 3 N.primeFactors,
    Finset.pred_card_le_card_erase, ?_⟩
  intro p hp
  have ⟨hp_ne3, hp_mem⟩ := Finset.mem_erase.mp hp
  exact qpn_sigma_prime_pow_exists_odd_val_cattaneo_prime h_qpn hp_mem (fun h => hp_ne3 h.1)

/-- Parameterized bound: at least `6` prime-power components of any quasiperfect number `N`
    emit an odd-multiplicity Cattaneo prime, instantiated unconditionally in
    `QuasiperfectCerts/PrasadSunithaCert.lean`. -/
theorem qpn_card_odd_val_cattaneo_components_ge_six_of_omega (h_omega_hyp : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ S : Finset ℕ, S ⊆ N.primeFactors ∧ 6 ≤ S.card ∧
      ∀ p ∈ S, ∃ q : ℕ, q.Prime ∧
        q ∣ sigma (p ^ (N.factorization p)) ∧
        q ∣ 2 * N + 1 ∧
        Odd ((sigma (p ^ (N.factorization p))).factorization q) ∧
        (q % 8 = 1 ∨ q % 8 = 3) := by
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound_of_cert h_omega_hyp h_qpn
    simpa only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] using h
  obtain ⟨S, hS_sub, hS_card, hS_prop⟩ := qpn_card_odd_val_cattaneo_components_ge h_qpn
  exact ⟨S, hS_sub, by omega, hS_prop⟩

/-- Mod-3 higher-power obstruction for squared prime components of a quasiperfect number:
    if `p ∈ N.primeFactors`, `p % 3 = 1`, `N.factorization p = 2`, and `2 ≤ k`,
    then `σ(p ^ 2) ≠ y ^ k`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_sq_not_perfect_power_of_mod3_eq_one {N p y k : ℕ}
    (_h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hp3 : p % 3 = 1) (_hv2 : N.factorization p = 2) (hk : 2 ≤ k) :
    sigma (p ^ 2) ≠ y ^ k := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hsig : sigma (p ^ 2) = p ^ 2 + p + 1 := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow hp_prime]
    simp [Finset.sum_range_succ]
    ring
  rw [hsig]
  exact geomSum_three_mod_three_obstruction hp3 hk

end UALBF.QPN.LjunggrenBridge
