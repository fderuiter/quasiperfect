import UALBF.Basic
import Mathlib.Data.Nat.Factorization.Basic
import UALBF.QPN.BasicProperties

namespace UALBF.Engine.Mod3Bridge

open UALBF
open UALBF.QPN.BasicProperties

/--
  For any quasiperfect number `N` coprime to 3 (`N % 3 ≠ 0`),
  `N = m^2` with `3 ∤ m` implies `N ≡ 1 (mod 3)`, so
  `σ(N) = 2N + 1 ≡ 0 (mod 3)`.
-/
theorem qpn_coprime_3_sigma_mod_3 {N : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_cop3 : N % 3 ≠ 0) :
    sigma N % 3 = 0 := by
  have h_sq : ∃ m, N = m ^ 2 := (qpn_is_odd_square h_qpn).2
  rcases h_sq with ⟨m, rfl⟩
  have h_sigma : sigma (m ^ 2) = 2 * (m ^ 2) + 1 := h_qpn.2
  rw [h_sigma]
  have hm_mod : m % 3 = 1 ∨ m % 3 = 2 := by
    have h0 : m % 3 ≠ 0 := by
      intro h
      apply h_cop3
      rw [pow_two, Nat.mul_mod, h]
    omega
  have hsq_mod : (m ^ 2) % 3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hm_mod with h1 | h2
    · rw [h1]
    · rw [h2]
  omega

/--
  Phase 2 reachability soundness for the `CoprimeTo3` (`3 ∤ N`) partition:
  if `N = n_l * n_r` is a coprime bipartition of a quasiperfect number with `N % 3 ≠ 0`,
  it is impossible for both `σ(n_l)` and `σ(n_r)` to be non-divisible by 3.
  Consequently, if `3 ∤ σ(n_l)` and no remaining active component can supply a factor
  of 3 to `σ(n_r)`, the entire subtree under `n_l` contains no quasiperfect number.
-/
theorem coprime_3_reachability_soundness {N n_l n_r : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_cop3 : N % 3 ≠ 0)
    (h_eq : N = n_l * n_r)
    (h_cop : Nat.Coprime n_l n_r)
    (h_nl : sigma n_l % 3 ≠ 0)
    (h_nr : sigma n_r % 3 ≠ 0) :
    False := by
  have h_sig_mod3 : sigma N % 3 = 0 := qpn_coprime_3_sigma_mod_3 h_qpn h_cop3
  have h_dvd : 3 ∣ sigma N := Nat.dvd_of_mod_eq_zero h_sig_mod3
  have h_mul : sigma N = sigma n_l * sigma n_r := by
    rw [h_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul h_cop
  rw [h_mul] at h_dvd
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h_dvd with h_l | h_r
  · exact h_nl (Nat.mod_eq_zero_of_dvd h_l)
  · exact h_nr (Nat.mod_eq_zero_of_dvd h_r)

end UALBF.Engine.Mod3Bridge
