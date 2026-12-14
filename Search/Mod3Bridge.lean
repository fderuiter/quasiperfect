import Quasiperfect.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Search.SieveSoundness
import Quasiperfect.BasicProperties
namespace UALBF.Engine.Mod3Bridge

open UALBF
open UALBF.Engine.SieveSoundness
open UALBF.QPN.BasicProperties

def check_mod_3_loop (p_mod : UInt64) : Nat → UInt64 → UInt64 → Bool
  | 0, _, sum => sum == 0
  | n + 1, term, sum =>
    check_mod_3_loop p_mod n ((term * p_mod) % 3) ((sum + term) % 3)

def check_mod_3_impl (p : UInt64) (two_e : UInt32) : Bool :=
  check_mod_3_loop (p % 3) (two_e.toNat + 1) 1 0

private lemma ualbf_check_mod_3_loop_spec (p_mod : UInt64) (hp_mod : p_mod.toNat < 3) :
    ∀ (n : ℕ) (term sum : UInt64),
      term.toNat < 3 → sum.toNat < 3 →
      check_mod_3_loop p_mod n term sum = true →
      ((sum.toNat : ZMod 3) + (term.toNat : ZMod 3) * ∑ x ∈ Finset.range n, (p_mod.toNat : ZMod 3) ^ x) = 0 := by
  intro n
  induction n with
  | zero =>
    intro term sum _ _ h_loop
    unfold check_mod_3_loop at h_loop
    simp only [beq_iff_eq] at h_loop
    subst h_loop
    simp
  | succ k ih =>
    intro term sum h_term h_sum h_loop
    unfold check_mod_3_loop at h_loop
    have h_next_term_toNat : ((term * p_mod) % 3).toNat = (term.toNat * p_mod.toNat) % 3 := by
      have h_mul_le : term.toNat * p_mod.toNat ≤ 2 * 2 :=
        Nat.mul_le_mul (by omega) (by omega)
      have h_mul : (term * p_mod).toNat = term.toNat * p_mod.toNat := by
        rw [UInt64.toNat_mul]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h_mul_le (by decide))
      change (term * p_mod).toNat % 3 = (term.toNat * p_mod.toNat) % 3
      rw [h_mul]
    have h_next_sum_toNat : ((sum + term) % 3).toNat = (sum.toNat + term.toNat) % 3 := by
      have h_add_le : sum.toNat + term.toNat ≤ 2 + 2 := by omega
      have h_add : (sum + term).toNat = sum.toNat + term.toNat := by
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h_add_le (by decide))
      change (sum + term).toNat % 3 = (sum.toNat + term.toNat) % 3
      rw [h_add]
    have h_next_term_lt : ((term * p_mod) % 3).toNat < 3 := by
      rw [h_next_term_toNat]
      omega
    have h_next_sum_lt : ((sum + term) % 3).toNat < 3 := by
      rw [h_next_sum_toNat]
      omega
    have h_ih := ih ((term * p_mod) % 3) ((sum + term) % 3) h_next_term_lt h_next_sum_lt h_loop
    rw [h_next_sum_toNat, h_next_term_toNat] at h_ih
    rw [ZMod.natCast_mod, ZMod.natCast_mod] at h_ih
    push_cast at h_ih
    rw [Finset.sum_range_succ']
    have h_pow_pull : ∑ x ∈ Finset.range k, (p_mod.toNat : ZMod 3) ^ (x + 1) =
        (p_mod.toNat : ZMod 3) * ∑ x ∈ Finset.range k, (p_mod.toNat : ZMod 3) ^ x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_succ']
    rw [h_pow_pull, pow_zero]
    calc (sum.toNat : ZMod 3) + (term.toNat : ZMod 3) *
          ((p_mod.toNat : ZMod 3) * ∑ x ∈ Finset.range k, (p_mod.toNat : ZMod 3) ^ x + 1)
        = ((sum.toNat : ZMod 3) + (term.toNat : ZMod 3)) +
          ((term.toNat : ZMod 3) * (p_mod.toNat : ZMod 3)) *
            ∑ x ∈ Finset.range k, (p_mod.toNat : ZMod 3) ^ x := by ring
      _ = 0 := h_ih

@[ualbf_core_theorem]
theorem ualbf_check_mod_3_soundness_ffi (p : UInt64) (two_e : UInt32) (hp : p.toNat.Prime)
    (h_even : two_e.toNat % 2 = 0)
    (h_ffi : check_mod_3_impl p two_e = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_mod3 : N % 3 = 0) :
    ¬ ExactValuation p.toNat two_e.toNat N := by
  have h_p_mod_lt : (p % 3).toNat < 3 := by
    change p.toNat % 3 < 3
    omega
  have h_one_lt : (1 : UInt64).toNat < 3 := by decide
  have h_zero_lt : (0 : UInt64).toNat < 3 := by decide
  have h_zmod := ualbf_check_mod_3_loop_spec (p % 3) h_p_mod_lt (two_e.toNat + 1) 1 0 h_one_lt h_zero_lt h_ffi
  have h_p_cast : ((p % 3).toNat : ZMod 3) = (p.toNat : ZMod 3) := by
    change ((p.toNat % 3 : ℕ) : ZMod 3) = (p.toNat : ZMod 3)
    exact ZMod.natCast_mod p.toNat 3
  have h_sum_zmod : (sigma (p.toNat ^ two_e.toNat) : ZMod 3) = 0 := by
    have h_sum : sigma (p.toNat ^ two_e.toNat) = ∑ x ∈ Finset.range (two_e.toNat + 1), p.toNat ^ x :=
      Nat.sum_divisors_prime_pow hp
    rw [h_sum]
    push_cast
    have h_eq : ∑ x ∈ Finset.range (two_e.toNat + 1), ((p % 3).toNat : ZMod 3) ^ x =
        ∑ x ∈ Finset.range (two_e.toNat + 1), (p.toNat : ZMod 3) ^ x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [h_p_cast]
    rw [← h_eq]
    simpa using h_zmod
  have h_bad : sigma (p.toNat ^ two_e.toNat) % 3 = 0 := by
    have h_val : ((sigma (p.toNat ^ two_e.toNat) : ZMod 3)).val = (0 : ZMod 3).val := by
      rw [h_sum_zmod]
    rw [ZMod.val_natCast, ZMod.val_zero] at h_val
    exact h_val
  have h_pow_eq : two_e.toNat = 2 * (two_e.toNat / 2) := by omega
  rw [h_pow_eq] at h_bad
  rw [h_pow_eq]
  exact rust_sieve_soundness_mod_3 h_qpn h_mod3 hp h_bad

/--
  For any quasiperfect number `N` coprime to 3 (`N % 3 ≠ 0`),
  `N = m^2` with `3 ∤ m` implies `N ≡ 1 (mod 3)`, so
  `σ(N) = 2N + 1 ≡ 0 (mod 3)`.
-/
@[ualbf_core_theorem]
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
@[ualbf_core_theorem]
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
