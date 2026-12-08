import UALBF.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import UALBF.QPN.TouchardQPN

namespace UALBF.Engine.TouchardBridge

open UALBF
open UALBF.QPN.TouchardQPN

theorem sigma_p_mod_2 (p e : ℕ) (hp : p.Prime) (hp1 : p % 2 = 1) (he : e % 2 = 1) :
  (sigma (p ^ e) : ZMod 2) = 0 := by
  have h_sum : sigma (p ^ e) = ∑ x ∈ Finset.range (e + 1), p ^ x := by
    exact (Nat.sum_divisors_prime_pow hp)
  rw [h_sum]
  push_cast
  have h_p_zmod : (p : ZMod 2) = 1 := by
    have h1 : ((p % 2 : ℕ) : ZMod 2) = (1 : ZMod 2) := by rw [hp1]; rfl
    have h2 : ((p % 2 : ℕ) : ZMod 2) = (p : ZMod 2) := by exact ZMod.natCast_mod p 2
    rw [←h2]
    exact h1
  have h_pow : ∀ x, (p : ZMod 2) ^ x = 1 := by
    intro x
    rw [h_p_zmod, one_pow]
  have h_sum_zmod : ∑ x ∈ Finset.range (e + 1), (p : ZMod 2) ^ x = ∑ x ∈ Finset.range (e + 1), (1 : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro x _
    exact h_pow x
  rw [h_sum_zmod, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h_e_zmod : (e : ZMod 2) = 1 := by
    have ha : ((e % 2 : ℕ) : ZMod 2) = (1 : ZMod 2) := by rw [he]; rfl
    have hb : ((e % 2 : ℕ) : ZMod 2) = (e : ZMod 2) := by exact ZMod.natCast_mod e 2
    rw [←hb]
    exact ha
  push_cast
  rw [h_e_zmod]
  rfl

theorem touchard_bridge (p e : ℕ) (hp : p.Prime)
  (h_p : p % 2 = 1) (h_e : e % 2 = 1) :
  sigma (p ^ e) % 2 = 0 := by
  have h1 := sigma_p_mod_2 p e hp h_p h_e
  have h3 : ((sigma (p ^ e)) : ZMod 2).val = (0 : ZMod 2).val := by rw [h1]
  rw [ZMod.val_natCast, ZMod.val_zero] at h3
  exact h3

theorem reachability_soundness {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 24 = 3 ∨ sigma N % 24 = 19 := by
  exact qpn_sigma_mod_24 h_qpn

end UALBF.Engine.TouchardBridge
