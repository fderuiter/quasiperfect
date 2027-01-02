import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.CompressionLeafCore
import Quasiperfect.Kernel.FarkasLP
import Quasiperfect.Kernel.LRATBridge

/-!
# Shared Soundness Helpers for `CompressionLeaf` Bridges

Small reusable lemmas shared by `CompressionLeafSoundness/Entries.lean` and
`CompressionLeafSoundness/BranchCtx.lean`:
- `nodupNat_sound`
- `clause_eval_true_of_mem`
- `odd_square_cofactor_decomp`

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.CompressionLeafSoundness

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.Certificate
open UALBF.Certificate.LRATBridge
open UALBF.QPN.BasicProperties

lemma nodupNat_sound : ∀ {xs : List ℕ}, nodupNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold nodupNat at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupNat_sound h.2⟩
    intro hmem
    have ht : memNat x xs = true := memNat_iff.mpr hmem
    rw [ht] at h; exact Bool.noConfusion h.1

lemma clause_eval_true_of_mem {val : Nat → Bool} {cl : Clause} {l : Lit}
    (hl : l ∈ cl) (he : l.eval val = true) : Clause.eval val cl = true := by
  induction cl with
  | nil => cases hl
  | cons x xs ih =>
    unfold Clause.eval
    rcases List.mem_cons.mp hl with rfl | hm
    · rw [he]; rfl
    · rw [ih hm, Bool.or_true]

lemma odd_square_cofactor_decomp {m0 N : ℕ}
    (h_qpn : IsQuasiperfect N) (hm0_pos : 0 < m0)
    (hdvd : m0 ^ 2 ∣ N) (hcop : (m0 ^ 2).Coprime (N / m0 ^ 2)) :
    let R := N / m0 ^ 2
    (R.primeFactors.card = 0 → N = m0 ^ 2) ∧
    (R.primeFactors.card = 1 → ∃ p a, p.Prime ∧ 1 ≤ a ∧ Nat.Coprime m0 p ∧
      N = m0 ^ 2 * p ^ (2 * a)) ∧
    (R.primeFactors.card = 2 → ∃ p a q b, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
      Nat.Coprime m0 p ∧ Nat.Coprime m0 q ∧ N = m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro R
  have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hN_eq; have := h_qpn.1; omega
  have hfac_R_eq : ∀ p ∈ R.primeFactors, R.factorization p = N.factorization p := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_not_m0 : ¬ (p ∣ m0 ^ 2) := fun hdm =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm (Nat.mem_primeFactors.mp hp).2.1)
    rw [← hN_eq, Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt hm0_pos)) hR_ne,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not_m0, zero_add]
  have hcop_m0 : ∀ p ∈ R.primeFactors, Nat.Coprime m0 p := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_not_m0 : ¬ (p ∣ m0) := fun hdm =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow hdm (by decide))
        (Nat.mem_primeFactors.mp hp).2.1)
    exact (hp_prime.coprime_iff_not_dvd.mpr hp_not_m0).symm
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hR1 : R = 1 := by
      have hp := Nat.prod_factorization_pow_eq_self hR_ne
      rw [Finsupp.prod, Nat.support_factorization, Finset.card_eq_zero.mp h0, Finset.prod_empty] at hp
      exact hp.symm
    rw [hR1, mul_one] at hN_eq; exact hN_eq.symm
  · intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨p, hpf⟩
    have hp_mem : p ∈ R.primeFactors := by rw [hpf]; simp
    have hp_prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_N : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hN_eq ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hp_mem).2.1 _,
        Nat.ne_of_gt h_qpn.1⟩
    obtain ⟨a, ha_eq⟩ := qpn_factorization_even h_qpn p
    have ha_ge2 := qpn_factorization_ge_two h_qpn hp_N
    have hR_prod := Nat.prod_factorization_pow_eq_self hR_ne
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton,
      hfac_R_eq p hp_mem, ha_eq] at hR_prod
    exact ⟨p, a, hp_prime, by omega, hcop_m0 p hp_mem, by rw [← hN_eq, ← hR_prod]⟩
  · intro h2
    rcases Finset.card_eq_two.mp h2 with ⟨p, q, hpq, hpf⟩
    have hp_mem : p ∈ R.primeFactors := by rw [hpf]; simp
    have hq_mem : q ∈ R.primeFactors := by rw [hpf]; simp
    have hp_prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hq_prime := (Nat.mem_primeFactors.mp hq_mem).1
    have hp_N : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hN_eq ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hp_mem).2.1 _,
        Nat.ne_of_gt h_qpn.1⟩
    have hq_N : q ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hN_eq ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hq_mem).2.1 _,
        Nat.ne_of_gt h_qpn.1⟩
    obtain ⟨a, ha_eq⟩ := qpn_factorization_even h_qpn p
    obtain ⟨b, hb_eq⟩ := qpn_factorization_even h_qpn q
    have ha_ge2 := qpn_factorization_ge_two h_qpn hp_N
    have hb_ge2 := qpn_factorization_ge_two h_qpn hq_N
    have hR_prod := Nat.prod_factorization_pow_eq_self hR_ne
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq,
      hfac_R_eq p hp_mem, hfac_R_eq q hq_mem, ha_eq, hb_eq] at hR_prod
    exact ⟨p, a, q, b, hp_prime, hq_prime, hpq, by omega, by omega,
      hcop_m0 p hp_mem, hcop_m0 q hq_mem, by rw [← hN_eq, ← hR_prod, mul_assoc]⟩

end UALBF.Certificate.CompressionLeafSoundness
