import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.FactorCertSoundness
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.EllipticClosure
import Quasiperfect.Kernel.EllipticTailCore
import Quasiperfect.Kernel.EllipticTailVerifier
import Quasiperfect.Kernel.EllipticTailVerifier.TwoPrime

/-!
# Sharded Elliptic-Tail Soundness Verifier

Proves pure-kernel soundness for:
1. Pure Layer-2 modular-floor `EllipticTailCert` checks (`checkSuperCriticalFloorMod_sound`,
   `checkTwoPrimePCandMod_sound`, `checkTwoPrimePTreeMod_sound`).
2. Sharded one-prime and two-prime certificate closures (`checkShardedOnePrimeClosure_sound`,
   `checkShardedTwoPrimeClosure_sound`), covering `.onePrimeRange`, `.twoPrimePRange`,
   `.twoPrimeQRange`, `.twoPrimeSubcritical`, `.twoPrimeSupercritical`, `.onePrimeFull`,
   `.onePrimeOverflow`, and `.twoPrimeFull`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.EllipticTailCert

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open NumberTheory.PrimalityCert
open UALBF.Certificate
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.EllipticClosure
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

private lemma shiftLeft2_eq (k : ℕ) : Nat.shiftLeft 2 k = 2 * 2 ^ k := by
  change 2 <<< k = 2 * 2 ^ k
  rw [Nat.shiftLeft_eq]

private lemma odd_prime_ge3_of_two_prime_qpn {m0 p a q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h_qpn : IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    p % 2 = 1 ∧ q % 2 = 1 ∧ 3 ≤ p ∧ 3 ≤ q := by
  obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
  have hodd_of : ∀ r : ℕ, r.Prime → r ∣ m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b) → r % 2 = 1 ∧ 3 ≤ r := by
    intro r hr hrd
    have hne2 : r ≠ 2 := by
      intro h2; subst h2
      have := Nat.mod_eq_zero_of_dvd hrd; have := Nat.odd_iff.mp hodd; omega
    have h1 := hr.eq_two_or_odd.resolve_left hne2
    have := hr.two_le; exact ⟨h1, by omega⟩
  have ⟨hp1, hp3⟩ := hodd_of p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _)
  have ⟨hq1, hq3⟩ := hodd_of q hq (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
  exact ⟨hp1, hq1, hp3, hq3⟩

private lemma two_prime_min_p_bound {m0 D p a q b : ℕ}
    (hD : sigma (m0 ^ 2) = D) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop_p : Nat.Coprime m0 p) (hcop_q : Nat.Coprime m0 q)
    (h_qpn : IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    (2 * m0 ^ 2 - D) * p < 4 * m0 ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hpb⟩ :=
    qpn_two_prime_tail_norm_split_reduction hp hq (Nat.ne_of_lt hpq) (Nat.le_of_lt hpq)
      ha hb hcop_p hcop_q h_qpn
  rw [← hD]; exact hpb

/-! ### Part 1: Pure Layer-2 Modular-Floor Two-Prime Soundness -/

theorem checkSuperCriticalFloorMod_sound {m0 D p : ℕ}
    (hD : sigma (m0 ^ 2) = D) (hp : p.Prime) (hcop_p : Nat.Coprime m0 p)
    (h : checkSuperCriticalFloorMod m0 D p = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ p → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b ha hq hqp hb hcop_q h_qpn
  unfold checkSuperCriticalFloorMod at h
  dsimp only at h
  by_cases h33 : (Nat.beq (Nat.mod m0 3) 0 && Nat.beq p 11 && !(Nat.beq (Nat.mod m0 729) 0)) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_beq, nat_mod_eq, beq_iff_eq,
      beq_eq_false_iff_ne] at h33
    rcases h33 with ⟨⟨h3mod, hp11⟩, h729⟩
    subst hp11
    exact qpn_two_prime_tail_supercritical_div33 hq ha (Nat.dvd_of_mod_eq_zero h3mod)
      (fun hd => h729 (Nat.mod_eq_zero_of_dvd hd)) hcop_q h_qpn
  · have hb33 : (Nat.beq (Nat.mod m0 3) 0 && Nat.beq p 11 && !(Nat.beq (Nat.mod m0 729) 0)) = false :=
      Bool.eq_false_iff.mpr h33
    rw [hb33] at h; dsimp only [cond] at h
    simp only [nat_ble_eq_decide, nat_mul_eq, nat_pow_eq, decide_eq_true_eq] at h
    have hdiv3 : Nat.beq (Nat.mod m0 3) 0 = true → 3 ∣ m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      intro h3m
      simp only [nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at h3m
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_of_mod_eq_zero h3m) (by decide)) _) _
    have hp_mem : p ∈ (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _,
        Nat.ne_of_gt h_qpn.1⟩
    set e := modPrimeFloor (Nat.beq (Nat.mod m0 3) 0) p
    have he := modPrimeFloor_le_factorization h_qpn _ hdiv3 hp_mem
    have hsig_eq : sigma (m0 ^ 2 * p ^ e) = D * sigmaPP p e := by
      rw [← hD, NumberTheory.ReflectivePrimitives.sigmaPP_eq_sigma hp]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul ((hcop_p.pow_left 2).pow_right e)
    have hov : 2 * (m0 ^ 2 * p ^ e) ≤ sigma (m0 ^ 2 * p ^ e) := by
      rw [hsig_eq]
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at h; linarith
    exact qpn_two_prime_tail_supercritical_floor_overflow hp hq (Ne.symm hqp) hb
      hcop_p hcop_q h_qpn he hov

theorem checkTwoPrimePCandMod_sound {m0 D qDepth p : ℕ}
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hcop_p : Nat.Coprime m0 p)
    (hltT : p + 2 + 2 * 2 ^ qDepth < 1052676)
    (h : checkTwoPrimePCandMod m0 D (2 * (m0 * m0)) qDepth p = true) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → p < q → 1 ≤ b → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b ha hq hpq hb hcop_q h_qpn
  unfold checkTwoPrimePCandMod at h
  have hgcd_f : Nat.blt 1 (Nat.gcd m0 p) = false := by rw [hcop_p.gcd_eq_one]; decide
  have hp_t : NumberTheory.ReflectivePrimitives.isPrimeSmall p = true :=
    isPrimeSmall_complete_of_lt hp (by omega)
  rw [hgcd_f, hp_t] at h; dsimp only [cond] at h
  have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
  by_cases hsuper : 2 * m0 ^ 2 * (p - 1) ≤ D * p
  · have hble_t : Nat.ble (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1)) (Nat.mul D p) = true := by
      simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_true_eq, hm0sq]; exact hsuper
    rw [hble_t] at h; dsimp only [cond] at h
    exact checkSuperCriticalFloorMod_sound hD hp hcop_p h a q b ha hq (by omega) hb hcop_q h_qpn
  · have hsub : D * p < 2 * m0 ^ 2 * (p - 1) := by omega
    have hble_f : Nat.ble (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1)) (Nat.mul D p) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_false_iff_not, not_le, hm0sq]
      exact hsub
    rw [hble_f] at h; dsimp only [cond] at h
    have hcond_split :
        Nat.ble (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1))
          (Nat.mul (Nat.sub (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1)) (Nat.mul D p))
            (Nat.add (Nat.add p 2) (Nat.shiftLeft 2 qDepth))) = true ∧
        checkTwoPrimeQTree m0 D p (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1))
          (Nat.sub (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1)) (Nat.mul D p)) qDepth (Nat.add p 2) = true := by
      cases hb1 : Nat.ble (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1))
          (Nat.mul (Nat.sub (Nat.mul (2 * (m0 * m0)) (Nat.sub p 1)) (Nat.mul D p))
            (Nat.add (Nat.add p 2) (Nat.shiftLeft 2 qDepth)))
      · rw [hb1] at h; simp at h
      · rw [hb1] at h; exact ⟨rfl, h⟩
    rcases hcond_split with ⟨hqhi_bound, hqtree⟩
    simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, nat_add_eq,
      decide_eq_true_eq, hm0sq] at hqhi_bound
    rw [shiftLeft2_eq] at hqhi_bound
    have ⟨_, hq_odd, _, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
    by_cases hq_lt : q < p + 2 + 2 * 2 ^ qDepth
    · have hqtree' : checkTwoPrimeQTree m0 D p (2 * m0 ^ 2 * (p - 1))
          (2 * m0 ^ 2 * (p - 1) - D * p) qDepth (p + 2) = true := by
        simpa only [nat_mul_eq, nat_sub_eq, nat_add_eq, hm0sq] using hqtree
      exact checkTwoPrimeQTree_sound hm0_pos hD hp hcop_p rfl hsub rfl qDepth (p + 2) hltT hqtree'
        a q b ha hq (by omega) (by omega) hq_lt (by omega) hb hcop_q h_qpn
    · have hsub' : sigma (m0 ^ 2) * p < 2 * m0 ^ 2 * (p - 1) := by rw [hD]; exact hsub
      have hqhi_bound' : 2 * m0 ^ 2 * (p - 1) ≤ (2 * m0 ^ 2 * (p - 1) - sigma (m0 ^ 2) * p) *
          (p + 2 + 2 * 2 ^ qDepth) := by rw [hD]; exact hqhi_bound
      exact qpn_two_prime_tail_subcritical_closure_ge hp hcop_p hsub' hqhi_bound'
        a q b ha hq (by omega) (by omega) hb hcop_q h_qpn

theorem checkTwoPrimePTreeMod_sound {m0 D qDepth : ℕ}
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D) :
    ∀ (pDepth pLo : ℕ),
      pLo % 2 = 1 →
      pLo + 2 * 2 ^ pDepth + 2 + 2 * 2 ^ qDepth < 1052676 →
      checkTwoPrimePTreeMod m0 D (2 * (m0 * m0)) (2 * (m0 * m0) - D) (4 * (m0 * m0))
        qDepth pDepth pLo = true →
      ∀ p a q b : ℕ, p.Prime → p % 2 = 1 → pLo ≤ p → p < pLo + 2 * 2 ^ pDepth →
        1 ≤ a → q.Prime → p < q → 1 ≤ b → Nat.Coprime m0 p → Nat.Coprime m0 q →
        ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro pDepth
  induction pDepth with
  | zero =>
    intro pLo hoddLo hltT h p a q b hp hp_odd hlo hhi ha hq hpq hb hcop_p hcop_q h_qpn
    have hp_eq : p = pLo := by omega
    subst hp_eq
    unfold checkTwoPrimePTreeMod at h
    have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
    have hp_lt_bound := two_prime_min_p_bound hD hp hq hpq ha hb hcop_p hcop_q h_qpn
    have hble_f : Nat.ble (4 * (m0 * m0)) (Nat.mul (2 * (m0 * m0) - D) p) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_false_iff_not, not_le, hm0sq]
      exact hp_lt_bound
    rw [hble_f] at h; dsimp only [cond] at h
    have hlt' : p + 2 + 2 * 2 ^ qDepth < 1052676 := by
      have : 2 * 2 ^ 0 = 2 := by decide
      omega
    exact checkTwoPrimePCandMod_sound hm0_pos hD hp hp_odd hcop_p hlt' h
      a q b ha hq hpq hb hcop_q h_qpn
  | succ pDepth ih =>
    intro pLo hoddLo hltT h p a q b hp hp_odd hlo hhi ha hq hpq hb hcop_p hcop_q h_qpn
    unfold checkTwoPrimePTreeMod at h
    have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
    have hp_lt_bound := two_prime_min_p_bound hD hp hq hpq ha hb hcop_p hcop_q h_qpn
    have hble_f : Nat.ble (4 * (m0 * m0)) (Nat.mul (2 * (m0 * m0) - D) pLo) = false := by
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_false_iff_not, not_le, hm0sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hlo) hp_lt_bound
    rw [hble_f] at h; dsimp only [cond] at h
    have hsplit :
        checkTwoPrimePTreeMod m0 D (2 * (m0 * m0)) (2 * (m0 * m0) - D) (4 * (m0 * m0))
          qDepth pDepth pLo = true ∧
        checkTwoPrimePTreeMod m0 D (2 * (m0 * m0)) (2 * (m0 * m0) - D) (4 * (m0 * m0))
          qDepth pDepth (pLo + 2 * 2 ^ pDepth) = true := by
      cases hL : checkTwoPrimePTreeMod m0 D (2 * (m0 * m0)) (2 * (m0 * m0) - D) (4 * (m0 * m0))
          qDepth pDepth pLo
      · rw [hL] at h; simp at h
      · rw [hL] at h; rw [nat_add_eq, shiftLeft2_eq] at h; exact ⟨rfl, h⟩
    have hpow : 2 * 2 ^ (pDepth + 1) = 2 * 2 ^ pDepth + 2 * 2 ^ pDepth := by ring
    by_cases hmid : p < pLo + 2 * 2 ^ pDepth
    · exact ih pLo hoddLo (by omega) hsplit.1 p a q b hp hp_odd hlo hmid ha hq hpq hb hcop_p hcop_q h_qpn
    · exact ih (pLo + 2 * 2 ^ pDepth) (by omega) (by omega) hsplit.2 p a q b hp hp_odd (by omega) (by omega)
        ha hq hpq hb hcop_p hcop_q h_qpn

/-! ### Part 2: Sharded One-Prime & Two-Prime Closure Soundness -/

lemma checkOnePrimeShardList_sound {m0 D : ℕ}
    (hD : sigma (m0 ^ 2) = D) :
    ∀ (certs : List EllipticTailCert) (curLo : ℕ),
      3 ≤ curLo → curLo % 2 = 1 →
      checkOnePrimeShardList m0 D curLo certs = true →
      ∀ p a : ℕ, p.Prime → p % 2 = 1 → curLo ≤ p → 1 ≤ a → Nat.Coprime m0 p →
        ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) := by
  intro certs
  induction certs with
  | nil =>
    intro curLo h3 hodd h p a hp hp_odd hlo ha hcop h_qpn
    unfold checkOnePrimeShardList at h
    simp only [nat_ble_eq_decide, nat_mul_eq, nat_sub_eq, decide_eq_true_eq] at h
    obtain ⟨_, _, _, _, hp_bound, _⟩ := qpn_one_prime_tail_norm_split_cofactor hp ha hcop h_qpn
    rw [hD] at hp_bound
    have hmul : curLo * (curLo - 1) ≤ p * (p - 1) := Nat.mul_le_mul hlo (by omega)
    omega
  | cons c rest ih =>
    intro curLo h3 hodd h p a hp hp_odd hlo ha hcop h_qpn
    unfold checkOnePrimeShardList at h
    cases c with
    | onePrimeOverflow m0' D' m0Cert =>
      simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
      rcases h with ⟨⟨hm0, hD'⟩, hcert⟩; subst hm0; subst hD'
      exact checkEllipticTailCert_onePrimeOverflow_sound hcert p a hp ha hcop h_qpn
    | onePrimeFull m0' D' m0Cert depth =>
      simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
      rcases h with ⟨⟨hm0, hD'⟩, hcert⟩; subst hm0; subst hD'
      exact checkEllipticTailCert_onePrimeFull_sound hcert p a hp ha hcop h_qpn
    | onePrimeRange m0' D' m0Cert lo depth =>
      simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hm0, hD'⟩, hlo_eq⟩, hcert⟩, hrest⟩
      subst hm0; subst hD'; subst hlo_eq
      by_cases hlt : p < lo + 2 * 2 ^ depth
      · exact checkEllipticTailCert_onePrimeRange_sound hcert p a hp hlo hlt ha hcop h_qpn
      · rw [nat_add_eq, shiftLeft2_eq] at hrest
        exact ih (lo + 2 * 2 ^ depth) (by omega) (by omega) hrest p a hp hp_odd (by omega) ha hcop h_qpn
    | _ => simp at h

theorem checkShardedOnePrimeClosure_sound {m0 D : ℕ} {certs : List EllipticTailCert}
    (hD : sigma (m0 ^ 2) = D)
    (h : checkShardedOnePrimeClosure m0 D certs = true) :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m0 p →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a)) := by
  intro p a hp ha hcop h_qpn
  unfold checkShardedOnePrimeClosure at h
  simp only [Bool.and_eq_true] at h
  have hp_odd : p % 2 = 1 := by
    obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2d : 2 ∣ m0 ^ 2 * 2 ^ (2 * a) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
      have := Nat.mod_eq_zero_of_dvd h2d; have := Nat.odd_iff.mp hodd; omega
    exact hp.eq_two_or_odd.resolve_left hp_ne2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  exact checkOnePrimeShardList_sound hD certs 3 (by omega) (by omega) h.2 p a
    hp hp_odd hp3 ha hcop h_qpn

private lemma consumeTwoPrimeQRanges_sound {m0 D p rhs gap : ℕ}
    (hD : sigma (m0 ^ 2) = D) (hp : p.Prime) (hcop_p : Nat.Coprime m0 p)
    (hrhs : rhs = 2 * m0 ^ 2 * (p - 1)) (hsub : D * p < rhs) (hgap : gap = rhs - D * p) :
    ∀ (cs : List EllipticTailCert) (curQ : ℕ) (rest' : List EllipticTailCert),
      p < curQ → curQ % 2 = 1 →
      consumeTwoPrimeQRanges m0 D p rhs gap curQ cs = some rest' →
      ∀ a q b : ℕ, 1 ≤ a → q.Prime → curQ ≤ q → 1 ≤ b → Nat.Coprime m0 q →
        ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro cs
  induction cs with
  | nil =>
    intro curQ rest' hpQ _ h a q b ha hq hlo hb hcop_q h_qpn
    unfold consumeTwoPrimeQRanges at h
    split at h
    · rename_i hble
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hble
      have hsub' : sigma (m0 ^ 2) * p < 2 * m0 ^ 2 * (p - 1) := by rw [hD, ← hrhs]; exact hsub
      have hble' : 2 * m0 ^ 2 * (p - 1) ≤ (2 * m0 ^ 2 * (p - 1) - sigma (m0 ^ 2) * p) * curQ := by
        rw [← hrhs, hD, ← hgap]; exact hble
      exact qpn_two_prime_tail_subcritical_closure_ge hp hcop_p hsub' hble'
        a q b ha hq (by omega) hlo hb hcop_q h_qpn
    · cases h
  | cons c tl ih =>
    intro curQ rest' hpQ hoddQ h a q b ha hq hlo hb hcop_q h_qpn
    unfold consumeTwoPrimeQRanges at h
    split at h
    · rename_i hble
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hble
      have hsub' : sigma (m0 ^ 2) * p < 2 * m0 ^ 2 * (p - 1) := by rw [hD, ← hrhs]; exact hsub
      have hble' : 2 * m0 ^ 2 * (p - 1) ≤ (2 * m0 ^ 2 * (p - 1) - sigma (m0 ^ 2) * p) * curQ := by
        rw [← hrhs, hD, ← hgap]; exact hble
      exact qpn_two_prime_tail_subcritical_closure_ge hp hcop_p hsub' hble'
        a q b ha hq (by omega) hlo hb hcop_q h_qpn
    · cases c with
      | twoPrimeSubcritical m0' D' p' m0Cert pCert qMin =>
        dsimp only at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_ble_eq_decide,
            beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨hm0, hD'⟩, hp'⟩, hqmin⟩, hcert⟩
          subst hm0; subst hD'; subst hp'
          exact checkEllipticTailCert_twoPrimeSubcritical_sound hcert a q b ha hq (by omega)
            (le_trans hqmin hlo) hb hcop_q h_qpn
        · cases h
      | twoPrimeQRange m0' D' p' m0Cert pCert qLo qDepth =>
        dsimp only at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨hm0, hD'⟩, hp'⟩, hqLo⟩, hcert⟩
          subst hm0; subst hD'; subst hp'; subst hqLo
          by_cases hlt : q < qLo + 2 * 2 ^ qDepth
          · exact checkEllipticTailCert_twoPrimeQRange_sound hcert a q b ha hq hlo hlt hb hcop_q h_qpn
          · rw [nat_add_eq, shiftLeft2_eq] at h
            exact ih (qLo + 2 * 2 ^ qDepth) rest' (by omega) (by omega) h a q b ha hq (by omega) hb hcop_q h_qpn
        · cases h
      | _ => simp at h

private lemma checkTwoPrimeShardList_sound {useTable : Bool} {m0 D : ℕ}
    (h_floor : useTable = true → checkFloorTable improvedPrimeFloorTable = true)
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D) :
    ∀ (fuel : ℕ) (certs : List EllipticTailCert) (curP : ℕ),
      3 ≤ curP → curP % 2 = 1 →
      checkTwoPrimeShardList useTable m0 D (2 * (m0 * m0)) (2 * (m0 * m0) - D) (4 * (m0 * m0))
        fuel curP certs = true →
      ∀ p a q b : ℕ, p.Prime → p % 2 = 1 → curP ≤ p → 1 ≤ a → q.Prime → p < q → 1 ≤ b →
        Nat.Coprime m0 p → Nat.Coprime m0 q →
        ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro certs curP _ _ h p a q b hp _ hlo ha hq hpq hb hcop_p hcop_q h_qpn
    cases certs with
    | nil =>
      simp only [checkTwoPrimeShardList, nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at h
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at h
      have hp_lt := two_prime_min_p_bound hD hp hq hpq ha hb hcop_p hcop_q h_qpn
      have hle := Nat.mul_le_mul_left (2 * m0 ^ 2 - D) hlo
      omega
    | cons _ _ => simp [checkTwoPrimeShardList] at h
  | succ fuel ih =>
    intro certs curP h3 hodd h p a q b hp hp_odd hlo ha hq hpq hb hcop_p hcop_q h_qpn
    cases certs with
    | nil =>
      simp only [checkTwoPrimeShardList, nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at h
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at h
      have hp_lt := two_prime_min_p_bound hD hp hq hpq ha hb hcop_p hcop_q h_qpn
      have hle := Nat.mul_le_mul_left (2 * m0 ^ 2 - D) hlo
      omega
    | cons c rest =>
      simp only [checkTwoPrimeShardList] at h
      cases c with
      | twoPrimeFull m0' D' m0Cert pDepth qDepth =>
        simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
        rcases h with ⟨⟨hm0, hD'⟩, hcert⟩; subst hm0; subst hD'
        cases useTable
        · unfold checkEllipticTailCertWith at hcert
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, nat_blt_eq_decide,
            nat_ble_eq_decide, nat_add_eq, nat_mul_eq, nat_sub_eq, decide_eq_true_eq] at hcert
          rcases hcert with ⟨⟨⟨⟨_, _⟩, hbound⟩, hmaxQ⟩, hptree⟩
          rw [shiftLeft2_eq, shiftLeft2_eq] at hmaxQ
          rw [shiftLeft2_eq] at hbound
          have hm0sq : m0' * m0' = m0' ^ 2 := (pow_two m0').symm
          by_cases hlt : p < 3 + 2 * 2 ^ pDepth
          · exact checkTwoPrimePTreeMod_sound hm0_pos hD pDepth 3 (by decide) hmaxQ
              (by simpa only [nat_mul_eq, nat_sub_eq] using hptree)
              p a q b hp hp_odd (by omega) hlt ha hq hpq hb hcop_p hcop_q h_qpn
          · have hp_lt := two_prime_min_p_bound hD hp hq hpq ha hb hcop_p hcop_q h_qpn
            rw [hm0sq] at hbound
            have hle := Nat.mul_le_mul_left (2 * m0' ^ 2 - D') (by omega : 3 + 2 * 2 ^ pDepth ≤ p)
            omega
        · unfold checkEllipticTailCertWith at hcert
          simp only [↓reduceIte] at hcert
          exact checkEllipticTailCert_twoPrimeFull_sound (h_floor rfl) hcert p a q b
            hp hq (by omega) ha hb hcop_p hcop_q h_qpn
      | twoPrimePRange m0' D' m0Cert pLo pDepth qDepth =>
        simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨hm0, hD'⟩, hpLo⟩, hcert⟩, hrest⟩
        subst hm0; subst hD'; subst hpLo
        by_cases hlt : p < pLo + 2 * 2 ^ pDepth
        · cases useTable
          · unfold checkEllipticTailCertWith at hcert
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, nat_blt_eq_decide,
              nat_ble_eq_decide, nat_beq_eq_beq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_mod_eq,
              decide_eq_true_eq, beq_iff_eq] at hcert
            rcases hcert with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hmaxQ⟩, hptree⟩
            rw [shiftLeft2_eq, shiftLeft2_eq] at hmaxQ
            exact checkTwoPrimePTreeMod_sound hm0_pos hD pDepth pLo hodd hmaxQ
              (by simpa only [nat_mul_eq, nat_sub_eq] using hptree)
              p a q b hp hp_odd hlo hlt ha hq hpq hb hcop_p hcop_q h_qpn
          · unfold checkEllipticTailCertWith at hcert
            simp only [↓reduceIte] at hcert
            exact checkEllipticTailCert_twoPrimePRange_sound (h_floor rfl) hcert p a q b
              hp hq hpq hlo hlt ha hb hcop_p hcop_q h_qpn
        · rw [nat_add_eq, shiftLeft2_eq] at hrest
          exact ih rest (pLo + 2 * 2 ^ pDepth) (by omega) (by omega)
            hrest p a q b hp hp_odd (by omega) ha hq hpq hb hcop_p hcop_q h_qpn
      | twoPrimeSupercritical m0' D' p' m0Cert pCert =>
        simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨hm0, hD'⟩, hp'⟩, hcert⟩, hrest⟩
        subst hm0; subst hD'; subst hp'
        rcases eq_or_lt_of_le hlo with rfl | hgt
        · cases useTable
          · unfold checkEllipticTailCertWith at hcert
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
            exact checkSuperCriticalFloorMod_sound hD hp hcop_p hcert.2 a q b ha hq (by omega) hb hcop_q h_qpn
          · unfold checkEllipticTailCertWith at hcert
            simp only [↓reduceIte] at hcert
            exact checkEllipticTailCert_twoPrimeSupercritical_sound (h_floor rfl) hcert a q b ha hq (by omega) hb hcop_q h_qpn
        · rw [nat_add_eq] at hrest
          exact ih rest (p' + 2) (by omega) (by omega)
            hrest p a q b hp hp_odd (by omega) ha hq hpq hb hcop_p hcop_q h_qpn
      | twoPrimeSubcritical m0' D' p' m0Cert pCert qMin =>
        simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_ble_eq_decide,
          beq_iff_eq, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨hm0, hD'⟩, hp'⟩, hqmin⟩, hcert⟩, hrest⟩
        subst hm0; subst hD'; subst hp'
        rcases eq_or_lt_of_le hlo with rfl | hgt
        · have hcert' : checkEllipticTailCert (.twoPrimeSubcritical m0' D' p' m0Cert pCert qMin) = true := by
            cases useTable <;> simpa [checkEllipticTailCertWith] using hcert
          have ⟨_, hq_odd, _, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
          simp only [nat_add_eq] at hqmin
          exact checkEllipticTailCert_twoPrimeSubcritical_sound hcert' a q b ha hq (by omega)
            (by omega) hb hcop_q h_qpn
        · rw [nat_add_eq] at hrest
          exact ih rest (p' + 2) (by omega) (by omega)
            hrest p a q b hp hp_odd (by omega) ha hq hpq hb hcop_p hcop_q h_qpn
      | twoPrimeQRange m0' D' p' m0Cert pCert qLo qDepth =>
        dsimp only at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, nat_beq_eq_beq, nat_blt_eq_decide, nat_add_eq,
            nat_mul_eq, nat_sub_eq, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨hm0, hD'⟩, hp'⟩, hqLo⟩, hsub⟩, hcert⟩
          subst hm0; subst hD'; subst hp'; subst hqLo
          split at h
          · rename_i rest' hcons
            rcases eq_or_lt_of_le hlo with rfl | hgt
            · have ⟨_, hq_odd, _, _⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
              by_cases hltq : q < p' + 2 + 2 * 2 ^ qDepth
              · exact checkEllipticTailCert_twoPrimeQRange_sound hcert a q b ha hq
                  (by omega) hltq hb hcop_q h_qpn
              · have hm0sq : m0' * m0' = m0' ^ 2 := (pow_two m0').symm
                rw [nat_add_eq, nat_mul_eq, nat_sub_eq, shiftLeft2_eq, hm0sq] at hcons
                exact consumeTwoPrimeQRanges_sound hD hp hcop_p rfl
                  (by simpa only [hm0sq] using hsub) rfl rest (p' + 2 + 2 * 2 ^ qDepth) rest'
                  (by omega) (by omega) hcons a q b ha hq (by omega) hb hcop_q h_qpn
            · rw [nat_add_eq] at h
              exact ih rest' (p' + 2) (by omega) (by omega) h
                p a q b hp hp_odd (by omega) ha hq hpq hb hcop_p hcop_q h_qpn
          · simp at h
        · simp at h
      | _ => simp at h

theorem checkShardedTwoPrimeClosure_sound {useTable : Bool} {m0 D : ℕ}
    {certs : List EllipticTailCert}
    (h_floor : useTable = true → checkFloorTable improvedPrimeFloorTable = true)
    (hm0_pos : 0 < m0) (hD : sigma (m0 ^ 2) = D)
    (h : checkShardedTwoPrimeClosure useTable m0 D certs = true) :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime m0 p → Nat.Coprime m0 q →
      ¬ IsQuasiperfect (m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro p a q b hp hq hpq ha hb hcop_p hcop_q h_qpn
  unfold checkShardedTwoPrimeClosure at h
  simp only [Bool.and_eq_true, nat_blt_eq_decide, nat_mul_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, _⟩, hlist⟩
  have hlist' : checkTwoPrimeShardList useTable m0 D (2 * (m0 * m0)) (2 * (m0 * m0) - D)
      (4 * (m0 * m0)) certs.length 3 certs = true := by
    simpa only [nat_mul_eq, nat_sub_eq] using hlist
  have ⟨hp_odd, hq_odd, hp3, hq3⟩ := odd_prime_ge3_of_two_prime_qpn hp hq ha hb h_qpn
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact checkTwoPrimeShardList_sound h_floor hm0_pos hD certs.length certs 3
      (by omega) (by omega) hlist' p a q b hp hp_odd hp3 ha hq hlt hb hcop_p hcop_q h_qpn
  · have hswap : m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b) = m0 ^ 2 * q ^ (2 * b) * p ^ (2 * a) := by ring
    rw [hswap] at h_qpn
    exact checkTwoPrimeShardList_sound h_floor hm0_pos hD certs.length certs 3
      (by omega) (by omega) hlist' q b p a hq hq_odd hq3 hb hp hgt ha hcop_q hcop_p h_qpn

end UALBF.Certificate.EllipticTailCert
