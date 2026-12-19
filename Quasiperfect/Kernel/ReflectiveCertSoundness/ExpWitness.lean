import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertSoundness.Entries
/-!
# Canonical `ExpWitness` Soundness (`ReflectiveCertSoundness.ExpWitness`)

Proves one unified soundness theorem `checkExpWitness_sound` covering all six
witness constructors (`mod8`, `mod3`, `cattaneo`, `coprime`, `cyclotomic`,
`certifiedPrime`), together with `checkEvenRange_sound` and `checkExpGap_sound`.
-/

namespace UALBF.QPN.ReflectiveCertSoundness

open UALBF
open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness
open UALBF.QPN.HagisCohen

private lemma cond_false_true {b t : Bool} (h : cond b t false = true) :
    b = true ∧ t = true := by
  cases b <;> [simp at h; exact ⟨rfl, h⟩]

private lemma sigma_pp_mul_pred {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) * (p - 1) = p ^ (k + 1) - 1 := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hmul : p ^ (k + 1) * (p - 1) = p ^ (k + 2) - p ^ (k + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    rw [hmul]
    have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have he2 : k + 1 + 1 = k + 2 := by omega
    rw [he2]
    omega

private lemma sigma_pp_dvd_of_dvd_add_one {p k r : ℕ}
    (hp : p.Prime) (hr_ge2 : 2 ≤ r) (hdvd : r ∣ k + 1) :
    sigma (p ^ (r - 1)) ∣ sigma (p ^ k) := by
  obtain ⟨m, hm⟩ := hdvd
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have h1 : sigma (p ^ (r - 1)) * (p - 1) = p ^ r - 1 := by
    have hr1 : r - 1 + 1 = r := by omega
    have h := sigma_pp_mul_pred (k := r - 1) hp
    rwa [hr1] at h
  have h2 : sigma (p ^ k) * (p - 1) = p ^ (k + 1) - 1 :=
    sigma_pp_mul_pred hp
  have hpow_dvd : p ^ r - 1 ∣ p ^ (r * m) - 1 := by
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one (p ^ r) m
  rw [← hm, ← h1, ← h2] at hpow_dvd
  exact (Nat.mul_dvd_mul_iff_right hpm1_pos).mp hpow_dvd

private lemma sigma_dvd_of_certifiedPrime {p k q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hcheck : cond (Nat.beq (Nat.mod (Nat.sub p 1) q) 0)
      (Nat.beq (Nat.mod (Nat.add k 1) q) 0)
      (Nat.beq (modPow p (Nat.add k 1) q) 1) = true) :
    q ∣ sigma (p ^ k) := by
  have hsig_eq : sigma (p ^ k) * (p - 1) = p ^ (k + 1) - 1 :=
    sigma_pp_mul_pred hp
  rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at hcheck
  split at hcheck
  · rename_i hq_dvd_pm1
    simp only [nat_beq_eq_beq, nat_mod_eq, nat_sub_eq, beq_iff_eq] at hq_dvd_pm1
    simp only [nat_beq_eq_beq, nat_mod_eq, nat_add_eq, beq_iff_eq] at hcheck
    have hpm1_mod : p ≡ 1 [MOD q] := by
      have hdvd : q ∣ p - 1 := Nat.dvd_of_mod_eq_zero hq_dvd_pm1
      rw [Nat.ModEq]
      have hp1 : 1 ≤ p := hp.one_lt.le
      obtain ⟨t, ht⟩ := hdvd
      have hp_eq : p = 1 + q * t := by omega
      rw [hp_eq, Nat.add_mul_mod_self_left]
    have hsum : sigma (p ^ k) ≡ k + 1 [MOD q] := by
      unfold sigma
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
      clear hsig_eq hcheck
      induction k with
      | zero => simp [Nat.ModEq]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hpow : p ^ (k + 1) ≡ 1 [MOD q] := by simpa using hpm1_mod.pow (k + 1)
        exact ih.add hpow
    have hmod0 : sigma (p ^ k) % q = 0 := by
      rw [hsum, hcheck]
    exact Nat.dvd_of_mod_eq_zero hmod0
  · rename_i hq_ndvd_pm1
    simp only [nat_beq_eq_beq, nat_mod_eq, nat_sub_eq, beq_iff_eq] at hq_ndvd_pm1
    simp only [nat_beq_eq_beq, nat_add_eq, beq_iff_eq] at hcheck
    rw [modPow_sound p (k + 1) q hq.one_lt] at hcheck
    have hpow_ge : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hq_dvd_pow : q ∣ p ^ (k + 1) - 1 := by
      have hmod : (p ^ (k + 1) - 1) % q = 0 := by
        have h1 : q * (p ^ (k + 1) / q) + p ^ (k + 1) % q = p ^ (k + 1) :=
          Nat.div_add_mod (p ^ (k + 1)) q
        rw [hcheck] at h1
        have h2 : p ^ (k + 1) - 1 = q * (p ^ (k + 1) / q) := by omega
        rw [h2, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hmod
    rw [← hsig_eq] at hq_dvd_pow
    rcases hq.dvd_mul.mp hq_dvd_pow with hsig | hpm1
    · exact hsig
    · exact absurd (Nat.mod_eq_zero_of_dvd hpm1) hq_ndvd_pm1

/-- Unified soundness theorem for canonical `ExpWitness`: if `checkExpWitness has3 hasP p k w = true`
    (with `has3 = true → 3 ∣ N` and `hasP q = true → q ∈ N.primeFactors`), then `N.factorization p ≠ k`. -/
theorem checkExpWitness_sound {N p k : ℕ} {has3 : Bool} {hasP : Nat → Bool} {w : ExpWitness}
    (h_qpn : IsQuasiperfect N)
    (hhas3 : has3 = true → 3 ∣ N)
    (hhasP : ∀ q, hasP q = true → q ∈ N.primeFactors)
    (hp : p ∈ N.primeFactors) (hk_even : 2 ∣ k)
    (hcheck : checkExpWitness has3 hasP p k w = true) :
    N.factorization p ≠ k := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  cases w with
  | mod8 =>
    exact checkMod8Invalid_sound h_qpn hp hcheck
  | mod3 =>
    intro heq
    unfold checkExpWitness at hcheck
    simp only [nat_add_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨h3_b, hmod3⟩ := hcheck
    have h3 : 3 ∣ N := hhas3 h3_b
    rcases hmod3 with ⟨hp3, hk3⟩ | hsig3
    · exact qpn_exp_mod3_rule h_qpn h3 hp hp3 (by rw [heq]; exact hk3)
    · obtain ⟨j, hj⟩ := hk_even
      have hexact : ExactValuation p (2 * j) N := by
        rw [← hj, ← heq]; exact qpn_exact_val h_qpn hp
      have hbad : sigma (p ^ (2 * j)) % 3 = 0 := by
        rw [← hj, ← sigmaPP_eq_sigma hprime]; exact hsig3
      exact rust_sieve_soundness_mod_3 h_qpn (Nat.mod_eq_zero_of_dvd h3) hprime hbad hexact
  | cattaneo q =>
    unfold checkExpWitness at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
    obtain ⟨⟨hq_p, hq_mod⟩, hdvd⟩ := hcheck
    have hq_prime := prime_of_isPrimeBool hq_p
    have hq_odd : q ≠ 2 := by rcases hq_mod with h | h <;> omega
    have h_sig_dvd : q ∣ sigma (p ^ k) := by
      rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hdvd
    exact qpn_exp_ne_of_cattaneo h_qpn hp hk_even hq_prime hq_odd hq_mod h_sig_dvd
  | coprime q =>
    unfold checkExpWitness at hcheck
    simp only [nat_mod_eq, Bool.and_eq_true, Nat.beq_eq] at hcheck
    have hq_mem := hhasP q hcheck.1
    have h_sig_dvd : q ∣ sigma (p ^ k) := by
      rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hcheck.2
    exact qpn_exp_ne_of_coprime h_qpn hp hq_mem hk_even h_sig_dvd
  | cyclotomic r q =>
    unfold checkExpWitness at hcheck
    simp only [nat_add_eq, nat_sub_eq, nat_mod_eq, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Nat.beq_eq] at hcheck
    obtain ⟨⟨⟨⟨hr_p, hr_ne2⟩, hr_dvd_k1⟩, hq_dvd_sig⟩, hq_kind⟩ := hcheck
    have hr_prime := prime_of_isPrimeBool hr_p
    have hq_dvd_r : q ∣ sigma (p ^ (r - 1)) := by
      rw [← sigmaPP_eq_sigma hprime]; exact Nat.dvd_of_mod_eq_zero hq_dvd_sig
    have h_sig_dvd : q ∣ sigma (p ^ k) :=
      dvd_trans hq_dvd_r (sigma_pp_dvd_of_dvd_add_one hprime hr_prime.two_le
        (Nat.dvd_of_mod_eq_zero hr_dvd_k1))
    rcases hq_kind with ⟨hq_p, hq_mod⟩ | hq_has
    · have hq_prime := prime_of_isPrimeBool hq_p
      have hq_odd : q ≠ 2 := by rcases hq_mod with h | h <;> omega
      exact qpn_exp_ne_of_cattaneo h_qpn hp hk_even hq_prime hq_odd hq_mod h_sig_dvd
    · exact qpn_exp_ne_of_coprime h_qpn hp (hhasP q hq_has) hk_even h_sig_dvd
  | certifiedPrime q qCert =>
    unfold checkExpWitness at hcheck
    rcases cond_false_true hcheck with ⟨htarget, hcheck⟩
    rcases cond_false_true hcheck with ⟨hcert, hcheck⟩
    rcases cond_false_true hcheck with ⟨hq_mod, hdiv⟩
    simp only [nat_beq_eq_beq, beq_iff_eq] at htarget
    simp only [Bool.or_eq_true, nat_beq_eq_beq, nat_mod_eq, beq_iff_eq] at hq_mod
    have hq_prime : q.Prime := by rw [← htarget]; exact checkPrimalityCert_sound qCert hcert
    have hq_odd : q ≠ 2 := by rcases hq_mod with h | h <;> omega
    have h_sig_dvd : q ∣ sigma (p ^ k) := sigma_dvd_of_certifiedPrime hprime hq_prime hdiv
    exact qpn_exp_ne_of_cattaneo h_qpn hp hk_even hq_prime hq_odd hq_mod h_sig_dvd

lemma checkEvenRange_sound {N p : ℕ} {has3 : Bool} {hasP : Nat → Bool}
    {wits : List (Nat × ExpWitness)}
    (h_qpn : IsQuasiperfect N)
    (hhas3 : has3 = true → 3 ∣ N)
    (hhasP : ∀ q, hasP q = true → q ∈ N.primeFactors)
    (hp : p ∈ N.primeFactors) :
    ∀ steps start, 2 ∣ start →
      checkEvenRange has3 hasP p wits steps start = true →
      ∀ k, start ≤ k → k < start + 2 * steps → 2 ∣ k → N.factorization p ≠ k := by
  intro steps
  induction steps with
  | zero => intro start _ _ k h1 h2 _; omega
  | succ steps ih =>
    intro start hst_even hcheck k hk_lo hk_hi hk_even
    unfold checkEvenRange at hcheck
    cases hlook : lookupExpWit start wits with
    | none => rw [hlook] at hcheck; simp at hcheck
    | some w =>
      rw [hlook] at hcheck
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at hcheck
      by_cases hw : checkExpWitness has3 hasP p start w = true
      · simp only [hw, ↓reduceIte] at hcheck
        by_cases hkeq : k = start
        · subst hkeq; exact checkExpWitness_sound h_qpn hhas3 hhasP hp hst_even hw
        · have hk_ge : start + 2 ≤ k := by
            obtain ⟨a, ha⟩ := hst_even
            obtain ⟨b, hb⟩ := hk_even
            omega
          exact ih (start + 2) (by obtain ⟨a, ha⟩ := hst_even; exact ⟨a + 1, by omega⟩)
            hcheck k hk_ge (by omega) hk_even
      · simp [hw] at hcheck

lemma checkExpGap_sound {N p : ℕ} {has3 : Bool} {hasP : Nat → Bool}
    (h_qpn : IsQuasiperfect N)
    (hhas3 : has3 = true → 3 ∣ N)
    (hhasP : ∀ q, hasP q = true → q ∈ N.primeFactors)
    (hp : p ∈ N.primeFactors) :
    ∀ (cur target : ℕ) (wits : List ExpWitness),
      2 ∣ cur → cur ≤ N.factorization p →
      checkExpGap has3 hasP p cur target wits = true →
      target ≤ N.factorization p := by
  intro cur target wits
  induction wits generalizing cur with
  | nil =>
    intro _ hcur hcheck
    unfold checkExpGap at hcheck
    simp only [Nat.beq_eq] at hcheck
    omega
  | cons w ws ih =>
    intro heven hcur hcheck
    unfold checkExpGap at hcheck
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hcheck
    obtain ⟨⟨_, hw⟩, hrest⟩ := hcheck
    have hne : N.factorization p ≠ cur :=
      checkExpWitness_sound h_qpn hhas3 hhasP hp heven hw
    have hveven : 2 ∣ N.factorization p := qpn_factorization_even h_qpn p
    have hcur2 : cur + 2 ≤ N.factorization p := by
      obtain ⟨a, ha⟩ := heven
      obtain ⟨b, hb⟩ := hveven
      omega
    exact ih (cur + 2) (by obtain ⟨a, ha⟩ := heven; exact ⟨a + 1, by omega⟩) hcur2 hrest

end UALBF.QPN.ReflectiveCertSoundness
