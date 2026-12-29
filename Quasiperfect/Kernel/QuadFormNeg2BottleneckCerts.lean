import Quasiperfect.Kernel.QuadFormNeg2BottleneckCore
import Quasiperfect.Kernel.QuadFormNeg2CertVerifier

/-!
# Exact-Valuation Prefix Helpers for `QuadFormNeg2Cert` Bottleneck Certificates

Layer 2 bridge helpers for the 13 audited `3^4 * 5^6` bottleneck prefixes.
The zero-Mathlib certificate definitions live in
`Quasiperfect/Kernel/QuadFormNeg2BottleneckCore.lean`, the pure-kernel `decide` sweeps live
in `QuasiperfectCerts/QuadFormNeg2BottleneckCertAssembly.lean`, and the unconditional
`@[ualbf_core_theorem]` results are re-exported in
`QuasiperfectCerts/QuadFormNeg2BottleneckCert.lean`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.QuadFormNeg2BottleneckCerts

open UALBF
open UALBF.Certificate.QuadFormNeg2Cert

/-- Conjunction of the 9 exact-prefix `3^4 * 5^6 * q^2` obstruction refutations for
    `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}`, discharged in Layer 3 by
    `QuasiperfectCerts.QuadFormNeg2BottleneckCert.quadFormNeg2_obstructed_primes_refuted`. -/
abbrev QuadFormNeg2ObstructedPrimesRefuted : Prop :=
  (∀ {n : ℕ}, IsQuasiperfect n → 7875 ^ 2 ∣ n → Nat.Coprime 7875 (n / 7875 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 12375 ^ 2 ∣ n → Nat.Coprime 12375 (n / 12375 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 14625 ^ 2 ∣ n → Nat.Coprime 14625 (n / 14625 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 21375 ^ 2 ∣ n → Nat.Coprime 21375 (n / 21375 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 25875 ^ 2 ∣ n → Nat.Coprime 25875 (n / 25875 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 32625 ^ 2 ∣ n → Nat.Coprime 32625 (n / 32625 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 34875 ^ 2 ∣ n → Nat.Coprime 34875 (n / 34875 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 41625 ^ 2 ∣ n → Nat.Coprime 41625 (n / 41625 ^ 2) → False) ∧
  (∀ {n : ℕ}, IsQuasiperfect n → 48375 ^ 2 ∣ n → Nat.Coprime 48375 (n / 48375 ^ 2) → False)

/-! ### Exact-Valuation Prefix Bridge Helpers -/

/-- Combine two coprime exact prime-power divisibilities into a single exact prefix square. -/
lemma exact_prefix_sq_mul {n a b : ℕ}
    (ha_dvd : a ^ 2 ∣ n) (ha_cop : Nat.Coprime a (n / a ^ 2))
    (hb_dvd : b ^ 2 ∣ n) (hb_cop : Nat.Coprime b (n / b ^ 2))
    (hab : Nat.Coprime a b) :
    (a * b) ^ 2 ∣ n ∧ Nat.Coprime (a * b) (n / (a * b) ^ 2) := by
  have hab_sq : Nat.Coprime (a ^ 2) (b ^ 2) := (hab.pow_left 2).pow_right 2
  have hdvd : (a * b) ^ 2 ∣ n := by
    rw [mul_pow]
    exact hab_sq.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  have hcop_a : Nat.Coprime a (n / (a * b) ^ 2) := by
    have hdiv_dvd : n / (a * b) ^ 2 ∣ n / a ^ 2 := by
      rcases hdvd with ⟨k, hk⟩
      by_cases ha0 : a = 0
      · subst ha0; simp [hk]
      by_cases hb0 : b = 0
      · subst hb0; simp [hk]
      have ha2 : 0 < a ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero ha0)
      have hab2 : 0 < (a * b) ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.pos_of_ne_zero ha0)
        (Nat.pos_of_ne_zero hb0))
      rw [hk, Nat.mul_div_cancel_left _ hab2]
      refine ⟨b ^ 2, ?_⟩
      have hrewrite : (a * b) ^ 2 * k = a ^ 2 * (b ^ 2 * k) := by ring
      rw [hrewrite, Nat.mul_div_cancel_left _ ha2]
      ring
    exact ha_cop.coprime_dvd_right hdiv_dvd
  have hcop_b : Nat.Coprime b (n / (a * b) ^ 2) := by
    have hdiv_dvd : n / (a * b) ^ 2 ∣ n / b ^ 2 := by
      rcases hdvd with ⟨k, hk⟩
      by_cases ha0 : a = 0
      · subst ha0; simp [hk]
      by_cases hb0 : b = 0
      · subst hb0; simp [hk]
      have hb2 : 0 < b ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hb0)
      have hab2 : 0 < (a * b) ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.pos_of_ne_zero ha0)
        (Nat.pos_of_ne_zero hb0))
      rw [hk, Nat.mul_div_cancel_left _ hab2]
      refine ⟨a ^ 2, ?_⟩
      have hrewrite : (a * b) ^ 2 * k = b ^ 2 * (a ^ 2 * k) := by ring
      rw [hrewrite, Nat.mul_div_cancel_left _ hb2]
      ring
    exact hb_cop.coprime_dvd_right hdiv_dvd
  exact ⟨hdvd, hcop_a.mul_left hcop_b⟩

/-- Convert `ExactValuation p (2 * k) n` (for prime `p`) to `(p ^ k) ^ 2 ∣ n` and
    `Nat.Coprime (p ^ k) (n / (p ^ k) ^ 2)`. -/
lemma exact_prefix_sq_of_exactValuation {n p k : ℕ} (hp : p.Prime)
    (h : ExactValuation p (2 * k) n) :
    (p ^ k) ^ 2 ∣ n ∧ Nat.Coprime (p ^ k) (n / (p ^ k) ^ 2) := by
  have hpow : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [hpow]
  refine ⟨h.1, ?_⟩
  have hp_not_dvd : ¬ (p ∣ n / p ^ (2 * k)) := by
    intro hpdvd
    rcases hpdvd with ⟨m, hm⟩
    have hn : n = p ^ (2 * k) * (n / p ^ (2 * k)) := (Nat.mul_div_cancel' h.1).symm
    have hnext : p ^ (2 * k + 1) ∣ n := by
      rw [hn, hm, pow_succ]
      exact ⟨m, by ring⟩
    exact h.2 hnext
  exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hp_not_dvd).pow_left k

/-- Bridge from `ExactValuation 3 4 n ∧ ExactValuation 5 6 n` to `1125^2 ‖ n`. -/
lemma exact_prefix_1125_of_exactVal {n : ℕ}
    (h3 : ExactValuation 3 4 n) (h5 : ExactValuation 5 6 n) :
    1125 ^ 2 ∣ n ∧ Nat.Coprime 1125 (n / 1125 ^ 2) := by
  have h3' := exact_prefix_sq_of_exactValuation (k := 2) (by decide : Nat.Prime 3) h3
  have h5' := exact_prefix_sq_of_exactValuation (k := 3) (by decide : Nat.Prime 5) h5
  simpa only [show 3 ^ 2 * 5 ^ 3 = 1125 by decide] using
    exact_prefix_sq_mul h3'.1 h3'.2 h5'.1 h5'.2 (by decide)

/-- Bridge from `ExactValuation 3 4 n`, `ExactValuation 5 6 n`, and `ExactValuation q 2 n`
    (for prime `q` coprime to `1125`) to `(1125 * q)^2 ‖ n`. -/
lemma exact_prefix_1125_mul_of_exactVal {n q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime 1125 q)
    (h3 : ExactValuation 3 4 n) (h5 : ExactValuation 5 6 n) (hq2 : ExactValuation q 2 n) :
    (1125 * q) ^ 2 ∣ n ∧ Nat.Coprime (1125 * q) (n / (1125 * q) ^ 2) := by
  have h1125 := exact_prefix_1125_of_exactVal h3 h5
  have hq' := exact_prefix_sq_of_exactValuation (k := 1) hq hq2
  rw [pow_one] at hq'
  exact exact_prefix_sq_mul h1125.1 h1125.2 hq'.1 hq'.2 hcop

end UALBF.Certificate.QuadFormNeg2BottleneckCerts
