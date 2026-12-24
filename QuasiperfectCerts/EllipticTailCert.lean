import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.RefutationTree.Soundness
import QuasiperfectCerts.EllipticTailCertShard1125
import QuasiperfectCerts.EllipticTailCertShard19125
import QuasiperfectCerts.EllipticTailCertShard46125A
import QuasiperfectCerts.EllipticTailCertShard46125B

/-!
# Certified Pure-Kernel Elliptic Infinite-Tail Closure (`QuasiperfectCerts`)

Assembles the Layer 3 zero-Mathlib `decide` shards into unconditional fixed-`m₀`
one-prime infinite-tail closure theorems for all four `3^4 * 5^6` bottleneck prefixes
(`m₀ ∈ {1125, 19125, 46125, 784125}`), certifies concrete sub-critical two-prime
infinite-tail closures, and invokes both `LeafPlugin.ellipticTail` and
`LeafPlugin.quadFormNeg2` through `UALBF.Kernel.checkStandaloneLeafPlugin`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.EllipticTailCert

open UALBF
open NumberTheory.PrimalityCert
open UALBF.Kernel
open UALBF.QPN.BasicProperties
open UALBF.QPN.EllipticClosure
open UALBF.Certificate.EllipticTailCert
open UALBF.Certificate.QuadFormNeg2BottleneckCerts

/-! ### Part 1: Unconditional Fixed-`m₀` One-Prime Infinite-Tail Closure -/

/-- Unconditional one-prime infinite-tail closure for `m₀ = 1125` (`3^4 * 5^6`):
    no quasiperfect number has the form `1125² * p^(2a)` (`p` prime, `a ≥ 1`, `gcd(1125, p) = 1`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_1125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 1125 p →
      ¬ IsQuasiperfect (1125 ^ 2 * p ^ (2 * a)) :=
  checkStandaloneLeafPlugin_ellipticTail_onePrimeFull_sound ellipticTail_1125_full_ok

private lemma odd_prime_ge_three_of_qpn_tail {m0 p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h_qpn : IsQuasiperfect (m0 ^ 2 * p ^ (2 * a))) :
    3 ≤ p := by
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    subst hp2
    obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
    have h2dvd : 2 ∣ m0 ^ 2 * 2 ^ (2 * a) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) (m0 ^ 2)
    have hmod0 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    have hmod1 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have := hp.two_le
  omega

/-- Unconditional one-prime infinite-tail closure for `m₀ = 19125` (`3^4 * 5^6 * 17^2`):
    no quasiperfect number has the form `19125² * p^(2a)` (`p` prime, `a ≥ 1`, `gcd(19125, p) = 1`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_19125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 19125 p →
      ¬ IsQuasiperfect (19125 ^ 2 * p ^ (2 * a)) := by
  have hD_eq : sigma (19125 ^ 2) = 725518057 :=
    (checkPrefixSigmaSq_sound (m0 := 19125) (D := 725518057) (m0Cert := factorCert19125)
      (by decide)).2
  refine qpn_one_prime_tail_closure_of_finite_check ?_
  intro p a hp ha hcop hp_bound _ _ h_qpn
  have hp_ge3 : 3 ≤ p := odd_prime_ge_three_of_qpn_tail hp ha h_qpn
  rw [hD_eq] at hp_bound
  have hp_lt : p < 32771 := by
    by_contra hge
    push Not at hge
    have : 32771 * 32770 ≤ p * (p - 1) :=
      Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  by_cases h0 : p < 8195
  · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
      ellipticTail_19125_chunk0_ok p a hp hp_ge3 (by omega) ha hcop h_qpn
  · by_cases h1 : p < 16387
    · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
        ellipticTail_19125_chunk1_ok p a hp (by omega) (by omega) ha hcop h_qpn
    · by_cases h2 : p < 24579
      · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
          ellipticTail_19125_chunk2_ok p a hp (by omega) (by omega) ha hcop h_qpn
      · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
          ellipticTail_19125_chunk3_ok p a hp (by omega) (by omega) ha hcop h_qpn

/-- Unconditional one-prime infinite-tail closure for `m₀ = 46125` (`3^4 * 5^6 * 41^2`):
    no quasiperfect number has the form `46125² * p^(2a)` (`p` prime, `a ≥ 1`, `gcd(46125, p) = 1`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_46125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 46125 p →
      ¬ IsQuasiperfect (46125 ^ 2 * p ^ (2 * a)) := by
  have hD_eq : sigma (46125 ^ 2) = 4071881473 :=
    (checkPrefixSigmaSq_sound (m0 := 46125) (D := 4071881473) (m0Cert := factorCert46125)
      (by decide)).2
  refine qpn_one_prime_tail_closure_of_finite_check ?_
  intro p a hp ha hcop hp_bound _ _ h_qpn
  have hp_ge3 : 3 ≤ p := odd_prime_ge_three_of_qpn_tail hp ha h_qpn
  rw [hD_eq] at hp_bound
  have hp_lt : p < 65539 := by
    by_contra hge
    push Not at hge
    have : 65539 * 65538 ≤ p * (p - 1) :=
      Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  by_cases h0 : p < 8195
  · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
      ellipticTail_46125_chunk0_ok p a hp hp_ge3 (by omega) ha hcop h_qpn
  · by_cases h1 : p < 16387
    · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
        ellipticTail_46125_chunk1_ok p a hp (by omega) (by omega) ha hcop h_qpn
    · by_cases h2 : p < 24579
      · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
          ellipticTail_46125_chunk2_ok p a hp (by omega) (by omega) ha hcop h_qpn
      · by_cases h3 : p < 32771
        · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
            ellipticTail_46125_chunk3_ok p a hp (by omega) (by omega) ha hcop h_qpn
        · by_cases h4 : p < 40963
          · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
              ellipticTail_46125_chunk4_ok p a hp (by omega) (by omega) ha hcop h_qpn
          · by_cases h5 : p < 49155
            · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
                ellipticTail_46125_chunk5_ok p a hp (by omega) (by omega) ha hcop h_qpn
            · by_cases h6 : p < 57347
              · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
                  ellipticTail_46125_chunk6_ok p a hp (by omega) (by omega) ha hcop h_qpn
              · exact checkStandaloneLeafPlugin_ellipticTail_onePrimeRange_sound
                  ellipticTail_46125_chunk7_ok p a hp (by omega) (by omega) ha hcop h_qpn

/-- FactorCert for `m₀ = 784125 = 3² * 5³ * 17 * 41`. -/
def factorCert784125 : FactorCert :=
  { n := 784125, factors := [(3, 2), (5, 3), (17, 1), (41, 1)],
    primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 17, .smallPrime 41] }

theorem ellipticTail_784125_overflow_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.onePrimeOverflow 784125 1250067612211 factorCert784125)) = true := by
  decide

/-- Unconditional one-prime infinite-tail closure for `m₀ = 784125` (`3^4 * 5^6 * 17^2 * 41^2`):
    `σ(784125²) = 1,250,067,612,211 > 2 * 784125² = 1,229,704,031,250`, refuting every
    one-prime tail `784125² * p^(2a)` via `LeafPlugin.ellipticTail (.onePrimeOverflow ...)`. -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_784125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 784125 p →
      ¬ IsQuasiperfect (784125 ^ 2 * p ^ (2 * a)) :=
  checkStandaloneLeafPlugin_ellipticTail_onePrimeOverflow_sound ellipticTail_784125_overflow_ok

/-! ### Part 2: Sub-Critical Ordered Two-Prime Tail Closure via `LeafPlugin.ellipticTail` -/

theorem ellipticTail_twoPrime_1125_31_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.twoPrimeSubcritical 1125 2363251 31 factorCert1125
        (.smallPrime 31) 32)) = true := by
  decide

/-- Ordered sub-critical two-prime tail closure for `(m₀ = 1125, p = 31)`:
    no quasiperfect number has the form `1125² * 31^(2a) * q^(2b)` with `q > 31`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closed_1125_31 :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ 31 → 32 ≤ q → 1 ≤ b → Nat.Coprime 1125 q →
      ¬ IsQuasiperfect (1125 ^ 2 * 31 ^ (2 * a) * q ^ (2 * b)) :=
  checkStandaloneLeafPlugin_ellipticTail_twoPrimeSubcritical_sound ellipticTail_twoPrime_1125_31_ok

theorem ellipticTail_twoPrime_19125_251_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.twoPrimeSubcritical 19125 725518057 251 factorCert19125
        (.smallPrime 251) 252)) = true := by
  decide

/-- Ordered sub-critical two-prime tail closure for `(m₀ = 19125, p = 251)`:
    no quasiperfect number has the form `19125² * 251^(2a) * q^(2b)` with `q > 251`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closed_19125_251 :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ 251 → 252 ≤ q → 1 ≤ b → Nat.Coprime 19125 q →
      ¬ IsQuasiperfect (19125 ^ 2 * 251 ^ (2 * a) * q ^ (2 * b)) :=
  checkStandaloneLeafPlugin_ellipticTail_twoPrimeSubcritical_sound ellipticTail_twoPrime_19125_251_ok

theorem ellipticTail_twoPrime_46125_53_ok :
    checkStandaloneLeafPlugin
      (.ellipticTail (.twoPrimeSubcritical 46125 4071881473 53 factorCert46125
        (.smallPrime 53) 54)) = true := by
  decide

/-- Ordered sub-critical two-prime tail closure for `(m₀ = 46125, p = 53)`:
    no quasiperfect number has the form `46125² * 53^(2a) * q^(2b)` with `q > 53`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closed_46125_53 :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ 53 → 54 ≤ q → 1 ≤ b → Nat.Coprime 46125 q →
      ¬ IsQuasiperfect (46125 ^ 2 * 53 ^ (2 * a) * q ^ (2 * b)) :=
  checkStandaloneLeafPlugin_ellipticTail_twoPrimeSubcritical_sound ellipticTail_twoPrime_46125_53_ok

/-! ### Part 3: Layer 3 `LeafPlugin.quadFormNeg2` Bottleneck Dispatch -/

/-- Layer 3 `RefutationTree` dispatch for `LeafPlugin.quadFormNeg2` on `m₀ = 1125`. -/
theorem qpn_lower_bound_prefix_1125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 1125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 1125 (n / 1125 ^ 2)) :
    147191446766390625 ≤ n := by
  have hvalid : checkStandaloneLeafPlugin (.quadFormNeg2 certPrefix1125) = true :=
    certPrefix1125_valid
  unfold certPrefix1125 at hvalid
  have h := checkStandaloneLeafPlugin_quadFormNeg2_lower_bound_sound hvalid n h_qpn h_dvd h_cop
  omega

/-- Layer 3 `RefutationTree` dispatch for `LeafPlugin.quadFormNeg2` on `m₀ = 19125`. -/
theorem qpn_lower_bound_prefix_19125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 19125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 19125 (n / 19125 ^ 2)) :
    106529059985172135121265625 ≤ n := by
  have hvalid : checkStandaloneLeafPlugin (.quadFormNeg2 certPrefix19125) = true :=
    certPrefix19125_valid
  unfold certPrefix19125 at hvalid
  have h := checkStandaloneLeafPlugin_quadFormNeg2_lower_bound_sound hvalid n h_qpn h_dvd h_cop
  omega

/-- Layer 3 `RefutationTree` dispatch for `LeafPlugin.quadFormNeg2` on `m₀ = 46125`. -/
theorem qpn_lower_bound_prefix_46125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 46125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 46125 (n / 46125 ^ 2)) :
    90232621776527993984390625 ≤ n := by
  have hvalid : checkStandaloneLeafPlugin (.quadFormNeg2 certPrefix46125) = true :=
    certPrefix46125_valid
  unfold certPrefix46125 at hvalid
  have h := checkStandaloneLeafPlugin_quadFormNeg2_lower_bound_sound hvalid n h_qpn h_dvd h_cop
  omega

/-- Layer 3 `RefutationTree` dispatch for `LeafPlugin.quadFormNeg2` on `m₀ = 784125`. -/
theorem qpn_lower_bound_prefix_784125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 784125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 784125 (n / 784125 ^ 2)) :
    7336501866354321591803733892640625 ≤ n := by
  have hvalid : checkStandaloneLeafPlugin (.quadFormNeg2 certPrefix784125) = true :=
    certPrefix784125_valid
  unfold certPrefix784125 at hvalid
  have h := checkStandaloneLeafPlugin_quadFormNeg2_lower_bound_sound hvalid n h_qpn h_dvd h_cop
  omega

end UALBF.QPN.EllipticTailCert
