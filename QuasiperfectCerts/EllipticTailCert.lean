import Quasiperfect.Kernel.EllipticTailVerifier
import Quasiperfect.Kernel.EllipticTailVerifier.BranchBridge
import Quasiperfect.Kernel.EllipticTailVerifier.TwoPrime
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.QuadFormNeg2CertVerifier
import QuasiperfectCerts.QuadFormNeg2BottleneckCert
import QuasiperfectCerts.EllipticTailCertShard1125
import QuasiperfectCerts.EllipticTailCertShard19125
import QuasiperfectCerts.EllipticTailCertShard19125TwoPrimeA
import QuasiperfectCerts.EllipticTailCertShard19125TwoPrimeB
import QuasiperfectCerts.EllipticTailCertShard19125TwoPrimeC
import QuasiperfectCerts.EllipticTailCertShard19125TwoPrimeD
import QuasiperfectCerts.EllipticTailCertShard441
import QuasiperfectCerts.EllipticTailCertShard46125A
import QuasiperfectCerts.EllipticTailCertShard46125B
import QuasiperfectCerts.EllipticTailCertShard46125TwoPrime
import QuasiperfectCerts.EllipticTailCertShard7497
import QuasiperfectCerts.EllipticTailCertShard91125A
import QuasiperfectCerts.EllipticTailCertShard91125B
import QuasiperfectCerts.EllipticTailCertShard91125C
import QuasiperfectCerts.EllipticTailCertShard91125D
import QuasiperfectCerts.EllipticTailCertShard91125TwoPrime
import QuasiperfectCerts.PrasadSunithaCert
import QuasiperfectCerts.ValuationOrderCert

/-!
# Certified Pure-Kernel Elliptic Infinite-Tail Closure (`QuasiperfectCerts`)

Assembles Layer 3 zero-Mathlib `decide` shards into unconditional fixed-`m₀`
one-prime and two-prime infinite-tail closure theorems across all six core
bottleneck prefixes (`1125`, `46125`, `19125`, `91125`, `441`, `7497`) plus
`784125`, and exercises active-`BranchCtx` `RefutationTree` branch dispatch via
`ellipticTailTwoPrimeLeaf` and `checkEllipticTailBranchTree_sound`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.EllipticTailCert

open UALBF
open NumberTheory.PrimalityCert
open UALBF.QPN.BasicProperties
open UALBF.QPN.EllipticClosure
open UALBF.Certificate
open UALBF.Certificate.EllipticTailCert
open UALBF.Certificate.QuadFormNeg2Cert
open UALBF.Certificate.QuadFormNeg2BottleneckCerts

/-! ### Part 1: Unconditional Fixed-`m₀` One-Prime Infinite-Tail Closure -/

/-- Unconditional one-prime infinite-tail closure for `m₀ = 1125` (`3^4 * 5^6`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_1125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 1125 p →
      ¬ IsQuasiperfect (1125 ^ 2 * p ^ (2 * a)) :=
  checkEllipticTailCert_onePrimeFull_sound ellipticTail_1125_full_ok

/-- Unconditional one-prime infinite-tail closure for `m₀ = 441` (`3^4 * 7^4`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_441 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 441 p →
      ¬ IsQuasiperfect (441 ^ 2 * p ^ (2 * a)) :=
  checkEllipticTailCert_onePrimeFull_sound ellipticTail_441_onePrime_ok

private lemma odd_prime_ge_three_of_qpn_tail {m0 p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h_qpn : IsQuasiperfect (m0 ^ 2 * p ^ (2 * a))) :
    3 ≤ p := by
  have hp_ne2 : p ≠ 2 := by
    intro hp2; subst hp2
    obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
    have h2dvd : 2 ∣ m0 ^ 2 * 2 ^ (2 * a) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) (m0 ^ 2)
    have hmod0 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    have hmod1 : (m0 ^ 2 * 2 ^ (2 * a)) % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have := hp.two_le; omega

/-- Unconditional one-prime infinite-tail closure for `m₀ = 7497` (`3^4 * 7^4 * 17^2`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_7497 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 7497 p →
      ¬ IsQuasiperfect (7497 ^ 2 * p ^ (2 * a)) := by
  have hD_eq : sigma (7497 ^ 2) = 104048747 :=
    (checkPrefixSigmaSq_sound (m0 := 7497) (D := 104048747) (m0Cert := factorCert7497)
      (by decide)).2
  refine qpn_one_prime_tail_closure_of_finite_check ?_
  intro p a hp ha hcop hp_bound _ _ h_qpn
  have hp_ge3 : 3 ≤ p := odd_prime_ge_three_of_qpn_tail hp ha h_qpn
  rw [hD_eq] at hp_bound
  have hp_lt : p < 16387 := by
    by_contra hge; push Not at hge
    have : 16387 * 16386 ≤ p * (p - 1) := Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  by_cases h0 : p < 8195
  · exact checkEllipticTailCert_onePrimeRange_sound
      ellipticTail_7497_chunk0_ok p a hp hp_ge3 (by omega) ha hcop h_qpn
  · exact checkEllipticTailCert_onePrimeRange_sound
      ellipticTail_7497_chunk1_ok p a hp (by omega) (by omega) ha hcop h_qpn

/-- Unconditional one-prime infinite-tail closure for `m₀ = 19125` (`3^4 * 5^6 * 17^2`). -/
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
    by_contra hge; push Not at hge
    have : 32771 * 32770 ≤ p * (p - 1) := Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  by_cases h0 : p < 8195
  · exact checkEllipticTailCert_onePrimeRange_sound
      ellipticTail_19125_chunk0_ok p a hp hp_ge3 (by omega) ha hcop h_qpn
  · by_cases h1 : p < 16387
    · exact checkEllipticTailCert_onePrimeRange_sound
        ellipticTail_19125_chunk1_ok p a hp (by omega) (by omega) ha hcop h_qpn
    · by_cases h2 : p < 24579
      · exact checkEllipticTailCert_onePrimeRange_sound
          ellipticTail_19125_chunk2_ok p a hp (by omega) (by omega) ha hcop h_qpn
      · exact checkEllipticTailCert_onePrimeRange_sound
          ellipticTail_19125_chunk3_ok p a hp (by omega) (by omega) ha hcop h_qpn

/-- Unconditional one-prime infinite-tail closure for `m₀ = 46125` (`3^4 * 5^6 * 41^2`). -/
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
    by_contra hge; push Not at hge
    have : 65539 * 65538 ≤ p * (p - 1) := Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  by_cases h0 : p < 8195
  · exact checkEllipticTailCert_onePrimeRange_sound
      ellipticTail_46125_chunk0_ok p a hp hp_ge3 (by omega) ha hcop h_qpn
  · by_cases h1 : p < 16387
    · exact checkEllipticTailCert_onePrimeRange_sound
        ellipticTail_46125_chunk1_ok p a hp (by omega) (by omega) ha hcop h_qpn
    · by_cases h2 : p < 24579
      · exact checkEllipticTailCert_onePrimeRange_sound
          ellipticTail_46125_chunk2_ok p a hp (by omega) (by omega) ha hcop h_qpn
      · by_cases h3 : p < 32771
        · exact checkEllipticTailCert_onePrimeRange_sound
            ellipticTail_46125_chunk3_ok p a hp (by omega) (by omega) ha hcop h_qpn
        · by_cases h4 : p < 40963
          · exact checkEllipticTailCert_onePrimeRange_sound
              ellipticTail_46125_chunk4_ok p a hp (by omega) (by omega) ha hcop h_qpn
          · by_cases h5 : p < 49155
            · exact checkEllipticTailCert_onePrimeRange_sound
                ellipticTail_46125_chunk5_ok p a hp (by omega) (by omega) ha hcop h_qpn
            · by_cases h6 : p < 57347
              · exact checkEllipticTailCert_onePrimeRange_sound
                  ellipticTail_46125_chunk6_ok p a hp (by omega) (by omega) ha hcop h_qpn
              · exact checkEllipticTailCert_onePrimeRange_sound
                  ellipticTail_46125_chunk7_ok p a hp (by omega) (by omega) ha hcop h_qpn

/-- Unconditional one-prime infinite-tail closure for `m₀ = 91125` (`3^12 * 5^6`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_91125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 91125 p →
      ¬ IsQuasiperfect (91125 ^ 2 * p ^ (2 * a)) := by
  have hD_eq : sigma (91125 ^ 2) = 15569351491 :=
    (checkPrefixSigmaSq_sound (m0 := 91125) (D := 15569351491) (m0Cert := factorCert91125)
      (by decide)).2
  refine qpn_one_prime_tail_closure_of_finite_check ?_
  intro p a hp ha hcop hp_bound _ _ h_qpn
  have hp_ge3 : 3 ≤ p := odd_prime_ge_three_of_qpn_tail hp ha h_qpn
  rw [hD_eq] at hp_bound
  have hp_lt : p < 131075 := by
    by_contra hge; push Not at hge
    have : 131075 * 131074 ≤ p * (p - 1) := Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
    omega
  by_cases hA : p < 32771
  · by_cases h0 : p < 8195
    · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk0_ok p a hp hp_ge3 (by omega) ha hcop h_qpn
    · by_cases h1 : p < 16387
      · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk1_ok p a hp (by omega) (by omega) ha hcop h_qpn
      · by_cases h2 : p < 24579
        · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk2_ok p a hp (by omega) (by omega) ha hcop h_qpn
        · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk3_ok p a hp (by omega) (by omega) ha hcop h_qpn
  · by_cases hB : p < 65539
    · by_cases h4 : p < 40963
      · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk4_ok p a hp (by omega) (by omega) ha hcop h_qpn
      · by_cases h5 : p < 49155
        · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk5_ok p a hp (by omega) (by omega) ha hcop h_qpn
        · by_cases h6 : p < 57347
          · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk6_ok p a hp (by omega) (by omega) ha hcop h_qpn
          · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk7_ok p a hp (by omega) (by omega) ha hcop h_qpn
    · by_cases hC : p < 98307
      · by_cases h8 : p < 73731
        · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk8_ok p a hp (by omega) (by omega) ha hcop h_qpn
        · by_cases h9 : p < 81923
          · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk9_ok p a hp (by omega) (by omega) ha hcop h_qpn
          · by_cases h10 : p < 90115
            · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk10_ok p a hp (by omega) (by omega) ha hcop h_qpn
            · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk11_ok p a hp (by omega) (by omega) ha hcop h_qpn
      · by_cases h12 : p < 106499
        · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk12_ok p a hp (by omega) (by omega) ha hcop h_qpn
        · by_cases h13 : p < 114691
          · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk13_ok p a hp (by omega) (by omega) ha hcop h_qpn
          · by_cases h14 : p < 122883
            · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk14_ok p a hp (by omega) (by omega) ha hcop h_qpn
            · exact checkEllipticTailCert_onePrimeRange_sound ellipticTail_91125_chunk15_ok p a hp (by omega) (by omega) ha hcop h_qpn

/-- FactorCert for `m₀ = 784125 = 3² * 5³ * 17 * 41`. -/
def factorCert784125 : NumberTheory.PrimalityCert.FactorCert :=
  { n := 784125, factors := [(3, 2), (5, 3), (17, 1), (41, 1)],
    primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 17, .smallPrime 41] }

theorem ellipticTail_784125_overflow_ok :
    checkEllipticTailCert (.onePrimeOverflow 784125 1250067612211 factorCert784125) = true := by
  decide

/-- Unconditional one-prime infinite-tail closure for `m₀ = 784125` (`3^4 * 5^6 * 17^2 * 41^2`). -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closed_784125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 784125 p →
      ¬ IsQuasiperfect (784125 ^ 2 * p ^ (2 * a)) :=
  checkEllipticTailCert_onePrimeOverflow_sound ellipticTail_784125_overflow_ok

/-! ### Part 2: Full Unconditional Six-Prefix Two-Prime Infinite-Tail Closure -/

/-- Unconditional full two-prime infinite-tail closure for `m₀ = 441` (`3^4 * 7^4`). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_closed_441 :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime 441 p → Nat.Coprime 441 q →
      ¬ IsQuasiperfect (441 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeFull_sound
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_441_twoPrime_ok

/-- Unconditional full two-prime infinite-tail closure for `m₀ = 7497` (`3^4 * 7^4 * 17^2`). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_closed_7497 :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime 7497 p → Nat.Coprime 7497 q →
      ¬ IsQuasiperfect (7497 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeFull_sound
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_7497_twoPrime_ok

/-- Unconditional full two-prime infinite-tail closure for `m₀ = 1125` (`3^4 * 5^6`). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_closed_1125 :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime 1125 p → Nat.Coprime 1125 q →
      ¬ IsQuasiperfect (1125 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeFull_sound
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_1125_twoPrime_ok

/-- Unconditional full two-prime infinite-tail closure for `m₀ = 46125` (`3^4 * 5^6 * 41^2`). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_closed_46125 :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime 46125 p → Nat.Coprime 46125 q →
      ¬ IsQuasiperfect (46125 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeFull_sound
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_46125_twoPrime_ok

/-- Unconditional full two-prime infinite-tail closure for `m₀ = 91125` (`3^12 * 5^6`). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_closed_91125 :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime 91125 p → Nat.Coprime 91125 q →
      ¬ IsQuasiperfect (91125 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeFull_sound
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_91125_twoPrime_ok

/-- Unconditional full two-prime infinite-tail closure for `m₀ = 19125` (`3^4 * 5^6 * 17^2`),
    assembled from zero-Mathlib sharded pure-kernel `decide` certificates (`5,379` checks). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_closed_19125 :
    ∀ p a q b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime 19125 p → Nat.Coprime 19125 q →
      ¬ IsQuasiperfect (19125 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  have hD_eq : sigma (19125 ^ 2) = 725518057 :=
    (checkPrefixSigmaSq_sound (m0 := 19125) (D := 725518057) (m0Cert := factorCert19125)
      (by decide)).2
  have hord : ∀ p a q b : ℕ, p.Prime → q.Prime → p < q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime 19125 p → Nat.Coprime 19125 q →
      ¬ IsQuasiperfect (19125 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
    intro p a q b hp hq hpq ha hb hcop_p hcop_q h_qpn
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
      have h2dvd : 2 ∣ 19125 ^ 2 * 2 ^ (2 * a) * q ^ (2 * b) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _) _
      have := Nat.mod_eq_zero_of_dvd h2dvd; have := Nat.odd_iff.mp hodd; omega
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨_, _, _, _, _, _, hpb⟩ :=
      qpn_two_prime_tail_norm_split_reduction hp hq (Nat.ne_of_lt hpq) (Nat.le_of_lt hpq)
        ha hb hcop_p hcop_q h_qpn
    rw [hD_eq] at hpb
    have hp_lt : p < 245 := by omega
    by_cases h1 : p < 67
    · exact checkEllipticTailCert_twoPrimePRange_sound
        UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_sup0_ok
        p a q b hp hq hpq hp_ge3 (by omega) ha hb hcop_p hcop_q h_qpn
    · by_cases h2 : p < 99
      · exact checkEllipticTailCert_twoPrimePRange_sound
          UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_sup1_ok
          p a q b hp hq hpq (by omega) (by omega) ha hb hcop_p hcop_q h_qpn
      · by_cases h3 : p < 115
        · exact checkEllipticTailCert_twoPrimePRange_sound
            UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_sup2_ok
            p a q b hp hq hpq (by omega) (by omega) ha hb hcop_p hcop_q h_qpn
        · by_cases h4 : p < 123
          · exact checkEllipticTailCert_twoPrimePRange_sound
              UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_sup3_ok
              p a q b hp hq hpq (by omega) (by omega) ha hb hcop_p hcop_q h_qpn
          · by_cases h5 : p < 127
            · exact checkEllipticTailCert_twoPrimePRange_sound
                UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_sup4_ok
                p a q b hp hq hpq (by omega) (by omega) ha hb hcop_p hcop_q h_qpn
            · by_cases h127 : p = 127
              · subst h127
                have hq_ge : 129 ≤ q := by
                  have hq_odd : q % 2 = 1 := by
                    obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
                    have hq2 : q ≠ 2 := by omega
                    exact hq.eq_two_or_odd.resolve_left hq2
                  omega
                by_cases hq0 : q < 1153
                · exact checkEllipticTailCert_twoPrimeQRange_sound ellipticTail_19125_tp_p127_q0_ok
                    a q b ha hq hq_ge (by omega) hb hcop_q h_qpn
                · by_cases hq1 : q < 2177
                  · exact checkEllipticTailCert_twoPrimeQRange_sound ellipticTail_19125_tp_p127_q1_ok
                      a q b ha hq (by omega) (by omega) hb hcop_q h_qpn
                  · by_cases hq2 : q < 3201
                    · exact checkEllipticTailCert_twoPrimeQRange_sound ellipticTail_19125_tp_p127_q2_ok
                        a q b ha hq (by omega) (by omega) hb hcop_q h_qpn
                    · exact checkEllipticTailCert_twoPrimeSubcritical_sound ellipticTail_19125_tp_p127_ge_ok
                        a q b ha hq (by omega) (by omega) hb hcop_q h_qpn
              · by_cases h131 : p = 131
                · subst h131
                  have hq_ge : 133 ≤ q := by
                    have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
                    omega
                  by_cases hq0 : q < 1157
                  · exact checkEllipticTailCert_twoPrimeQRange_sound ellipticTail_19125_tp_p131_q0_ok
                      a q b ha hq hq_ge (by omega) hb hcop_q h_qpn
                  · by_cases hq1 : q < 2181
                    · exact checkEllipticTailCert_twoPrimeQRange_sound ellipticTail_19125_tp_p131_q1_ok
                        a q b ha hq (by omega) (by omega) hb hcop_q h_qpn
                    · exact checkEllipticTailCert_twoPrimeSubcritical_sound ellipticTail_19125_tp_p131_ge_ok
                        a q b ha hq (by omega) (by omega) hb hcop_q h_qpn
                · have hp_ge133 : 133 ≤ p := by
                    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
                    have h129 : p ≠ 129 := fun h => by subst h; exact absurd hp (by decide)
                    omega
                  by_cases h6 : p < 149
                  · exact checkEllipticTailCert_twoPrimePRange_sound
                      UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_p133_149_ok
                      p a q b hp hq hpq hp_ge133 (by omega) ha hb hcop_p hcop_q h_qpn
                  · by_cases h7 : p < 181
                    · exact checkEllipticTailCert_twoPrimePRange_sound
                        UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_p149_181_ok
                        p a q b hp hq hpq (by omega) (by omega) ha hb hcop_p hcop_q h_qpn
                    · exact checkEllipticTailCert_twoPrimePRange_sound
                        UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid ellipticTail_19125_tp_p181_245_ok
                        p a q b hp hq hpq (by omega) (by omega) ha hb hcop_p hcop_q h_qpn
  intro p a q b hp hq hpq ha hb hcop_p hcop_q h_qpn
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hord p a q b hp hq hlt ha hb hcop_p hcop_q h_qpn
  · have hswap : 19125 ^ 2 * q ^ (2 * b) * p ^ (2 * a) = 19125 ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      ring
    exact hord q b p a hq hp hgt hb ha hcop_q hcop_p (hswap.symm ▸ h_qpn)

/-! ### Part 3: Backward-Compatible Sub-Critical & `QuadFormNeg2` Corollaries -/

theorem ellipticTail_twoPrime_1125_31_ok :
    checkEllipticTailCert
      (.twoPrimeSubcritical 1125 2363251 31 factorCert1125 (.smallPrime 31) 32) = true := by
  decide

@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closed_1125_31 :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ 31 → 32 ≤ q → 1 ≤ b → Nat.Coprime 1125 q →
      ¬ IsQuasiperfect (1125 ^ 2 * 31 ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeSubcritical_sound ellipticTail_twoPrime_1125_31_ok

theorem ellipticTail_twoPrime_19125_251_ok :
    checkEllipticTailCert
      (.twoPrimeSubcritical 19125 725518057 251 factorCert19125 (.smallPrime 251) 252) = true := by
  decide

@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closed_19125_251 :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ 251 → 252 ≤ q → 1 ≤ b → Nat.Coprime 19125 q →
      ¬ IsQuasiperfect (19125 ^ 2 * 251 ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeSubcritical_sound ellipticTail_twoPrime_19125_251_ok

theorem ellipticTail_twoPrime_46125_53_ok :
    checkEllipticTailCert
      (.twoPrimeSubcritical 46125 4071881473 53 factorCert46125 (.smallPrime 53) 54) = true := by
  decide

@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closed_46125_53 :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ 53 → 54 ≤ q → 1 ≤ b → Nat.Coprime 46125 q →
      ¬ IsQuasiperfect (46125 ^ 2 * 53 ^ (2 * a) * q ^ (2 * b)) :=
  checkEllipticTailCert_twoPrimeSubcritical_sound ellipticTail_twoPrime_46125_53_ok

theorem qpn_lower_bound_prefix_1125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 1125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 1125 (n / 1125 ^ 2)) :
    147191446766390625 ≤ n := by
  have hvalid : checkQuadFormNeg2Cert certPrefix1125 = true := certPrefix1125_valid
  unfold certPrefix1125 at hvalid
  have h := checkQuadFormNeg2Cert_lower_bound_sound hvalid n h_qpn h_dvd h_cop; omega

theorem qpn_lower_bound_prefix_19125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 19125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 19125 (n / 19125 ^ 2)) :
    106529059985172135121265625 ≤ n := by
  have hvalid : checkQuadFormNeg2Cert certPrefix19125 = true := certPrefix19125_valid
  unfold certPrefix19125 at hvalid
  have h := checkQuadFormNeg2Cert_lower_bound_sound hvalid n h_qpn h_dvd h_cop; omega

theorem qpn_lower_bound_prefix_46125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 46125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 46125 (n / 46125 ^ 2)) :
    90232621776527993984390625 ≤ n := by
  have hvalid : checkQuadFormNeg2Cert certPrefix46125 = true := certPrefix46125_valid
  unfold certPrefix46125 at hvalid
  have h := checkQuadFormNeg2Cert_lower_bound_sound hvalid n h_qpn h_dvd h_cop; omega

theorem qpn_lower_bound_prefix_784125_via_plugin {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 784125 ^ 2 ∣ n)
    (h_cop : Nat.Coprime 784125 (n / 784125 ^ 2)) :
    7336501866354321591803733892640625 ≤ n := by
  have hvalid : checkQuadFormNeg2Cert certPrefix784125 = true := certPrefix784125_valid
  unfold certPrefix784125 at hvalid
  have h := checkQuadFormNeg2Cert_lower_bound_sound hvalid n h_qpn h_dvd h_cop; omega

/-! ### Part 4: Active-`BranchCtx` `RefutationTree` Branch Dispatch Proof -/

/-- Branch `RefutationTree` for `N ≤ 200000` closing the exact `3^4 * 7^4 ‖ N` (`m₀ = 441`)
    branch directly via `ellipticTailTwoPrimeLeaf` inside `checkRefutationTree`. -/
def branchRefutationTree441 : EllipticTailBranchTree :=
  .splitPrimePower 3 1
    (.splitMinPrime 3 (.leaf (.core (.directCheck none))) []
      (.leaf (.core (.abundancyTailBound 3))))
    (.leaf (.core (.sieveMod8 3 1 13)))
    (.splitPrimePower 3 2
      (.leaf (.core .targetBound))
      (.splitPrimePower 5 1
        (.splitMinPrime 5 (.leaf (.core (.directCheck none))) []
          (.splitPrimePower 7 1
            (.splitMinPrime 7 (.leaf (.core (.directCheck none))) []
              (.leaf (.core (.abundancyTailBound 1))))
            (.leaf (.core (.sieveMod3 7 1)))
            (.splitPrimePower 7 2
              (.leaf (.core .targetBound))
              (ellipticTailTwoPrimeLeaf certOnePrimeFull441 certTwoPrimeFull441)
              (.leaf (.core .targetBound)))))
        (.leaf (.core (.sieveMod8 5 1 31)))
        (.splitPrimePower 5 2
          (.leaf (.core .targetBound))
          (.leaf (.core (.sieveMod8 5 2 71)))
          (.leaf (.core .targetBound))))
      (.splitPrimePower 3 3
        (.leaf (.core .targetBound))
        (.leaf (.core (.sieveMod8 3 3 1093)))
        (.splitPrimePower 3 4
          (.leaf (.core .targetBound))
          (.leaf (.core (.sieveMod8 3 4 13)))
          (.splitPrimePower 3 5
            (.leaf (.core .targetBound))
            (.leaf (.core (.sieveMod8 3 5 23)))
            (.leaf (.core .targetBound))))))

theorem branchRefutationTree441_ok :
    checkRefutationTree checkEllipticTailBranchLeaf branchRefutationTree441 200000 = true := by
  decide

/-- Pure-kernel refutation `∀ N ≤ 200000, ¬ IsQuasiperfect N` invoking
    `ellipticTailTwoPrimeLeaf` inside a `RefutationTree` via `checkRefutationTree_sound`. -/
@[ualbf_core_theorem]
theorem no_qpn_le_200000_via_ellipticTail_branch_tree :
    ∀ N ≤ 200000, ¬ IsQuasiperfect N :=
  checkEllipticTailBranchTree_sound
    UALBF.QPN.PrasadSunitha.omegaBoundsHyp
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    branchRefutationTree441 200000 branchRefutationTree441_ok

end UALBF.QPN.EllipticTailCert
