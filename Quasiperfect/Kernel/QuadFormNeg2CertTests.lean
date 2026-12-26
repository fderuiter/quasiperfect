import Quasiperfect.Kernel.QuadFormNeg2CertVerifier
import Quasiperfect.Kernel.RefutationTree.Core

/-!
# Pure-Kernel `QuadFormNeg2Cert` Verification Tests

Proves concrete lower bounds and mod-8 obstructions for all
`defaultNearAbundantPrefixes = [7, 9, 15, 105, 441]` by pure kernel `decide` on
emitted `QuadFormNeg2Cert` certificates — completing in `O(ω(D) + 2^ω(D))` kernel
steps without `O(D)` `Finset.range` evaluation — along with negative regression
tests rejecting forged certificates and composite mod-8 witnesses.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.QuadFormNeg2CertTests

open UALBF
open NumberTheory.PrimalityCert
open UALBF.Certificate.QuadFormNeg2Cert

/-! ### Part 1: Concrete Pure-Kernel Certificates for `defaultNearAbundantPrefixes` -/

/-- CRT lower-bound certificate for `m₀ = 7` (`D = σ(7²) = 57 = 3 * 19`, `rMin = 5`). -/
def certPrefix7 : QuadFormNeg2Cert :=
  .crtLowerBound 7 57 5
    { n := 7, factors := [(7, 1)], primeCerts := [.smallPrime 7] }
    { n := 57, factors := [(3, 1), (19, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 19] }
    [2, 3]
    49
    [5, 14, 43, 52]

theorem certPrefix7_valid : checkQuadFormNeg2Cert certPrefix7 = true := by
  decide

/-- Concrete lower bound for exact prefix square `7² ‖ n`: `7² * 5² = 1225 ≤ n`. -/
theorem qpn_lower_bound_prefix_7 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 7 ^ 2 ∣ n) (h_cop : Nat.Coprime 7 (n / 7 ^ 2)) :
    7 ^ 2 * 5 ^ 2 ≤ n :=
  checkQuadFormNeg2Cert_lower_bound_sound certPrefix7_valid n h_qpn h_dvd h_cop

/-- CRT lower-bound certificate for `m₀ = 9` (`D = σ(9²) = 121 = 11²`, `rMin = 121`). -/
def certPrefix9 : QuadFormNeg2Cert :=
  .crtLowerBound 9 121 121
    { n := 9, factors := [(3, 2)], primeCerts := [.smallPrime 3] }
    { n := 121, factors := [(11, 2)], primeCerts := [.smallPrime 11] }
    [51]
    27
    [46, 75]

theorem certPrefix9_valid : checkQuadFormNeg2Cert certPrefix9 = true := by
  decide

/-- Concrete lower bound for exact prefix square `9² ‖ n`: `9² * 121² = 1185921 ≤ n`. -/
theorem qpn_lower_bound_prefix_9 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 9 ^ 2 ∣ n) (h_cop : Nat.Coprime 9 (n / 9 ^ 2)) :
    9 ^ 2 * 121 ^ 2 ≤ n :=
  checkQuadFormNeg2Cert_lower_bound_sound certPrefix9_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `m₀ = 15` (`D = σ(15²) = 403 = 13 * 31`, `13 ≡ 5 mod 8`). -/
def certPrefix15 : QuadFormNeg2Cert :=
  .mod8Obstruction 15 403
    { n := 15, factors := [(3, 1), (5, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5] }
    13
    (.smallPrime 13)

theorem certPrefix15_valid : checkQuadFormNeg2Cert certPrefix15 = true := by
  decide

/-- No quasiperfect number has exact prefix square `15² ‖ n`. -/
theorem no_qpn_exact_prefix_15 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 15 ^ 2 ∣ n) (h_cop : Nat.Coprime 15 (n / 15 ^ 2)) :
    False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix15_valid n h_qpn h_dvd h_cop

/-- Mod-8 obstruction certificate for `m₀ = 105` (`D = σ(105²) = 22971`, `13 ∣ D`, `13 ≡ 5 mod 8`). -/
def certPrefix105 : QuadFormNeg2Cert :=
  .mod8Obstruction 105 22971
    { n := 105, factors := [(3, 1), (5, 1), (7, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
    13
    (.smallPrime 13)

theorem certPrefix105_valid : checkQuadFormNeg2Cert certPrefix105 = true := by
  decide

/-- No quasiperfect number has exact prefix square `105² ‖ n`. -/
theorem no_qpn_exact_prefix_105 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 105 ^ 2 ∣ n) (h_cop : Nat.Coprime 105 (n / 105 ^ 2)) :
    False :=
  checkQuadFormNeg2Cert_obstruction_sound certPrefix105_valid n h_qpn h_dvd h_cop

/-- CRT lower-bound certificate for `m₀ = 441` (`D = σ(441²) = 338921 = 11² * 2801`, `rMin = 338921`).
    Verifies in `O(ω(D) + 2^ω(D))` kernel steps without `O(D)` `Finset.range 338921` evaluation. -/
def certPrefix441 : QuadFormNeg2Cert :=
  .crtLowerBound 441 338921 338921
    { n := 441, factors := [(3, 2), (7, 2)],
      primeCerts := [.smallPrime 3, .smallPrime 7] }
    { n := 338921, factors := [(11, 2), (2801, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 2801] }
    [51, 1538]
    298189
    [21058, 57471, 281450, 317863]

theorem certPrefix441_valid : checkQuadFormNeg2Cert certPrefix441 = true := by
  decide

/-- Concrete lower bound for exact prefix square `441² ‖ n`:
    `441² * 338921² = 22339535423433921 ≤ n`, verified purely in the Lean kernel. -/
theorem qpn_lower_bound_prefix_441 {n : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : 441 ^ 2 ∣ n) (h_cop : Nat.Coprime 441 (n / 441 ^ 2)) :
    441 ^ 2 * 338921 ^ 2 ≤ n :=
  checkQuadFormNeg2Cert_lower_bound_sound certPrefix441_valid n h_qpn h_dvd h_cop

/-! ### Part 2: Negative Pure-Kernel Regression Tests -/

/-- Negative test: forged CRT certificate with missing residue (`[14, 43, 52]` omitting `5`)
    is rejected. -/
theorem negative_missing_residue_rejected :
    checkQuadFormNeg2Cert
      (.crtLowerBound 7 57 14
        { n := 7, factors := [(7, 1)], primeCerts := [.smallPrime 7] }
        { n := 57, factors := [(3, 1), (19, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 19] }
        [2, 3]
        49
        [14, 43, 52]) = false := by
  decide

/-- Negative test: forged CRT certificate claiming `rMin = 6` for `m₀ = 7` (ignoring valid
    odd coprime residue `5`) is rejected. -/
theorem negative_inflated_rMin_rejected :
    checkQuadFormNeg2Cert
      (.crtLowerBound 7 57 6
        { n := 7, factors := [(7, 1)], primeCerts := [.smallPrime 7] }
        { n := 57, factors := [(3, 1), (19, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 19] }
        [2, 3]
        49
        [5, 14, 43, 52]) = false := by
  decide

/-- Negative test: forged CRT certificate claiming composite `D = 403 = 13 * 31` (`13 ≡ 5 mod 8`,
    `31 ≡ 7 mod 8`, `403 ≡ 3 mod 8`) is prime is rejected by `checkFactorCert`. -/
theorem negative_composite_mod8_as_prime_rejected :
    checkQuadFormNeg2Cert
      (.crtLowerBound 15 403 403
        { n := 15, factors := [(3, 1), (5, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 5] }
        { n := 403, factors := [(403, 1)],
          primeCerts := [.smallPrime 403] }
        [0]
        269
        [0, 1]) = false := by
  decide

/-- Negative test: forged mod-8 obstruction witness using composite `q = 5 * 7 = 35` is rejected. -/
theorem negative_composite_obstruction_witness_rejected :
    checkQuadFormNeg2Cert
      (.mod8Obstruction 15 403
        { n := 15, factors := [(3, 1), (5, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 5] }
        35
        (.smallPrime 35)) = false := by
  decide

/-- Negative test: forged CRT certificate with wrong `m0Inv` is rejected. -/
theorem negative_wrong_m0Inv_rejected :
    checkQuadFormNeg2Cert
      (.crtLowerBound 7 57 5
        { n := 7, factors := [(7, 1)], primeCerts := [.smallPrime 7] }
        { n := 57, factors := [(3, 1), (19, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 19] }
        [2, 3]
        48
        [5, 14, 43, 52]) = false := by
  decide

/-- Parameterized `RefutationTree` leaf test wrapping `certPrefix7` and `certPrefix15`. -/
theorem refutationTree_quadFormNeg2_leaf_valid :
    (match (UALBF.Kernel.RefutationTree.leaf certPrefix7 : QuadFormNeg2Tree) with
      | .leaf c => checkQuadFormNeg2Cert c
      | _ => false) = true ∧
    (match (UALBF.Kernel.RefutationTree.leaf certPrefix15 : QuadFormNeg2Tree) with
      | .leaf c => checkQuadFormNeg2Cert c
      | _ => false) = true := by
  decide

/-! ### Part 3: Pure-Kernel `.coprimeObstruction` Positive and Negative Tests -/

/-- Valid `.coprimeObstruction` certificate for `3^4 * 5^6 * 7^2` (`m₀ = 7875`, `p = 3`). -/
def certCoprime7875 : QuadFormNeg2Cert :=
  .coprimeObstruction 7875 134705307
    { n := 7875, factors := [(3, 2), (5, 3), (7, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
    3 (.smallPrime 3)

theorem certCoprime7875_valid : checkQuadFormNeg2Cert certCoprime7875 = true := by
  decide

/-- Valid `.coprimeObstruction` certificate for `3^4 * 5^6 * 31^2` (`m₀ = 34875`, `p = 3`). -/
def certCoprime34875 : QuadFormNeg2Cert :=
  .coprimeObstruction 34875 2346708243
    { n := 34875, factors := [(3, 2), (5, 3), (31, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 31] }
    3 (.smallPrime 3)

theorem certCoprime34875_valid : checkQuadFormNeg2Cert certCoprime34875 = true := by
  decide

/-- Parameterized `RefutationTree` leaf test wrapping `.coprimeObstruction`. -/
theorem refutationTree_quadFormNeg2_coprime_leaf_valid :
    (match (UALBF.Kernel.RefutationTree.leaf certCoprime7875 : QuadFormNeg2Tree) with
      | .leaf c => checkQuadFormNeg2Cert c
      | _ => false) = true ∧
    (match (UALBF.Kernel.RefutationTree.leaf certCoprime34875 : QuadFormNeg2Tree) with
      | .leaf c => checkQuadFormNeg2Cert c
      | _ => false) = true := by
  decide

/-- Negative test: forged `.coprimeObstruction` with `p = 1` (non-prime) is rejected. -/
theorem negative_coprime_p_eq_one_rejected :
    checkQuadFormNeg2Cert
      (.coprimeObstruction 7875 134705307
        { n := 7875, factors := [(3, 2), (5, 3), (7, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
        1 (.smallPrime 1)) = false := by
  decide

/-- Negative test: forged `.coprimeObstruction` with composite `p = 9` is rejected. -/
theorem negative_coprime_composite_p_rejected :
    checkQuadFormNeg2Cert
      (.coprimeObstruction 7875 134705307
        { n := 7875, factors := [(3, 2), (5, 3), (7, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
        9 (.smallPrime 9)) = false := by
  decide

/-- Negative test: forged `.coprimeObstruction` where prime `p = 5` divides `m₀` but not `D`
    is rejected. -/
theorem negative_coprime_p_not_dvd_D_rejected :
    checkQuadFormNeg2Cert
      (.coprimeObstruction 7875 134705307
        { n := 7875, factors := [(3, 2), (5, 3), (7, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
        5 (.smallPrime 5)) = false := by
  decide

/-- Negative test: forged `.coprimeObstruction` where prime `p = 11` divides `D` but not `m₀`
    is rejected. -/
theorem negative_coprime_p_not_dvd_m0_rejected :
    checkQuadFormNeg2Cert
      (.coprimeObstruction 7875 134705307
        { n := 7875, factors := [(3, 2), (5, 3), (7, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
        11 (.smallPrime 11)) = false := by
  decide

end UALBF.Certificate.QuadFormNeg2CertTests
