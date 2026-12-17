import Quasiperfect.Kernel.HagisCohenVerifier
import Quasiperfect.AbundancyBound
import Quasiperfect.PrasadSunitha
import Quasiperfect.Constants
/-!
# Pure-Kernel 9-Factor Bound for Quasiperfect Numbers Coprime to 3

Proves unconditionally that every quasiperfect number `N` with `gcd(N, 3) = 1`
has at least `9` distinct prime factors (`9 ≤ N.primeFactors.card`), purely by
Lean 4 kernel reduction (`rfl`) with zero custom axioms, zero `sorry`, and zero
`native_decide`.

For `3 ∤ N` and `ω(N) ≤ 8`, `qpn_coprime_15_omega_bound` forces `5 ∣ N`, which
supplies the proven Euler ceiling `qpn_totient_bound_div_5_coprime_3`
(`N / φ(N) < EULER_CEILING_DIV_5_COPRIME_3_NUM / EULER_CEILING_DIV_5_COPRIME_3_DEN`).
The certificate tree refutes all 8-prime coprime-to-3 sets using `Cert.eulerCeiling`,
`Cert.deficient`, `Cert.lastPrimeRange`, `Cert.splitExp`, `Cert.branchNext`, and
`Cert.multilinearResolve` (closing the single `E(S_7) ≥ 2` prefix
`{5, 7, 11, 13, 17, 19, 37}`).
-/

namespace UALBF.QPN.HagisCohen

open UALBF UALBF.QPN.AbundancyBound UALBF.QPN.PrasadSunitha

private abbrev D := Cert.deficient
private abbrev B := Cert.branchNext
private abbrev S := Cert.splitExp
private abbrev R := Cert.lastPrimeRange
private abbrev M := Cert.multilinearResolve
private abbrev EC := Cert.eulerCeiling
  UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM
  UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
private abbrev m8 := ExpWitness.mod8
private abbrev cp := ExpWitness.coprime
private abbrev wM := P6Witness.minExp
private abbrev w2 := P6Witness.split2

/-- Pure-kernel certificate refuting `gcd(N, 3) = 1 ∧ 5 ∣ N ∧ ω(N) ≤ 8`. -/
private def coprime3Omega9Cert : Cert :=
  (B [(5, 6, [(2, m8), (4, m8)], (B [(7, 2, [], (B [(11, 12, [(2, m8), (4, (cp 5)), (6, m8), (8,
    (cp 7)), (10, m8)], (B [(13, 6, [(2, m8), (4, m8)], (B [(17, 2, [], (B [(19, 4, [(2, m8)],
    (B [(23, 4, [(2, (cp 7))], EC), (29, 16, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10,
    m8), (12, m8), (14, (cp 13))], EC), (31, 2, [], EC), (37, 6, [(2, m8), (4, m8)], (M [(5, 4,
    [(2, (cp 19))])])), (41, 2, [], (S 5 4 [] (S 2 10 [(4, m8), (6, m8), (8, (cp 19))] (R 235
    236 []) (R 247 248 [])) (S 2 10 [(4, m8), (6, m8), (8, (cp 19))] (S 0 8 [(4, m8), (6, m8)]
    (S 5 6 [] (R 712 718 []) (S 6 16 [(8, (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (S 5 10
    [(8, (cp 19))] (R 743 742 []) (S 1 8 [(6, m8)] (R 743 742 []) (R 744 743 []))) (R 750 750
    []))) (S 5 6 [] (S 6 16 [(8, (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (S 1 8 [(6, m8)]
    (R 719 718 []) (R 720 719 [])) (R 726 725 [])) (S 6 16 [(8, (cp 19)), (10, m8), (12, m8),
    (14, (cp 11))] (S 5 10 [(8, (cp 19))] (R 751 750 []) (R 752 751 [])) (R 758 758 [])))) (S 0
    8 [(4, m8), (6, m8)] (S 5 6 [] (S 6 16 [(8, (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (R
    832 832 []) (R 841 841 [])) (S 6 16 [(8, (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (R 875
    875 []) (R 885 885 []))) (S 5 6 [] (R 843 851 []) (S 6 16 [(8, (cp 19)), (10, m8), (12, m8),
    (14, (cp 11))] (R 886 886 []) (R 896 896 []))))))), ((42 + 1), 4, [(2, m8)], (S 5 4 [] (S 2
    10 [(4, m8), (6, m8), (8, (cp 19))] (R 186 185 []) (R 193 192 [])) (S 2 10 [(4, m8), (6,
    m8), (8, (cp 19))] (S 5 6 [] (R 393 394 []) (R 402 403 [])) (S 5 6 [] (R 426 428 []) (S 6 16
    [(8, (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (R 437 437 []) (R 440 439 [])))))), (47,
    2, [], (S 5 4 [] (S 2 10 [(4, m8), (6, m8), (8, (cp 19))] (R 135 135 []) (R 139 138 [])) (S
    2 10 [(4, m8), (6, m8), (8, (cp 19))] (R 219 222 []) (S 0 6 [(4, (cp 11))] (S 5 6 [] (S 6 16
    [(8, (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (R 229 228 []) (R 230 229 [])) (R 232 232
    [])) (R 230 232 []))))), (53, 6, [(2, m8), (4, m8)], (S 5 4 [] (S 2 10 [(4, m8), (6, m8),
    (8, (cp 19))] (R 102 101 []) (R 104 103 [])) (R 143 148 []))), (59, 8, [(2, m8), (4, (cp
    11)), (6, m8)], (S 5 4 [] (R 85 86 []) (S 2 10 [(4, m8), (6, m8), (8, (cp 19))] (R 112 112
    []) (R 115 115 [])))), (61, 6, [(2, m8), (4, m8)], (S 5 4 [] (R 82 82 []) (S 2 10 [(4, m8),
    (6, m8), (8, (cp 19))] (R 106 105 []) (R 108 108 [])))), (67, 4, [(2, m8)], (S 5 4 [] (S 2
    10 [(4, m8), (6, m8), (8, (cp 19))] (R 73 72 []) (R 74 73 [])) (R 92 93 []))), (71, 2, [],
    (S 5 4 [] (D [73] 74) (R 85 86 []))), (73, 2, [], (S 5 4 [] (D [79] 80) (S 2 10 [(4, m8),
    (6, m8), (8, (cp 19))] (R 82 82 []) (R 84 83 []))))] 79 (D [79, 83] 84))), (23, 4, [(2, (cp
    7))], (B [(29, 16, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10, m8), (12, m8), (14,
    (cp 13))], (S 5 4 [] (S 2 8 [(4, m8), (6, m8)] (R 289 289 []) (S 6 8 [] (R 307 306 []) (R
    308 307 []))) (S 2 8 [(4, m8), (6, m8)] (S 5 8 [(6, (cp 29))] (S 6 8 [] (R 1645 1644 []) (R
    1679 1679 [])) (S 6 8 [] (R 1823 1822 []) (R 1864 1866 []))) (S 5 8 [(6, (cp 29))] (S 6 8 []
    (R 2471 2471 []) (S 1 12 [(6, (cp 29)), (8, (cp 7)), (10, (cp 11))] (S 6 16 [(10, m8), (12,
    m8), (14, (cp 11))] (R 2548 2548 []) (R 2552 2551 [])) (S 6 16 [(10, m8), (12, m8), (14, (cp
    11))] (R 2550 2549 []) (R 2553 2552 [])))) (S 6 8 [] (S 1 12 [(6, (cp 29)), (8, (cp 7)),
    (10, (cp 11))] (R 2897 2896 []) (R 2898 2897 [])) (R 3003 3009 [])))))), (31, 2, [], (S 5 4
    [] (S 2 8 [(4, m8), (6, m8)] (S 0 6 [(4, (cp 5))] (S 6 16 [(8, (cp 31)), (10, m8), (12, m8),
    (14, (cp 11))] (R 173 172 []) (R 174 173 [])) (R 174 174 [])) (R 180 180 [])) (S 2 8 [(4,
    m8), (6, m8)] (S 0 6 [(4, (cp 5))] (S 5 6 [] (R 341 341 []) (R 348 348 [])) (S 5 6 [] (R 345
    345 []) (R 352 352 []))) (S 0 6 [(4, (cp 5))] (S 5 6 [] (S 6 16 [(8, (cp 31)), (10, m8),
    (12, m8), (14, (cp 11))] (R 366 365 []) (R 368 367 [])) (R 374 375 [])) (S 5 6 [] (R 371 371
    []) (S 6 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 11))] (R 379 378 []) (R 380 380
    []))))))), (37, 6, [(2, m8), (4, m8)], (S 5 4 [] (R 91 91 []) (R 121 125 []))), (41, 2, [],
    (S 5 4 [] (S 2 8 [(4, m8), (6, m8)] (R 73 72 []) (R 74 73 [])) (R 92 93 []))), ((42 + 1), 4,
    [(2, m8)], (S 5 4 [] (R 68 68 []) (S 2 8 [(4, m8), (6, m8)] (S 5 6 [] (R 83 82 []) (R 84 83
    [])) (R 85 84 [])))), (47, 2, [], (S 5 4 [] (R 60 59 []) (S 2 8 [(4, m8), (6, m8)] (S 0 6
    [(4, (cp 11))] (S 5 6 [] (R 71 70 []) (R 72 71 [])) (S 5 6 [] (S 6 8 [] (R 71 70 []) (R 72
    71 [])) (R 72 71 []))) (R 72 72 [])))), (53, 6, [(2, m8), (4, m8)], (S 5 4 [] (D [59] 60) (S
    2 8 [(4, m8), (6, m8)] (R 61 60 []) (R 62 61 []))))] 59 (D [59, 61] 62))), (29, 16, [(2,
    m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10, m8), (12, m8), (14, (cp 13))], (B [(31, 2, [],
    (S 5 4 [] (S 2 8 [(4, m8), (6, m8)] (R 67 66 []) (R 68 67 [])) (S 2 8 [(4, m8), (6, m8)] (R
    82 82 []) (R 84 83 [])))), (37, 6, [(2, m8), (4, m8)], (S 5 4 [] (R 50 49 []) (R 58 58
    []))), (41, 2, [], (S 5 4 [] (R 44 43 []) (R 50 50 []))), ((42 + 1), 4, [(2, m8)], (S 5 4 []
    (D [47] 48) (S 2 8 [(4, m8), (6, m8)] (S 5 8 [(6, (cp 29))] (D [47] 48) (R 48 47 [])) (R 48
    47 []))))] 47 (D [47, 53] 54))), (31, 2, [], (B [(37, 6, [(2, m8), (4, m8)], (S 5 4 [] (R 45
    44 []) (R 51 51 []))), (41, 2, [], (S 5 4 [] (D [(42 + 1)] 44) (R 45 45 [])))] (42 + 1) (D
    [(42 + 1), 47] 48)))] 37 (D [37, 41, (42 + 1)] 44))), (19, 4, [(2, m8)], (B [(23, 4, [(2,
    (cp 7))], (B [(29, 16, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10, m8), (12, m8),
    (14, (cp 13))], (S 5 4 [] (R 103 102 []) (R 145 145 []))), (31, 2, [], (S 5 4 [] (S 0 6 [(4,
    (cp 5))] (R 83 82 []) (S 6 16 [(8, (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (R 83 82 [])
    (R 84 83 []))) (S 0 6 [(4, (cp 5))] (R 109 108 []) (S 5 6 [] (R 109 108 []) (R 110 109
    []))))), (37, 6, [(2, m8), (4, m8)], (S 5 4 [] (R 58 57 []) (R 69 69 []))), (41, 2, [], (S 5
    4 [] (R 50 49 []) (R 59 58 []))), ((42 + 1), 4, [(2, m8)], (S 5 4 [] (R 48 47 []) (R 55 54
    [])))] 47 (D [47, 53] 54))), (29, 16, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10,
    m8), (12, m8), (14, (cp 13))], (B [(31, 2, [], (S 5 4 [] (S 0 6 [(4, (cp 5))] (S 6 16 [(8,
    (cp 19)), (10, m8), (12, m8), (14, (cp 11))] (R 47 46 []) (R 47 47 [(47, w2)])) (R 48 47
    [])) (R 55 54 []))), (37, 6, [(2, m8), (4, m8)], (S 5 4 [] (D [41] 42) (R 43 42 [])))] 41 (D
    [41, (42 + 1)] 44)))] 31 (D [31, 37, 41] 42)))] 23 (D [23, 29, 31, 37] 38))), (17, 2, [], (B
    [(19, 4, [(2, m8)], (B [(23, 4, [(2, (cp 7))], (B [(29, 8, [(2, m8), (4, m8), (6, (cp 7))],
    (S 5 4 [] (R 35 34 []) (R 39 38 [])))] 31 (D [31, 37] 38)))] 29 (D [29, 31, 37] 38)))] 23 (D
    [23, 29, 31, 37] 38)))] 19 (D [19, 23, 29, 31, 37] 38)))] 13 (D [13, 17, 19, 23, 29, 31]
    32)))] 11 (D [11, 13, 17, 19, 23, 29, 31] 32)))] 7 (D [7, 11, 13, 17, 19, 23, 29, 31] 32))

private theorem coprime3Omega9Cert_ok :
    verifyCertWithCeiling
      UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM
      UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 coprime3Omega9Cert [] 3 8 = true := rfl

/-- Unconditional 9-factor lower bound for all quasiperfect numbers coprime to 3.
    Proved purely by Lean 4 kernel reduction (`rfl`) with zero custom axioms,
    zero `sorry`, and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_ge_9 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    9 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le8 : N.primeFactors.card ≤ 8 := by omega
  have h_div5 : 5 ∣ N := by
    by_contra h_ndiv5
    have h_cop15 : N.gcd 15 = 1 := by
      have h5 : Nat.Coprime 5 N := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h_ndiv5
      have h3 : Nat.Coprime N 3 := h_coprime
      exact Nat.Coprime.mul_right h3 h5.symm
    have h_ge15 := qpn_coprime_15_omega_bound h_qpn h_cop15
    unfold UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND at h_ge15
    omega
  have h_ceil := qpn_totient_bound_div_5_coprime_3 h_qpn h_coprime h_div5
  exact qpn_coprime_3_omega_bound_of_cert_with_ceiling h_qpn h_coprime
    UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM
    UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
    h_ceil 8 h_le8 16 coprime3Omega9Cert coprime3Omega9Cert_ok

end UALBF.QPN.HagisCohen

namespace UALBF.QPN.PrasadSunitha

open UALBF

/-- Proved purely by Lean 4 kernel reduction (`UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9`):
    a quasiperfect number `N` coprime to 3 has at least `DIV_5_COPRIME_3_PROOF_BOUND` (= 9)
    distinct prime factors, with zero custom axioms, zero `sorry`, and zero `native_decide`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ N.primeFactors.card :=
  UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9 h_qpn h_coprime

/-- Proved here (not assumed) via `qpn_coprime_3_omega_bound`: a quasiperfect number `N`
    divisible by 5 but coprime to 3 has at least `DIV_5_COPRIME_3_PROOF_BOUND` (= 9)
    distinct prime factors. (The hypothesis `5 ∈ N.primeFactors` is kept for interface
    compatibility but is not needed by the proof.) -/
@[ualbf_core_theorem]
theorem qpn_div_5_coprime_3_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (_h_div_5 : 5 ∈ N.primeFactors) :
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND ≤ N.primeFactors.card :=
  qpn_coprime_3_omega_bound h_qpn h_coprime

end UALBF.QPN.PrasadSunitha
