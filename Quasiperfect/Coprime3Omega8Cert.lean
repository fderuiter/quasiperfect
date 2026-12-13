import Quasiperfect.Kernel.HagisCohenVerifier
/-!
# Pure-Kernel 8-Factor Bound for Quasiperfect Numbers Coprime to 3

Proves unconditionally that every quasiperfect number `N` with `gcd(N, 3) = 1`
has at least `8` distinct prime factors (`8 ≤ N.primeFactors.card`), purely by
Lean 4 kernel reduction (`rfl`) with zero axioms, zero `sorry`, and zero
`native_decide`.

For `3 ∤ N` and `ω(N) ≤ 7`, every prime factor satisfies `p ≥ 5`. Any set of
at most 7 primes missing one of `{5, 7, 11, 13, 17, 19}` has Euler product
`< 2` (closed by `Cert.deficient`), leaving only the four 7-prime stems
`{5, 7, 11, 13, 17, 19, p₇}` with `p₇ ∈ {23, 29, 31, 37}`. The first three
are immediately abundant under mod-8 exponent lower bounds; the fourth
(`p₇ = 37`) closes via `Cert.multilinearResolve`, lifting `v₇(N) ≥ 4` using
`19 ∣ σ(7²) = 57` (`ExpWitness.coprime 19`).
-/

namespace UALBF.QPN.HagisCohen

private abbrev A := Cert.abundant
private abbrev D := Cert.deficient
private abbrev B := Cert.branchNext
private abbrev M := Cert.multilinearResolve
private abbrev m8 := ExpWitness.mod8
private abbrev cp := ExpWitness.coprime

/-- Pure-kernel certificate refuting `gcd(N, 3) = 1 ∧ ω(N) ≤ 7`. -/
private def coprime3Omega8Cert : Cert :=
  B [(5, 6, [(2, m8), (4, m8)],
    B [(7, 2, [],
      B [(11, 4, [(2, m8)],
        B [(13, 6, [(2, m8), (4, m8)],
          B [(17, 2, [],
            B [(19, 4, [(2, m8)],
              B [(23, 2, [], A),
                 (29, 6, [(2, m8), (4, m8)], A),
                 (31, 2, [], A),
                 (37, 6, [(2, m8), (4, m8)], M [(5, 4, [(2, cp 19)])])]
                41 (D [41] 42))]
              23 (D [23, 29] 31))]
            19 (D [19, 23, 29] 31))]
          17 (D [17, 19, 23, 29] 31))]
        13 (D [13, 17, 19, 23, 29] 31))]
      11 (D [11, 13, 17, 19, 23, 29] 31))]
    7 (D [7, 11, 13, 17, 19, 23, 29] 31)

private theorem coprime3Omega8Cert_ok :
    verifyCert 10 coprime3Omega8Cert [] 3 7 = true := rfl

/-- Unconditional 8-factor lower bound for all quasiperfect numbers coprime to 3.
    Proved purely by Lean 4 kernel reduction (`rfl`) with zero axioms,
    zero `sorry`, and zero `native_decide`. -/
theorem qpn_coprime_3_omega_ge_8 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    8 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le7 : N.primeFactors.card ≤ 7 := by omega
  exact qpn_coprime_3_omega_bound_of_cert h_qpn h_coprime 7 h_le7 10
    coprime3Omega8Cert coprime3Omega8Cert_ok

end UALBF.QPN.HagisCohen
