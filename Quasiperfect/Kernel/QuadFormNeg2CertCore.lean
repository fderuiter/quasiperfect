import NumberTheory.PrimalityCert
import NumberTheory.ReflectivePrimitives

/-!
# Zero-Mathlib Pure-Kernel `QuadFormNeg2Cert` Certificate Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) certificate data types and
executable verifier functions, with ZERO Mathlib imports and ZERO `Lean.Data.Json`
imports so pure-kernel `decide` and `rfl` remain fast, deterministic, and auditable.

Supports two certificate branches for exact prefix squares `m₀² ‖ n` with modulus
`D = σ(m₀²)`:

1. `mod8Obstruction`: certifies `D = σ(m₀²)` via `m0Cert : FactorCert` and exhibits
   an odd prime `q ∣ D` (with `qCert : PrimeCert`) satisfying `q % 8 ∈ {5, 7}`,
   refuting any quasiperfect number with `m₀² ‖ n`.
2. `crtLowerBound`: certifies `D = σ(m₀²)`, the complete prime-power factorization
   `dCert : FactorCert` of `D`, per-prime-power roots `s_i < q_i^e_i` satisfying
   `q_i^e_i ∣ 2 s_i² + 1`, the modular inverse `m0Inv` of `m₀` mod `D`, and the
   exact `2^ω(D)` multiplier residues solving `2(m₀ r)² + 1 ≡ 0 (mod D)`, certifying
   that every valid odd coprime multiplier residue is `≥ rMin` (with `rMin ≤ D`)
   in `O(ω(D) + 2^ω(D))` kernel steps without `O(D)` `Finset.range` reduction.
-/

namespace UALBF.Certificate.QuadFormNeg2Cert

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert

/-! ### Part 1: Primality and Prime-Power Factorization Certificates -/

/-- Recursive pure-Init primality certificate (small-prime trial division below `1026^2`,
    single- and multi-witness Pocklington/Lucas, and single- and multi-witness BLS). -/
abbrev PrimeCert := PrimalityCert

/-- Pure-Init primality certificate checker. -/
def checkPrimeCert (c : PrimeCert) : Bool :=
  checkPrimalityCert c

/-- Certified prime-power factorization `n = ∏ (p, e) ∈ factors, p ^ e` with strictly
    increasing primes `p`, positive exponents `e ≥ 1`, and paired `PrimeCert`s. -/
structure FactorCert where
  n : Nat
  factors : List (Nat × Nat)
  primeCerts : List PrimeCert
  deriving Repr, BEq, Inhabited

/-- Verify that every `(q, e)` in `fs` has `prev < q` and `1 ≤ e`, and primes are strictly
    increasing. -/
def checkStrictlyIncreasingFactorsFrom (prev : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (q, e) :: rest =>
    cond (Nat.blt prev q)
      (cond (Nat.ble 1 e)
        (checkStrictlyIncreasingFactorsFrom q rest)
        false)
      false

/-- Verify that `fs` has strictly increasing prime bases and positive exponents `e ≥ 1`. -/
def checkStrictlyIncreasingFactors : List (Nat × Nat) → Bool
  | [] => true
  | (q, e) :: rest =>
    cond (Nat.ble 1 e)
      (checkStrictlyIncreasingFactorsFrom q rest)
      false

/-- Verify a `FactorCert`: strictly increasing prime bases, positive exponents, product
    equals `fc.n`, and every base passes its paired `PrimeCert`. -/
def checkFactorCert (fc : FactorCert) : Bool :=
  cond (checkStrictlyIncreasingFactors fc.factors)
    (cond (Nat.beq (prodPrimePows fc.factors) fc.n)
      (checkPrimeFactorCerts fc.factors fc.primeCerts)
      false)
    false

/-- Compute `σ(m₀²) = ∏ σ(p^(2e))` directly from the prime-power factorization of `m₀`. -/
def sigmaSqOfFactors : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => Nat.mul (sigmaPP p (Nat.mul 2 e)) (sigmaSqOfFactors rest)

/-! ### Part 2: `QuadFormNeg2Cert` Schema & Pure-Kernel Checker -/

/-- Verify that `rs` is strictly increasing above `prev`. -/
def checkStrictlyIncreasingNatFrom (prev : Nat) : List Nat → Bool
  | [] => true
  | r :: rest =>
    cond (Nat.blt prev r)
      (checkStrictlyIncreasingNatFrom r rest)
      false

/-- Verify that `rs` is strictly increasing (hence duplicate-free). -/
def checkStrictlyIncreasingNat : List Nat → Bool
  | [] => true
  | r :: rest => checkStrictlyIncreasingNatFrom r rest

/-- Verify that each `(q, e)` in `factors` has odd `q > 2` and a paired local root
    `s < q^e` satisfying `q^e ∣ 2 * s^2 + 1`. -/
def checkLocalRoots : List (Nat × Nat) → List Nat → Bool
  | [], [] => true
  | (q, e) :: fs, s :: ss =>
    let qe := Nat.pow q e
    cond (Nat.blt 2 q)
      (cond (Nat.blt s qe)
        (cond (Nat.beq (Nat.mod (Nat.add (Nat.mul 2 (Nat.mul s s)) 1) qe) 0)
          (checkLocalRoots fs ss)
          false)
        false)
      false
  | _, _ => false

/-- Verify that every `r ∈ rs` satisfies `r < D`, `D ∣ 2 * (m0 * r)^2 + 1`, and if `r` is
    odd and coprime to `m0`, then `rMin ≤ r`. -/
def checkMultiplierResidues (m0 D rMin : Nat) : List Nat → Bool
  | [] => true
  | r :: rest =>
    let mr := Nat.mul m0 r
    let validOk :=
      cond (Nat.beq (Nat.mod r 2) 1)
        (cond (Nat.beq (Nat.gcd m0 r) 1)
          (Nat.ble rMin r)
          true)
        true
    cond (Nat.blt r D)
      (cond (Nat.beq (Nat.mod (Nat.add (Nat.mul 2 (Nat.mul mr mr)) 1) D) 0)
        (cond validOk
          (checkMultiplierResidues m0 D rMin rest)
          false)
        false)
      false

/-- Machine-checkable `ℤ[√(-2)]` norm-split certificate for an exact prefix square `m₀² ‖ n`
    with modulus `D = σ(m₀²)`. -/
inductive QuadFormNeg2Cert where
  /-- Legendre–Cattaneo mod-8 obstruction witness: `q ∣ D` is an odd prime with
      `q % 8 ∈ {5, 7}`. -/
  | mod8Obstruction
      (m0 : Nat)
      (D : Nat)
      (m0Cert : FactorCert)
      (q : Nat)
      (qCert : PrimeCert)
  /-- CRT residue-enumeration lower-bound witness: certifies `D = σ(m₀²)`, the complete
      odd prime-power factorization `dCert` of `D`, per-prime-power roots `localRoots`,
      modular inverse `m0Inv` of `m₀` mod `D`, and all `2^ω(D)` multiplier residues
      satisfying `rMin ≤ r` for every valid odd coprime residue. -/
  | crtLowerBound
      (m0 : Nat)
      (D : Nat)
      (rMin : Nat)
      (m0Cert : FactorCert)
      (dCert : FactorCert)
      (localRoots : List Nat)
      (m0Inv : Nat)
      (residues : List Nat)
  deriving Repr, BEq, Inhabited

/-- Pure-kernel executable verifier for `QuadFormNeg2Cert`. Runs in `O(ω(D) + 2^ω(D))`
    kernel steps without `O(D)` `Finset.range` evaluation. -/
def checkQuadFormNeg2Cert : QuadFormNeg2Cert → Bool
  | .mod8Obstruction m0 D m0Cert q qCert =>
    cond (Nat.beq m0Cert.n m0)
      (cond (checkFactorCert m0Cert)
        (cond (Nat.beq (sigmaSqOfFactors m0Cert.factors) D)
          (cond (Nat.beq qCert.target q)
            (cond (checkPrimeCert qCert)
              (cond (Nat.blt 2 q)
                (cond (Nat.beq (Nat.mod D q) 0)
                  (cond (Nat.beq (Nat.mod q 8) 5) true (Nat.beq (Nat.mod q 8) 7))
                  false)
                false)
              false)
            false)
          false)
        false)
      false
  | .crtLowerBound m0 D rMin m0Cert dCert localRoots m0Inv residues =>
    cond (Nat.beq m0Cert.n m0)
      (cond (checkFactorCert m0Cert)
        (cond (Nat.beq (sigmaSqOfFactors m0Cert.factors) D)
          (cond (Nat.beq dCert.n D)
            (cond (checkFactorCert dCert)
              (cond (checkLocalRoots dCert.factors localRoots)
                (cond (cond (Nat.beq D 1) true (Nat.beq (Nat.mod (Nat.mul m0 m0Inv) D) 1))
                  (cond (Nat.ble rMin D)
                    (cond (Nat.beq residues.length (Nat.pow 2 dCert.factors.length))
                      (cond (checkStrictlyIncreasingNat residues)
                        (checkMultiplierResidues m0 D rMin residues)
                        false)
                      false)
                    false)
                  false)
                false)
              false)
            false)
          false)
        false)
      false

end UALBF.Certificate.QuadFormNeg2Cert
