import NumberTheory.ReflectivePrimitives
/-!
# Zero-Mathlib Layer 1 Primality & Compositeness Certificates

Pure Lean 4 `Init` (`Nat`/`Bool`/`List`) schemas and executable checkers for:
1. Integer square root (`natSqrt`) and 2-adic valuation stripping (`stripTwos`).
2. Unified recursive primality certificates (`PrimalityCert`) supporting:
   - small-prime trial division (`smallPrime`, strictly `< 1026^2`),
   - single-witness Pocklington (`pocklington`, `F^2 > n - 1`),
   - single-witness Brillhart–Lehmer–Selfridge (`bls`, `F^3 > n - 1`),
   - per-factor multi-witness Pocklington (`pocklingtonMulti`),
   - per-factor multi-witness BLS (`blsMulti`).
3. Arbitrary-precision divisor and Miller–Rabin compositeness witnesses (`CompositenessWitness`).

Contains ZERO Mathlib imports and ZERO `Lean.Data.Json` imports so pure-kernel
`decide` remains fast, deterministic, and auditable.
-/

namespace NumberTheory.PrimalityCert

open NumberTheory.ReflectivePrimitives

/-! ### Part 1: Pure-Init Integer Square Root and 2-Adic Stripping -/

/-- Doubling upper bound for `⌊√n⌋`: finds `(hi, steps)` with `n < hi * hi`
    and `hi ≤ 1 + 2^steps`. -/
def sqrtUpperAux (n : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (Nat.add n 1, n)
  | fuel + 1, hi, steps =>
    cond (Nat.blt n (Nat.mul hi hi)) (hi, steps)
      (sqrtUpperAux n fuel (Nat.mul hi 2) (Nat.add steps 1))

/-- Binary-search step for computing `⌊√n⌋` on `[lo, hi)`. -/
def natSqrtStep (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    cond (Nat.ble hi (Nat.add lo 1)) lo
      (let mid := Nat.div (Nat.add lo hi) 2
       cond (Nat.ble (Nat.mul mid mid) n)
         (natSqrtStep n mid hi fuel)
         (natSqrtStep n lo mid fuel))

/-- Pure `Init` integer square root `⌊√n⌋` with `O(log n)` kernel reduction. -/
def natSqrt (n : Nat) : Nat :=
  cond (Nat.ble n 1) n
    (let p := sqrtUpperAux n 256 2 1
     natSqrtStep n 1 p.1 p.2)

/-- Factor out powers of 2 from `d`: returns `(s, d')` preserving `2^s * d = 2^s' * d'`. -/
def stripTwosAux : Nat → Nat → Nat → Nat × Nat
  | 0, s, d => (s, d)
  | fuel + 1, s, d =>
    cond (Nat.beq (Nat.mod d 2) 0)
      (stripTwosAux fuel (Nat.add s 1) (Nat.div d 2))
      (s, d)

/-- Strip factors of 2 from `n`: returns `(s, d)` with `2^s * d = n`. -/
def stripTwos (n : Nat) : Nat × Nat :=
  cond (Nat.beq n 0) (0, 0)
    (stripTwosAux (Nat.add (Nat.log2 n) 1) 0 n)

/-! ### Part 2: Unified Primality Certificate Schema & Checker -/

/-- Product `∏_{(q, e, _) ∈ fs} q ^ e` for per-factor multi-witness lists. -/
def prodPrimePowsMulti : List (Nat × Nat × Nat) → Nat
  | [] => 1
  | (q, e, _) :: rest => Nat.mul (Nat.pow q e) (prodPrimePowsMulti rest)

/-- Check the BLS non-square condition for `s = r / (2*f)` and `rem = r % (2*f)`. -/
def checkBlsNoSquare (f blsS blsR : Nat) : Bool :=
  cond (Nat.beq blsS 0) true
    (cond (Nat.blt f blsR) true
      (cond (Nat.blt (Nat.mul blsR blsR) (Nat.mul 8 blsS)) true
        (let diff := Nat.sub (Nat.mul blsR blsR) (Nat.mul 8 blsS)
         let t := natSqrt diff
         !(Nat.beq (Nat.mul t t) diff))))

/-- Machine-checkable primality certificate tree:
    - `smallPrime n`: directly checked by deterministic binary-tree trial division below `1026^2`.
    - `pocklington n a f r factors subCerts`: single-base Pocklington `F^2 > n - 1` certificate.
    - `bls n a f r blsS blsR factors subCerts`: single-base BLS `F^3 > n - 1` certificate.
    - `pocklingtonMulti n f r factors subCerts`: multi-base Pocklington certificate where each
      entry `(q, e, a_q)` in `factors` carries its own witness base `a_q`.
    - `blsMulti n f r blsS blsR factors subCerts`: multi-base BLS `F^3 > n - 1` certificate
      where each entry `(q, e, a_q)` in `factors` carries its own witness base `a_q`. -/
inductive PrimalityCert where
  | smallPrime (n : Nat)
  | pocklington (n a f r : Nat) (factors : List (Nat × Nat)) (subCerts : List PrimalityCert)
  | bls (n a f r blsS blsR : Nat) (factors : List (Nat × Nat)) (subCerts : List PrimalityCert)
  | pocklingtonMulti (n f r : Nat) (factors : List (Nat × Nat × Nat))
      (subCerts : List PrimalityCert)
  | blsMulti (n f r blsS blsR : Nat) (factors : List (Nat × Nat × Nat))
      (subCerts : List PrimalityCert)
  deriving Repr, BEq, Inhabited

/-- Target integer `n` whose primality is certified by `cert`. -/
def PrimalityCert.target : PrimalityCert → Nat
  | .smallPrime n => n
  | .pocklington n _ _ _ _ _ => n
  | .bls n _ _ _ _ _ _ _ => n
  | .pocklingtonMulti n _ _ _ _ => n
  | .blsMulti n _ _ _ _ _ _ => n

mutual
  /-- Verify a `PrimalityCert` recursively using pure `Init` arithmetic. -/
  def checkPrimalityCert : PrimalityCert → Bool
    | .smallPrime n => isPrimeSmall n
    | .pocklington n a f r factors subCerts =>
      cond (Nat.blt 1 n)
        (cond (Nat.beq (Nat.mul f r) (Nat.sub n 1))
          (cond (Nat.blt r f)
            (cond (Nat.beq (prodPrimePows factors) f)
              (cond (Nat.beq (modPow a (Nat.sub n 1) n) 1)
                (checkPocklingtonFactors n a factors subCerts)
                false)
              false)
            false)
          false)
        false
    | .bls n a f r blsS blsR factors subCerts =>
      let twoF := Nat.mul 2 f
      let fCube := Nat.mul (Nat.mul f f) f
      cond (Nat.blt 1 n)
        (cond (Nat.beq (Nat.mul f r) (Nat.sub n 1))
          (cond (Nat.beq (Nat.mod f 2) 0)
            (cond (Nat.beq (Nat.mod r 2) 1)
              (cond (Nat.blt (Nat.sub n 1) fCube)
                (cond (Nat.beq blsS (Nat.div r twoF))
                  (cond (Nat.beq blsR (Nat.mod r twoF))
                    (cond (checkBlsNoSquare f blsS blsR)
                      (cond (Nat.beq (prodPrimePows factors) f)
                        (cond (Nat.beq (modPow a (Nat.sub n 1) n) 1)
                          (checkPocklingtonFactors n a factors subCerts)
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
    | .pocklingtonMulti n f r factors subCerts =>
      cond (Nat.blt 1 n)
        (cond (Nat.beq (Nat.mul f r) (Nat.sub n 1))
          (cond (Nat.blt r f)
            (cond (Nat.beq (prodPrimePowsMulti factors) f)
              (checkPocklingtonFactorsMulti n factors subCerts)
              false)
            false)
          false)
        false
    | .blsMulti n f r blsS blsR factors subCerts =>
      let twoF := Nat.mul 2 f
      let fCube := Nat.mul (Nat.mul f f) f
      cond (Nat.blt 1 n)
        (cond (Nat.beq (Nat.mul f r) (Nat.sub n 1))
          (cond (Nat.beq (Nat.mod f 2) 0)
            (cond (Nat.beq (Nat.mod r 2) 1)
              (cond (Nat.blt (Nat.sub n 1) fCube)
                (cond (Nat.beq blsS (Nat.div r twoF))
                  (cond (Nat.beq blsR (Nat.mod r twoF))
                    (cond (checkBlsNoSquare f blsS blsR)
                      (cond (Nat.beq (prodPrimePowsMulti factors) f)
                        (checkPocklingtonFactorsMulti n factors subCerts)
                        false)
                      false)
                    false)
                  false)
                false)
              false)
            false)
          false)
        false

  /-- Verify every prime factor `(q, e)` of `F` has `e ≥ 1`, a valid recursive `PrimalityCert`
      targeting `q`, and satisfies `a^((n-1)/q) % n ≠ 1` and `gcd(a^((n-1)/q) % n - 1, n) = 1`. -/
  def checkPocklingtonFactors (n a : Nat) : List (Nat × Nat) → List PrimalityCert → Bool
    | [], [] => true
    | (q, e) :: fs, c :: cs =>
      cond (Nat.ble 1 e)
        (cond (Nat.beq c.target q)
          (cond (checkPrimalityCert c)
            (let x := modPow a (Nat.div (Nat.sub n 1) q) n
             cond (!(Nat.beq x 1))
               (cond (Nat.beq (Nat.gcd (Nat.sub x 1) n) 1)
                 (checkPocklingtonFactors n a fs cs)
                 false)
               false)
            false)
          false)
        false
    | _, _ => false

  /-- Verify every prime factor `(q, e, a)` of `F` has `e ≥ 1`, a valid recursive `PrimalityCert`
      targeting `q`, `a^(n-1) % n = 1`, `a^((n-1)/q) % n ≠ 1`, and
      `gcd(a^((n-1)/q) % n - 1, n) = 1`. -/
  def checkPocklingtonFactorsMulti (n : Nat) :
      List (Nat × Nat × Nat) → List PrimalityCert → Bool
    | [], [] => true
    | (q, e, a) :: fs, c :: cs =>
      cond (Nat.ble 1 e)
        (cond (Nat.beq c.target q)
          (cond (checkPrimalityCert c)
            (cond (Nat.beq (modPow a (Nat.sub n 1) n) 1)
              (let x := modPow a (Nat.div (Nat.sub n 1) q) n
               cond (!(Nat.beq x 1))
                 (cond (Nat.beq (Nat.gcd (Nat.sub x 1) n) 1)
                   (checkPocklingtonFactorsMulti n fs cs)
                   false)
                 false)
              false)
            false)
          false)
        false
    | _, _ => false
end

/-- Verify that each `(p, _)` in `factors` matches its paired `PrimalityCert` in `certs`. -/
def checkPrimeFactorCerts : List (Nat × Nat) → List PrimalityCert → Bool
  | [], [] => true
  | (p, _) :: fs, c :: cs =>
    cond (Nat.beq c.target p)
      (cond (checkPrimalityCert c)
        (checkPrimeFactorCerts fs cs)
        false)
      false
  | _, _ => false

/-! ### Part 2b: Certified Prime-Power Factorization (`FactorCert`) -/

/-- Certified prime-power factorization `n = ∏ (p, e) ∈ factors, p ^ e` with strictly
    increasing primes `p`, positive exponents `e ≥ 1`, and paired `PrimalityCert`s. -/
structure FactorCert where
  n : Nat
  factors : List (Nat × Nat)
  primeCerts : List PrimalityCert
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
    equals `fc.n`, and every base passes its paired `PrimalityCert`. -/
def checkFactorCert (fc : FactorCert) : Bool :=
  cond (checkStrictlyIncreasingFactors fc.factors)
    (cond (Nat.beq (prodPrimePows fc.factors) fc.n)
      (checkPrimeFactorCerts fc.factors fc.primeCerts)
      false)
    false

/-- Compute `σ(n^k) = ∏ σ(p^(k*e))` directly from the prime-power factorization of `n`. -/
def sigmaPowOfFactors (k : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => Nat.mul (sigmaPP p (Nat.mul k e)) (sigmaPowOfFactors k rest)

/-- Compute `σ(n) = ∏ σ(p^e)` directly from the prime-power factorization of `n`. -/
def sigmaOfFactors : List (Nat × Nat) → Nat :=
  sigmaPowOfFactors 1

/-- Compute `σ(m₀²) = ∏ σ(p^(2e))` directly from the prime-power factorization of `m₀`. -/
def sigmaSqOfFactors : List (Nat × Nat) → Nat :=
  sigmaPowOfFactors 2

/-- Compute Euler's totient `φ(n) = ∏ p^(e-1) * (p - 1)` directly from the prime-power
    factorization of `n` (contributing `1` for any entry with `e = 0`). -/
def totientOfFactors : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest =>
    let phiPE := cond (Nat.beq e 0) 1 (Nat.mul (Nat.pow p (Nat.sub e 1)) (Nat.sub p 1))
    Nat.mul phiPE (totientOfFactors rest)

/-- Compute the divisor count `τ(n) = |divisors(n)| = ∏ (e + 1)` directly from the
    prime-power factorization of `n`. -/
def tauOfFactors : List (Nat × Nat) → Nat
  | [] => 1
  | (_, e) :: rest => Nat.mul (Nat.add e 1) (tauOfFactors rest)

/-! ### Part 3: Arbitrary-Precision Compositeness Witness Schema & Checker -/

/-- Kind of compositeness witness refuting primality of `candidate`. -/
inductive CompositenessKind where
  | divisor
  | millerRabin
  deriving Repr, BEq, Inhabited

/-- Arbitrary-precision compositeness witness (`candidate` is composite, witnessed by `witness`). -/
structure CompositenessWitness where
  candidate : Nat
  kind : CompositenessKind
  witness : Nat
  deriving Repr, BEq, Inhabited

/-- Check that `x, x^2, ..., x^(2^(steps-1))` modulo `n` never equals `n - 1`. -/
def mrNoNeg1 (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (Nat.beq x (Nat.sub n 1)) false
      (mrNoNeg1 n steps (Nat.mod (Nat.mul x x) n))

/-- Verify an arbitrary-precision compositeness witness. -/
def checkCompositenessWitness (w : CompositenessWitness) : Bool :=
  match w.kind with
  | .divisor =>
    cond (Nat.blt 1 w.witness)
      (cond (Nat.blt w.witness w.candidate)
        (Nat.beq (Nat.mod w.candidate w.witness) 0)
        false)
      false
  | .millerRabin =>
    cond (Nat.blt 2 w.candidate)
      (cond (Nat.beq (Nat.mod w.candidate 2) 1)
        (cond (Nat.blt 1 w.witness)
          (cond (Nat.blt w.witness w.candidate)
            (let sd := stripTwos (Nat.sub w.candidate 1)
             let s := sd.1
             let d := sd.2
             let x0 := modPow w.witness d w.candidate
             cond (Nat.ble 1 s)
               (cond (!(Nat.beq x0 1))
                 (mrNoNeg1 w.candidate s x0)
                 false)
               false)
            false)
          false)
        false)
      false

end NumberTheory.PrimalityCert
