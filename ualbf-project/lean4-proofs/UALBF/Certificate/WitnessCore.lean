import UALBF.Certificate.Core

/-!
# UALBF Pure-Kernel Primality, Compositeness, and Sidecar Witness Core

Pure Lean 4 `Init` (`Nat`/`Bool`) schemas and executable boolean checkers for:
1. Recursive Pocklington and Brillhart–Lehmer–Selfridge (BLS) primality certificates.
2. Arbitrary-precision divisor and Miller–Rabin compositeness witnesses.
3. Sidecar resolution witness entries (`unresolved_candidate` and `overflow`).

This module has ZERO Mathlib imports so pure kernel `decide` remains fast,
deterministic, and auditable.
-/

namespace UALBF.Certificate

/-! ### Part 1: Pure-Init Modular Arithmetic and List Helpers -/

/-- Structurally recursive binary modular exponentiation helper.
    When `e < 2 ^ fuel`, `m > 0`, and `acc < m`, returns `(acc * b ^ e) % m`. -/
def modPowAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    cond (Nat.beq e 0) acc
      (let acc' := cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc
       let b' := Nat.mod (Nat.mul b b) m
       modPowAux m fuel b' (Nat.div e 2) acc')

/-- Pure-Init arbitrary-precision modular exponentiation `(b ^ e) % m`. -/
def modPow (b e m : Nat) : Nat :=
  cond (Nat.beq m 0) 0
    (modPowAux m (Nat.add (Nat.log2 e) 1) (Nat.mod b m) e (Nat.mod 1 m))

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

/-- Product `∏_{(p, e) ∈ fs} p ^ e`. -/
def prodPrimePows : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => Nat.mul (Nat.pow p e) (prodPrimePows rest)

/-- Check that all exponents in `fs` are `≥ 1` and bases are strictly increasing
    (guaranteeing pairwise distinct primes). -/
def factorsStrictlyIncreasing : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | prev, (p, e) :: rest =>
    cond (Nat.blt prev p)
      (cond (Nat.ble 1 e)
        (factorsStrictlyIncreasing p rest)
        false)
      false

/-- Compute `σ(z^2) = ∏_{(p, e) ∈ fs} σ(p^(2*e))` from the prime-power factorization of `z`. -/
def sigmaSquareFromFactors : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest =>
    Nat.mul (sigmaPrimePow p (Nat.mul 2 e)) (sigmaSquareFromFactors rest)

/-! ### Part 2: Primality Certificate Schema & Checker -/

/-- Machine-checkable primality certificate tree:
    - `smallPrime n`: directly checked by deterministic trial division `isPrimeBool n`.
    - `pocklington n a f r factors subCerts`: Pocklington `F^2 > n - 1` certificate.
    - `bls n a f r blsS blsR factors subCerts`: Brillhart–Lehmer–Selfridge `F^3 > n - 1` certificate. -/
inductive PrimalityCert where
  | smallPrime (n : Nat)
  | pocklington (n a f r : Nat) (factors : List (Nat × Nat)) (subCerts : List PrimalityCert)
  | bls (n a f r blsS blsR : Nat) (factors : List (Nat × Nat)) (subCerts : List PrimalityCert)
  deriving Repr, BEq, Inhabited

/-- Target integer `n` whose primality is certified by `cert`. -/
def PrimalityCert.target : PrimalityCert → Nat
  | .smallPrime n => n
  | .pocklington n _ _ _ _ _ => n
  | .bls n _ _ _ _ _ _ _ => n

/-- Check the BLS non-square condition for `s = r / (2*f)` and `rem = r % (2*f)`. -/
def checkBlsNoSquare (f blsS blsR : Nat) : Bool :=
  cond (Nat.beq blsS 0) true
    (cond (Nat.blt f blsR) true
      (cond (Nat.blt (Nat.mul blsR blsR) (Nat.mul 8 blsS)) true
        (let diff := Nat.sub (Nat.mul blsR blsR) (Nat.mul 8 blsS)
         let t := natSqrt diff
         !(Nat.beq (Nat.mul t t) diff))))

mutual
  /-- Verify a `PrimalityCert` recursively using pure `Init` arithmetic. -/
  def checkPrimalityCert : PrimalityCert → Bool
    | .smallPrime n => isPrimeBool n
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
end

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

/-! ### Part 4: Sidecar Resolution Witness Schema & Checker -/

/-- Machine-checkable witness discharging an `unresolved_candidate` sidecar record
    by providing the complete prime factorization of `z`, recursive primality certificates
    for every prime factor of `z`, and proving `σ(z^2) ≠ required_s_r`. -/
structure UnresolvedResolutionWitness where
  nL : Nat
  z : Nat
  requiredSR : Nat
  factors : List (Nat × Nat)
  primeCerts : List PrimalityCert
  computedSR : Nat
  deriving Repr, BEq, Inhabited

/-- Machine-checkable witness discharging an `overflow` sidecar record by proving
    exact `p^pow` and `σ(p^pow)` values and verifying that either the 512-bit limit
    (`≥ 2^511`) or `thresholdBound` is exceeded. -/
structure OverflowWitness where
  p : Nat
  pow : Nat
  pPow : Nat
  sigmaPPow : Nat
  thresholdBound : Nat
  deriving Repr, BEq, Inhabited

/-- Union of sidecar resolution witness entries. -/
inductive SidecarResolutionEntry where
  | unresolved (w : UnresolvedResolutionWitness)
  | overflow (w : OverflowWitness)
  deriving Repr, BEq, Inhabited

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

/-- Check an `UnresolvedResolutionWitness`. -/
def checkUnresolvedResolution (w : UnresolvedResolutionWitness) : Bool :=
  cond (Nat.blt 0 w.z)
    (cond (factorsStrictlyIncreasing 0 w.factors)
      (cond (Nat.beq (prodPrimePows w.factors) w.z)
        (cond (checkPrimeFactorCerts w.factors w.primeCerts)
          (cond (Nat.beq (sigmaSquareFromFactors w.factors) w.computedSR)
            (!(Nat.beq w.computedSR w.requiredSR))
            false)
          false)
        false)
      false)
    false

/-- 512-bit unsigned overflow threshold: `x.bits() >= 512 ↔ x ≥ 2^511`. -/
def overflowBitThreshold : Nat :=
  Nat.shiftLeft 1 511

/-- Check an `OverflowWitness`. -/
def checkOverflowWitness (w : OverflowWitness) : Bool :=
  cond (Nat.blt 1 w.p)
    (cond (Nat.ble 1 w.pow)
      (cond (Nat.beq w.pPow (Nat.pow w.p w.pow))
        (cond (Nat.beq w.sigmaPPow (sigmaPrimePow w.p w.pow))
          (cond (Nat.ble overflowBitThreshold w.pPow) true
            (cond (Nat.ble overflowBitThreshold w.sigmaPPow) true
              (Nat.blt w.thresholdBound w.pPow)))
          false)
        false)
      false)
    false

/-- Check a single sidecar resolution witness entry. -/
def checkSidecarResolution : SidecarResolutionEntry → Bool
  | .unresolved w => checkUnresolvedResolution w
  | .overflow w => checkOverflowWitness w

/-- Check a list of sidecar resolution witness entries. -/
def checkSidecarResolutionBundle : List SidecarResolutionEntry → Bool
  | [] => true
  | e :: rest =>
    cond (checkSidecarResolution e)
      (checkSidecarResolutionBundle rest)
      false

end UALBF.Certificate
