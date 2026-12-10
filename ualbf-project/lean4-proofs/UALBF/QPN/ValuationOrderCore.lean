/-!
# Pure-Kernel Reflective Checker Core for Prime Valuation Floor Tables

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) certificate data types
and executable verifier functions, with ZERO Mathlib imports.

Modeled on `UALBF/QPN/Div3Omega8Core.lean`:
- All hot-path functions use direct `Nat` primitives and structural recursion
  for fast, deterministic kernel reduction via `decide`.
- Supports trial-division primality checks for small primes (`q < 1026^2`) and
  recursive Pocklington primality certificates (`lemma_pocklington_certificate`)
  for large prime witnesses (such as 10- and 11-digit witnesses).
- Supports both Cattaneo mod-8 exponent exclusions and prime divisor witnesses
  `q ∣ σ(p^v)` with `q ≡ 5` or `7 (mod 8)`.
-/

namespace UALBF.QPN.ValuationOrder

/-! ### Part 1: Pure-Kernel Trial Division and Binary Modular Exponentiation -/

def noDivRange (n : Nat) : Nat → Nat → Bool
  | 0, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (!(Nat.beq (Nat.mod n d) 0))
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (noDivRange n k d)
        (noDivRange n k (Nat.add d (Nat.shiftLeft 1 k)))
        false)

def isPrimeTrial (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.blt q (Nat.mul 1026 1026))
        (noDivRange q 10 2)
        false))

def modPowAux (base exp m acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 =>
    cond (Nat.beq exp 0) acc
      (let acc' := cond (Nat.beq (Nat.mod exp 2) 1) (Nat.mod (Nat.mul acc base) m) acc
       modPowAux (Nat.mod (Nat.mul base base) m) (Nat.div exp 2) m acc' fuel)

def modPow (base exp m : Nat) : Nat :=
  cond (Nat.beq m 1) 0 (modPowAux (Nat.mod base m) exp m 1 64)

/-! ### Part 2: Recursive Primality Certificates (Trial Division + Pocklington) -/

inductive PrimeCert where
  | trialDiv : PrimeCert
  | pocklington (a f r : Nat) (factors : List (Nat × Nat × PrimeCert)) : PrimeCert

def prodPow : List (Nat × Nat × PrimeCert) → Nat
  | [] => 1
  | (s, e, _) :: rest => Nat.mul (Nat.pow s e) (prodPow rest)

mutual
def checkPrimeCert (q : Nat) : PrimeCert → Bool
  | .trialDiv => isPrimeTrial q
  | .pocklington a f r factors =>
    cond (Nat.blt 1 q)
      (cond (Nat.blt (Nat.sub q 1) (Nat.shiftLeft 1 64))
        (cond (Nat.beq (Nat.sub q 1) (Nat.mul f r))
          (cond (Nat.blt r f)
            (cond (Nat.beq (modPow a (Nat.sub q 1) q) 1)
              (cond (Nat.beq (prodPow factors) f)
                (checkPocklingtonFactors q a factors)
                false)
              false)
            false)
          false)
        false)
      false

def checkPocklingtonFactors (q a : Nat) : List (Nat × Nat × PrimeCert) → Bool
  | [] => true
  | (s, _e, cert) :: rest =>
    cond (checkPrimeCert s cert)
      (let exp := Nat.div (Nat.sub q 1) s
       let v := modPow a exp q
       cond (Nat.blt exp (Nat.shiftLeft 1 64))
         (cond (!(Nat.beq v 1))
           (cond (Nat.beq (Nat.gcd (Nat.sub v 1) q) 1)
             (checkPocklingtonFactors q a rest)
             false)
           false)
         false)
      false
end

/-! ### Part 3: Exponent Obstruction Witnesses and Floor Table Checker -/

inductive ExpWitness where
  | cattaneoMod8 : ExpWitness
  | primeDiv (q : Nat) (cert : PrimeCert) : ExpWitness

def checkCattaneoMod8 (p v : Nat) : Bool :=
  let r := Nat.mod p 8
  cond (Nat.beq r 1)
    (!(Nat.beq (Nat.mod v 8) 0) && !(Nat.beq (Nat.mod v 8) 2))
    (cond (Nat.beq r 3)
      (!(Nat.beq (Nat.mod v 4) 0))
      (cond (Nat.beq r 5)
        (!(Nat.beq (Nat.mod v 8) 0) && !(Nat.beq (Nat.mod v 8) 6))
        false))

def checkExpWitness (p v : Nat) : ExpWitness → Bool
  | .cattaneoMod8 => checkCattaneoMod8 p v
  | .primeDiv q cert =>
    cond (checkPrimeCert q cert)
      (cond (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7)
        (cond (Nat.beq (Nat.mod (Nat.sub p 1) q) 0)
          (Nat.beq (Nat.mod (Nat.add v 1) q) 0)
          (cond (Nat.blt (Nat.add v 1) (Nat.shiftLeft 1 64))
            (Nat.beq (modPow p (Nat.add v 1) q) 1)
            false))
        false)
      false

structure FloorEntry where
  p : Nat
  floor : Nat
  witnesses : List ExpWitness

def checkWitnessList (p v floor : Nat) : List ExpWitness → Bool
  | [] => Nat.beq v floor
  | w :: ws =>
    cond (checkExpWitness p v w)
      (checkWitnessList p (Nat.add v 2) floor ws)
      false

def checkFloorEntry (e : FloorEntry) : Bool :=
  checkWitnessList e.p 2 e.floor e.witnesses

def checkFloorTable : List FloorEntry → Bool
  | [] => true
  | e :: es => cond (checkFloorEntry e) (checkFloorTable es) false

end UALBF.QPN.ValuationOrder
