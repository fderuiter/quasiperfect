/-!
# Pure-Kernel Multiplicative-Order Valuation Floor Verifier Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) certificate data types,
executable verifier functions, and the 70-prime improved valuation floor table
for `bounds_manifest.json`, with ZERO Mathlib imports.

All hot-path functions use direct `Nat` primitives (`Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.blt`,
`Nat.shiftLeft`, `Nat.gcd`, `Nat.log2`) and `cond` for fast, deterministic
pure-kernel reduction via `decide` / `rfl`.
-/

namespace UALBF.QPN.ValuationOrder

/-! ### Part 1: Pure-Kernel Trial Division, Modular Exponentiation, and Pocklington Primality -/

/-- Upper threshold below which binary-tree trial division is used (`1026^2 = 1_052_676`). -/
def TRIAL_DIV_THRESHOLD : Nat :=
  Nat.mul 1026 1026

/-- Binary-tree divisor check verifying no `x ∈ [d, d + 2^k)` with `x * x ≤ n`
    divides `n`. -/
def noDivRange (n : Nat) : Nat → Nat → Bool
  | 0, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (!(Nat.beq (Nat.mod n d) 0))
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (noDivRange n k d)
        (noDivRange n k (Nat.add d (Nat.shiftLeft 1 k)))
        false)

/-- Fast binary-tree trial-division primality check for `n < 1026^2`. -/
def isPrimeSmall (n : Nat) : Bool :=
  cond (Nat.blt n 2) false
    (cond (Nat.blt n TRIAL_DIV_THRESHOLD)
      (noDivRange n 10 2)
      false)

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

/-- Product `∏_{(q, e) ∈ fs} q ^ e`. -/
def prodPrimePows : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: rest => Nat.mul (Nat.pow q e) (prodPrimePows rest)

/-- Machine-checkable primality certificate:
    - `smallPrime n`: checked by deterministic binary-tree trial division (`n < 1026^2`).
    - `pocklington n a f r factors subCerts`: Pocklington `F^2 > n - 1` certificate. -/
inductive PrimalityCert where
  | smallPrime (n : Nat)
  | pocklington (n a f r : Nat) (factors : List (Nat × Nat)) (subCerts : List PrimalityCert)
  deriving Repr, BEq

/-- Target integer `n` whose primality is certified by `cert`. -/
def PrimalityCert.target : PrimalityCert → Nat
  | .smallPrime n => n
  | .pocklington n _ _ _ _ _ => n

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

/-! ### Part 2: Multiplicative-Order Valuation Floor Witness Checker -/

/-- Witness ruling out `v_p(N) = v` via a prime `q ≡ 5` or `7 (mod 8)` dividing `σ(p^v)`. -/
structure ExpWitness where
  v : Nat
  q : Nat
  qCert : PrimalityCert
  deriving Repr, BEq

/-- Verify that `w.q` is a certified prime with `w.q % 8 ∈ {5, 7}` dividing `σ(p^w.v)`. -/
def checkExpWitness (p : Nat) (w : ExpWitness) : Bool :=
  cond (Nat.beq w.qCert.target w.q)
    (cond (checkPrimalityCert w.qCert)
      (cond (Nat.beq (Nat.mod w.q 8) 5 || Nat.beq (Nat.mod w.q 8) 7)
        (cond (Nat.beq (Nat.mod (Nat.sub p 1) w.q) 0)
          (Nat.beq (Nat.mod (Nat.add w.v 1) w.q) 0)
          (Nat.beq (modPow p (Nat.add w.v 1) w.q) 1))
        false)
      false)
    false

/-- Cattaneo (1951) modulo-8 admissibility predicate for even exponent `v` of odd prime `p`. -/
def allowedMod8 (p v : Nat) : Bool :=
  cond (Nat.beq (Nat.mod p 8) 1)
    (Nat.beq (Nat.mod v 8) 0 || Nat.beq (Nat.mod v 8) 2)
    (cond (Nat.beq (Nat.mod p 8) 3)
      (Nat.beq (Nat.mod v 4) 0)
      (cond (Nat.beq (Nat.mod p 8) 5)
        (Nat.beq (Nat.mod v 8) 0 || Nat.beq (Nat.mod v 8) 6)
        true))

/-- Walk even exponents `v, v + 2, ..., v + 2 * (steps - 1)`, checking a witness for every
    mod-8-admissible exponent. -/
def checkWitnessesLoop (p : Nat) : Nat → Nat → List ExpWitness → Bool
  | 0, _, ws => ws.isEmpty
  | steps + 1, v, ws =>
    cond (allowedMod8 p v)
      (match ws with
       | [] => false
       | w :: rest =>
         cond (Nat.beq w.v v)
           (cond (checkExpWitness p w)
             (checkWitnessesLoop p steps (Nat.add v 2) rest)
             false)
           false)
      (checkWitnessesLoop p steps (Nat.add v 2) ws)

/-- Certified unconditional valuation floor entry `v_p(N) ≥ floor` for odd prime `p`. -/
structure PrimeFloorEntry where
  p : Nat
  floor : Nat
  witnesses : List ExpWitness
  deriving Repr, BEq

/-- Verify a single `PrimeFloorEntry`: `p` is an odd prime `< 1026^2`, `floor ≥ 2` is even,
    and every mod-8-admissible even exponent `2 ≤ v < floor` is ruled out by a certified witness. -/
def checkPrimeFloor (e : PrimeFloorEntry) : Bool :=
  cond (isPrimeSmall e.p)
    (cond (Nat.beq (Nat.mod e.p 2) 1)
      (cond (Nat.ble 2 e.floor)
        (cond (Nat.beq (Nat.mod e.floor 2) 0)
          (checkWitnessesLoop e.p (Nat.div (Nat.sub e.floor 2) 2) 2 e.witnesses)
          false)
        false)
      false)
    false

/-- Verify every entry in a prime valuation floor table. -/
def checkFloorTable : List PrimeFloorEntry → Bool
  | [] => true
  | e :: rest =>
    cond (checkPrimeFloor e) (checkFloorTable rest) false

/-- Pure-Init lookup verifying that `(p, floor)` appears in a floor table. -/
def hasFloor (p floor : Nat) : List PrimeFloorEntry → Bool
  | [] => false
  | e :: rest =>
    cond (Nat.beq e.p p && Nat.beq e.floor floor) true (hasFloor p floor rest)

/-! ### Part 3: Certified 70-Prime Improved Valuation Floor Table (`bounds_manifest.json`) -/

/-- All 70 improved unconditional valuation floors among the 128 odd primes in
    `bounds_manifest.json` (`3` through `727`), strictly tightening the Cattaneo mod-8 baseline
    via multiplicative-order witnesses `q ≡ 5, 7 (mod 8)` with trial-division or Pocklington
    primality certificates. -/
def improvedPrimeFloorTable : List PrimeFloorEntry := [
  ⟨11, 16, [⟨4, 5, .smallPrime 5⟩, ⟨8, 7, .smallPrime 7⟩, ⟨12, 1093, .smallPrime 1093⟩]⟩,
  ⟨19, 16, [⟨4, 151, .smallPrime 151⟩, ⟨8, 127, .smallPrime 127⟩, ⟨12, 599, .smallPrime 599⟩]⟩,
  ⟨23, 4, [⟨2, 7, .smallPrime 7⟩]⟩,
  ⟨29, 22, [
    ⟨6, 7, .smallPrime 7⟩,
    ⟨8, 13, .smallPrime 13⟩,
    ⟨14, 13, .smallPrime 13⟩,
    ⟨16, 3911, .smallPrime 3911⟩
  ]⟩,
  ⟨37, 30, [
    ⟨6, 71, .smallPrime 71⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨14, 7, .smallPrime 7⟩,
    ⟨16, 613, .smallPrime 613⟩,
    ⟨22, 47, .smallPrime 47⟩,
    ⟨24, 4271, .smallPrime 4271⟩
  ]⟩,
  ⟨47, 6, [⟨2, 37, .smallPrime 37⟩, ⟨4, 31, .smallPrime 31⟩]⟩,
  ⟨53, 30, [
    ⟨6, 29, .smallPrime 29⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨14, 7, .smallPrime 7⟩,
    ⟨16, 647, .smallPrime 647⟩,
    ⟨22, 47, .smallPrime 47⟩,
    ⟨24, 5581, .smallPrime 5581⟩
  ]⟩,
  ⟨59, 12, [⟨4, 151, .smallPrime 151⟩, ⟨8, 3541, .smallPrime 3541⟩]⟩,
  ⟨79, 4, [⟨2, 7, .smallPrime 7⟩]⟩,
  ⟨101, 30, [
    ⟨6, 71, .smallPrime 71⟩,
    ⟨8, 10303, .smallPrime 10303⟩,
    ⟨14, 5, .smallPrime 5⟩,
    ⟨16, 239, .smallPrime 239⟩,
    ⟨22, 47, .smallPrime 47⟩,
    ⟨24, 5, .smallPrime 5⟩
  ]⟩,
  ⟨113, 10, [⟨2, 13, .smallPrime 13⟩, ⟨8, 13, .smallPrime 13⟩]⟩,
  ⟨131, 16, [⟨4, 5, .smallPrime 5⟩, ⟨8, 17293, .smallPrime 17293⟩, ⟨12, 13, .smallPrime 13⟩]⟩,
  ⟨137, 10, [⟨2, 7, .smallPrime 7⟩, ⟨8, 7, .smallPrime 7⟩]⟩,
  ⟨151, 6, [⟨2, 7, .smallPrime 7⟩, ⟨4, 5, .smallPrime 5⟩]⟩,
  ⟨157, 16, [⟨6, 12503, .smallPrime 12503⟩, ⟨8, 8269, .smallPrime 8269⟩, ⟨14, 8269, .smallPrime 8269⟩]⟩,
  ⟨163, 12, [⟨4, 31, .smallPrime 31⟩, ⟨8, 7, .smallPrime 7⟩]⟩,
  ⟨173, 16, [
    ⟨6, 3144079, .pocklington 3144079 2 24953 126 [(24953, 1)] [.smallPrime 24953]⟩,
    ⟨8, 30103, .smallPrime 30103⟩,
    ⟨14, 30103, .smallPrime 30103⟩
  ]⟩,
  ⟨181, 16, [⟨6, 29, .smallPrime 29⟩, ⟨8, 79, .smallPrime 79⟩, ⟨14, 5, .smallPrime 5⟩]⟩,
  ⟨191, 12, [
    ⟨2, 7, .smallPrime 7⟩,
    ⟨4, 5, .smallPrime 5⟩,
    ⟨6, 127, .smallPrime 127⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨10, 34179328063, .pocklington 34179328063 2 3672827 9306 [(3672827, 1)] [.pocklington 3672827 2 1836413 2 [(1836413, 1)] [.pocklington 1836413 2 19961 92 [(19961, 1)] [.smallPrime 19961]]]⟩
  ]⟩,
  ⟨193, 16, [⟨2, 7, .smallPrime 7⟩, ⟨8, 7, .smallPrime 7⟩, ⟨10, 23, .smallPrime 23⟩]⟩,
  ⟨197, 30, [
    ⟨6, 7, .smallPrime 7⟩,
    ⟨8, 2053, .smallPrime 2053⟩,
    ⟨14, 2053, .smallPrime 2053⟩,
    ⟨16, 613, .smallPrime 613⟩,
    ⟨22, 47, .smallPrime 47⟩,
    ⟨24, 661, .smallPrime 661⟩
  ]⟩,
  ⟨211, 36, [
    ⟨4, 5, .smallPrime 5⟩,
    ⟨8, 13, .smallPrime 13⟩,
    ⟨12, 37181, .smallPrime 37181⟩,
    ⟨16, 239, .smallPrime 239⟩,
    ⟨20, 7, .smallPrime 7⟩,
    ⟨24, 5, .smallPrime 5⟩,
    ⟨28, 74953823981, .pocklington 74953823981 2 18461533 4060 [(449, 1), (41117, 1)] [.smallPrime 449, .smallPrime 41117]⟩,
    ⟨32, 13, .smallPrime 13⟩
  ]⟩,
  ⟨233, 16, [⟨2, 7, .smallPrime 7⟩, ⟨8, 7, .smallPrime 7⟩, ⟨10, 23, .smallPrime 23⟩]⟩,
  ⟨251, 12, [⟨4, 5, .smallPrime 5⟩, ⟨8, 1471, .smallPrime 1471⟩]⟩,
  ⟨257, 16, [⟨2, 61, .smallPrime 61⟩, ⟨8, 61, .smallPrime 61⟩, ⟨10, 23, .smallPrime 23⟩]⟩,
  ⟨263, 4, [⟨2, 7, .smallPrime 7⟩]⟩,
  ⟨269, 16, [⟨6, 631, .smallPrime 631⟩, ⟨8, 13, .smallPrime 13⟩, ⟨14, 13, .smallPrime 13⟩]⟩,
  ⟨277, 16, [⟨6, 29, .smallPrime 29⟩, ⟨8, 7, .smallPrime 7⟩, ⟨14, 7, .smallPrime 7⟩]⟩,
  ⟨281, 10, [⟨2, 109, .smallPrime 109⟩, ⟨8, 109, .smallPrime 109⟩]⟩,
  ⟨283, 28, [
    ⟨4, 31, .smallPrime 31⟩,
    ⟨8, 367, .smallPrime 367⟩,
    ⟨12, 79, .smallPrime 79⟩,
    ⟨16, 2381, .smallPrime 2381⟩,
    ⟨20, 367, .smallPrime 367⟩,
    ⟨24, 31, .smallPrime 31⟩
  ]⟩,
  ⟨307, 28, [
    ⟨4, 1621, .smallPrime 1621⟩,
    ⟨8, 733, .smallPrime 733⟩,
    ⟨12, 53, .smallPrime 53⟩,
    ⟨16, 16661, .smallPrime 16661⟩,
    ⟨20, 733, .smallPrime 733⟩,
    ⟨24, 1621, .smallPrime 1621⟩
  ]⟩,
  ⟨313, 16, [⟨2, 181, .smallPrime 181⟩, ⟨8, 181, .smallPrime 181⟩, ⟨10, 199, .smallPrime 199⟩]⟩,
  ⟨331, 28, [
    ⟨4, 5, .smallPrime 5⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨12, 53, .smallPrime 53⟩,
    ⟨16, 7580566663, .pocklington 7580566663 2 1109243 6834 [(1109243, 1)] [.pocklington 1109243 2 17891 62 [(17891, 1)] [.smallPrime 17891]]⟩,
    ⟨20, 7, .smallPrime 7⟩,
    ⟨24, 5, .smallPrime 5⟩
  ]⟩,
  ⟨347, 16, [⟨4, 311, .smallPrime 311⟩, ⟨8, 7, .smallPrime 7⟩, ⟨12, 3797, .smallPrime 3797⟩]⟩,
  ⟨359, 4, [⟨2, 7, .smallPrime 7⟩]⟩,
  ⟨367, 4, [⟨2, 13, .smallPrime 13⟩]⟩,
  ⟨373, 22, [
    ⟨6, 29, .smallPrime 29⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨14, 7, .smallPrime 7⟩,
    ⟨16, 103, .smallPrime 103⟩
  ]⟩,
  ⟨389, 16, [⟨6, 127, .smallPrime 127⟩, ⟨8, 7, .smallPrime 7⟩, ⟨14, 7, .smallPrime 7⟩]⟩,
  ⟨397, 30, [
    ⟨6, 29, .smallPrime 29⟩,
    ⟨8, 31, .smallPrime 31⟩,
    ⟨14, 31, .smallPrime 31⟩,
    ⟨16, 55718734439, .pocklington 55718734439 2 16225607 3434 [(313, 1), (51839, 1)] [.smallPrime 313, .smallPrime 51839]⟩,
    ⟨22, 47, .smallPrime 47⟩,
    ⟨24, 24903325661, .pocklington 24903325661 2 6257117 3980 [(397, 1), (15761, 1)] [.smallPrime 397, .smallPrime 15761]⟩
  ]⟩,
  ⟨401, 10, [⟨2, 7, .smallPrime 7⟩, ⟨8, 7, .smallPrime 7⟩]⟩,
  ⟨419, 12, [⟨4, 31, .smallPrime 31⟩, ⟨8, 13, .smallPrime 13⟩]⟩,
  ⟨421, 40, [
    ⟨6, 7, .smallPrime 7⟩,
    ⟨8, 59221, .smallPrime 59221⟩,
    ⟨14, 5, .smallPrime 5⟩,
    ⟨16, 103, .smallPrime 103⟩,
    ⟨22, 1151, .smallPrime 1151⟩,
    ⟨24, 5, .smallPrime 5⟩,
    ⟨30, 171045911, .pocklington 171045911 2 78823 2170 [(78823, 1)] [.smallPrime 78823]⟩,
    ⟨32, 59221, .smallPrime 59221⟩,
    ⟨38, 59221, .smallPrime 59221⟩
  ]⟩,
  ⟨431, 16, [
    ⟨2, 7, .smallPrime 7⟩,
    ⟨4, 5, .smallPrime 5⟩,
    ⟨6, 29, .smallPrime 29⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨10, 87653303, .pocklington 87653303 2 3984241 22 [(1129, 1), (3529, 1)] [.smallPrime 1129, .smallPrime 3529]⟩,
    ⟨12, 2029, .smallPrime 2029⟩,
    ⟨14, 5, .smallPrime 5⟩
  ]⟩,
  ⟨433, 10, [⟨2, 37, .smallPrime 37⟩, ⟨8, 37, .smallPrime 37⟩]⟩,
  ⟨439, 4, [⟨2, 31, .smallPrime 31⟩]⟩,
  ⟨457, 16, [⟨2, 7, .smallPrime 7⟩, ⟨8, 7, .smallPrime 7⟩, ⟨10, 661, .smallPrime 661⟩]⟩,
  ⟨467, 36, [
    ⟨4, 31, .smallPrime 31⟩,
    ⟨8, 11503, .smallPrime 11503⟩,
    ⟨12, 157, .smallPrime 157⟩,
    ⟨16, 50287, .smallPrime 50287⟩,
    ⟨20, 11503, .smallPrime 11503⟩,
    ⟨24, 31, .smallPrime 31⟩,
    ⟨28, 349, .smallPrime 349⟩,
    ⟨32, 11503, .smallPrime 11503⟩
  ]⟩,
  ⟨487, 16, [
    ⟨2, 7, .smallPrime 7⟩,
    ⟨4, 181, .smallPrime 181⟩,
    ⟨6, 29, .smallPrime 29⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨10, 23, .smallPrime 23⟩,
    ⟨12, 53, .smallPrime 53⟩,
    ⟨14, 7, .smallPrime 7⟩
  ]⟩,
  ⟨491, 40, [
    ⟨4, 5, .smallPrime 5⟩,
    ⟨8, 37, .smallPrime 37⟩,
    ⟨12, 911, .smallPrime 911⟩,
    ⟨16, 103, .smallPrime 103⟩,
    ⟨20, 7, .smallPrime 7⟩,
    ⟨24, 5, .smallPrime 5⟩,
    ⟨28, 19141, .smallPrime 19141⟩,
    ⟨32, 37, .smallPrime 37⟩,
    ⟨36, 54983, .smallPrime 54983⟩
  ]⟩,
  ⟨499, 12, [⟨4, 101, .smallPrime 101⟩, ⟨8, 7, .smallPrime 7⟩]⟩,
  ⟨503, 4, [⟨2, 13, .smallPrime 13⟩]⟩,
  ⟨509, 30, [
    ⟨6, 29, .smallPrime 29⟩,
    ⟨8, 6037, .smallPrime 6037⟩,
    ⟨14, 6037, .smallPrime 6037⟩,
    ⟨16, 17239, .smallPrime 17239⟩,
    ⟨22, 375009343, .pocklington 375009343 2 2717459 138 [(1579, 1), (1721, 1)] [.smallPrime 1579, .smallPrime 1721]⟩,
    ⟨24, 6114099671, .pocklington 6114099671 2 1196497 5110 [(157, 1), (7621, 1)] [.smallPrime 157, .smallPrime 7621]⟩
  ]⟩,
  ⟨521, 10, [⟨2, 31, .smallPrime 31⟩, ⟨8, 31, .smallPrime 31⟩]⟩,
  ⟨547, 40, [
    ⟨4, 431, .smallPrime 431⟩,
    ⟨8, 613, .smallPrime 613⟩,
    ⟨12, 13, .smallPrime 13⟩,
    ⟨16, 52837, .smallPrime 52837⟩,
    ⟨20, 7, .smallPrime 7⟩,
    ⟨24, 431, .smallPrime 431⟩,
    ⟨28, 2437, .smallPrime 2437⟩,
    ⟨32, 613, .smallPrime 613⟩,
    ⟨36, 109707531023, .pocklington 109707531023 2 4736531 23162 [(4736531, 1)] [.pocklington 4736531 2 473653 10 [(311, 1), (1523, 1)] [.smallPrime 311, .smallPrime 1523]]⟩
  ]⟩,
  ⟨569, 10, [⟨2, 7, .smallPrime 7⟩, ⟨8, 7, .smallPrime 7⟩]⟩,
  ⟨571, 16, [⟨4, 5, .smallPrime 5⟩, ⟨8, 7, .smallPrime 7⟩, ⟨12, 79, .smallPrime 79⟩]⟩,
  ⟨599, 6, [⟨2, 7, .smallPrime 7⟩, ⟨4, 2221, .smallPrime 2221⟩]⟩,
  ⟨601, 18, [
    ⟨2, 13, .smallPrime 13⟩,
    ⟨8, 13, .smallPrime 13⟩,
    ⟨10, 23, .smallPrime 23⟩,
    ⟨16, 2585910053, .pocklington 2585910053 2 3457099 748 [(1319, 1), (2621, 1)] [.smallPrime 1319, .smallPrime 2621]⟩
  ]⟩,
  ⟨607, 18, [
    ⟨2, 13, .smallPrime 13⟩,
    ⟨4, 61, .smallPrime 61⟩,
    ⟨6, 54517, .smallPrime 54517⟩,
    ⟨8, 13, .smallPrime 13⟩,
    ⟨10, 23, .smallPrime 23⟩,
    ⟨12, 53, .smallPrime 53⟩,
    ⟨14, 13, .smallPrime 13⟩,
    ⟨16, 647, .smallPrime 647⟩
  ]⟩,
  ⟨613, 30, [
    ⟨6, 71, .smallPrime 71⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨14, 7, .smallPrime 7⟩,
    ⟨16, 72504389, .pocklington 72504389 2 96931 748 [(96931, 1)] [.smallPrime 96931]⟩,
    ⟨22, 47, .smallPrime 47⟩,
    ⟨24, 53551, .smallPrime 53551⟩
  ]⟩,
  ⟨619, 28, [
    ⟨4, 61, .smallPrime 61⟩,
    ⟨8, 6733, .smallPrime 6733⟩,
    ⟨12, 53, .smallPrime 53⟩,
    ⟨16, 534311, .smallPrime 534311⟩,
    ⟨20, 6733, .smallPrime 6733⟩,
    ⟨24, 61, .smallPrime 61⟩
  ]⟩,
  ⟨641, 18, [
    ⟨2, 7, .smallPrime 7⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨10, 28909, .smallPrime 28909⟩,
    ⟨16, 103, .smallPrime 103⟩
  ]⟩,
  ⟨653, 16, [⟨6, 21757, .smallPrime 21757⟩, ⟨8, 7, .smallPrime 7⟩, ⟨14, 7, .smallPrime 7⟩]⟩,
  ⟨659, 12, [⟨4, 31, .smallPrime 31⟩, ⟨8, 13, .smallPrime 13⟩]⟩,
  ⟨661, 16, [⟨6, 29, .smallPrime 29⟩, ⟨8, 145861, .smallPrime 145861⟩, ⟨14, 5, .smallPrime 5⟩]⟩,
  ⟨683, 28, [
    ⟨4, 1151, .smallPrime 1151⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨12, 53, .smallPrime 53⟩,
    ⟨16, 15572749, .pocklington 15572749 2 76337 204 [(23, 1), (3319, 1)] [.smallPrime 23, .smallPrime 3319]⟩,
    ⟨20, 7, .smallPrime 7⟩,
    ⟨24, 1151, .smallPrime 1151⟩
  ]⟩,
  ⟨691, 12, [⟨4, 5, .smallPrime 5⟩, ⟨8, 8389, .smallPrime 8389⟩]⟩,
  ⟨701, 16, [⟨6, 7, .smallPrime 7⟩, ⟨8, 492103, .smallPrime 492103⟩, ⟨14, 5, .smallPrime 5⟩]⟩,
  ⟨709, 16, [
    ⟨6, 8407757, .pocklington 8407757 2 300277 28 [(300277, 1)] [.smallPrime 300277]⟩,
    ⟨8, 7, .smallPrime 7⟩,
    ⟨14, 7, .smallPrime 7⟩
  ]⟩,
  ⟨719, 4, [⟨2, 487, .smallPrime 487⟩]⟩
]

end UALBF.QPN.ValuationOrder
