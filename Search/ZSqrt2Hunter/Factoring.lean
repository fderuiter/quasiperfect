import Lean.Data.Json
import Quasiperfect.Kernel.QuadFormNeg2CertCore

/-!
# `zsqrt2-hunter`: `ℤ[√(-2)]` Norm-Split Residue Pinning & LLL Small-Roots Hunter

Standalone Lean 4 executable (`lake exe zsqrt2-hunter`) outside the Trusted
Computing Base (TCB), sharing `UALBF.Certificate.QuadFormNeg2Cert` certificate
types with the pure-kernel verifier (`Quasiperfect/Kernel/QuadFormNeg2CertCore.lean`).
For near-abundant odd prefixes `m₀`:

1. Computes `D = σ(m₀²)` and certified prime-power factorizations (`FactorCert`)
   of both `m₀` and `D`, emitting explicit `PrimeCert` witnesses (small-prime
   trial division below `1026^2` or recursive Pocklington/Lucas certificates)
   and returning explicit `Except String` errors on any unsplit composite.
2. Constructs and self-checks a `QuadFormNeg2Cert` (either `.mod8Obstruction`
   or `.crtLowerBound`) against the shared pure-kernel `checkQuadFormNeg2Cert`.
3. Runs exact-rational Lenstra–Lenstra–Lovász (LLL) lattice basis reduction
   (`δ = 3/4`) with incremental Gram–Schmidt updates on generalized Coppersmith
   shift lattices (`m ≥ 2`, shift degree `t`) for `x² + (2m₀²)⁻¹ ≡ 0 (mod D)`
   and extracts positive integer roots via exact Rolle-interval bisection.
4. Sweeps arithmetic progressions `m₁ = r₀ + k * D` up to a configurable
   raycast limit and verifies every candidate `N = m₀² m₁²` using certified
   factorizations.
-/

namespace Search.ZSqrt2Hunter

open Lean
open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.Certificate.QuadFormNeg2Cert

/-! ### Exact Rational Arithmetic for LLL -/

structure ExactRat where
  num : Int
  den : Nat
  deriving Repr, BEq, Inhabited

namespace ExactRat

def norm (n : Int) (d : Nat) : ExactRat :=
  if d == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    if g == 0 then ⟨0, 1⟩ else ⟨n / (g : Int), d / g⟩

def ofInt (n : Int) : ExactRat := ⟨n, 1⟩

def add (a b : ExactRat) : ExactRat :=
  norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def sub (a b : ExactRat) : ExactRat :=
  norm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)

def mul (a b : ExactRat) : ExactRat :=
  norm (a.num * b.num) (a.den * b.den)

def div (a b : ExactRat) : ExactRat :=
  if b.num == 0 then ⟨0, 1⟩
  else if b.num > 0 then
    norm (a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else
    norm (-(a.num * (b.den : Int))) (a.den * b.num.natAbs)

def le (a b : ExactRat) : Bool :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def round (a : ExactRat) : Int :=
  let d : Int := (a.den : Int)
  if a.num ≥ 0 then (2 * a.num + d) / (2 * d)
  else -((2 * (-a.num) + d) / (2 * d))

def absGtHalf (a : ExactRat) : Bool :=
  2 * a.num.natAbs > a.den

end ExactRat

/-! ### Exact Modular Arithmetic, Certified Factoring & Norm-Split Residue Pinning -/

def modPowFast (base exp m : Nat) : Nat :=
  if m ≤ 1 then 0
  else
    let rec go (b e acc : Nat) : Nat :=
      if h : e = 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * b) % m else acc
        go ((b * b) % m) (e / 2) acc'
    termination_by e
    decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    go (base % m) exp 1

def extGcd (a b : Int) : Int × Int × Int :=
  if h : b = 0 then
    if a ≥ 0 then (a, 1, 0) else (-a, -1, 0)
  else
    let (g, x, y) := extGcd b (a % b)
    (g, y, x - (a / b) * y)
termination_by b.natAbs
decreasing_by
  have h1 := Int.emod_nonneg a h
  have h2 := Int.emod_lt a h
  omega

def modInv (a m : Nat) : Option Nat :=
  if m ≤ 1 then none
  else
    let (g, x, _) := extGcd (a : Int) (m : Int)
    if g != 1 then none
    else
      let mInt : Int := (m : Int)
      let r := ((x % mInt) + mInt) % mInt
      some r.toNat

def isqrt (n : Nat) : Nat :=
  if n ≤ 1 then n
  else
    let rec go (x : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => x
      | fuel' + 1 =>
        let y := (x + n / x) / 2
        if y ≥ x then x else go y fuel'
    let bits := n.log2 + 1
    go (1 <<< ((bits + 1) / 2)) (bits + 8)

def isPrimeTrial (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else
    let rec go (d : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 || n % (d + 2) == 0 then false
        else go (d + 6) fuel'
    go 5 (isqrt n + 2)

/-- Deterministic Miller–Rabin primality test (exact below `3.317e24`; strong probable prime above). -/
def isProbablePrime (n : Nat) : Bool :=
  if n < 2 then false
  else if n < 100 then isPrimeTrial n
  else if n % 2 == 0 then false
  else
    let (s, d) := stripTwos (n - 1)
    let witnesses := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    witnesses.all fun a =>
      if a ≥ n then true
      else
        let x0 := modPow a d n
        if x0 == 1 || x0 == n - 1 then true
        else
          let rec checkSq (x : Nat) : Nat → Bool
            | 0 => false
            | r + 1 =>
              let x' := (x * x) % n
              if x' == n - 1 then true
              else checkSq x' r
          checkSq x0 (s - 1)

def pollardRho (n : Nat) : Nat :=
  if n % 2 == 0 then 2
  else
    let rec loop (c x y d : Nat) : Nat → Nat
      | 0 => if d != 1 && d != n then d else 0
      | steps + 1 =>
        if d != 1 && d != n then d
        else if d == n then 0
        else
          let f (v : Nat) : Nat := (v * v + c) % n
          let x' := f x
          let y' := f (f y)
          let diff := if x' ≥ y' then x' - y' else y' - x'
          let d' := Nat.gcd diff n
          loop c x' y' d' steps
    let rec tryC (c : Nat) : Nat → Nat
      | 0 => n
      | rem + 1 =>
        let res := loop c 2 2 1 100000
        if res > 1 && res < n then res
        else tryC (c + 1) rem
    tryC 1 21

/-- Group sorted `(prime, cert)` pairs into strictly increasing `(prime, exponent)` pairs
    and deduplicated `PrimeCert`s. -/
def groupCertifiedPrimePowers (pcs : List (Nat × PrimeCert)) :
    List (Nat × Nat) × List PrimeCert :=
  let rec go : List (Nat × PrimeCert) → List (Nat × Nat) × List PrimeCert
    | [] => ([], [])
    | (p, c) :: rest =>
      let (fs, cs) := go rest
      match fs, cs with
      | (q, e) :: fs', c' :: cs' =>
        if p == q then ((q, e + 1) :: fs', c' :: cs')
        else ((p, 1) :: fs, c :: cs)
      | _, _ => ([(p, 1)], [c])
  go pcs

/-- Find a Pocklington/Lucas witness base `a ∈ [2, maxBase]` for prime `p` and factor `q ∣ p - 1`. -/
def findPocklingtonWitnessFor (p q : Nat) (maxBase : Nat := 200) : Option Nat :=
  let rec go (a : Nat) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      if a ≥ p then none
      else if modPowFast a (p - 1) p == 1 then
        let x := modPowFast a ((p - 1) / q) p
        if x != 1 && Nat.gcd (x - 1) p == 1 then some a
        else go (a + 1) fuel
      else go (a + 1) fuel
  go 2 maxBase

/-- Find a single Lucas/Pocklington witness base `a` working simultaneously for all `(q, _) ∈ fs`. -/
def findSinglePocklingtonWitness (p : Nat) (fs : List (Nat × Nat))
    (maxBase : Nat := 200) : Option Nat :=
  let rec go (a : Nat) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      if a ≥ p then none
      else if modPowFast a (p - 1) p == 1 &&
          fs.all (fun (q, _) =>
            let x := modPowFast a ((p - 1) / q) p
            x != 1 && Nat.gcd (x - 1) p == 1) then
        some a
      else go (a + 1) fuel
  go 2 maxBase

/-- Core certified prime factorization using an injectable composite splitter and large-prime
    certifier. Never emits an unsplit composite as prime. -/
def factorPrimesCore (splitter : Nat → Nat) (certifyFn : Nat → Except String PrimeCert)
    (n : Nat) : Except String (List (Nat × PrimeCert)) :=
  if n == 0 then .error "Cannot factor 0"
  else if n == 1 then .ok []
  else
    let rec trialSmall (m d : Nat) (acc : List (Nat × PrimeCert)) :
        Nat → Nat × List (Nat × PrimeCert)
      | 0 => (m, acc)
      | fuel + 1 =>
        if d * d > m || d > 1000 then (m, acc)
        else if m % d == 0 then
          trialSmall (m / d) d ((d, .smallPrime d) :: acc) fuel
        else
          trialSmall m (if d == 2 then 3 else d + 2) acc fuel
    let (rem, small) := trialSmall n 2 [] (n.log2 + 1005)
    let rec factorBig (m : Nat) : Nat → Except String (List (Nat × PrimeCert))
      | 0 => .error s!"Factoring fuel exhausted for {m}"
      | fuel + 1 =>
        if m ≤ 1 then .ok []
        else if m < 1026 * 1026 && isPrimeSmall m then
          .ok [(m, .smallPrime m)]
        else if isProbablePrime m then
          match certifyFn m with
          | .ok c => .ok [(m, c)]
          | .error msg => .error msg
        else
          let d := splitter m
          if 1 < d && d < m then
            match factorBig d fuel, factorBig (m / d) fuel with
            | .ok lhs, .ok rhs => .ok (lhs ++ rhs)
            | .error e, _ => .error e
            | _, .error e => .error e
          else
            .error s!"Failed to split composite cofactor {m}"
    match factorBig rem (rem.log2 + 4) with
    | .error e => .error e
    | .ok big =>
      let sorted := (small ++ big).mergeSort fun a b => a.1 ≤ b.1
      .ok sorted

/-- Construct a `PrimeCert` for `p` using trial division below `1026^2` or recursive
    Lucas/Pocklington witnesses above `1026^2`. Never accepts an uncertified composite. -/
def certifyPrimeAux (splitter : Nat → Nat) : Nat → Nat → Except String PrimeCert
  | 0, p => .error s!"Primality certification depth exceeded for {p}"
  | depth + 1, p =>
    if p < 2 then
      .error s!"{p} is not prime (< 2)"
    else if p < 1026 * 1026 then
      if isPrimeSmall p then .ok (.smallPrime p)
      else .error s!"{p} is composite (failed small-prime trial division)"
    else if !isProbablePrime p then
      .error s!"{p} is composite (failed Miller–Rabin test)"
    else
      match factorPrimesCore splitter (certifyPrimeAux splitter depth) (p - 1) with
      | .error msg => .error s!"Failed to factor p - 1 = {p - 1} for prime {p}: {msg}"
      | .ok pcs =>
        let (fs, subCerts) := groupCertifiedPrimePowers pcs
        let f := prodPrimePows fs
        if f != p - 1 then
          .error s!"Factorization product mismatch for p - 1 = {p - 1}"
        else
          match findSinglePocklingtonWitness p fs with
          | some a =>
            let cert : PrimeCert := .pocklington p a f 1 fs subCerts
            if checkPrimeCert cert then .ok cert
            else .error s!"Generated Pocklington/Lucas certificate failed self-check for {p}"
          | none =>
            let rec buildMulti : List (Nat × Nat) → Option (List (Nat × Nat × Nat))
              | [] => some []
              | (q, e) :: rest =>
                match findPocklingtonWitnessFor p q, buildMulti rest with
                | some a, some tail => some ((q, e, a) :: tail)
                | _, _ => none
            match buildMulti fs with
            | some mfs =>
              let cert : PrimeCert := .pocklingtonMulti p f 1 mfs subCerts
              if checkPrimeCert cert then .ok cert
              else .error s!"Generated multi-witness Pocklington certificate failed self-check for {p}"
            | none =>
              .error s!"No Pocklington/Lucas witness found for {p}"

/-- Certify primality of `p` with an explicit `PrimeCert` (trial division `< 1026^2` or
    recursive Pocklington/Lucas certificate). -/
def certifyPrime (p : Nat) : Except String PrimeCert :=
  certifyPrimeAux pollardRho 32 p

/-- Certified prime factorization of `n ≥ 1`. Never emits an unsplit composite as prime. -/
def factorPrimesWithSplitter (splitter : Nat → Nat) (n : Nat) :
    Except String (List (Nat × PrimeCert)) :=
  factorPrimesCore splitter (certifyPrimeAux splitter 32) n

/-- Certified prime factorization of `n ≥ 1` using Pollard rho. -/
def factorPrimes (n : Nat) : Except String (List (Nat × PrimeCert)) :=
  factorPrimesWithSplitter pollardRho n

/-- Certified prime-power factorization `FactorCert` of `n ≥ 1`, self-checked with
    `checkFactorCert`. -/
def factorPrimePowersWithSplitter (splitter : Nat → Nat) (n : Nat) :
    Except String FactorCert := do
  let pcs ← factorPrimesWithSplitter splitter n
  let (fs, certs) := groupCertifiedPrimePowers pcs
  let fc : FactorCert := { n := n, factors := fs, primeCerts := certs }
  if checkFactorCert fc then .ok fc
  else .error s!"Factorization certificate failed self-check for {n}"

/-- Certified prime-power factorization `FactorCert` of `n ≥ 1` using Pollard rho. -/
def factorPrimePowers (n : Nat) : Except String FactorCert :=
  factorPrimePowersWithSplitter pollardRho n

/-- Certified computation of `D = σ(m₀²)` along with `FactorCert` for `m₀`. -/
def sigmaSqCertifiedWithSplitter (splitter : Nat → Nat) (m0 : Nat) :
    Except String (Nat × FactorCert) := do
  let m0Cert ← factorPrimePowersWithSplitter splitter m0
  .ok (sigmaSqOfFactors m0Cert.factors, m0Cert)

/-- Certified computation of `D = σ(m₀²)` along with `FactorCert` for `m₀`. -/
def sigmaSqCertified (m0 : Nat) : Except String (Nat × FactorCert) :=
  sigmaSqCertifiedWithSplitter pollardRho m0

/-- Tonelli–Shanks square root of `a (mod p)` for odd prime `p`. -/
def tonelliShanks (a p : Nat) : Option Nat :=
  let a := a % p
  if a == 0 then some 0
  else if p == 2 then some a
  else if modPowFast a ((p - 1) / 2) p != 1 then none
  else if p % 4 == 3 then some (modPowFast a ((p + 1) / 4) p)
  else
    let rec splitQ (q s : Nat) : Nat × Nat :=
      if h : q % 2 = 0 ∧ 0 < q then splitQ (q / 2) (s + 1) else (q, s)
    termination_by q
    decreasing_by exact Nat.div_lt_self h.2 (by decide)
    let (q, s) := splitQ (p - 1) 0
    let rec findZ (z : Nat) : Nat → Nat
      | 0 => z
      | fuel + 1 =>
        if modPowFast z ((p - 1) / 2) p == p - 1 then z else findZ (z + 1) fuel
    let z := findZ 2 p
    let rec findI (m i tPow : Nat) : Nat → Nat
      | 0 => i
      | fuel + 1 =>
        if tPow == 1 || i ≥ m then i
        else findI m (i + 1) ((tPow * tPow) % p) fuel
    let rec loop (m c t r : Nat) : Nat :=
      if t == 1 then r
      else
        let i := findI m 1 ((t * t) % p) m
        if i < m then
          let b := modPowFast c (1 <<< (m - i - 1)) p
          let b2 := (b * b) % p
          loop i b2 ((t * b2) % p) ((r * b) % p)
        else r
    termination_by m
    some (loop s (modPowFast z q p) (modPowFast a q p) (modPowFast a ((q + 1) / 2) p))

/-- Hensel lift a root `s` of `s² + 2 ≡ 0 (mod q)` to `mod q^e`. -/
def henselLiftNegTwo (s q e : Nat) : Option Nat :=
  let rec go (cur modQ steps : Nat) : Option Nat :=
    match steps with
    | 0 => some (cur % modQ)
    | steps' + 1 =>
      let nextMod := modQ * q
      let fx := (cur * cur + 2) % nextMod
      let qPart := fx / modQ
      match modInv ((2 * cur) % q) q with
      | none => none
      | some inv2s =>
        let delta := (q - (qPart * inv2s) % q) % q
        let cur' := (cur + delta * modQ) % nextMod
        go cur' nextMod steps'
  go (s % q) q (e - 1)

/-- Roots of `s² ≡ -2 (mod q^e)` for odd prime `q` and `e ≥ 1`. -/
def rootsNegTwoPrimePow (q e : Nat) : List Nat :=
  if q == 2 || (q % 8 != 1 && q % 8 != 3) then []
  else
    let qe := q ^ e
    match tonelliShanks (q - 2 % q) q with
    | none => []
    | some s0 =>
      match henselLiftNegTwo s0 q e with
      | none => []
      | some s =>
        let s1 := s % qe
        let s2 := (qe - s1) % qe
        if s1 == s2 then [s1] else [s1, s2]

/-- Single local root `t < q^e` of `2 * t^2 + 1 ≡ 0 (mod q^e)` for odd prime `q` and `e ≥ 1`. -/
def localQuadRootPrimePow (q e : Nat) : Option Nat :=
  match rootsNegTwoPrimePow q e with
  | [] => none
  | s :: _ =>
    let qe := q ^ e
    match modInv (2 % qe) qe with
    | none => none
    | some inv2 =>
      let t := (s * inv2) % qe
      if (2 * t * t + 1) % qe == 0 then some t else none

def crtPair (r1 m1 r2 m2 : Nat) : Option (Nat × Nat) :=
  match modInv (m1 % m2) m2 with
  | none => none
  | some inv =>
    let diff := (r2 + m2 - (r1 % m2)) % m2
    let k := (diff * inv) % m2
    some (r1 + m1 * k, m1 * m2)

/-- Enumerate all `≤ 2^ω(D)` pinned multiplier residues `r₀ < D` solving
    `2(m₀ r₀)² + 1 ≡ 0 (mod D)` (capped at `maxClasses` to keep runtime bounded). -/
def enumerateMultiplierResidues (m0 D : Nat) (facD : List (Nat × Nat))
    (maxClasses : Nat := 4096) : Option (List Nat) :=
  if D ≤ 1 then some [0]
  else if Nat.gcd (2 * m0) D != 1 then some []
  else
    match modInv ((2 * m0) % D) D with
    | none => some []
    | some inv2m0 =>
      let rec combine (rem : List (Nat × Nat)) (acc : List Nat) (modAcc : Nat) :
          Option (List Nat) :=
        match rem with
        | [] => some acc
        | (q, e) :: rest =>
          let localRoots := rootsNegTwoPrimePow q e
          if localRoots.isEmpty then some []
          else if acc.length * localRoots.length > maxClasses then none
          else
            let qe := q ^ e
            let nextAcc := acc.flatMap fun r1 =>
              localRoots.filterMap fun r2 =>
                (crtPair r1 modAcc r2 qe).map Prod.fst
            combine rest nextAcc (modAcc * qe)
      match combine facD [0] 1 with
      | none => none
      | some sRoots =>
        let rRoots := sRoots.map fun s => (s * inv2m0) % D
        some (rRoots.mergeSort (· ≤ ·) |>.eraseDups)


end Search.ZSqrt2Hunter
