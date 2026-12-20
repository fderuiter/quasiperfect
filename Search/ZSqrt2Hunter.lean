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

/-! ### Exact-Rational LLL Lattice Basis Reduction with Incremental Gram–Schmidt (`δ = 3/4`) -/

def vecDotInt (u v : Array Int) : Int :=
  (Array.zip u v).foldl (init := 0) fun acc (a, b) => acc + a * b

def vecDotRat (u v : Array ExactRat) : ExactRat :=
  (Array.zip u v).foldl (init := ExactRat.ofInt 0) fun acc (a, b) =>
    ExactRat.add acc (ExactRat.mul a b)

def vecSubScaledInt (u v : Array Int) (q : Int) : Array Int :=
  (Array.zip u v).map fun (a, b) => a - q * b

def vecSubScaledRat (u v : Array ExactRat) (mu : ExactRat) : Array ExactRat :=
  (Array.zip u v).map fun (a, b) => ExactRat.sub a (ExactRat.mul mu b)

/-- Initial exact-rational Gram–Schmidt orthogonalization (computed once before LLL loop). -/
def gramSchmidt (basis : Array (Array Int)) :
    Array (Array ExactRat) × Array (Array ExactRat) × Array ExactRat :=
  let n := basis.size
  Id.run do
    let mut bStar : Array (Array ExactRat) := Array.replicate n #[]
    let mut mu : Array (Array ExactRat) :=
      Array.replicate n (Array.replicate n (ExactRat.ofInt 0))
    let mut normSq : Array ExactRat := Array.replicate n (ExactRat.ofInt 0)
    for i in [:n] do
      let mut vi := basis[i]!.map ExactRat.ofInt
      for j in [:i] do
        let denom := normSq[j]!
        let cij :=
          if denom.num == 0 then ExactRat.ofInt 0
          else ExactRat.div (vecDotRat (basis[i]!.map ExactRat.ofInt) bStar[j]!) denom
        mu := mu.set! i (mu[i]!.set! j cij)
        vi := vecSubScaledRat vi bStar[j]! cij
      bStar := bStar.set! i vi
      normSq := normSq.set! i (vecDotRat vi vi)
    return (bStar, mu, normSq)

/-- Standard LLL reduction with exact rational incremental Gram–Schmidt updates
    (size-reduction and Lovász swap updates without calling `gramSchmidt` inside the loop)
    and Lovász parameter `δ = 3/4`. -/
def lllReduce (basis : Array (Array Int)) (maxIter : Nat := 500) : Array (Array Int) :=
  let n := basis.size
  if n ≤ 1 then basis
  else
    Id.run do
      let mut B := basis
      let (_, muInit, normSqInit) := gramSchmidt B
      let mut mu := muInit
      let mut normSq := normSqInit
      let mut k := 1
      let mut iter := 0
      let delta : ExactRat := ⟨3, 4⟩
      while k < n && iter < maxIter do
        iter := iter + 1
        -- Size reduction for j = k - 1 down to 0 with O(j) incremental mu updates
        for off in [:k] do
          let j := k - 1 - off
          let mukj := mu[k]![j]!
          if ExactRat.absGtHalf mukj then
            let q := ExactRat.round mukj
            let qRat := ExactRat.ofInt q
            B := B.set! k (vecSubScaledInt B[k]! B[j]! q)
            let mut rowK := mu[k]!
            rowK := rowK.set! j (ExactRat.sub mukj qRat)
            let rowJ := mu[j]!
            for i in [:j] do
              rowK := rowK.set! i (ExactRat.sub rowK[i]! (ExactRat.mul qRat rowJ[i]!))
            mu := mu.set! k rowK
        -- Lovász condition check
        let muk := mu[k]![k - 1]!
        let bCur := normSq[k]!
        let bPrev := normSq[k - 1]!
        let rhsFactor := ExactRat.sub delta (ExactRat.mul muk muk)
        let rhs := ExactRat.mul rhsFactor bPrev
        if ExactRat.le rhs bCur then
          k := k + 1
        else
          -- Incremental Lovász swap of B[k - 1] and B[k]
          let tmpB := B[k]!
          B := B.set! k B[k - 1]!
          B := B.set! (k - 1) tmpB
          let bNew := ExactRat.add bCur (ExactRat.mul (ExactRat.mul muk muk) bPrev)
          if bNew.num == 0 then
            -- Degenerate zero-norm vector: advance to avoid division by zero
            k := k + 1
          else
            let muNew := ExactRat.div (ExactRat.mul muk bPrev) bNew
            let bCurNew := ExactRat.div (ExactRat.mul bCur bPrev) bNew
            normSq := normSq.set! (k - 1) bNew
            normSq := normSq.set! k bCurNew
            -- Swap mu[k - 1][j] and mu[k][j] for j < k - 1
            let mut rowPrev := mu[k - 1]!
            let mut rowK := mu[k]!
            for j in [:k - 1] do
              let tmp := rowPrev[j]!
              rowPrev := rowPrev.set! j rowK[j]!
              rowK := rowK.set! j tmp
            rowK := rowK.set! (k - 1) muNew
            mu := mu.set! (k - 1) rowPrev
            mu := mu.set! k rowK
            -- Update mu[i][k - 1] and mu[i][k] for i > k
            for i in [k + 1 : n] do
              let mut rowI := mu[i]!
              let t := rowI[k]!
              let newMik := ExactRat.sub rowI[k - 1]! (ExactRat.mul muk t)
              let newMikm1 := ExactRat.add t (ExactRat.mul muNew newMik)
              rowI := rowI.set! k newMik
              rowI := rowI.set! (k - 1) newMikm1
              mu := mu.set! i rowI
            k := if k > 1 then k - 1 else 1
      return B

/-! ### Exact Integer Polynomial Arithmetic, Higher-Degree Root Extraction & Coppersmith Lattices -/

/-- Trim trailing zero coefficients from a dense integer polynomial `#[a₀, a₁, ..., a_d]`. -/
def polyTrim (p : Array Int) : Array Int :=
  let rec go (sz : Nat) : Nat :=
    match sz with
    | 0 => 0
    | sz' + 1 => if p[sz']! == 0 then go sz' else sz' + 1
  p.extract 0 (go p.size)

/-- Exact Horner evaluation of integer polynomial `p` at integer `x`. -/
def polyEval (p : Array Int) (x : Int) : Int :=
  let rec go (i : Nat) (acc : Int) : Int :=
    match i with
    | 0 => acc
    | i' + 1 => go i' (acc * x + p[i']!)
  go p.size 0

/-- Formal derivative `p'(x)` of an integer polynomial. -/
def polyDeriv (p : Array Int) : Array Int :=
  if p.size ≤ 1 then #[]
  else
    Array.ofFn (n := p.size - 1) fun idx =>
      let k := idx.val + 1
      p[k]! * (k : Int)

/-- Exact integer polynomial multiplication. -/
def polyMul (a b : Array Int) : Array Int :=
  if a.isEmpty || b.isEmpty then #[]
  else
    let sz := a.size + b.size - 1
    Id.run do
      let mut out : Array Int := Array.replicate sz 0
      for i in [:a.size] do
        let ai := a[i]!
        if ai != 0 then
          for j in [:b.size] do
            out := out.set! (i + j) (out[i + j]! + ai * b[j]!)
      return polyTrim out

/-- Multiply polynomial `p` by scalar `c`. -/
def polyScale (c : Int) (p : Array Int) : Array Int :=
  if c == 0 then #[] else polyTrim (p.map (· * c))

/-- Multiply polynomial `p` by `x^j`. -/
def polyShiftX (j : Nat) (p : Array Int) : Array Int :=
  if p.isEmpty then #[] else Array.replicate j 0 ++ p

/-- Integer polynomial power `p^e`. -/
def polyPow (p : Array Int) : Nat → Array Int
  | 0 => #[1]
  | e + 1 => polyMul p (polyPow p e)

/-- Extract positive integer roots of `a₂ x² + a₁ x + a₀ = 0`. -/
def solveQuadraticIntRoots (a0 a1 a2 : Int) : List Nat :=
  if a2 == 0 then
    if a1 == 0 then []
    else if a0 % a1 == 0 then
      let r := -a0 / a1
      if r > 0 then [r.toNat] else []
    else []
  else
    let disc := a1 * a1 - 4 * a2 * a0
    if disc < 0 then []
    else
      let dNat := disc.toNat
      let s := isqrt dNat
      if s * s != dNat then []
      else
        let sInt : Int := (s : Int)
        let denom := 2 * a2
        let cands := [(-a1 + sInt), (-a1 - sInt)]
        cands.filterMap fun num =>
          if num % denom == 0 then
            let r := num / denom
            if r > 0 then some r.toNat else none
          else none

/-- Binary search for a sign-change or zero of a monotone polynomial `p` on `[lo, hi]`. -/
def bisectSignChange (p : Array Int) (lo hi : Nat) : List Nat :=
  let vLo := polyEval p (lo : Int)
  let vHi := polyEval p (hi : Int)
  if vLo == 0 then [lo]
  else if vHi == 0 then [hi]
  else if (vLo < 0 && vHi > 0) || (vLo > 0 && vHi < 0) then
    let rec go (l r : Nat) (vL : Int) : Nat → List Nat
      | 0 => [l, r]
      | fuel + 1 =>
        if r ≤ l + 1 then [l, r]
        else
          let mid := (l + r) / 2
          let vM := polyEval p (mid : Int)
          if vM == 0 then [mid]
          else if (vL < 0 && vM > 0) || (vL > 0 && vM < 0) then
            go l mid vL fuel
          else
            go mid r vM fuel
    go lo hi vLo ((hi - lo).log2 + 4)
  else []

/-- Isolate all sign-change and root integer points of `p` on `[lo, hi]` by Rolle's theorem
    recursion on `p'` followed by exact integer bisection on each monotone sub-interval. -/
def isolateSignPoints (lo hi : Nat) : Nat → Array Int → List Nat
  | 0, _ => [lo, hi]
  | fuel + 1, p =>
    let p := polyTrim p
    if p.size ≤ 1 then [lo, hi]
    else if p.size == 2 then
      let pts := bisectSignChange p lo hi
      ([lo] ++ pts ++ [hi]).mergeSort (· ≤ ·) |>.eraseDups
    else
      let critPts := isolateSignPoints lo hi fuel (polyDeriv p)
      let rec scanPairs : List Nat → List Nat
        | [] => []
        | [_] => []
        | a :: b :: rest => bisectSignChange p a b ++ scanPairs (b :: rest)
      let found := scanPairs critPts
      ([lo] ++ found ++ [hi]).mergeSort (· ≤ ·) |>.eraseDups

/-- Extract all positive integer roots `1 ≤ r ≤ xBound` of an integer polynomial `p` of
    arbitrary degree. Uses closed-form quadratic solver for degree `≤ 2` and exact
    Rolle-interval bisection for higher-degree Coppersmith polynomials. -/
def solvePolyIntRoots (p : Array Int) (xBound : Nat) : List Nat :=
  let p := polyTrim p
  if p.size ≤ 1 || xBound == 0 then []
  else if p.size == 2 then
    solveQuadraticIntRoots p[0]! p[1]! 0 |>.filter (· ≤ xBound)
  else if p.size == 3 then
    solveQuadraticIntRoots p[0]! p[1]! p[2]! |>.filter (· ≤ xBound)
  else
    let pts := isolateSignPoints 1 xBound p.size p
    pts.filter fun r => 1 ≤ r && r ≤ xBound && polyEval p (r : Int) == 0

/-- Build the `(2 * m + t)`-dimensional Coppersmith shift lattice for `f(x) = x² + c (mod D)`
    with multiplicity `m ≥ 1`, extra x-shifts `t ≥ 0`, and small-root bound `X`.
    Row polynomials:
    - `D^(m - i) * x^j * f(x)^i` for `0 ≤ i < m`, `0 ≤ j < 2`
    - `x^j * f(x)^m` for `0 ≤ j < t`
    with column `k` scaled by `X^k`. -/
def buildCoppersmithBasis (c D X m t : Nat) : Array (Array Int) :=
  let dI : Int := (D : Int)
  let cI : Int := (c : Int)
  let xI : Int := (X : Int)
  let dim := 2 * m + t
  let fPoly : Array Int := #[cI, 0, 1]
  let xPows : Array Int := Id.run do
    let mut arr : Array Int := Array.replicate dim 1
    let mut cur : Int := 1
    for k in [:dim] do
      arr := arr.set! k cur
      cur := cur * xI
    return arr
  let polyToRow (poly : Array Int) : Array Int :=
    Array.ofFn (n := dim) fun idx =>
      let k := idx.val
      let coeff := if k < poly.size then poly[k]! else 0
      coeff * xPows[k]!
  Id.run do
    let mut rows : Array (Array Int) := #[]
    for i in [:m] do
      let dPow : Int := dI ^ (m - i)
      let fi := polyPow fPoly i
      let base := polyScale dPow fi
      rows := rows.push (polyToRow base)
      rows := rows.push (polyToRow (polyShiftX 1 base))
    let fm := polyPow fPoly m
    for j in [:t] do
      rows := rows.push (polyToRow (polyShiftX j fm))
    return rows

/-- Generalized Coppersmith-LLL small-roots search for `2(m₀ x)² + 1 ≡ 0 (mod D)` with
    `1 ≤ x ≤ X`, configurable multiplicity `m ≥ 1` (default `m = 2`) and shift degree `t`
    (default `t = 1`). -/
def lllSmallRoots (m0 D X : Nat) (m : Nat := 2) (t : Nat := 1) : List Nat :=
  let mEff := if m == 0 then 1 else m
  if D ≤ 1 || X == 0 then []
  else
    let coeff := (2 * m0 * m0) % D
    match modInv coeff D with
    | none => []
    | some c =>
      let dim := 2 * mEff + t
      let xI : Int := (X : Int)
      let xPows : Array Int := Id.run do
        let mut arr : Array Int := Array.replicate dim 1
        let mut cur : Int := 1
        for k in [:dim] do
          arr := arr.set! k cur
          cur := cur * xI
        return arr
      let basis := buildCoppersmithBasis c D X mEff t
      let maxIter := max 500 (dim * dim * 20)
      let reduced := lllReduce basis maxIter
      let rawRoots := reduced.toList.flatMap fun v =>
        if v.size == dim then
          let divisible := (List.range dim).all fun k =>
            let xk := xPows[k]!
            xk != 0 && v[k]! % xk == 0
          if divisible then
            let poly := Array.ofFn (n := dim) fun idx =>
              v[idx.val]! / xPows[idx.val]!
            solvePolyIntRoots poly X
          else []
        else []
      let valid := rawRoots.filter fun r =>
        r > 0 && (2 * (m0 * r) ^ 2 + 1) % D == 0
      valid.mergeSort (· ≤ ·) |>.eraseDups

/-! ### Prefix Analysis, Raycasting, Certificate Emission & CLI -/

/-- Certified quasiperfect candidate check `σ(m₀² m₁²) = 2 (m₀ m₁)² + 1` using certified
    prime-power factorizations of `m₀` and `m₁`. -/
def isQpnCandidateWithSplitter (splitter : Nat → Nat) (m0 m1 : Nat) : Except String Bool := do
  if m0 == 0 || m1 == 0 || m1 % 2 == 0 || Nat.gcd m0 m1 != 1 then
    .ok false
  else
    let (s0, _) ← sigmaSqCertifiedWithSplitter splitter m0
    let (s1, _) ← sigmaSqCertifiedWithSplitter splitter m1
    .ok (s0 * s1 == 2 * (m0 * m1) ^ 2 + 1)

/-- Certified quasiperfect candidate check using Pollard rho. -/
def isQpnCandidate (m0 m1 : Nat) : Except String Bool :=
  isQpnCandidateWithSplitter pollardRho m0 m1

structure PrefixReport where
  m0 : Nat
  modulusD : Nat
  omegaD : Nat
  obstructedMod8 : Bool
  obstructedCoprime : Bool := false
  pinnedCount : Option Nat
  minValidResidue : Option Nat
  impliedLowerBound : Option Nat
  lllRoots : List Nat
  raycastTested : Nat
  qpnCandidates : List Nat
  cert : Option QuadFormNeg2Cert
  verifiedByKernelChecker : Bool

/-- Find the first mod-8 obstructed `(q, qCert)` in a `FactorCert`. -/
def findMod8Obstruction (fc : FactorCert) : Option (Nat × PrimeCert) :=
  let rec go : List (Nat × Nat) → List PrimeCert → Option (Nat × PrimeCert)
    | (q, _) :: fs, c :: cs =>
      if q != 2 && (q % 8 == 5 || q % 8 == 7) then some (q, c)
      else go fs cs
    | _, _ => none
  go fc.factors fc.primeCerts

/-- Find the first shared prime `(p, pCert)` dividing both `m0` and `D` (from `dCert`). -/
def findCoprimeObstruction (m0 : Nat) (dCert : FactorCert) : Option (Nat × PrimeCert) :=
  let rec go : List (Nat × Nat) → List PrimeCert → Option (Nat × PrimeCert)
    | (p, _) :: fs, c :: cs =>
      if p > 1 && m0 % p == 0 then some (p, c)
      else go fs cs
    | _, _ => none
  go dCert.factors dCert.primeCerts

/-- Compute the arithmetic-progression raycast candidates `m₁ = r₀ + k * D` for
    `r₀ ∈ residues` and `k ∈ [0, raycastLimit]`, filtered to odd coprime multipliers. -/
def buildRaycastCandidates (m0 D : Nat) (residues : List Nat) (raycastLimit : Nat) : List Nat :=
  let ks := List.range (raycastLimit + 1)
  let raw := residues.flatMap fun r0 =>
    ks.filterMap fun k =>
      let m1 := r0 + k * D
      if m1 > 0 && m1 % 2 == 1 && Nat.gcd m0 m1 == 1 then some m1 else none
  raw.mergeSort (· ≤ ·) |>.eraseDups

/-- Analyze an odd prefix `m₀` with an injectable composite splitter, certified factoring,
    kernel `QuadFormNeg2Cert` emission and self-check, generalized Coppersmith-LLL, and
    configurable arithmetic-progression raycasting `m₁ = r₀ + k * D`. -/
def analyzePrefixWithSplitter (splitter : Nat → Nat) (m0 : Nat) (lllBound : Nat)
    (coppersmithM : Nat := 2) (coppersmithT : Nat := 1) (raycastLimit : Nat := 0) :
    Except String PrefixReport := do
  let (D, m0Cert) ← sigmaSqCertifiedWithSplitter splitter m0
  let dCert ← factorPrimePowersWithSplitter splitter D
  let omegaD := dCert.factors.length
  match findMod8Obstruction dCert with
  | some (q, qCert) =>
    let cert : QuadFormNeg2Cert := .mod8Obstruction m0 D m0Cert q qCert
    let verified := checkQuadFormNeg2Cert cert
    .ok {
      m0 := m0, modulusD := D, omegaD := omegaD, obstructedMod8 := true,
      pinnedCount := some 0, minValidResidue := none, impliedLowerBound := none,
      lllRoots := [], raycastTested := 0, qpnCandidates := [],
      cert := some cert, verifiedByKernelChecker := verified
    }
  | none =>
    match findCoprimeObstruction m0 dCert with
    | some (p, pCert) =>
      let cert : QuadFormNeg2Cert := .coprimeObstruction m0 D m0Cert p pCert
      let verified := checkQuadFormNeg2Cert cert
      .ok {
        m0 := m0, modulusD := D, omegaD := omegaD, obstructedMod8 := false,
        obstructedCoprime := true,
        pinnedCount := some 0, minValidResidue := none, impliedLowerBound := none,
        lllRoots := [], raycastTested := 0, qpnCandidates := [],
        cert := some cert, verifiedByKernelChecker := verified
      }
    | none =>
    let pinnedOpt := enumerateMultiplierResidues m0 D dCert.factors
    let xBound := if lllBound > 0 then lllBound else max 2 (isqrt (isqrt D) + 1)
    let lll := lllSmallRoots m0 D xBound coppersmithM coppersmithT
    let minValidOpt := match pinnedOpt with
      | none => none
      | some rs =>
        let valid := rs.filter fun r => r % 2 == 1 && Nat.gcd m0 r == 1
        match valid with
        | [] => some D
        | r :: _ => some r
    let lbOpt := minValidOpt.map fun rMin => m0 * m0 * rMin * rMin
    let certOpt : Option QuadFormNeg2Cert :=
      match pinnedOpt, minValidOpt with
      | some rs, some rMin =>
        let localRootsOpt := dCert.factors.mapM fun (q, e) => localQuadRootPrimePow q e
        let m0InvOpt := if D ≤ 1 then some 0 else modInv (m0 % D) D
        match localRootsOpt, m0InvOpt with
        | some localRoots, some m0Inv =>
          some (.crtLowerBound m0 D rMin m0Cert dCert localRoots m0Inv rs)
        | _, _ => none
      | _, _ => none
    let verified := match certOpt with
      | some c => checkQuadFormNeg2Cert c
      | none => false
    let rayCands := buildRaycastCandidates m0 D (pinnedOpt.getD []) raycastLimit
    let toCheck := (rayCands ++ lll).mergeSort (· ≤ ·) |>.eraseDups
    let rec checkCandidates : List Nat → Except String (List Nat)
      | [] => .ok []
      | m1 :: rest => do
        let ok ← isQpnCandidateWithSplitter splitter m0 m1
        let tail ← checkCandidates rest
        .ok (if ok then m1 :: tail else tail)
    let hits ← checkCandidates toCheck
    .ok {
      m0 := m0, modulusD := D, omegaD := omegaD, obstructedMod8 := false,
      pinnedCount := pinnedOpt.map List.length,
      minValidResidue := minValidOpt,
      impliedLowerBound := lbOpt,
      lllRoots := lll,
      raycastTested := rayCands.length,
      qpnCandidates := hits,
      cert := certOpt,
      verifiedByKernelChecker := verified
    }

/-- Analyze an odd prefix `m₀` using Pollard rho with certified factoring and kernel
    certificate self-checking. -/
def analyzePrefix (m0 : Nat) (lllBound : Nat)
    (coppersmithM : Nat := 2) (coppersmithT : Nat := 1) (raycastLimit : Nat := 0) :
    Except String PrefixReport :=
  analyzePrefixWithSplitter pollardRho m0 lllBound coppersmithM coppersmithT raycastLimit

/-! ### JSON Serialization and Native Lean Certificate Emission -/

def PrefixReport.toJson (r : PrefixReport) : Json :=
  Json.mkObj [
    ("m0", Json.num r.m0),
    ("D", Json.num r.modulusD),
    ("omega_D", Json.num r.omegaD),
    ("obstructed_mod8", Json.bool r.obstructedMod8),
    ("obstructed_coprime", Json.bool r.obstructedCoprime),
    ("pinned_residue_count", match r.pinnedCount with | some c => Json.num c | none => Json.null),
    ("min_valid_residue", match r.minValidResidue with | some v => Json.num v | none => Json.null),
    ("implied_lower_bound", match r.impliedLowerBound with | some b => Json.num b | none => Json.null),
    ("lll_small_roots", Json.arr (r.lllRoots.toArray.map Lean.toJson)),
    ("raycast_tested", Json.num r.raycastTested),
    ("qpn_candidates", Json.arr (r.qpnCandidates.toArray.map Lean.toJson)),
    ("verified_by_kernel_checker", Json.bool r.verifiedByKernelChecker)
  ]

/-- Render a native Lean 4 certificate term and `decide` theorem for a verified report. -/
def renderLeanCert (r : PrefixReport) : String :=
  match r.cert with
  | none => s!"-- No QuadFormNeg2Cert emitted for m0 = {r.m0}\n"
  | some c =>
    let certName := s!"certPrefix{r.m0}"
    let proofName := s!"prefix{r.m0}_valid"
    s!"def {certName} : QuadFormNeg2Cert :=\n  {reprStr c}\n\n" ++
    s!"theorem {proofName} : checkQuadFormNeg2Cert {certName} = true := by\n  decide\n"

def defaultNearAbundantPrefixes : List Nat :=
  [7, 9, 15, 105, 441]

/-- Real `3^4 * 5^6` bottleneck prefixes (`m₀ = 1125` and its 12 single/double-prime extensions). -/
def bottleneck3_4_5_6Prefixes : List Nat :=
  [1125, 19125, 46125, 784125, 7875, 34875, 12375, 14625, 21375, 25875, 32625, 41625, 48375]

structure CliConfig where
  prefixes : List Nat := defaultNearAbundantPrefixes
  lllBound : Nat := 0
  coppersmithM : Nat := 2
  coppersmithT : Nat := 1
  raycastLimit : Nat := 0
  jsonOutput : Bool := false
  emitLean : Bool := false
  showHelp : Bool := false

def parseArgs : List String → Except String CliConfig
  | [] => .ok {}
  | "--help" :: _ | "-h" :: _ => .ok { showHelp := true }
  | "--json" :: rest => do
    let cfg ← parseArgs rest
    pure { cfg with jsonOutput := true }
  | "--emit-lean" :: rest => do
    let cfg ← parseArgs rest
    pure { cfg with emitLean := true }
  | "--bottlenecks" :: rest => do
    let cfg ← parseArgs rest
    pure { cfg with prefixes := bottleneck3_4_5_6Prefixes }
  | "--prefix" :: val :: rest => do
    match val.toNat? with
    | none => .error s!"Invalid integer for --prefix: {val}"
    | some m0 =>
      let cfg ← parseArgs rest
      let ps := if cfg.prefixes == defaultNearAbundantPrefixes then [m0] else m0 :: cfg.prefixes
      pure { cfg with prefixes := ps }
  | "--bound" :: val :: rest => do
    match val.toNat? with
    | none => .error s!"Invalid integer for --bound: {val}"
    | some b =>
      let cfg ← parseArgs rest
      pure { cfg with lllBound := b }
  | "--raycast" :: val :: rest => do
    match val.toNat? with
    | none => .error s!"Invalid integer for --raycast: {val}"
    | some k =>
      let cfg ← parseArgs rest
      pure { cfg with raycastLimit := k }
  | "--coppersmith-m" :: val :: rest => do
    match val.toNat? with
    | none => .error s!"Invalid integer for --coppersmith-m: {val}"
    | some m =>
      if m == 0 then .error "--coppersmith-m must be >= 1"
      else
        let cfg ← parseArgs rest
        pure { cfg with coppersmithM := m }
  | "--coppersmith-t" :: val :: rest => do
    match val.toNat? with
    | none => .error s!"Invalid integer for --coppersmith-t: {val}"
    | some t =>
      let cfg ← parseArgs rest
      pure { cfg with coppersmithT := t }
  | flag :: _ => .error s!"Unknown argument: {flag}"

def usageText : String :=
  "Usage: lake exe zsqrt2-hunter [--prefix <m0>] [--bound <X>] [--raycast <K>] [--coppersmith-m <m>] [--coppersmith-t <t>] [--emit-lean] [--json] [--help]\n" ++
  "  --prefix <m0>        Analyze odd prefix m0 (may be repeated; default: [7, 9, 15, 105, 441])\n" ++
  "  --bottlenecks        Analyze all 13 audited 3^4 * 5^6 bottleneck prefixes\n" ++
  "  --bound <X>          Small-root bound X for Coppersmith-LLL (default: floor(D^(1/4)) + 1)\n" ++
  "  --raycast <K>        Sweep m1 = r0 + k * D for k = 0..K per pinned residue (default: 0)\n" ++
  "  --coppersmith-m <m>  Coppersmith shift multiplicity m >= 1 (default: 2)\n" ++
  "  --coppersmith-t <t>  Coppersmith extra x-shift degree t >= 0 (default: 1)\n" ++
  "  --emit-lean          Emit native Lean 4 QuadFormNeg2Cert definitions and decide proofs\n" ++
  "  --json               Emit machine-readable JSON output\n"

def run (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error msg =>
      IO.eprintln msg
      IO.eprintln usageText
      return 2
  if cfg.showHelp then
    IO.println usageText
    return 0
  let mut reports : List PrefixReport := []
  let mut errors : List (Nat × String) := []
  for m0 in cfg.prefixes do
    match analyzePrefix m0 cfg.lllBound cfg.coppersmithM cfg.coppersmithT cfg.raycastLimit with
    | .ok r => reports := reports ++ [r]
    | .error msg => errors := errors ++ [(m0, msg)]
  if cfg.emitLean then
    for r in reports do
      IO.println (renderLeanCert r)
  else if cfg.jsonOutput then
    let errJson := errors.toArray.map fun (m0, msg) =>
      Json.mkObj [("m0", Json.num m0), ("error", Json.str msg)]
    let out := Json.mkObj [
      ("tool", Json.str "zsqrt2-hunter"),
      ("reports", Json.arr (reports.toArray.map PrefixReport.toJson)),
      ("errors", Json.arr errJson),
      ("all_verified", Json.bool (errors.isEmpty && reports.all (·.verifiedByKernelChecker)))
    ]
    IO.println out.pretty
  else
    for r in reports do
      IO.println s!"m0={r.m0} D=sigma(m0^2)={r.modulusD} omega(D)={r.omegaD} mod8_obstructed={r.obstructedMod8} pinned={r.pinnedCount} rMin={r.minValidResidue} lb={r.impliedLowerBound} lll_roots={r.lllRoots} raycast_tested={r.raycastTested} qpn_hits={r.qpnCandidates} verified={r.verifiedByKernelChecker}"
  if !errors.isEmpty then
    for (m0, msg) in errors do
      IO.eprintln s!"Error analyzing prefix m0={m0}: {msg}"
    return 1
  return 0

/-! ### Pure-Kernel Regression Tests (Unsplit Composites, Coppersmith m >= 2, Raycasting) -/

set_option maxRecDepth 2048 in
/-- Regression test: an unsplit composite `m = q1 * q2` (`q1 = 1013 ≡ 5 mod 8`, `q2 = 1031 ≡ 7 mod 8`,
    so `m = 1044403 ≡ 3 mod 8`) must return `.error` from `factorPrimesWithSplitter` when the
    splitter fails to split `m`, instead of silently treating `m` as prime. -/
theorem regression_factorPrimes_rejects_unsplit_composite_mod8 :
    (factorPrimesWithSplitter (fun n => n) (1013 * 1031)).isOk = false := by
  decide

set_option maxRecDepth 2048 in
/-- Regression test: `analyzePrefixWithSplitter` returns `.error` on an unsplit composite
    `m0 = q1 * q2` (`q1 = 1013 ≡ 5 mod 8`, `q2 = 1031 ≡ 7 mod 8`) instead of emitting a false
    lower bound. -/
theorem regression_analyzePrefix_rejects_unsplit_composite :
    (analyzePrefixWithSplitter (fun n => n) (1013 * 1031) 2).isOk = false := by
  decide

/-- Executable self-test suite verifying:
    1. Unsplit composite rejection (`q1 ≡ 5 mod 8`, `q2 ≡ 7 mod 8`) in `factorPrimesWithSplitter`
       and `analyzePrefixWithSplitter`,
    2. Recursive Pocklington/Lucas primality certification for primes above `1026^2` (`4294967311`),
    3. Generalized Coppersmith `m >= 2` LLL small-root extraction above the `D^(1/4)` threshold
       with incremental Gram–Schmidt reduction,
    4. Arithmetic-progression raycasting `m1 = r0 + k * D` above `D`. -/
def runSelfTests : Except String Unit := do
  -- 1. Unsplit composite m = 1013 * 1031 (1013 ≡ 5 mod 8, 1031 ≡ 7 mod 8, m ≡ 3 mod 8)
  if (factorPrimesWithSplitter (fun n => n) (1013 * 1031)).isOk then
    throw "Self-test failed: factorPrimesWithSplitter accepted unsplit composite"
  if (analyzePrefixWithSplitter (fun n => n) (1013 * 1031) 2).isOk then
    throw "Self-test failed: analyzePrefixWithSplitter accepted unsplit composite"
  -- 2. Large prime certification > 2^32 via recursive Pocklington/Lucas
  let cLarge ← certifyPrime 4294967311
  if !checkPrimeCert cLarge then
    throw "Self-test failed: certifyPrime 4294967311 failed checkPrimeCert"
  -- 3. Coppersmith m = 2, t = 2 extracts roots strictly above D^(1/4)
  let roots57 := lllSmallRoots 7 57 10 2 2
  if !roots57.contains 5 then
    throw s!"Self-test failed: expected root 5 in lllSmallRoots 7 57 10 2 2, got {roots57}"
  let rootsBig := lllSmallRoots 100 450000001 300 2 2
  if !rootsBig.contains 150 then
    throw s!"Self-test failed: expected root 150 > 450000001^(1/4) in lllSmallRoots, got {rootsBig}"
  -- 4. Raycast progression m1 = r0 + k * D above D
  let ray := buildRaycastCandidates 7 57 [5, 14, 43, 52] 1
  if ray != [5, 43, 71, 109] then
    throw s!"Self-test failed: unexpected raycast candidates {ray}"
  -- 5. Coprimality obstruction emission and kernel verification for 3^4 * 5^6 * 7^2 (m0 = 7875)
  let rep7875 ← analyzePrefix 7875 2
  if !rep7875.obstructedCoprime || !rep7875.verifiedByKernelChecker then
    throw "Self-test failed: expected verified coprimeObstruction for m0 = 7875"
  .ok ()

end Search.ZSqrt2Hunter
