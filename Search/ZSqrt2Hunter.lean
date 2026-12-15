import Lean.Data.Json

/-!
# `zsqrt2-hunter`: `ℤ[√(-2)]` Norm-Split Residue Pinning & LLL Small-Roots Hunter

Standalone Lean 4 executable (`lake exe zsqrt2-hunter`) outside the Trusted
Computing Base (TCB). For near-abundant odd prefixes `m₀`:

1. Computes `D = σ(m₀²)` and its prime-power factorization.
2. Applies the Legendre–Cattaneo mod-8 obstruction (`q ≡ 1, 3 (mod 8)` for all
   odd primes `q ∣ D`) and Tonelli–Shanks + Hensel lifting + CRT to enumerate
   the `≤ 2^ω(D)` pinned multiplier residues `r₀ < D` solving
   `2(m₀ r₀)² + 1 ≡ 0 (mod D)`.
3. Runs exact-rational Lenstra–Lenstra–Lovász (LLL) lattice basis reduction
   (`δ = 3/4`) on the Coppersmith small-root lattice for
   `x² + (2m₀²)⁻¹ ≡ 0 (mod D)` to extract integer roots `m₁ ≤ X`.
4. Verifies every candidate `N = m₀² m₁²` against `σ(N) = 2N + 1` and reports
   the minimum valid residue `rMin` and implied multiplicative lower bound
   `m₀² rMin²`.
-/

namespace Search.ZSqrt2Hunter

open Lean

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

/-! ### Exact Modular Arithmetic, Factoring & Norm-Split Residue Pinning -/

def modPow (base exp m : Nat) : Nat :=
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

/-- Deterministic Miller–Rabin primality test (exact for 64-bit; strong probable prime above). -/
def isProbablePrime (n : Nat) : Bool :=
  if n < 2 then false
  else if n < 100 then isPrimeTrial n
  else if n % 2 == 0 then false
  else
    let rec splitTwo (d s : Nat) : Nat × Nat :=
      if h : d % 2 = 0 ∧ 0 < d then splitTwo (d / 2) (s + 1) else (d, s)
    termination_by d
    decreasing_by exact Nat.div_lt_self h.2 (by decide)
    let (d, s) := splitTwo (n - 1) 0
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

def factorPrimes (n : Nat) : List Nat :=
  if n ≤ 1 then []
  else
    let rec trialSmall (m d : Nat) (acc : List Nat) : Nat → Nat × List Nat
      | 0 => (m, acc)
      | fuel + 1 =>
        if d * d > m || d > 1000 then (m, acc)
        else if m % d == 0 then trialSmall (m / d) d (d :: acc) fuel
        else trialSmall m (if d == 2 then 3 else d + 2) acc fuel
    let (rem, small) := trialSmall n 2 [] (n.log2 + 1005)
    let rec factorBig (m : Nat) : List Nat :=
      if m ≤ 1 then []
      else if isProbablePrime m then [m]
      else
        let d := pollardRho m
        if 1 < d ∧ d < m then
          factorBig d ++ factorBig (m / d)
        else [m]
    termination_by m
    decreasing_by
      · omega
      · exact Nat.div_lt_self (by omega) (by omega)
    (small ++ factorBig rem).mergeSort (· ≤ ·)

def groupPrimePowers (ps : List Nat) : List (Nat × Nat) :=
  ps.foldr (init := []) fun p acc =>
    match acc with
    | (q, e) :: rest => if p == q then (q, e + 1) :: rest else (p, 1) :: acc
    | [] => [(p, 1)]

def factorPrimePowers (n : Nat) : List (Nat × Nat) :=
  groupPrimePowers (factorPrimes n)

def sigmaPrimePow (p e : Nat) : Nat :=
  let rec go (k term acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (term * p) (acc + term)
  go (e + 1) 1 0

def sigmaOfFactorization (fac : List (Nat × Nat)) : Nat :=
  fac.foldl (init := 1) fun acc (p, e) => acc * sigmaPrimePow p e

/-- Exact `σ(m₀²)` via the prime factorization of `m₀`. -/
def sigmaSq (m0 : Nat) : Nat :=
  let fac := factorPrimePowers m0
  fac.foldl (init := 1) fun acc (p, e) => acc * sigmaPrimePow p (2 * e)

/-- Tonelli–Shanks square root of `a (mod p)` for odd prime `p`. -/
def tonelliShanks (a p : Nat) : Option Nat :=
  let a := a % p
  if a == 0 then some 0
  else if p == 2 then some a
  else if modPow a ((p - 1) / 2) p != 1 then none
  else if p % 4 == 3 then some (modPow a ((p + 1) / 4) p)
  else
    let rec splitQ (q s : Nat) : Nat × Nat :=
      if h : q % 2 = 0 ∧ 0 < q then splitQ (q / 2) (s + 1) else (q, s)
    termination_by q
    decreasing_by exact Nat.div_lt_self h.2 (by decide)
    let (q, s) := splitQ (p - 1) 0
    let rec findZ (z : Nat) : Nat → Nat
      | 0 => z
      | fuel + 1 =>
        if modPow z ((p - 1) / 2) p == p - 1 then z else findZ (z + 1) fuel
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
          let b := modPow c (1 <<< (m - i - 1)) p
          let b2 := (b * b) % p
          loop i b2 ((t * b2) % p) ((r * b) % p)
        else r
    termination_by m
    some (loop s (modPow z q p) (modPow a q p) (modPow a ((q + 1) / 2) p))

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
        some (rRoots.mergeSort (· ≤ ·))

/-! ### Exact-Rational LLL Lattice Basis Reduction (`δ = 3/4`) -/

def vecDotInt (u v : Array Int) : Int :=
  (Array.zip u v).foldl (init := 0) fun acc (a, b) => acc + a * b

def vecDotRat (u v : Array ExactRat) : ExactRat :=
  (Array.zip u v).foldl (init := ExactRat.ofInt 0) fun acc (a, b) =>
    ExactRat.add acc (ExactRat.mul a b)

def vecSubScaledInt (u v : Array Int) (q : Int) : Array Int :=
  (Array.zip u v).map fun (a, b) => a - q * b

def vecSubScaledRat (u v : Array ExactRat) (mu : ExactRat) : Array ExactRat :=
  (Array.zip u v).map fun (a, b) => ExactRat.sub a (ExactRat.mul mu b)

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

/-- Standard LLL reduction with exact rational Gram–Schmidt and Lovász `δ = 3/4`. -/
def lllReduce (basis : Array (Array Int)) (maxIter : Nat := 200) : Array (Array Int) :=
  let n := basis.size
  if n ≤ 1 then basis
  else
    Id.run do
      let mut B := basis
      let mut k := 1
      let mut iter := 0
      let delta : ExactRat := ⟨3, 4⟩
      while k < n && iter < maxIter do
        iter := iter + 1
        let (_, mu0, _) := gramSchmidt B
        let mut mu := mu0
        -- Size reduction for j = k - 1 down to 0
        for off in [:k] do
          let j := k - 1 - off
          let mukj := mu[k]![j]!
          if ExactRat.absGtHalf mukj then
            let q := ExactRat.round mukj
            B := B.set! k (vecSubScaledInt B[k]! B[j]! q)
            let (_, mu', _) := gramSchmidt B
            mu := mu'
        let (_, mu1, normSq) := gramSchmidt B
        let muk := mu1[k]![k - 1]!
        let lhs := normSq[k]!
        let rhsFactor := ExactRat.sub delta (ExactRat.mul muk muk)
        let rhs := ExactRat.mul rhsFactor normSq[k - 1]!
        if ExactRat.le rhs lhs then
          k := k + 1
        else
          let tmp := B[k]!
          B := B.set! k B[k - 1]!
          B := B.set! (k - 1) tmp
          k := if k > 1 then k - 1 else 1
      return B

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

/-- Coppersmith-LLL small-roots search for `2(m₀ x)² + 1 ≡ 0 (mod D)` with `|x| ≤ X`. -/
def lllSmallRoots (m0 D X : Nat) : List Nat :=
  if D ≤ 1 || X == 0 then []
  else
    let coeff := (2 * m0 * m0) % D
    match modInv coeff D with
    | none => []
    | some c =>
      let dI : Int := (D : Int)
      let cI : Int := (c : Int)
      let xI : Int := (X : Int)
      let x2I : Int := xI * xI
      let basis : Array (Array Int) := #[
        #[dI, 0, 0],
        #[0, dI * xI, 0],
        #[cI, 0, x2I]
      ]
      let reduced := lllReduce basis
      let rawRoots := reduced.toList.flatMap fun v =>
        if v.size == 3 && v[1]! % xI == 0 && v[2]! % x2I == 0 then
          let a0 := v[0]!
          let a1 := v[1]! / xI
          let a2 := v[2]! / x2I
          solveQuadraticIntRoots a0 a1 a2
        else []
      let valid := rawRoots.filter fun r =>
        r > 0 && (2 * (m0 * r) ^ 2 + 1) % D == 0
      valid.mergeSort (· ≤ ·) |>.eraseDups

/-! ### Prefix Analysis, Candidate Verification & CLI -/

def isQpnCandidate (m0 m1 : Nat) : Bool :=
  if m0 == 0 || m1 == 0 || m1 % 2 == 0 || Nat.gcd m0 m1 != 1 then false
  else
    let s0 := sigmaSq m0
    let s1 := sigmaSq m1
    s0 * s1 == 2 * (m0 * m1) ^ 2 + 1

structure PrefixReport where
  m0 : Nat
  modulusD : Nat
  omegaD : Nat
  obstructedMod8 : Bool
  pinnedCount : Option Nat
  minValidResidue : Option Nat
  impliedLowerBound : Option Nat
  lllRoots : List Nat
  qpnCandidates : List Nat

def analyzePrefix (m0 : Nat) (lllBound : Nat) : PrefixReport :=
  let D := sigmaSq m0
  let facD := factorPrimePowers D
  let omegaD := facD.length
  let obstructed := facD.any fun (q, _) => q != 2 && (q % 8 == 5 || q % 8 == 7)
  if obstructed then
    { m0 := m0, modulusD := D, omegaD := omegaD, obstructedMod8 := true,
      pinnedCount := some 0, minValidResidue := none, impliedLowerBound := none,
      lllRoots := [], qpnCandidates := [] }
  else
    let pinnedOpt := enumerateMultiplierResidues m0 D facD
    let xBound := if lllBound > 0 then lllBound else max 2 (isqrt (isqrt D) + 1)
    let lll := lllSmallRoots m0 D xBound
    let minValidOpt := match pinnedOpt with
      | none => none
      | some rs =>
        let valid := rs.filter fun r => r % 2 == 1 && Nat.gcd m0 r == 1
        match valid with
        | [] => some D
        | r :: _ => some r
    let lbOpt := minValidOpt.map fun rMin => m0 * m0 * rMin * rMin
    let toCheck := (pinnedOpt.getD [] ++ lll).eraseDups
    let hits := toCheck.filter (isQpnCandidate m0)
    { m0 := m0, modulusD := D, omegaD := omegaD, obstructedMod8 := false,
      pinnedCount := pinnedOpt.map List.length,
      minValidResidue := minValidOpt,
      impliedLowerBound := lbOpt,
      lllRoots := lll,
      qpnCandidates := hits }

def PrefixReport.toJson (r : PrefixReport) : Json :=
  Json.mkObj [
    ("m0", Json.num r.m0),
    ("D", Json.num r.modulusD),
    ("omega_D", Json.num r.omegaD),
    ("obstructed_mod8", Json.bool r.obstructedMod8),
    ("pinned_residue_count", match r.pinnedCount with | some c => Json.num c | none => Json.null),
    ("min_valid_residue", match r.minValidResidue with | some v => Json.num v | none => Json.null),
    ("implied_lower_bound", match r.impliedLowerBound with | some b => Json.num b | none => Json.null),
    ("lll_small_roots", Json.arr (r.lllRoots.toArray.map Lean.toJson)),
    ("qpn_candidates", Json.arr (r.qpnCandidates.toArray.map Lean.toJson))
  ]

def defaultNearAbundantPrefixes : List Nat :=
  [7, 9, 15, 105, 441]

structure CliConfig where
  prefixes : List Nat := defaultNearAbundantPrefixes
  lllBound : Nat := 0
  jsonOutput : Bool := false
  showHelp : Bool := false

def parseArgs : List String → Except String CliConfig
  | [] => .ok {}
  | "--help" :: _ | "-h" :: _ => .ok { showHelp := true }
  | "--json" :: rest => do
    let cfg ← parseArgs rest
    pure { cfg with jsonOutput := true }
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
  | flag :: _ => .error s!"Unknown argument: {flag}"

def usageText : String :=
  "Usage: lake exe zsqrt2-hunter [--prefix <m0>] [--bound <X>] [--json] [--help]\n" ++
  "  --prefix <m0>  Analyze odd prefix m0 (may be repeated; default: [7, 9, 15, 105, 441])\n" ++
  "  --bound <X>    Small-root bound X for Coppersmith-LLL (default: floor(D^(1/4)) + 1)\n" ++
  "  --json         Emit machine-readable JSON output\n"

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
  let reports := cfg.prefixes.map fun m0 => analyzePrefix m0 cfg.lllBound
  if cfg.jsonOutput then
    let out := Json.mkObj [
      ("tool", Json.str "zsqrt2-hunter"),
      ("reports", Json.arr (reports.toArray.map PrefixReport.toJson))
    ]
    IO.println out.pretty
  else
    for r in reports do
      IO.println s!"m0={r.m0} D=sigma(m0^2)={r.modulusD} omega(D)={r.omegaD} mod8_obstructed={r.obstructedMod8} pinned={r.pinnedCount} rMin={r.minValidResidue} lb={r.impliedLowerBound} lll_roots={r.lllRoots} qpn_hits={r.qpnCandidates}"
  return 0

end Search.ZSqrt2Hunter

def main (args : List String) : IO UInt32 :=
  Search.ZSqrt2Hunter.run args
