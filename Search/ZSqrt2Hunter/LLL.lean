import Search.ZSqrt2Hunter.Factoring

/-!
# Exact-Rational LLL Lattice Reduction and Coppersmith Small-Root Solver
-/

namespace Search.ZSqrt2Hunter

open Lean
open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.Certificate.QuadFormNeg2Cert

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


end Search.ZSqrt2Hunter
