import UALBF.ManifestConstants

/-!
# Zero-Mathlib Pure-Kernel Smoothness-Straddle Reflective Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) certificate data types
and executable verifier functions, with ZERO Mathlib imports and ZERO `Lean.Data.Json`
imports so kernel reduction via `rfl`/`decide` is fast and `rust-lld` links cleanly.

Modeled on `UALBF/QPN/Div3Omega8Core.lean`, this module provides a reusable reflective
checker `verifySmoothnessBound` for proving unconditional lower bounds `P^+(N) ≥ B` on
the largest prime factor of any quasiperfect number `N`:
1. Exhaustive odd-prime pool completeness (`checkOddPrimePool`),
2. Partitioned Euler-window bounds (`2 < ∏ p/(p-1) < 20094/10000` for `3 ∈ S`,
   `< 20069/10000` for `3 ∉ S`),
3. Proven `ω(N)` lower bounds (`≥ 7` for `3 ∣ N`, `≥ 9` for `3 ∤ N`, `≥ 15` for `gcd(N, 15) = 1`),
4. Local exponent filters (Cattaneo mod-8 rules, Hagis-Cohen mod-3 rule, pairwise
   coprimality `gcd(N, σ(N)) = 1`, and explicit prime-divisor mod-8 witnesses `r ∣ σ(p^v)`
   checked in-kernel by `isPrimeBool`),
5. Recursive depth-bounded exponent straddling (`v_q = v_lo` starvation vs `v_q ≥ v_next`
   overflow).
-/

namespace UALBF.QPN.SmoothnessStraddle

/-! ### Part 1: Pure-Kernel Primality and Compositeness Checks -/

def checkDiv6 (n d : Nat) : Bool :=
  cond (Nat.blt n (Nat.mul d d)) false
    (cond (Nat.beq (Nat.mod n d) 0) (Nat.blt d n)
      (cond (Nat.beq (Nat.mod n (Nat.add d 2)) 0) (Nat.blt (Nat.add d 2) n) false))

def hasDivTree (n : Nat) : Nat → Nat → Bool
  | 0, d => checkDiv6 n d
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) false
      (cond (hasDivTree n k d) true
        (hasDivTree n k (Nat.add d (Nat.mul 6 (Nat.shiftLeft 1 k)))))

def isComposite (n : Nat) : Bool :=
  cond (Nat.ble n 1) true
    (cond (Nat.beq n 2) false
      (cond (Nat.beq (Nat.mod n 2) 0) true
        (cond (Nat.beq n 3) false
          (cond (Nat.beq (Nat.mod n 3) 0) true
            (hasDivTree n 7 5)))))

def noDivRange (n : Nat) : Nat → Nat → Bool
  | 0, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (!(Nat.beq (Nat.mod n d) 0))
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (noDivRange n k d)
        (noDivRange n k (Nat.add d (Nat.shiftLeft 1 k)))
        false)

def noDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (Nat.beq (Nat.mod n d) 0) false
        (noDivisorFrom n (Nat.add d 1) fuel))

def isPrimeBool (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.blt q (Nat.mul 1026 1026))
        (noDivRange q 10 2)
        (noDivisorFrom q 2 q)))

/-! ### Part 2: List & Pool Completeness Primitives -/

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => cond (Nat.beq x y) true (memNat x ys)

def isStrictlyIncreasingFrom (lo : Nat) : List Nat → Bool
  | [] => true
  | p :: ps => Nat.blt lo p && isStrictlyIncreasingFrom p ps

def allOddPrimesLt (B : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    isPrimeBool p && Nat.beq (Nat.mod p 2) 1 && Nat.blt p B && allOddPrimesLt B ps

def allOddCoveredAux (primes : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (cond (memNat x primes) true (isComposite x))
      (allOddCoveredAux primes steps (Nat.add x 2))
      false

/-- Verifies that `primes` is strictly increasing, consists solely of odd primes `< B`,
    and covers every odd integer `3 ≤ x < B` (all uncovered odd integers are composite). -/
def checkOddPrimePool (B : Nat) (primes : List Nat) : Bool :=
  isStrictlyIncreasingFrom 2 primes &&
  allOddPrimesLt B primes &&
  allOddCoveredAux primes (Nat.div (Nat.sub B 2) 2) 3

/-! ### Part 3: Exact Arithmetic and Euler-Window Bounds -/

def sigmaPP (p e : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow p (Nat.add e 1)) 1) (Nat.sub p 1)

def prodList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul q (prodList qs)

def prodPredList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul (Nat.sub q 1) (prodPredList qs)

/-- Partitioned Euler-ceiling check backed by `qpn_totient_bound_div_3` (`< 20094/10000`)
    and `qpn_totient_bound_coprime_3` (`< 20069/10000`). -/
def isEulerCeilingExceeded (has3 : Bool) (eNum eDen : Nat) : Bool :=
  cond has3
    (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_NUM eDen)
      (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_DEN eNum))
    (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM eDen)
      (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN eNum))

/-! ### Part 4: Local Exponent Filters and Depth-Bounded Straddling -/

structure Entry where
  p : Nat
  e : Nat
  fixed : Bool
deriving Repr

def lNumOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul (sigmaPP x.p x.e) (lNumOf xs)

def lDenOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul (Nat.pow x.p x.e) (lDenOf xs)

def uNumOf : List Entry → Nat
  | [] => 1
  | x :: xs =>
    let fac := cond x.fixed (sigmaPP x.p x.e) x.p
    Nat.mul fac (uNumOf xs)

def uDenOf : List Entry → Nat
  | [] => 1
  | x :: xs =>
    let fac := cond x.fixed (Nat.pow x.p x.e) (Nat.sub x.p 1)
    Nat.mul fac (uDenOf xs)

def getEntry? : Nat → List Entry → Option Entry
  | _, [] => none
  | 0, x :: _ => some x
  | i + 1, _ :: xs => getEntry? i xs

def updateEntry (idx : Nat) (e' : Nat) (f' : Bool) : List Entry → List Entry
  | [] => []
  | x :: xs =>
    match idx with
    | 0 => { x with e := e', fixed := f' } :: xs
    | i + 1 => x :: updateEntry i e' f' xs

/-- Local exponent exclusion witness proving `v_p(N) ≠ e` for an even `e`:
    - `mod8`: Cattaneo mod-8 rules (`p ≡ 3 → 4 ∣ v_p`, `p ≡ 5 → v_p % 8 ∈ {0, 6}`,
      `p ≡ 1 → v_p % 8 ∈ {0, 2}`).
    - `mod3`: Hagis-Cohen mod-3 rule (`3 ∣ N ∧ p ≡ 1 (mod 3) → 3 ∤ (v_p + 1)`).
    - `coprime q`: `q ∈ S` divides `σ(p^e)`, contradicting `gcd(N, σ(N)) = 1`.
    - `primeMod8 r`: `r` is prime (verified in-kernel by `isPrimeBool r`), `r % 8 ∈ {5, 7}`,
      and `r ∣ σ(p^e)`, contradicting Legendre-Cattaneo. -/
inductive ExpWitness where
  | mod8 : ExpWitness
  | mod3 : ExpWitness
  | coprime (q : Nat) : ExpWitness
  | primeMod8 (r : Nat) : ExpWitness
deriving Repr

def checkExpWitness (has3 : Bool) (primesInS : List Nat) (p e : Nat) : ExpWitness → Bool
  | .mod8 =>
    let pm8 := Nat.mod p 8
    cond (Nat.beq pm8 3) (!(Nat.beq (Nat.mod e 4) 0))
      (cond (Nat.beq pm8 5) (!(Nat.beq (Nat.mod e 8) 0) && !(Nat.beq (Nat.mod e 8) 6))
        (cond (Nat.beq pm8 1) (!(Nat.beq (Nat.mod e 8) 0) && !(Nat.beq (Nat.mod e 8) 2))
          false))
  | .mod3 =>
    has3 && Nat.beq (Nat.mod p 3) 1 && Nat.beq (Nat.mod (Nat.add e 1) 3) 0
  | .coprime q =>
    memNat q primesInS && Nat.beq (Nat.mod (sigmaPP p e) q) 0
  | .primeMod8 r =>
    isPrimeBool r &&
    (Nat.beq (Nat.mod r 8) 5 || Nat.beq (Nat.mod r 8) 7) &&
    Nat.beq (Nat.mod (sigmaPP p e) r) 0

/-- Verifies that every even exponent `cur, cur+2, ..., target-2` is excluded by the
    corresponding witness in the list, advancing a lower bound `v_p(N) ≥ cur` to
    `v_p(N) ≥ target`. -/
def checkExpGap (has3 : Bool) (primesInS : List Nat) (p cur target : Nat) :
    List ExpWitness → Bool
  | [] => Nat.beq cur target
  | w :: ws =>
    Nat.blt cur target &&
    checkExpWitness has3 primesInS p cur w &&
    checkExpGap has3 primesInS p (Nat.add cur 2) target ws

/-- Recursive depth-bounded exponent-straddling refutation tree for a fixed prime set `S`. -/
inductive StraddleTree where
  | starve : StraddleTree
  | overflow : StraddleTree
  | split (idx : Nat) (nextE : Nat) (gapWits : List ExpWitness)
      (loFixed : StraddleTree) (hiGe : StraddleTree) : StraddleTree
deriving Repr

def checkStraddle (has3 : Bool) (primesInS : List Nat) (entries : List Entry) :
    Nat → StraddleTree → Bool
  | 0, _ => false
  | _ + 1, .starve =>
    Nat.ble (uNumOf entries) (Nat.mul 2 (uDenOf entries))
  | _ + 1, .overflow =>
    let lN := lNumOf entries
    let lD := lDenOf entries
    Nat.blt (Nat.mul 2 lD) lN && Nat.blt lD (Nat.mul (Nat.sub lN (Nat.mul 2 lD)) lD)
  | fuel + 1, .split idx nextE gapWits loFixed hiGe =>
    match getEntry? idx entries with
    | none => false
    | some ent =>
      cond ent.fixed false
        (Nat.blt ent.e nextE &&
         checkExpGap has3 primesInS ent.p (Nat.add ent.e 2) nextE gapWits &&
         checkStraddle has3 primesInS (updateEntry idx ent.e true entries) fuel loFixed &&
         checkStraddle has3 primesInS (updateEntry idx nextE false entries) fuel hiGe)

/-! ### Part 5: Subset Straddle Certificate and Reflective DFS Verifier -/

structure SubsetStraddleCert where
  initExps : List (Nat × List ExpWitness)
  tree : StraddleTree
deriving Repr

def buildInitEntries (has3 : Bool) (primesInS : List Nat) :
    List Nat → List (Nat × List ExpWitness) → Option (List Entry)
  | [], [] => some []
  | p :: ps, (e0, wits) :: ws =>
    cond (Nat.ble 2 e0 && checkExpGap has3 primesInS p 2 e0 wits)
      (match buildInitEntries has3 primesInS ps ws with
       | none => none
       | some rest => some ({ p := p, e := e0, fixed := false } :: rest))
      none
  | _, _ => none

def checkSubsetStraddle (has3 : Bool) (chosen : List Nat) (fuel : Nat)
    (sc : SubsetStraddleCert) : Bool :=
  match buildInitEntries has3 chosen chosen sc.initExps with
  | none => false
  | some entries => checkStraddle has3 chosen entries fuel sc.tree

inductive BTree (α : Type) where
  | empty : BTree α
  | node (k : Nat) (v : α) (l r : BTree α) : BTree α
deriving Repr

def lookupBTree {α : Type} (x : Nat) : BTree α → Option α
  | .empty => none
  | .node k v l r =>
    cond (Nat.beq x k) (some v)
      (cond (Nat.blt x k) (lookupBTree x l) (lookupBTree x r))

/-- Reflective DFS over all subsets of `rest`, pruning by:
    1. Partitioned Euler ceiling (`20094/10000` for `3 ∈ S`, `20069/10000` for `3 ∉ S`),
    2. Euler floor (`∏_{p ∈ chosen ∪ rest} p/(p-1) ≤ 2`),
    3. Proven omega lower bounds (`≥ 7` for `3 ∈ S`, `≥ 9` for `3 ∉ S`, `≥ 15` for `3, 5 ∉ S`),
    and dispatching surviving subsets to `checkSubsetStraddle` via bitmask lookup in `certs`. -/
def checkSmoothnessDFS (certs : BTree SubsetStraddleCert) (fuel : Nat) :
    List Nat → List Nat → Bool → Bool → Nat → Nat → Nat → Nat → Nat → Bool
  | rest, chosen, has3, has5, count, eNum, eDen, mask, bit =>
    let no3 := !has3 && !(memNat 3 rest)
    let no5 := !has5 && !(memNat 5 rest)
    -- 1. Partitioned Euler ceiling check
    cond (cond has3 (isEulerCeilingExceeded true eNum eDen)
           (cond no3 (isEulerCeilingExceeded false eNum eDen) false)) true
      -- 2. Euler floor (starvation) check
      (cond (Nat.ble (Nat.mul eNum (prodList rest))
              (Nat.mul 2 (Nat.mul eDen (prodPredList rest)))) true
        -- 3. Proven omega lower bounds
        (let maxCount := Nat.add count rest.length
         let omegaPruned :=
           cond has3 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
             (cond no3
               (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
               false)
         cond omegaPruned true
           (match rest with
            | [] =>
              match lookupBTree mask certs with
              | none => false
              | some sc => checkSubsetStraddle has3 chosen fuel sc
            | p :: ps =>
              let nextBit := Nat.mul bit 2
              checkSmoothnessDFS certs fuel ps (p :: chosen)
                (has3 || Nat.beq p 3) (has5 || Nat.beq p 5)
                (Nat.add count 1) (Nat.mul eNum p) (Nat.mul eDen (Nat.sub p 1))
                (Nat.add mask bit) nextBit &&
              checkSmoothnessDFS certs fuel ps chosen
                has3 has5 count eNum eDen mask nextBit)))

/-- Top-level pure-kernel smoothness-straddle verifier for `P^+(N) ≥ B`. -/
def verifySmoothnessBound (B : Nat) (primes : List Nat) (fuel : Nat)
    (certs : BTree SubsetStraddleCert) : Bool :=
  checkOddPrimePool B primes &&
  checkSmoothnessDFS certs fuel primes [] false false 0 1 1 0 1

end UALBF.QPN.SmoothnessStraddle
