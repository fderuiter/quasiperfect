import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Zero-Mathlib Pure-Kernel Reflective Core for `P^+(σ(N))` Smoothness Exclusion

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable functions
with ZERO Mathlib imports and ZERO `Lean.Data.Json` imports so kernel reduction
via `rfl`/`decide` is fast, deterministic, and easy to audit.

Consolidates the pure-kernel reflective helpers (`stripPrime`, `stripList`,
`allNotDvd`, `checkOddTree`) into one canonical module parameterized by bucket
list `rs : List Nat` and wired into polymorphic `RefutationTree` via
`SigmaSmoothnessLeaf`.

Verifies exhaustively over per-bucket odd-integer ranges for `B = 281`:
- `3 ≤ p < 65539` (`2^15 = 32,768` odd integers) for all 12 buckets
  `r ∈ R281 = {3, 5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113}`
- `65539 ≤ p < 262147` (`3 * 2^15 = 98,304` odd integers) for the 7 buckets
  `r ∈ R281_mid = {3, 5, 7, 11, 29, 89, 113}`
- `262147 ≤ p < 1048579` (`12 * 2^15 = 393,216` odd integers) for the 3 buckets
  `r ∈ R281_high = {3, 5, 29}`

Totaling `2,260,992` `(odd_int, r)` checks and confirming that `(p, r) = (7, 3)`
(`σ(7^2) = 57`) and `(p, r) = (3, 5)` (`σ(3^4) = 121`) are the ONLY pairs below
their per-bucket cutoffs `P_cut_281 r` for which `σ(p^(r - 1))` is `DForR281 r`-smooth.
-/

namespace UALBF.QPN.SigmaSmoothness281

abbrev modPow := NumberTheory.ReflectivePrimitives.modPow
abbrev sigmaPP := NumberTheory.ReflectivePrimitives.sigmaPP

/-- Flat pure-Init small-divisor compositeness check for odd `n > 31`:
    returns `true` only when `n` is divisible by a prime in `{3, 5, 7, 11, 13, 17, 19, 23, 29, 31}`
    strictly smaller than `n`. Uses only kernel-builtin `Nat.mod`/`Nat.beq`/`Nat.ble`. -/
def isSmallComp31 (n : Nat) : Bool :=
  cond (Nat.ble n 31) false
    (Nat.beq (Nat.mod n 3) 0 ||
     Nat.beq (Nat.mod n 5) 0 ||
     Nat.beq (Nat.mod n 7) 0 ||
     Nat.beq (Nat.mod n 11) 0 ||
     Nat.beq (Nat.mod n 13) 0 ||
     Nat.beq (Nat.mod n 17) 0 ||
     Nat.beq (Nat.mod n 19) 0 ||
     Nat.beq (Nat.mod n 23) 0 ||
     Nat.beq (Nat.mod n 29) 0 ||
     Nat.beq (Nat.mod n 31) 0)

/-- The 12 odd primes `r` dividing `q - 1` for some `q ∈ Q_{<281}`
    (`q < 281` prime with `q ≡ 1 or 3 (mod 8)`; Fermat prime `257 = 2^8 + 1` is inert). -/
def R281 : List Nat := [3, 5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113]

/-- The 7 buckets checked up to `P_cut = 262147`. -/
def R281_mid : List Nat := [3, 5, 7, 11, 29, 89, 113]

/-- The 3 dense buckets checked up to `P_cut = 1048579`. -/
def R281_high : List Nat := [3, 5, 29]

/-- Per-bucket cutoff `P_cut(r)` for Tier C (`B = 281`). -/
def P_cut_281 (r : Nat) : Nat :=
  match r with
  | 3 => 1048579
  | 5 => 1048579
  | 29 => 1048579
  | 7 => 262147
  | 11 => 262147
  | 89 => 262147
  | 113 => 262147
  | 13 => 65539
  | 17 => 65539
  | 23 => 65539
  | 41 => 65539
  | 53 => 65539
  | _ => 0

/-- The allowed prime factors `D_r = {q ∈ Q_{<281} | q = r ∨ q ≡ 1 (mod r)}`
    of `σ(p^(r - 1))` under the assumption that `σ(N)` is 280-smooth. -/
def DForR281 (r : Nat) : List Nat :=
  match r with
  | 3 => [3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241]
  | 5 => [11, 41, 131, 211, 241, 251]
  | 7 => [43, 113, 211]
  | 11 => [11, 67, 89]
  | 13 => [131]
  | 17 => [17, 137]
  | 23 => [139]
  | 29 => [59, 233]
  | 41 => [41, 83]
  | 53 => [107]
  | 89 => [89, 179]
  | 113 => [113, 227]
  | _ => []

/-- Unrolled modular exponentiation `p^r % m` for hot-path buckets `r ∈ {7, 11, 29, 89, 113}`
    with `modPow` fallback for other exponents. -/
def powModFast (p r m : Nat) : Nat :=
  let x := Nat.mod p m
  match r with
  | 7 =>
    let x2 := Nat.mod (Nat.mul x x) m
    let x3 := Nat.mod (Nat.mul x2 x) m
    let x6 := Nat.mod (Nat.mul x3 x3) m
    Nat.mod (Nat.mul x6 x) m
  | 11 =>
    let x2 := Nat.mod (Nat.mul x x) m
    let x4 := Nat.mod (Nat.mul x2 x2) m
    let x5 := Nat.mod (Nat.mul x4 x) m
    let x10 := Nat.mod (Nat.mul x5 x5) m
    Nat.mod (Nat.mul x10 x) m
  | 29 =>
    let x2 := Nat.mod (Nat.mul x x) m
    let x3 := Nat.mod (Nat.mul x2 x) m
    let x6 := Nat.mod (Nat.mul x3 x3) m
    let x7 := Nat.mod (Nat.mul x6 x) m
    let x14 := Nat.mod (Nat.mul x7 x7) m
    let x28 := Nat.mod (Nat.mul x14 x14) m
    Nat.mod (Nat.mul x28 x) m
  | 89 =>
    let x2 := Nat.mod (Nat.mul x x) m
    let x4 := Nat.mod (Nat.mul x2 x2) m
    let x5 := Nat.mod (Nat.mul x4 x) m
    let x10 := Nat.mod (Nat.mul x5 x5) m
    let x11 := Nat.mod (Nat.mul x10 x) m
    let x22 := Nat.mod (Nat.mul x11 x11) m
    let x44 := Nat.mod (Nat.mul x22 x22) m
    let x88 := Nat.mod (Nat.mul x44 x44) m
    Nat.mod (Nat.mul x88 x) m
  | 113 =>
    let x2 := Nat.mod (Nat.mul x x) m
    let x3 := Nat.mod (Nat.mul x2 x) m
    let x6 := Nat.mod (Nat.mul x3 x3) m
    let x7 := Nat.mod (Nat.mul x6 x) m
    let x14 := Nat.mod (Nat.mul x7 x7) m
    let x28 := Nat.mod (Nat.mul x14 x14) m
    let x56 := Nat.mod (Nat.mul x28 x28) m
    let x112 := Nat.mod (Nat.mul x56 x56) m
    Nat.mod (Nat.mul x112 x) m
  | _ => modPow p r m

/-- Direct upper bound on `q ^ v_q(s)` checking `q`, `q^2`, `q^3` (returns `0` if `q^3 ∣ s`). -/
def factorBoundDirect (s q : Nat) : Nat :=
  cond (Nat.beq (Nat.mod s q) 0)
    (let q2 := Nat.mul q q
     cond (Nat.beq (Nat.mod s q2) 0)
       (let q3 := Nat.mul q2 q
        cond (Nat.beq (Nat.mod s q3) 0) 0 q2)
       q)
    1

/-- Modular upper bound on `q ^ v_q(σ(p^(r - 1)))` using `powModFast` mod `q`, `q^2`, `q^3`
    (returns `0` if `q^3 ∣ p^r - 1`). -/
def factorBoundMod (p r q : Nat) : Nat :=
  cond (Nat.beq (Nat.mod p q) 1)
    (cond (Nat.beq q r) q 1)
    (cond (Nat.beq (powModFast p r q) 1)
      (let q2 := Nat.mul q q
       cond (Nat.beq (powModFast p r q2) 1)
         (let q3 := Nat.mul q2 q
          cond (Nat.beq (powModFast p r q3) 1) 0 q2)
         q)
      1)

/-- Repeatedly divides `v` by `q` while `v % q == 0`, with bounded fuel. -/
def stripPrime (q : Nat) : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v =>
    cond (Nat.beq (Nat.mod v q) 0)
      (stripPrime q fuel (Nat.div v q))
      v

/-- Strips prime factors in `ds` from `v` (up to 150 divisions per prime). -/
def stripList : List Nat → Nat → Nat
  | [], v => v
  | q :: qs, v => stripList qs (stripPrime q 150 v)

/-- Checks that no `q ∈ ds` divides `v`. -/
def allNotDvd : List Nat → Nat → Bool
  | [], _ => true
  | q :: qs, v =>
    cond (Nat.beq (Nat.mod v q) 0) false (allNotDvd qs v)

/-- Flat non-smoothness checker for `r = 3` (`s = 1 + p + p^2`). -/
def checkR3 (p : Nat) : Bool :=
  let s := Nat.add 1 (Nat.add p (Nat.mul p p))
  let b :=
    Nat.mul (factorBoundDirect s 3)
    (Nat.mul (factorBoundDirect s 19)
    (Nat.mul (factorBoundDirect s 43)
    (Nat.mul (factorBoundDirect s 67)
    (Nat.mul (factorBoundDirect s 73)
    (Nat.mul (factorBoundDirect s 97)
    (Nat.mul (factorBoundDirect s 139)
    (Nat.mul (factorBoundDirect s 163)
    (Nat.mul (factorBoundDirect s 193)
    (Nat.mul (factorBoundDirect s 211)
             (factorBoundDirect s 241))))))))))
  cond (Nat.blt 0 b && Nat.blt b s) true
    (let v := stripList (DForR281 3) s
     Nat.blt 1 v && allNotDvd (DForR281 3) v)

/-- Flat non-smoothness checker for `r = 5` (`s = 1 + p + p^2 + p^3 + p^4`). -/
def checkR5 (p : Nat) : Bool :=
  let p2 := Nat.mul p p
  let p4 := Nat.mul p2 p2
  let s := Nat.add 1 (Nat.add p (Nat.add p2 (Nat.add (Nat.mul p2 p) p4)))
  let b :=
    Nat.mul (factorBoundDirect s 11)
    (Nat.mul (factorBoundDirect s 41)
    (Nat.mul (factorBoundDirect s 131)
    (Nat.mul (factorBoundDirect s 211)
    (Nat.mul (factorBoundDirect s 241)
             (factorBoundDirect s 251)))))
  cond (Nat.blt 0 b && Nat.blt b s) true
    (let v := stripList (DForR281 5) s
     Nat.blt 1 v && allNotDvd (DForR281 5) v)

/-- Generic modular smooth-part product bound over `ds`. -/
def prodFactorBoundMod (p r : Nat) : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul (factorBoundMod p r q) (prodFactorBoundMod p r qs)

/-- Verifies that `σ(p^(r - 1))` is NOT `DForR281 r`-smooth (for prime `p ≥ 3`, `r ∈ R281`). -/
def checkNotSmooth281 (p r : Nat) : Bool :=
  match r with
  | 3 => checkR3 p
  | 5 => checkR5 p
  | _ =>
    let ds := DForR281 r
    let b := prodFactorBoundMod p r ds
    cond (Nat.blt 0 b && Nat.ble b (Nat.mul p p)) true
      (let v := stripList ds (sigmaPP p (Nat.sub r 1))
       Nat.blt 1 v && allNotDvd ds v)

/-- Checks all `r ∈ rs` for an odd prime `p`, allowing only `(p = 7, r = 3)` and `(p = 3, r = 5)`. -/
def checkPrimeRs (p : Nat) : List Nat → Bool
  | [] => true
  | r :: rs =>
    let isException := (Nat.beq p 7 && Nat.beq r 3) || (Nat.beq p 3 && Nat.beq r 5)
    let ok := cond isException true (checkNotSmooth281 p r)
    cond ok (checkPrimeRs p rs) false

/-- Checks a single odd candidate `p ≥ 3` against bucket list `rs`. -/
def checkOddCandidate (rs : List Nat) (p : Nat) : Bool :=
  cond (isSmallComp31 p) true (checkPrimeRs p rs)

/-- Binary-tree range checker over `2^d` consecutive odd integers
    `lo, lo + 2, ..., lo + 2 * (2^d - 1)` for bucket list `rs`. -/
def checkOddTree (rs : List Nat) (lo : Nat) : Nat → Bool
  | 0 => checkOddCandidate rs lo
  | d + 1 =>
    cond (checkOddTree rs lo d)
      (checkOddTree rs (Nat.add lo (Nat.shiftLeft 1 (Nat.add d 1))) d)
      false

/-- Per-verifier leaf payload for `SigmaSmoothness281` range checks. -/
structure SigmaSmoothnessLeaf where
  rs : List Nat
  lo : Nat
  depth : Nat
  deriving Repr, DecidableEq

/-- Parameterized `RefutationTree` specialized to `SigmaSmoothnessLeaf` leaves. -/
abbrev SigmaSmoothnessTree := UALBF.Kernel.RefutationTree SigmaSmoothnessLeaf

/-- Executable leaf checker for `SigmaSmoothnessLeaf`. -/
def checkSigmaSmoothnessLeaf (leaf : SigmaSmoothnessLeaf) : Bool :=
  checkOddTree leaf.rs leaf.lo leaf.depth

/-! ### `B = 331` Reflective Core (`|Q_<331| = 30`, 13 buckets, `8,126,464` checks) -/

/-- Odd primes in `[7, 199]` used for the single-GCD compositeness filter `M_comp_199`. -/
def smallPrimes199 : List Nat :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199]

/-- Product of all odd primes in `[7, 199]` (`smallPrimes199.prod`). -/
def M_comp_199 : Nat :=
  259997401389448718441639970210993795889599892996785031503101082495617051205490027

/-- Product of the 14 primes in `DForR331 3`. -/
def M_r3_331 : Nat := 7031388080386403515872061131

/-- Product of the 7 primes in `DForR331 5`. -/
def M_r5_331 : Nat := 211898253301361

/-- All 45 odd primes `< 210` checked directly before wheel-30 block `b = 7` (`30 * 7 = 210`). -/
def smallOddPrimes210 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199]

/-- Repeatedly divides out `gcd(v, M)` until `gcd(v, M) = 1`, returning `true` iff `v > 1`
    (proving `v` has a prime factor not dividing `M`). Uses kernel-builtin `Nat.gcd`. -/
def stripGcd (M : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, v =>
    let g := Nat.gcd v M
    cond (Nat.beq g 1) (Nat.blt 1 v) (stripGcd M fuel (Nat.div v g))

/-- The 13 odd primes `r` dividing `q - 1` for some `q ∈ Q_{<331}`
    (`q < 331` prime with `q ≡ 1 or 3 (mod 8)`; `|Q_{<331}| = 30`). -/
def R331 : List Nat := [3, 5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113]

/-- The 9 buckets checked up to `P_cut = 262147`. -/
def R331_t2 : List Nat := [3, 5, 7, 11, 13, 17, 29, 89, 113]

/-- The 4 buckets checked up to `P_cut = 1048579`. -/
def R331_t3 : List Nat := [3, 5, 7, 29]

/-- The 2 dense buckets checked up to `P_cut = 4194307`. -/
def R331_t4 : List Nat := [3, 5]

/-- The single densest bucket checked up to `P_cut = 8388611`. -/
def R331_t5 : List Nat := [5]

/-- Per-bucket cutoff `P_cut(r)` for `B = 331` (total `8,126,464` `(odd_int, r)` checks). -/
def P_cut_331 (r : Nat) : Nat :=
  match r with
  | 3 => 4194307
  | 5 => 8388611
  | 7 => 1048579
  | 29 => 1048579
  | 11 => 262147
  | 13 => 262147
  | 17 => 262147
  | 89 => 262147
  | 113 => 262147
  | 23 => 65539
  | 41 => 65539
  | 47 => 65539
  | 53 => 65539
  | _ => 0

/-- The allowed prime factors `D_r = {q ∈ Q_{<331} | q = r ∨ q ≡ 1 (mod r)}`
    of `σ(p^(r - 1))` under the assumption that `σ(N)` is 330-smooth. -/
def DForR331 (r : Nat) : List Nat :=
  match r with
  | 3 => [3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313]
  | 5 => [11, 41, 131, 211, 241, 251, 281]
  | 7 => [43, 113, 211, 281]
  | 11 => [11, 67, 89]
  | 13 => [131, 313]
  | 17 => [17, 137, 307]
  | 23 => [139]
  | 29 => [59, 233]
  | 41 => [41, 83]
  | 47 => [283]
  | 53 => [107]
  | 89 => [89, 179]
  | 113 => [113, 227]
  | _ => []

/-- Pure-kernel GCD non-smoothness checker for `r = 3` at `B = 331` (14 primes, `s = 1 + p + p^2`). -/
def checkR3_331 (p : Nat) : Bool :=
  let s := Nat.add 1 (Nat.add p (Nat.mul p p))
  stripGcd M_r3_331 50 s

/-- Pure-kernel GCD non-smoothness checker for `r = 5` at `B = 331`
    (7 primes, `s = 1 + p + p^2 + p^3 + p^4`). -/
def checkR5_331 (p : Nat) : Bool :=
  let p2 := Nat.mul p p
  let p4 := Nat.mul p2 p2
  let s := Nat.add 1 (Nat.add p (Nat.add p2 (Nat.add (Nat.mul p2 p) p4)))
  stripGcd M_r5_331 50 s

/-- Verifies that `σ(p^(r - 1))` is NOT `DForR331 r`-smooth (for prime `p ≥ 3`, `r ∈ R331`). -/
def checkNotSmooth331 (p r : Nat) : Bool :=
  match r with
  | 3 => checkR3_331 p
  | 5 => checkR5_331 p
  | _ =>
    let ds := DForR331 r
    let b := prodFactorBoundMod p r ds
    cond (Nat.blt 0 b && Nat.ble b (Nat.mul p p)) true
      (let v := stripList ds (sigmaPP p (Nat.sub r 1))
       Nat.blt 1 v && allNotDvd ds v)

/-- Checks all `r ∈ rs` for an odd prime `p` at `B = 331`, allowing only
    `(p = 7, r = 3)`, `(p = 17, r = 3)`, and `(p = 3, r = 5)`. -/
def checkPrimeRs331 (p : Nat) : List Nat → Bool
  | [] => true
  | r :: rs =>
    let isException :=
      (Nat.beq p 7 && Nat.beq r 3) ||
      (Nat.beq p 17 && Nat.beq r 3) ||
      (Nat.beq p 3 && Nat.beq r 5)
    let ok := cond isException true (checkNotSmooth331 p r)
    cond ok (checkPrimeRs331 p rs) false

/-- Checks all small odd primes in `ps` against bucket list `rs` at `B = 331`. -/
def checkPrimeList331 (rs : List Nat) : List Nat → Bool
  | [] => true
  | p :: ps => cond (checkPrimeRs331 p rs) (checkPrimeList331 rs ps) false

/-- Checks a single wheel-30 candidate `p ≥ 210` against bucket list `rs` at `B = 331`,
    skipping numbers with a prime factor in `[7, 199]` via one `Nat.gcd` call. -/
def checkWheelCand331 (rs : List Nat) (p : Nat) : Bool :=
  cond (Nat.blt 1 (Nat.gcd p M_comp_199)) true (checkPrimeRs331 p rs)

/-- Checks the 8 wheel-30 residues `{1, 7, 11, 13, 17, 19, 23, 29}` in block `30 * b`. -/
def checkBlock30_331 (rs : List Nat) (b : Nat) : Bool :=
  let base := Nat.mul 30 b
  cond (checkWheelCand331 rs (Nat.add base 1))
  (cond (checkWheelCand331 rs (Nat.add base 7))
  (cond (checkWheelCand331 rs (Nat.add base 11))
  (cond (checkWheelCand331 rs (Nat.add base 13))
  (cond (checkWheelCand331 rs (Nat.add base 17))
  (cond (checkWheelCand331 rs (Nat.add base 19))
  (cond (checkWheelCand331 rs (Nat.add base 23))
        (checkWheelCand331 rs (Nat.add base 29)) false) false) false) false) false) false) false

/-- Binary-tree wheel-30 range checker over `2^d` consecutive blocks `lo, lo + 1, ..., lo + 2^d - 1`. -/
def checkWheelTree331 (rs : List Nat) (lo : Nat) : Nat → Bool
  | 0 => checkBlock30_331 rs lo
  | d + 1 =>
    cond (checkWheelTree331 rs lo d)
      (checkWheelTree331 rs (Nat.add lo (Nat.shiftLeft 1 d)) d)
      false

/-- Linear span of `n` consecutive wheel-30 binary trees of depth `d` starting at block `lo`. -/
def checkWheelSpan331 (rs : List Nat) (lo d : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    cond (checkWheelTree331 rs lo d)
      (checkWheelSpan331 rs (Nat.add lo (Nat.shiftLeft 1 d)) d n)
      false

/-- Per-verifier leaf payload for `SigmaSmoothness331` wheel-30 range checks. -/
structure SigmaSmoothness331Leaf where
  rs : List Nat
  lo : Nat
  depth : Nat
  deriving Repr, DecidableEq

/-- Parameterized `RefutationTree` specialized to `SigmaSmoothness331Leaf` leaves. -/
abbrev SigmaSmoothness331Tree := UALBF.Kernel.RefutationTree SigmaSmoothness331Leaf

/-- Executable leaf checker for `SigmaSmoothness331Leaf`. -/
def checkSigmaSmoothness331Leaf (leaf : SigmaSmoothness331Leaf) : Bool :=
  checkWheelTree331 leaf.rs leaf.lo leaf.depth

/-! ### Mod-8 Residue-Skipping Wheel-30 Tree & Span Checkers -/

/-- Mod-8 residue-skipping wheel-30 block checker for block `30 * b`:
    - `mode = 1` (`p ≡ 1, 7 mod 8`, e.g. `r ∈ {3, 11}`)
    - `mode = 2` (`p ≡ 3, 7 mod 8`, e.g. `r = 5`)
    - `mode = 3` (`p ≡ 5, 7 mod 8`, e.g. `r = 7`)
    - `mode = 0` (default): all 8 wheel-30 residues `{1, 7, 11, 13, 17, 19, 23, 29}`. -/
def checkBlock30Mod8 (cand : Nat → Bool) (mode b : Nat) : Bool :=
  let base := Nat.mul 30 b
  match mode with
  | 1 =>
    match Nat.mod b 4 with
    | 0 => cand (Nat.add base 1) && cand (Nat.add base 7) && cand (Nat.add base 17) && cand (Nat.add base 23)
    | 1 => cand (Nat.add base 1) && cand (Nat.add base 11) && cand (Nat.add base 17) && cand (Nat.add base 19)
    | 2 => cand (Nat.add base 11) && cand (Nat.add base 13) && cand (Nat.add base 19) && cand (Nat.add base 29)
    | _ => cand (Nat.add base 7) && cand (Nat.add base 13) && cand (Nat.add base 23) && cand (Nat.add base 29)
  | 2 =>
    match Nat.mod b 2 with
    | 0 => cand (Nat.add base 7) && cand (Nat.add base 11) && cand (Nat.add base 19) && cand (Nat.add base 23)
    | _ => cand (Nat.add base 1) && cand (Nat.add base 13) && cand (Nat.add base 17) && cand (Nat.add base 29)
  | 3 =>
    match Nat.mod b 4 with
    | 0 => cand (Nat.add base 7) && cand (Nat.add base 13) && cand (Nat.add base 23) && cand (Nat.add base 29)
    | 1 => cand (Nat.add base 1) && cand (Nat.add base 7) && cand (Nat.add base 17) && cand (Nat.add base 23)
    | 2 => cand (Nat.add base 1) && cand (Nat.add base 11) && cand (Nat.add base 17) && cand (Nat.add base 19)
    | _ => cand (Nat.add base 11) && cand (Nat.add base 13) && cand (Nat.add base 19) && cand (Nat.add base 29)
  | _ =>
    cand (Nat.add base 1) && cand (Nat.add base 7) && cand (Nat.add base 11) && cand (Nat.add base 13) &&
    cand (Nat.add base 17) && cand (Nat.add base 19) && cand (Nat.add base 23) && cand (Nat.add base 29)

/-- Binary-tree mod-8 wheel-30 range checker over `2^d` consecutive blocks `lo .. lo + 2^d - 1`. -/
def checkWheelTreeMod8 (cand : Nat → Bool) (mode lo : Nat) : Nat → Bool
  | 0 => checkBlock30Mod8 cand mode lo
  | d + 1 =>
    cond (checkWheelTreeMod8 cand mode lo d)
      (checkWheelTreeMod8 cand mode (Nat.add lo (Nat.shiftLeft 1 d)) d)
      false

/-- Linear span of `n` consecutive mod-8 wheel-30 binary trees of depth `d` starting at `lo`. -/
def checkWheelSpanMod8 (cand : Nat → Bool) (mode lo d : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    cond (checkWheelTreeMod8 cand mode lo d)
      (checkWheelSpanMod8 cand mode (Nat.add lo (Nat.shiftLeft 1 d)) d n)
      false

end UALBF.QPN.SigmaSmoothness281
