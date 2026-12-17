import NumberTheory.ReflectivePrimitives
/-!
# Zero-Mathlib Pure-Kernel Reflective Core for `P^+(σ(N)) ≥ 139`

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable functions
with ZERO Mathlib imports and ZERO `Lean.Data.Json` imports so kernel reduction
via `rfl` is fast, deterministic, and easy to audit.

Verifies exhaustively over all odd integers `3 ≤ p < 65539` (`P_cut = 16^4 + 3`,
covering all 6,542 odd primes `p ≤ 65538`) and all 9 odd primes
`r ∈ R(Q_{<139}) = {3, 5, 7, 11, 13, 17, 29, 41, 53}` that `(p, r) = (7, 3)`
(`σ(7^2) = 57`) and `(p, r) = (3, 5)` (`σ(3^4) = 121`) are the ONLY pairs
for which `σ(p^(r - 1))` is `D_r`-smooth.
-/

namespace UALBF.QPN.SigmaSmoothness139

abbrev isComposite := NumberTheory.ReflectivePrimitives.isComposite
abbrev modPow := NumberTheory.ReflectivePrimitives.modPow
abbrev sigmaPP := NumberTheory.ReflectivePrimitives.sigmaPP

/-- The 9 odd primes `r` dividing `q - 1` for some `q ∈ Q_{<139}`
    (`q < 139` prime with `q ≡ 1 or 3 (mod 8)`). -/
def R139 : List Nat := [3, 5, 7, 11, 13, 17, 29, 41, 53]

/-- The allowed prime factors `D_r = {q ∈ Q_{<139} | q = r ∨ q ≡ 1 (mod r)}`
    of `σ(p^(r - 1))` under the assumption that `σ(N)` is 138-smooth. -/
def DForR (r : Nat) : List Nat :=
  match r with
  | 3 => [3, 19, 43, 67, 73, 97]
  | 5 => [11, 41, 131]
  | 7 => [43, 113]
  | 11 => [11, 67, 89]
  | 13 => [131]
  | 17 => [17, 137]
  | 29 => [59]
  | 41 => [41, 83]
  | 53 => [107]
  | _ => []

/-- Fast modular non-divisibility check: returns `true` only when no `q ∈ ds`
    divides `σ(p^(r - 1))`.
    - If `p % q == 1`, then `σ(p^(r - 1)) ≡ r (mod q)`, so `q ∤ σ(p^(r - 1))` iff `r % q ≠ 0`.
    - If `p % q ≠ 1`, then `q ∣ σ(p^(r - 1)) → p^r ≡ 1 (mod q)`, so `modPow p r q ≠ 1`
      implies `q ∤ σ(p^(r - 1))`. -/
def allNotDvdSigmaMod (p r : Nat) : List Nat → Bool
  | [] => true
  | q :: qs =>
    let ok :=
      cond (Nat.beq (Nat.mod p q) 1)
        (!(Nat.beq (Nat.mod r q) 0))
        (!(Nat.beq (modPow p r q) 1))
    cond ok (allNotDvdSigmaMod p r qs) false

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

/-- Verifies that `σ(p^(r - 1))` is NOT `ds`-smooth (assuming `p ≥ 3`, `r ≥ 3`).
    Uses the fast modular check first; falls back to stripping `ds` from `σ(p^(r - 1))`
    and checking that a cofactor `> 1` coprime to `ds` remains. -/
def checkNotSmooth (p r : Nat) (ds : List Nat) : Bool :=
  cond (allNotDvdSigmaMod p r ds) true
    (let v := stripList ds (sigmaPP p (Nat.sub r 1))
     Nat.blt 1 v && allNotDvd ds v)

/-- Checks all `r ∈ rs` for an odd prime `p`, allowing only the two known
    smooth pairs `(p = 7, r = 3)` and `(p = 3, r = 5)`. -/
def checkPrimeRs (p : Nat) : List Nat → Bool
  | [] => true
  | r :: rs =>
    let isException := (Nat.beq p 7 && Nat.beq r 3) || (Nat.beq p 3 && Nat.beq r 5)
    let ok := cond isException true (checkNotSmooth p r (DForR r))
    cond ok (checkPrimeRs p rs) false

/-- Checks a single odd candidate `p ≥ 3`: either `p` is composite (via `isComposite`)
    or every `r ∈ R139` is either an allowed exception or non-`D_r`-smooth. -/
def checkOddCandidate (p : Nat) : Bool :=
  cond (isComposite p) true (checkPrimeRs p R139)

/-- Binary-tree range checker over `2^d` consecutive odd integers
    `lo, lo + 2, ..., lo + 2 * (2^d - 1)`.
    Depth `d = 11` covers 2,048 odd integers with recursion depth 11. -/
def checkOddTree (lo : Nat) : Nat → Bool
  | 0 => checkOddCandidate lo
  | d + 1 =>
    cond (checkOddTree lo d)
      (checkOddTree (Nat.add lo (Nat.shiftLeft 1 (Nat.add d 1))) d)
      false

end UALBF.QPN.SigmaSmoothness139
