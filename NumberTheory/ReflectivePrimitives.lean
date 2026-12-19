/-!
# Shared Zero-Mathlib Reflective Primitives

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) executable primitives
with ZERO Mathlib imports and ZERO `Lean.Data.Json` imports. All hot-path functions
use direct `Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`,
`Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.blt`, `Nat.shiftLeft`, `Nat.log2`) and `cond`
(avoiding `ite`/`Decidable` typeclass overhead and `Nat.brecOn`) for fast,
deterministic pure-kernel reduction via `decide` and `rfl`.
-/

namespace NumberTheory.ReflectivePrimitives

/-! ### Part 1: Pure-Kernel Primality and Compositeness Checks -/

/-- Check whether `d` or `d + 2` is a nontrivial divisor of `n` (with `d^2 ≤ n`). -/
def checkDiv6 (n d : Nat) : Bool :=
  cond (Nat.blt n (Nat.mul d d)) false
    (cond (Nat.beq (Nat.mod n d) 0) (Nat.blt d n)
      (cond (Nat.beq (Nat.mod n (Nat.add d 2)) 0) (Nat.blt (Nat.add d 2) n) false))

/-- Binary-tree trial-division compositeness search over `6k ± 1` candidates. -/
def hasDivTree (n : Nat) : Nat → Nat → Bool
  | 0, d => checkDiv6 n d
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) false
      (cond (hasDivTree n k d) true
        (hasDivTree n k (Nat.add d (Nat.mul 6 (Nat.shiftLeft 1 k)))))

/-- Fast pure-Init compositeness certificate check (returns `true` only for non-primes). -/
def isComposite (n : Nat) : Bool :=
  cond (Nat.ble n 1) true
    (cond (Nat.beq n 2) false
      (cond (Nat.beq (Nat.mod n 2) 0) true
        (cond (Nat.beq n 3) false
          (cond (Nat.beq (Nat.mod n 3) 0) true
            (hasDivTree n 7 5)))))

/-- Fast small-divisor compositeness check against `{2, 3, 5, 7, 11, 13}` for `n > 13`. -/
def isSmallComp (n : Nat) : Bool :=
  cond (Nat.ble n 13) false
    (cond (Nat.beq (Nat.mod n 2) 0) true
      (cond (Nat.beq (Nat.mod n 3) 0) true
        (cond (Nat.beq (Nat.mod n 5) 0) true
          (cond (Nat.beq (Nat.mod n 7) 0) true
            (cond (Nat.beq (Nat.mod n 11) 0) true
              (Nat.beq (Nat.mod n 13) 0))))))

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

/-- Fallback trial-division primality helper checking that no `d` in `[d0, d0 + fuel)`
    with `d * d ≤ n` divides `n`. -/
def noDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (Nat.beq (Nat.mod n d) 0) false
        (noDivisorFrom n (Nat.add d 1) fuel))

/-- Upper threshold below which deterministic binary-tree trial division is used (`1026^2`). -/
abbrev TRIAL_DIV_THRESHOLD : Nat :=
  Nat.mul 1026 1026

/-- Total computable primality test for `Nat` using binary-tree divisor checks
    for `q < 1026 * 1026` and pure `Init` fallback for larger inputs. -/
def isPrimeBool (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.blt q TRIAL_DIV_THRESHOLD)
        (noDivRange q 10 2)
        (noDivisorFrom q 2 q)))

/-- Fast binary-tree trial-division primality check strictly below `1026^2`. -/
def isPrimeSmall (n : Nat) : Bool :=
  cond (Nat.blt n 2) false
    (cond (Nat.blt n TRIAL_DIV_THRESHOLD)
      (noDivRange n 10 2)
      false)

/-! ### Part 2: Modular Exponentiation and Arithmetic List Helpers -/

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

/-- Pure-Init geometric-series formula for `σ(p^e) = (p^(e+1) - 1) / (p - 1)`. -/
def sigmaPP (p e : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow p (Nat.add e 1)) 1) (Nat.sub p 1)

/-- Product of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul q (prodList qs)

/-- Product `∏_{q ∈ qs} (q - 1)`. -/
def prodPredList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul (Nat.sub q 1) (prodPredList qs)

/-- Pure-Init membership test for `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => cond (Nat.beq x y) true (memNat x ys)

/-! ### Part 3: Binary Search Tree for Exception / Certificate Lookups -/

/-- Binary search tree keyed by `Nat` for `O(log n)` pure-kernel lookups. -/
inductive BTree (α : Type) where
  | empty : BTree α
  | node (k : Nat) (v : α) (l r : BTree α) : BTree α
deriving Repr

/-- Pure-Init lookup in a `Nat`-keyed `BTree`. -/
def lookupBTree {α : Type} (x : Nat) : BTree α → Option α
  | .empty => none
  | .node k v l r =>
    cond (Nat.beq x k) (some v)
      (cond (Nat.blt x k) (lookupBTree x l) (lookupBTree x r))

/-- In-order flattening of a `BTree` into a `List` of stored values. -/
def btreeToList {α : Type} : BTree α → List α
  | .empty => []
  | .node _ v l r => btreeToList l ++ [v] ++ btreeToList r

/-- Universal predicate lifting `P : α → Prop` to every value stored in a `BTree`. -/
inductive BTreeAll {α : Type} (P : α → Prop) : BTree α → Prop where
  | empty : BTreeAll P .empty
  | node {k : Nat} {v : α} {l r : BTree α} :
      P v → BTreeAll P l → BTreeAll P r → BTreeAll P (.node k v l r)

/-- If every value in `t` satisfies `f x = true`, then `(btreeToList t).all f = true`. -/
theorem btreeAll_toList {α : Type} {f : α → Bool} {t : BTree α}
    (h : BTreeAll (fun x => f x = true) t) : (btreeToList t).all f = true := by
  induction h with
  | empty => rfl
  | node hv _ _ ihl ihr =>
    simp only [btreeToList, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨⟨ihl, hv⟩, ihr⟩

end NumberTheory.ReflectivePrimitives
