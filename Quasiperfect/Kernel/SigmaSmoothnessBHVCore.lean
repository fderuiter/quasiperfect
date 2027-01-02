import Quasiperfect.Kernel.RefutationTree.Core
import Quasiperfect.Kernel.SigmaSmoothnessCore

/-!
# Zero-Mathlib Pure-Kernel BHV Exponent Filter Core for `P^+(σ(N)) ≥ 281`

Layer 3 kernel core with ZERO Mathlib imports (`Init` `Nat`/`Bool`/`List` +
`Quasiperfect.Kernel.SigmaSmoothnessCore` only). Filters exponent candidates
`(p, v)` by the split-real BHV ceilings:
- `2 * v + 3 < B` for all even `v ≥ 2`
- `6 * v + 7 < B` whenever `v % 4 = 2`

and exposes pure-kernel `rfl` entry points compatible with
`QuasiperfectCerts/SigmaSmoothness281Cert.lean`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothnessBHV

open UALBF.QPN.SigmaSmoothness281

/-- Pure-kernel BHV exponent filter for smoothness cutoff `B`:
    accepts an exponent `v` iff `v ≥ 2`, `v` is even, `2 * v + 3 < B`,
    and whenever `v % 4 = 2` we also have `6 * v + 7 < B`. -/
def bhvExpAllowed (B v : Nat) : Bool :=
  Nat.ble 2 v &&
  Nat.beq (Nat.mod v 2) 0 &&
  Nat.blt (Nat.add (Nat.mul 2 v) 3) B &&
  cond (Nat.beq (Nat.mod v 4) 2)
    (Nat.blt (Nat.add (Nat.mul 6 v) 7) B)
    true

/-- Enumerates even exponents `v, v + 2, ...` for `fuel` steps, retaining those
    that satisfy `bhvExpAllowed B v`. -/
def bhvEvenExponentsAux (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, v =>
    let rest := bhvEvenExponentsAux B fuel (Nat.add v 2)
    cond (bhvExpAllowed B v) (v :: rest) rest

/-- All even exponents `v ≥ 2` surviving the BHV filter at cutoff `B`. -/
def bhvEvenExponents (B : Nat) : List Nat :=
  bhvEvenExponentsAux B (Nat.div B 2) 2

/-- All `v ≡ 2 (mod 4)` exponents surviving the BHV filter at cutoff `B`. -/
def bhvMod4Eq2Exponents (B : Nat) : List Nat :=
  (bhvEvenExponents B).filter (fun v => Nat.beq (Nat.mod v 4) 2)

/-- Pure-kernel candidate check for `(p, v, r)` under BHV exponent filtering:
    if `v` is excluded by `bhvExpAllowed B v`, returns `true` immediately;
    otherwise delegates to `checkNotSmooth281 p r` (allowing only `(7, 3)` and `(3, 5)`). -/
def checkBHVPrimeExp (B p v r : Nat) : Bool :=
  cond (bhvExpAllowed B v)
    (let isException := (Nat.beq p 7 && Nat.beq r 3) || (Nat.beq p 3 && Nat.beq r 5)
     cond isException true (checkNotSmooth281 p r))
    true

/-- Pure-kernel summary check at `B = 281`: confirms that exactly 11 `v ≡ 2 (mod 4)`
    exponents (`v ≤ 42`) and 45 total even exponents (`v ≤ 136`) survive BHV filtering. -/
def bhv281FilterSummary : Bool :=
  let evens := bhvEvenExponents 281
  let mod4eq2 := bhvMod4Eq2Exponents 281
  Nat.beq mod4eq2.length 11 &&
  mod4eq2.all (fun v => Nat.ble v 42) &&
  Nat.beq evens.length 45 &&
  evens.all (fun v => Nat.ble v 136)

/-- Pure-kernel candidate check for `(p, v, r)` under BHV exponent filtering at `B = 331`:
    if `v` is excluded by `bhvExpAllowed B v`, returns `true` immediately;
    otherwise delegates to `checkNotSmooth331 p r` (allowing only `(7, 3)`, `(17, 3)`, and `(3, 5)`). -/
def checkBHVPrimeExp331 (B p v r : Nat) : Bool :=
  cond (bhvExpAllowed B v)
    (let isException :=
      (Nat.beq p 7 && Nat.beq r 3) ||
      (Nat.beq p 17 && Nat.beq r 3) ||
      (Nat.beq p 3 && Nat.beq r 5)
     cond isException true (checkNotSmooth331 p r))
    true

/-- Pure-kernel summary check at `B = 331`: confirms that exactly 13 `v ≡ 2 (mod 4)`
    exponents (`v ≤ 50`) and 53 total even exponents (`v ≤ 160`) survive BHV filtering. -/
def bhv331FilterSummary : Bool :=
  let evens := bhvEvenExponents 331
  let mod4eq2 := bhvMod4Eq2Exponents 331
  Nat.beq mod4eq2.length 13 &&
  mod4eq2.all (fun v => Nat.ble v 50) &&
  Nat.beq evens.length 53 &&
  evens.all (fun v => Nat.ble v 160)

/-- Pure-kernel summary check at `B = 367`: confirms that exactly 15 `v ≡ 2 (mod 4)`
    exponents (`v ≤ 58`) and 60 total even exponents (`v ≤ 180`) survive BHV filtering. -/
def bhv367FilterSummary : Bool :=
  let evens := bhvEvenExponents 367
  let mod4eq2 := bhvMod4Eq2Exponents 367
  Nat.beq mod4eq2.length 15 &&
  mod4eq2.all (fun v => Nat.ble v 58) &&
  Nat.beq evens.length 60 &&
  evens.all (fun v => Nat.ble v 180)

/-- Leaf check type for BHV-filtered smoothness, instantiating polymorphic `RefutationTree`. -/
inductive SigmaSmoothnessBHVLeaf where
  | bhvExpAllowed (B v : Nat) : SigmaSmoothnessBHVLeaf
  | bhv281FilterSummary : SigmaSmoothnessBHVLeaf
  | bhv331FilterSummary : SigmaSmoothnessBHVLeaf
  | bhv367FilterSummary : SigmaSmoothnessBHVLeaf
  | primeExp281 (B p v r : Nat) : SigmaSmoothnessBHVLeaf
  | primeExp331 (B p v r : Nat) : SigmaSmoothnessBHVLeaf
  deriving Repr, BEq

/-- Polymorphic `RefutationTree` instantiation for `SigmaSmoothnessBHV`. -/
abbrev SigmaSmoothnessBHVTree := UALBF.Kernel.RefutationTree SigmaSmoothnessBHVLeaf

/-- Pure-Init reflective checker for `SigmaSmoothnessBHVLeaf`. -/
def checkSigmaSmoothnessBHVLeaf : SigmaSmoothnessBHVLeaf → Bool
  | .bhvExpAllowed B v => bhvExpAllowed B v
  | .bhv281FilterSummary => bhv281FilterSummary
  | .bhv331FilterSummary => bhv331FilterSummary
  | .bhv367FilterSummary => bhv367FilterSummary
  | .primeExp281 B p v r => checkBHVPrimeExp B p v r
  | .primeExp331 B p v r => checkBHVPrimeExp331 B p v r

end UALBF.QPN.SigmaSmoothnessBHV
