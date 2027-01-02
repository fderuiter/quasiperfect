import Quasiperfect.Kernel.SigmaSmoothnessCore
/-!
# Zero-Mathlib Pure-Kernel Reflective Core for `B = 367` (`P^+(σ(N)) ≥ 367`)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable functions
with ZERO Mathlib imports and ZERO `Lean.Data.Json` imports so kernel reduction
via `rfl` is fast, deterministic, and easy to audit.

Covers all 14 buckets `R367` using mod-8 residue-skipping wheel-30 binary trees
(`checkWheelTreeMod8` / `checkWheelSpanMod8` from `SigmaSmoothnessCore`):
- `mode = 0` (all 8 wheel-30 residues) on low tiers `t1` (`[210, 130770)`),
  `t2` (`[130770, 261330)`), and `t3` (`[261330, 537810)`)
- `mode = 3` (`p ≡ 5, 7 mod 8`) on `r = 7` up to `6,436,050`
- `mode = 1` (`p ≡ 1, 7 mod 8`) on `r ∈ {3, 11}` up to `10,859,730`
- `mode = 2` (`p ≡ 3, 7 mod 8`) on `r = 5` up to `12,580,050`
- `r ∈ {53, 173}` collapse to `0` for `p ≥ 5` via `χ_8` + Ljunggren, needing only
  the `< 210` prime list check.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SigmaSmoothness281

/-- Product of the 16 primes in `DForR367 3`. -/
def M_r3_367 : Nat := 784330246202862152984980802979657

/-- Product of the 8 primes in `DForR367 5`. -/
def M_r5_367 : Nat := 70138321842750491

/-- The 14 odd primes `r` dividing `q - 1` for some `q ∈ Q_{<367}`
    (`q < 367` prime with `q ≡ 1 or 3 (mod 8)`; `|Q_{<367}| = 34`). -/
def R367 : List Nat := [3, 5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113, 173]

/-- The 12 active wheel-30 buckets checked up to `130,770` (`r = 53, 173` stop at `210`). -/
def R367_t1 : List Nat := [3, 5, 7, 11, 13, 17, 23, 29, 41, 47, 89, 113]

/-- The 9 buckets checked up to `261,330`. -/
def R367_t2 : List Nat := [3, 5, 7, 11, 13, 17, 29, 89, 113]

/-- The 6 buckets checked up to `537,810`. -/
def R367_t3 : List Nat := [3, 5, 7, 11, 17, 29]

/-- High-tier `mode = 3` (`p ≡ 5, 7 mod 8`) bucket checked up to `6,436,050`. -/
def R367_r7 : List Nat := [7]

/-- High-tier `mode = 1` (`p ≡ 1, 7 mod 8`) buckets checked up to `10,859,730`. -/
def R367_r3_11 : List Nat := [3, 11]

/-- High-tier `mode = 2` (`p ≡ 3, 7 mod 8`) bucket checked up to `12,580,050`. -/
def R367_r5 : List Nat := [5]

/-- Per-bucket cutoff `P_cut(r)` for `B = 367` (aligned to wheel-30 block boundaries). -/
def P_cut_367 (r : Nat) : Nat :=
  match r with
  | 3 => 10859730
  | 5 => 12580050
  | 7 => 6436050
  | 11 => 10859730
  | 13 => 261330
  | 17 => 537810
  | 23 => 130770
  | 29 => 537810
  | 41 => 130770
  | 47 => 130770
  | 53 => 210
  | 89 => 261330
  | 113 => 261330
  | 173 => 210
  | _ => 0

/-- The allowed prime factors `D_r = {q ∈ Q_{<367} | q = r ∨ q ≡ 1 (mod r)}`
    of `σ(p^(r - 1))` under the assumption that `σ(N)` is 366-smooth. -/
def DForR367 (r : Nat) : List Nat :=
  match r with
  | 3 => [3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313, 331, 337]
  | 5 => [11, 41, 131, 211, 241, 251, 281, 331]
  | 7 => [43, 113, 211, 281, 337]
  | 11 => [11, 67, 89, 331, 353]
  | 13 => [131, 313]
  | 17 => [17, 137, 307]
  | 23 => [139]
  | 29 => [59, 233]
  | 41 => [41, 83]
  | 47 => [283]
  | 53 => [107]
  | 89 => [89, 179]
  | 113 => [113, 227]
  | 173 => [347]
  | _ => []

/-- Pure-kernel GCD non-smoothness checker for `r = 3` at `B = 367` (16 primes, `s = 1 + p + p^2`),
    with immediate mod-8 skip when `p % 8 ∈ {3, 5}`. -/
def checkR3_367 (p : Nat) : Bool :=
  let m := Nat.mod p 8
  cond (Nat.beq m 3 || Nat.beq m 5) true
    (let s := Nat.add 1 (Nat.add p (Nat.mul p p))
     stripGcd M_r3_367 50 s)

/-- Pure-kernel GCD non-smoothness checker for `r = 5` at `B = 367`
    (8 primes, `s = 1 + p + p^2 + p^3 + p^4`), with immediate mod-8 skip when `p % 8 ∈ {1, 5}`. -/
def checkR5_367 (p : Nat) : Bool :=
  let m := Nat.mod p 8
  cond (Nat.beq m 1 || Nat.beq m 5) true
    (let p2 := Nat.mul p p
     let p4 := Nat.mul p2 p2
     let s := Nat.add 1 (Nat.add p (Nat.add p2 (Nat.add (Nat.mul p2 p) p4)))
     stripGcd M_r5_367 50 s)

/-- Verifies that `σ(p^(r - 1))` is NOT `DForR367 r`-smooth (for prime `p ≥ 3`, `r ∈ R367`). -/
def checkNotSmooth367 (p r : Nat) : Bool :=
  match r with
  | 3 => checkR3_367 p
  | 5 => checkR5_367 p
  | _ =>
    let ds := DForR367 r
    let b := prodFactorBoundMod p r ds
    cond (Nat.blt 0 b && Nat.ble b (Nat.mul p p)) true
      (let v := stripList ds (sigmaPP p (Nat.sub r 1))
       Nat.blt 1 v && allNotDvd ds v)

/-- Checks all `r ∈ rs` for an odd prime `p` at `B = 367`, allowing only
    `(p = 7, r = 3)`, `(p = 17, r = 3)`, `(p = 31, r = 3)`, and `(p = 3, r = 5)`. -/
def checkPrimeRs367 (p : Nat) : List Nat → Bool
  | [] => true
  | r :: rs =>
    let isException :=
      (Nat.beq p 7 && Nat.beq r 3) ||
      (Nat.beq p 17 && Nat.beq r 3) ||
      (Nat.beq p 31 && Nat.beq r 3) ||
      (Nat.beq p 3 && Nat.beq r 5)
    let ok := cond isException true (checkNotSmooth367 p r)
    cond ok (checkPrimeRs367 p rs) false

/-- Checks all small odd primes in `ps` against bucket list `rs` at `B = 367`. -/
def checkPrimeList367 (rs : List Nat) : List Nat → Bool
  | [] => true
  | p :: ps => cond (checkPrimeRs367 p rs) (checkPrimeList367 rs ps) false

/-- Checks a single wheel-30 candidate `p ≥ 210` against bucket list `rs` at `B = 367`,
    skipping numbers with a prime factor in `[7, 199]` via one `Nat.gcd` call. -/
def checkWheelCand367 (rs : List Nat) (p : Nat) : Bool :=
  cond (Nat.blt 1 (Nat.gcd p M_comp_199)) true (checkPrimeRs367 p rs)

/-- Specialized mod-8 wheel-30 binary-tree checker for `B = 367`. -/
def checkWheelTree367 (rs : List Nat) (mode lo d : Nat) : Bool :=
  checkWheelTreeMod8 (checkWheelCand367 rs) mode lo d

/-- Specialized mod-8 wheel-30 span checker for `B = 367`. -/
def checkWheelSpan367 (rs : List Nat) (mode lo d n : Nat) : Bool :=
  checkWheelSpanMod8 (checkWheelCand367 rs) mode lo d n

end UALBF.QPN.SigmaSmoothness281
