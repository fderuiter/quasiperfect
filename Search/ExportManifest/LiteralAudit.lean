import Lean
import Search.ExportManifest.Types
import Search.ExportManifest.AxiomAudit
import Search.ExportManifest.ModuleRole

/-!
# MetaM Hardcoded Manifest Literal Audit

Audits elaborated Lean 4 expressions across all non-exempt user declarations
(including `private` and public `eq_*` declarations) to ensure manifest
constants—including JSON array bounds such as `static_suffix_bounds`,
`static_suffix_bounds_offset`, `crt_obstruction`, and `touchard_mod_24`—are
imported from `Quasiperfect.Constants` rather than hardcoded as raw literals.
-/

namespace Search.ExportManifest

open Lean

def excludedLiteralBoundSections : Array String := #[
  "verified_bounds",
  "coprime_partition_omega_bounds",
  "analytical_lower_bounds",
  "prime_factor_bounds",
  "multiplicity_bounds",
  "divisor_count_bounds",
  "omega_upper_bounds",
  "structural_bounds",
  "lattice_target_penalty_base",
  "lattice_precision_tolerance",
  -- Ordinary small primes (3, 5, 7, ..., 727) appear legitimately in general
  -- number theory proofs; suffix bounds, CRT moduli, and Touchard residues
  -- remain enabled for array auditing.
  "prime_factor_list"
]

def ignoredLiteralBounds : Std.HashSet Nat :=
  #[0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 16, 19, 24, 30, 35, 37, 46, 59, 61, 67, 69, 128, 1155, 2973, 100000].foldl
    (fun s n => s.insert n) {}

def collectBoundsIntsAux : Nat → Json → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, acc => acc
  | fuel + 1, j, acc =>
    match j with
    | .obj kvs =>
      kvs.foldl (init := acc) fun s k v =>
        if excludedLiteralBoundSections.contains k then s
        else collectBoundsIntsAux fuel v s
    | .arr elems =>
      elems.foldl (init := acc) fun s elem =>
        collectBoundsIntsAux fuel elem s
    | .num n =>
      if n.exponent == 0 && n.mantissa >= 0 then
        acc.insert n.mantissa.toNat
      else
        acc
    | _ => acc

def collectForbiddenLiterals (boundsVal : Json) : Std.HashSet Nat :=
  let raw := collectBoundsIntsAux 64 boundsVal {}
  raw.fold (init := {}) fun acc n =>
    if ignoredLiteralBounds.contains n then acc else acc.insert n

private def moduleLeafName (modName : Name) : String :=
  match modName with
  | .str _ s => s
  | _ => modName.toString

private def isAsciiUpper (c : Char) : Bool :=
  'A' ≤ c && c ≤ 'Z'

private def isAsciiAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isAsciiAlphaNum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

private def isNumericCertLeaf (leaf : String) : Bool :=
  match leaf.splitOn "Cert" with
  | [stem, ""] =>
    match stem.toList with
    | [] => false
    | first :: _ =>
      let chars := stem.toList
      if !isAsciiUpper first || !chars.all isAsciiAlphaNum then
        false
      else
        let rev := chars.reverse
        let trailingDigits := rev.takeWhile isAsciiDigit
        let prefixPart := rev.dropWhile isAsciiDigit
        !trailingDigits.isEmpty && !prefixPart.isEmpty
  | _ => false

/-- Shared structural classification of generated certificate module leaf names
    under `QuasiperfectCerts`:
    - Any sharded certificate (`ModuleRole.isCertShardLeaf`), including numeric
      and alphanumeric shards (e.g. `EllipticTailCertShard19125TwoPrimeA`,
      `Div15ConfigBCertShard0`, `HagisCohenCert1`).
    - Any sharded certificate assembly (`ModuleRole.isCertAssemblyLeaf`).
    - Any top-level numeric certificate module (`<UppercaseAlnumPrefix><Digits>Cert`,
      e.g. `Bound10Cert`, `Div15Omega20Cert`, `FourthLargest23Cert`).
    Hand-written `QuasiperfectCerts` summary modules without a shard, assembly,
    or trailing numeric bound before `Cert` (`AnalyticalLowerBoundCert`,
    `LargestPrimeFactorCert`, `MultiplicityBoundsCert`, `SmallestPrimeBoundCert`)
    remain strictly audited. -/
def isGeneratedCertModuleLeaf (leaf : String) : Bool :=
  isCertShardLeaf leaf || isCertAssemblyLeaf leaf || isNumericCertLeaf leaf

/-- Exact canonical allowlist of modules exempt from hardcoded manifest literal
    auditing (never matched by leaf name, so spoofed modules like
    `Search.Constants` are audited). -/
def literalAuditExemptModules : Array Name := #[
  `Quasiperfect.Constants,
  `Search.ExportManifest,
  `Search.ExportManifest.LiteralAudit,
  `Search.ExportManifest.ManifestJson,
  `Search.ExportManifest.Tests,
  `Search.ExportManifest.DiscoveryTests,
  `Search.ExportManifest.ModuleRoleTests
]

/-- Generated certificate modules are exempt only when rooted directly under
    the `QuasiperfectCerts` namespace. -/
def isGeneratedCertModule (modName : Name) : Bool :=
  modName.getRoot == `QuasiperfectCerts && isGeneratedCertModuleLeaf (moduleLeafName modName)

def isLiteralAuditExemptModule (modName : Name) : Bool :=
  literalAuditExemptModules.contains modName || isGeneratedCertModule modName

def extractNatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then
      match args[1]! with
      | .lit (.natVal n) => some n
      | _ => none
    else if (fn.isConstOf ``Nat.cast || fn.isConstOf ``Int.ofNat) && args.size >= 1 then
      match args.back! with
      | .lit (.natVal n) => some n
      | inner =>
        let ifn := inner.getAppFn
        let iargs := inner.getAppArgs
        if ifn.isConstOf ``OfNat.ofNat && iargs.size >= 2 then
          match iargs[1]! with
          | .lit (.natVal n) => some n
          | _ => none
        else
          none
    else
      none

/-- Return the subexpressions to continue auditing when `e` is a scoped contextual
    mathematical expression whose literal argument (such as `10000` in a ratio denominator,
    or `15` / `43` in divisibility, gcd, coprimality, or primality lemmas) is explicitly
    permitted. Returns `none` when `e` is not a scoped exemption. -/
def contextualAllowedSubexprs? (e : Expr) : Option (Array Expr) :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  -- Ratio denominator `lhs / 10000` (e.g., `10048 / (10000 : ℚ)` or `20018 / 10000`)
  if fn.isConstOf ``HDiv.hDiv && args.size == 6 then
    if extractNatLit? args[5]! == some 10000 then some #[args[4]!]
    else if extractNatLit? args[4]! == some 16 && extractNatLit? args[5]! == some 15 then some #[]
    else none
  else if fn.isConstOf ``Div.div && args.size == 4 then
    if extractNatLit? args[3]! == some 10000 then some #[args[2]!]
    else if extractNatLit? args[2]! == some 16 && extractNatLit? args[3]! == some 15 then some #[]
    else none
  else if fn.isConstOf ``Nat.div && args.size == 2 then
    if extractNatLit? args[1]! == some 10000 then some #[args[0]!] else none
  else if (fn.isConstOf ``Nat.gcd || fn.isConstOf `Nat.Coprime) && args.size == 2 then
    if extractNatLit? args[1]! == some 15 then some #[args[0]!]
    else if extractNatLit? args[0]! == some 15 then some #[args[1]!]
    else none
  else if fn.isConstOf ``Dvd.dvd && args.size == 4 then
    if extractNatLit? args[3]! == some 15 then some #[args[2]!]
    else if extractNatLit? args[2]! == some 15 then some #[args[3]!]
    else none
  else if fn.isConstOf ``LE.le && args.size == 4 then
    if extractNatLit? args[2]! == some 43 then some #[args[3]!] else none
  else if fn.isConstOf ``LT.lt && args.size == 4 then
    if extractNatLit? args[3]! == some 43 then some #[args[2]!] else none
  else
    none

private def collectDisallowedExprLiteralsAux (forbidden : Std.HashSet Nat)
    (foundRef : IO.Ref (Std.HashSet Nat)) : Nat → Array Expr → CoreM Unit
  | 0, _ => pure ()
  | fuel + 1, worklist => do
    if worklist.isEmpty then
      pure ()
    else
      let nextRef ← IO.mkRef (#[] : Array Expr)
      for root in worklist do
        root.forEach' fun sub => do
          if let some kept := contextualAllowedSubexprs? sub then
            for k in kept do
              nextRef.modify (·.push k)
            return false
          if let .lit (.natVal n) := sub then
            if forbidden.contains n then
              foundRef.modify (·.insert n)
          return true
      let next ← nextRef.get
      collectDisallowedExprLiteralsAux forbidden foundRef fuel next

def isInternalLiteralDecl (env : Environment) (n : Name) : Bool :=
  isCompilerAuxDecl env n

def auditModuleLiterals (env : Environment) (modName : Name) (target : String)
    (constNames : Array Name) (forbidden : Std.HashSet Nat) : CoreM (Array LiteralViolation) := do
  if forbidden.isEmpty || isLiteralAuditExemptModule modName then
    return #[]
  let modStr := modName.toString
  let file := moduleToFile modName
  let mut violations : Array LiteralViolation := #[]
  for declName in constNames do
    if !isInternalLiteralDecl env declName && !isDerivedReprOrBEqHelper env declName then
      if let some ci := env.find? declName then
        if let some declKind := declKindOf? ci then
          let foundRef ← IO.mkRef ({} : Std.HashSet Nat)
          let mut roots : Array Expr := #[ci.type]
          if let some val := ci.value? then
            roots := roots.push val
          collectDisallowedExprLiteralsAux forbidden foundRef 64 roots
          let found ← foundRef.get
          let sortedFound := found.toArray.qsort (· < ·)
          let displayName := ((privateToUserName? declName).getD declName).toString
          for lit in sortedFound do
            violations := violations.push {
              name := displayName
              module := modStr
              target := target
              file := file
              declKind := declKind
              literal := lit
            }
  return violations

end Search.ExportManifest
