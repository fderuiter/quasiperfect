import Search.ZSqrt2Hunter.LLL

/-!
# Prefix Analysis, Raycasting, Certificate Emission, CLI, and Regression Tests
-/

namespace Search.ZSqrt2Hunter

open Lean
open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.Certificate.QuadFormNeg2Cert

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
