import { loadProofManifest, type TheoremEntry, theoremSourceUrl } from './manifests';

export type ProofLayer = 'Layer 0: Basic' | 'Layer 1: Pure' | 'Layer 2: QPN' | 'Layer 3: Engine' | 'FFI & Cert';

export interface TheoremSummary {
  name: string;
  status: 'proven' | 'conjectural' | string;
  hypothesis_dependency?: string;
}

export interface LeanModuleNode {
  id: string;
  label: string;
  file: string;
  layer: ProofLayer;
  col: number;
  row: number;
  summary: string;
  imports: string[];
  theorems: TheoremSummary[];
  fileChecksum: string;
  sourceUrl: string;
}

export interface ModuleFilterOption {
  id: string;
  label: string;
  layer: ProofLayer;
  count: number;
}

interface ModuleSpec {
  id: string;
  label: string;
  file: string;
  layer: ProofLayer;
  col: number;
  row: number;
  summary: string;
  imports: string[];
}

type AutoRowModuleSpec = Omit<ModuleSpec, 'row'> & { row?: number };

function withAutoRows(specs: AutoRowModuleSpec[]): ModuleSpec[] {
  const nextRowByCol = new Map<number, number>();
  return specs.map((spec) => {
    const row = spec.row ?? nextRowByCol.get(spec.col) ?? 0;
    nextRowByCol.set(spec.col, Math.max(nextRowByCol.get(spec.col) ?? 0, row + 1));
    return { ...spec, row };
  });
}

export const MODULE_SPECS: ModuleSpec[] = withAutoRows([
  {
    id: 'Basic',
    label: 'Basic',
    file: 'UALBF/Basic.lean',
    layer: 'Layer 0: Basic',
    col: 0,
    row: 1,
    summary: 'Core definitions: sigma(N), IsQuasiperfect, abundancy_index, ExactValuation, Bipartition.',
    imports: [],
  },
  {
    id: 'Arithmetic',
    label: 'Pure.Arithmetic',
    file: 'UALBF/Pure/Arithmetic.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary: 'Primality, multiplicative order, Fermat little theorem, and Pocklington certificate lemmas.',
    imports: ['Basic'],
  },
  {
    id: 'Cyclotomic',
    label: 'Pure.Cyclotomic',
    file: 'UALBF/Pure/Cyclotomic.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary: 'Cyclotomic polynomial divisibility, LTE lemma, and primitive prime divisor structure.',
    imports: ['Arithmetic'],
  },
  {
    id: 'Zsigmondy',
    label: 'Pure.Zsigmondy',
    file: 'UALBF/Pure/Zsigmondy.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary: "Complete 7-sub-lemma formalization of Zsigmondy's theorem in Lean 4 / Mathlib.",
    imports: ['Cyclotomic'],
  },
  {
    id: 'Fixed64',
    label: 'Pure.Fixed64',
    file: 'UALBF/Pure/Fixed64.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary: 'Conservative 64-bit fixed-point scaling upper bounds for suffix abundancy checks.',
    imports: [],
  },
  {
    id: 'ABCConjecture',
    label: 'Pure.ABCConjecture',
    file: 'UALBF/Pure/ABCConjecture.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary:
      'Pure radical calculus, E_gap-th root floor extraction, Chebyshev primorial bound rad(n) <= 4^(P^+(n)), and global/local prime-power ABC inequalities.',
    imports: ['Basic'],
  },
  {
    id: 'MultiplicativeOrder',
    label: 'Pure.MultiplicativeOrder',
    file: 'UALBF/Pure/MultiplicativeOrder.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary: 'Pure prime-power divisor-sum equivalences: q | sigma(p^k) iff q | (k+1) or ord_q(p) | (k+1).',
    imports: ['Basic', 'Arithmetic'],
  },
  {
    id: 'QuadraticObstruction',
    label: 'Pure.QuadraticObstruction',
    file: 'UALBF/Pure/QuadraticObstruction.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary:
      'Pure ZMod q quadratic-residue image cardinality and closed-form prime-power/CRT survival cardinality formulas.',
    imports: [],
  },
  {
    id: 'DiophantinePower',
    label: 'Pure.DiophantinePower',
    file: 'UALBF/Pure/DiophantinePower.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary:
      'Self-contained Z[sqrt(-2)] EuclideanDomain/UFD, exact N solutions to 2m^2 + 1 = y^3 and y^5, and local sigma(p^2)/sigma(p^4) non-square theorems.',
    imports: ['Basic'],
  },
  {
    id: 'RationalBounds',
    label: 'Pure.RationalBounds',
    file: 'UALBF/Pure/RationalBounds.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary: 'Pure rational inequalities, geometric-series upper bounds, and injective-map tail bounds over Finset.',
    imports: [],
  },
  {
    id: 'ProductMinimization',
    label: 'Pure.ProductMinimization',
    file: 'UALBF/Pure/ProductMinimization.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary: 'Pure rational threshold and Euler-product-coupled Lagrangian product minimization lemmas over Finset.',
    imports: [],
  },
  {
    id: 'EulerProduct',
    label: 'Pure.EulerProduct',
    file: 'UALBF/Pure/EulerProduct.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    summary:
      'Pure Euler totient ratio decomposition and odd-integer telescoping upper bound (prod p/(p-1))^2 < (m + 2k - 2)/(m - 2).',
    imports: ['Basic'],
  },
  {
    id: 'BasicProperties',
    label: 'QPN.BasicProperties',
    file: 'UALBF/QPN/BasicProperties.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary: 'Cattaneo (1951): every quasiperfect number is an odd perfect square with odd sigma(N).',
    imports: ['Basic', 'Arithmetic'],
  },
  {
    id: 'Obstruction',
    label: 'QPN.Obstruction',
    file: 'UALBF/QPN/Obstruction.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Legendre-Cattaneo mod-8 filter and parametric odd-prime QR obstruction (qpn_sigma_mod_prime_qr) instantiated through q = 43.',
    imports: ['BasicProperties', 'QuadraticObstruction'],
  },
  {
    id: 'TouchardQPN',
    label: 'QPN.TouchardQPN',
    file: 'UALBF/QPN/TouchardQPN.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary: 'Touchard-style congruence: sigma(N) = 3 (mod 16), 3 or 19 (mod 48), and mod-8 screening.',
    imports: ['Basic', 'BasicProperties'],
  },
  {
    id: 'PrasadSunitha',
    label: 'QPN.PrasadSunitha',
    file: 'UALBF/QPN/PrasadSunitha.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Factor lower bounds: omega(N) >= 7 unconditionally (Hagis-Cohen), p_1(N) = 3 when omega(N) = 7 (qpn_omega7_minFac_eq_3), and >= 15 when gcd(N, 15) = 1.',
    imports: ['BasicProperties'],
  },
  {
    id: 'BaselineLowerBound',
    label: 'QPN.BaselineLowerBound',
    file: 'UALBF/QPN/BaselineLowerBound.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Lightweight pure odd-square baseline lower bounds (N >= 2.35e13 unconditionally, >= 1.52e43 when gcd(N,15)=1).',
    imports: ['Basic', 'BasicProperties', 'PrasadSunitha'],
  },
  {
    id: 'AbundancyBound',
    label: 'QPN.AbundancyBound',
    file: 'UALBF/QPN/AbundancyBound.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Integrated abundancy bounds N/phi(N) < 2.0067 (coprime to 3), < 2.0092 (3 | N), sub-partition ceilings (33 | N, gcd(N,105)=1, 3 ∤ N ∧ 19 | N), E(N) > 2, and Fixed64 starvation pruning.',
    imports: ['BasicProperties', 'PrasadSunitha', 'BaselineLowerBound'],
  },
  {
    id: 'Valuation',
    label: 'QPN.Valuation',
    file: 'UALBF/QPN/Valuation.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Cattaneo mod-8, Hagis-Cohen mod-3, universal multiplicative-order obstructions, infinite progression families, and periodic v_3/v_5 rules.',
    imports: ['BasicProperties', 'Obstruction', 'SieveSoundness', 'MultiplicativeOrder'],
  },
  {
    id: 'ValuationOrderCore',
    label: 'QPN.ValuationOrderCore',
    file: 'UALBF/QPN/ValuationOrderCore.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Zero-Mathlib pure-kernel reflective witness checker and 70-prime improved valuation floor table with Pocklington primality certificates.',
    imports: [],
  },
  {
    id: 'ValuationOrderCert',
    label: 'QPN.ValuationOrderCert',
    file: 'UALBF/QPN/ValuationOrderCert.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Pure-kernel soundness checkFloorTable_sound and 70-prime certification (val_11_ge_16, val_19_ge_16, val_23_ge_4, val_29_ge_22, val_37_ge_30).',
    imports: ['Arithmetic', 'MultiplicativeOrder', 'Valuation', 'ValuationOrderCore'],
  },
  {
    id: 'SmoothnessBound',
    label: 'QPN.SmoothnessBound',
    file: 'UALBF/QPN/SmoothnessBound.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Unconditional lower bounds P^+(2N+1) >= 19 (18-smoothness) and P^+(2N+1) >= 43 (42-smoothness exclusion, qpn_sigma_largest_prime_factor_ge_43).',
    imports: ['BasicProperties', 'LargestPrimeFactor', 'Obstruction', 'TouchardQPN', 'Valuation', 'Zsigmondy'],
  },
  {
    id: 'AnalyticalLowerBound',
    label: 'QPN.AnalyticalLowerBound',
    file: 'UALBF/QPN/AnalyticalLowerBound.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Abundancy-coupled valuation-floor lower bounds (N >= 5.89e22 unconditionally, >= 1.93e41 for gcd(N,3)=1, >= 9.44e118 for gcd(N,15)=1).',
    imports: [
      'Basic',
      'ProductMinimization',
      'BasicProperties',
      'Valuation',
      'ValuationOrderCert',
      'PrasadSunitha',
      'BaselineLowerBound',
      'AbundancyBound',
      'Coprime3Omega9Cert',
    ],
  },
  {
    id: 'SmallestPrimeBound',
    label: 'QPN.SmallestPrimeBound',
    file: 'UALBF/QPN/SmallestPrimeBound.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Unconditional smallest-prime bounds for IsQuasiperfect N: 3*p1 < 2*omega + 6, omega = 7 (p1 = 3, p2 <= 13, p3 <= 67), omega = 8 (p1 = 3, p2 <= 13), omega <= 14 (p1 <= 5), and 3 ∤ N, omega = 9 (35 | N, p1 = 5, p2 = 7, p3 <= 13).',
    imports: ['EulerProduct', 'PrasadSunitha', 'Coprime3Omega9Cert'],
  },
  {
    id: 'SmoothnessStraddleCore',
    label: 'QPN.SmoothnessStraddleCore',
    file: 'UALBF/QPN/SmoothnessStraddleCore.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Zero-Mathlib pure-kernel reflective smoothness-straddle core (verifySmoothnessBound) with Euler-window pruning, omega bounds, mod-8/coprimality filters, and exponent straddling.',
    imports: [],
  },
  {
    id: 'SmoothnessStraddleVerifier',
    label: 'QPN.SmoothnessStraddleVerifier',
    file: 'UALBF/QPN/SmoothnessStraddleVerifier.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Pure-kernel soundness proof verifySmoothnessBound_sound bridging SmoothnessStraddleCore to unconditional P^+(N) >= B bounds for IsQuasiperfect N.',
    imports: [
      'SmoothnessStraddleCore',
      'AbundancyBound',
      'Coprime3Omega9Cert',
      'Obstruction',
      'PrasadSunitha',
      'Valuation',
    ],
  },
  {
    id: 'LargestPrimeFactor',
    label: 'QPN.LargestPrimeFactor',
    file: 'UALBF/QPN/LargestPrimeFactor.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Unconditional lower bounds for IsQuasiperfect N: P^+(N) >= 59 (largestPrimeFactor_ge_59, largestPrimeFactor_ge_53, largestPrimeFactor_ge_29) and P^+(2N+1) >= 43 (largestPrimeFactor_sigma_ge_43).',
    imports: [
      'Basic',
      'Arithmetic',
      'DiophantinePower',
      'RationalBounds',
      'Zsigmondy',
      'AbundancyBound',
      'BasicProperties',
      'Obstruction',
      'PrasadSunitha',
      'SmoothnessStraddleVerifier',
      'Valuation',
      'SieveSoundness',
    ],
  },
  {
    id: 'Div3Omega8Core',
    label: 'QPN.Div3Omega8Core',
    file: 'UALBF/QPN/Div3Omega8Core.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Zero-Mathlib pure-kernel 7-prime reflective verifier types and executable sharded checker (checkSkeletonNode, checkDiv3Omega8).',
    imports: [],
  },
  {
    id: 'Div3Omega8Verifier',
    label: 'QPN.Div3Omega8Verifier',
    file: 'UALBF/QPN/Div3Omega8Verifier.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Pure-kernel soundness proofs checkSkeletonNode_sound, checkDiv3Omega8_sound, and checkDiv3Omega8_conditional_sound for the 3-divisible 7-factor partition problem (3 | N, omega(N) = 7).',
    imports: ['Div3Omega8Core', 'SmoothnessBound', 'AbundancyBound', 'TouchardQPN', 'PrasadSunitha'],
  },
  {
    id: 'Div3Omega8Cert',
    label: 'QPN.Div3Omega8Cert',
    file: 'UALBF/QPN/Div3Omega8Cert.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      '79-shard pure-kernel certificate proving qpn_div_3_omega_ge_8_outside_fermat_high_exp (3 | N -> not FermatStemHighExp N -> 8 <= omega(N)).',
    imports: ['Div3Omega8Verifier', 'PrasadSunitha'],
  },
  {
    id: 'Coprime3Omega9Cert',
    label: 'QPN.Coprime3Omega9Cert',
    file: 'UALBF/QPN/Coprime3Omega9Cert.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Pure-kernel certificate proving omega(N) >= 9 for all quasiperfect numbers coprime to 3 (3 ∤ N) via the Euler-ceiling leaf and multilinear resolution.',
    imports: ['AbundancyBound', 'PrasadSunitha'],
  },
  {
    id: 'ValuationObstruction',
    label: 'QPN.ValuationObstruction',
    file: 'UALBF/QPN/ValuationObstruction.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Parametric prime-power survival bridge lifting valuation floors to mod 5^6, 11^4, 13^6, joint 3^4*7^4, and lifted primes 17..43.',
    imports: ['QuadraticObstruction', 'Obstruction', 'Valuation'],
  },
  {
    id: 'MultiplicityBounds',
    label: 'QPN.MultiplicityBounds',
    file: 'UALBF/QPN/MultiplicityBounds.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Partitioned and unconditional bounds on omega(2N+1), Omega(2N+1) (>= 7/8/15), Omega(N) (>= 16/20/30), and tau(N) (>= 3645/15309/14348907).',
    imports: ['Basic', 'BasicProperties', 'PrasadSunitha', 'Valuation', 'Zsigmondy', 'SieveSoundness'],
  },
  {
    id: 'SigmaDiophantine',
    label: 'QPN.SigmaDiophantine',
    file: 'UALBF/QPN/SigmaDiophantine.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Unconditional Diophantine obstructions on sigma(N) = 2m^2 + 1: non-prime, non-square, non-cube, non-fifth-power, and mod-48 / Zsigmondy prime-power restrictions.',
    imports: [
      'Basic',
      'DiophantinePower',
      'Zsigmondy',
      'BasicProperties',
      'Obstruction',
      'PrasadSunitha',
      'SmoothnessBound',
      'TouchardQPN',
    ],
  },
  {
    id: 'ABCBridge',
    label: 'QPN.ABCBridge',
    file: 'UALBF/QPN/ABCBridge.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    summary:
      'Unconditional 4-full radical bounds plus conditional ABC-to-QPN bridge: tight effective ceilings (N <= 48), local prime-power valuation bridges, 4-full squarefull finiteness, and P^+(2N+1) smoothness growth.',
    imports: ['Basic', 'ABCConjecture', 'BasicProperties', 'Valuation', 'LargestPrimeFactor'],
  },
  {
    id: 'Bipartition',
    label: 'Engine.Bipartition',
    file: 'UALBF/Engine/Bipartition.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    summary: 'Prefix-suffix coprime multiplicativity and bipartition congruence lemma no_solution_no_qpn.',
    imports: ['Basic'],
  },
  {
    id: 'SieveSoundness',
    label: 'Engine.SieveSoundness',
    file: 'UALBF/Engine/SieveSoundness.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    summary: 'Soundness of Phase 1 modular sieves (mod 3, 5, 7, 8, 9, 13) and Phase 4 raycast valuation filter.',
    imports: ['Basic', 'Bipartition', 'Obstruction'],
  },
  {
    id: 'CyclotomicGraph',
    label: 'Engine.CyclotomicGraph',
    file: 'UALBF/Engine/CyclotomicGraph.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    summary: 'Zsigmondy preconditions and cyclotomic prime-divisor inclusion properties for sigma(N).',
    imports: ['Basic', 'Cyclotomic', 'Zsigmondy', 'SieveSoundness'],
  },
  {
    id: 'SearchMonad',
    label: 'Engine.SearchMonad',
    file: 'UALBF/Engine/SearchMonad.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    summary: 'Pruning rule safety (ruleA_safe, ruleB_safe) and component lower-bound invariants.',
    imports: ['Basic', 'CyclotomicGraph', 'PrasadSunitha'],
  },
  {
    id: 'EngineObstruction',
    label: 'Engine.Obstruction',
    file: 'UALBF/Engine/Obstruction.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    summary:
      'Modular sigma(N) obstruction wrappers for primes up to 43 and prime powers (5^6, 11^4, 13^6, 3^4*7^4, 17..43).',
    imports: ['BasicProperties', 'QuadraticObstruction', 'Obstruction', 'ValuationObstruction', 'Zsigmondy'],
  },
  {
    id: 'FFI',
    label: 'FFI & Bridges',
    file: 'UALBF/FFI.lean',
    layer: 'FFI & Cert',
    col: 4,
    row: 1,
    summary: 'C-exported verified U512 arithmetic, modular inverse, and Mod3/Mod5/Mod1155/Touchard FFI bridges.',
    imports: ['Fixed64', 'Arithmetic', 'Cyclotomic', 'SieveSoundness', 'TouchardQPN', 'EngineObstruction'],
  },
  {
    id: 'Soundness',
    label: 'Certificate.Soundness',
    file: 'UALBF/Certificate/Soundness.lean',
    layer: 'FFI & Cert',
    col: 4,
    row: 3,
    summary:
      'Standalone proof-tree certificate checker soundness (checkCert_sound, checkShardedStreamCert_sound), removing Rust from the TCB.',
    imports: [
      'BasicProperties',
      'Valuation',
      'AbundancyBound',
      'SearchMonad',
      'SieveSoundness',
      'Bipartition',
      'StreamChecker',
    ],
  },
  {
    id: 'WitnessSoundness',
    label: 'Certificate.WitnessSoundness',
    file: 'UALBF/Certificate/WitnessSoundness.lean',
    layer: 'FFI & Cert',
    col: 4,
    row: 5,
    summary:
      'Soundness proofs for pure-Init primality (Pocklington/BLS), compositeness (divisor/MR), and sidecar resolution witness checkers.',
    imports: ['Basic', 'Arithmetic'],
  },
  {
    id: 'StreamChecker',
    label: 'Certificate.StreamChecker',
    file: 'UALBF/Certificate/StreamChecker.lean',
    layer: 'FFI & Cert',
    col: 4,
    row: 7,
    summary:
      'Zero-Mathlib pure streaming shard verifier state machine with explicit-stack O(depth) memory and soundness proof (runStream_sound).',
    imports: [],
  },
]);

export const EXTRA_FFI_FILES = new Set([
  'UALBF/FFI.lean',
  'UALBF/FFI_generated.lean',
  'UALBF/Engine/Mod3Bridge.lean',
  'UALBF/Engine/Mod5Bridge.lean',
  'UALBF/Engine/Mod1155Bridge.lean',
  'UALBF/Engine/TouchardBridge.lean',
]);

const MODULE_SPEC_BY_FILE = new Map(MODULE_SPECS.map((spec) => [spec.file, spec]));

export const PROOF_LAYERS: ProofLayer[] = [
  'Layer 0: Basic',
  'Layer 1: Pure',
  'Layer 2: QPN',
  'Layer 3: Engine',
  'FFI & Cert',
];

function inferLayerFromFile(file: string): ProofLayer {
  if (file.startsWith('UALBF/Pure/')) return 'Layer 1: Pure';
  if (file.startsWith('UALBF/QPN/')) return 'Layer 2: QPN';
  if (file.startsWith('UALBF/Engine/')) return 'Layer 3: Engine';
  if (file.startsWith('UALBF/Certificate/') || file.startsWith('UALBF/FFI')) return 'FFI & Cert';
  return 'Layer 0: Basic';
}

export function resolveTheoremModule(file: string): { id: string; label: string; layer: ProofLayer } {
  if (EXTRA_FFI_FILES.has(file)) {
    return { id: 'FFI', label: 'FFI & Bridges', layer: 'FFI & Cert' };
  }
  const spec = MODULE_SPEC_BY_FILE.get(file);
  if (spec) {
    return { id: spec.id, label: spec.label, layer: spec.layer };
  }
  const normalized = file.replace(/^UALBF\//, '').replace(/\.lean$/, '');
  const parts = normalized.split('/');
  const id = parts[parts.length - 1] || normalized;
  const label = parts.join('.');
  return { id, label, layer: inferLayerFromFile(file) };
}

export function buildModuleFilterOptions(theorems: TheoremEntry[]): ModuleFilterOption[] {
  const counts = new Map<string, number>();
  const metaById = new Map<string, { label: string; layer: ProofLayer }>();

  for (const spec of MODULE_SPECS) {
    metaById.set(spec.id, { label: spec.label, layer: spec.layer });
  }

  for (const thm of theorems) {
    const mod = resolveTheoremModule(thm.file);
    counts.set(mod.id, (counts.get(mod.id) ?? 0) + 1);
    if (!metaById.has(mod.id)) {
      metaById.set(mod.id, { label: mod.label, layer: mod.layer });
    }
  }

  const orderedIds: string[] = [];
  const seen = new Set<string>();
  for (const spec of MODULE_SPECS) {
    if ((counts.get(spec.id) ?? 0) > 0) {
      orderedIds.push(spec.id);
      seen.add(spec.id);
    }
  }
  for (const id of counts.keys()) {
    if (!seen.has(id)) {
      orderedIds.push(id);
      seen.add(id);
    }
  }

  return orderedIds.map((id) => {
    const meta = metaById.get(id) ?? { label: id, layer: 'Layer 0: Basic' as ProofLayer };
    return {
      id,
      label: meta.label,
      layer: meta.layer,
      count: counts.get(id) ?? 0,
    };
  });
}

export function buildLeanProofGraph(): LeanModuleNode[] {
  const manifest = loadProofManifest();
  const checksumByFile = new Map(manifest.proof_files.map((pf) => [pf.file, pf.checksum]));

  return MODULE_SPECS.map((spec) => {
    const theorems: TheoremSummary[] = manifest.theorems
      .filter((t) => {
        if (spec.id === 'FFI') {
          return EXTRA_FFI_FILES.has(t.file);
        }
        return t.file === spec.file;
      })
      .map((t) =>
        t.hypothesis_dependency
          ? { name: t.name, status: t.status, hypothesis_dependency: t.hypothesis_dependency }
          : { name: t.name, status: t.status },
      );

    return {
      ...spec,
      theorems,
      fileChecksum: checksumByFile.get(spec.file) ?? '',
      sourceUrl: theoremSourceUrl(spec.file),
    };
  });
}
