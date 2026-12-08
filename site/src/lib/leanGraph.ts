import { loadProofManifest, theoremSourceUrl, type TheoremEntry } from './manifests';

export type ProofLayer = 'Layer 0: Basic' | 'Layer 1: Pure' | 'Layer 2: QPN' | 'Layer 3: Engine' | 'FFI & Cert';

export interface LeanModuleNode {
  id: string;
  label: string;
  file: string;
  layer: ProofLayer;
  col: number;
  row: number;
  summary: string;
  imports: string[];
  theorems: TheoremEntry[];
  fileChecksum: string;
  sourceUrl: string;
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

const MODULE_SPECS: ModuleSpec[] = [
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
    row: 0,
    summary: 'Primality, multiplicative order, Fermat little theorem, and Pocklington certificate lemmas.',
    imports: ['Basic'],
  },
  {
    id: 'Cyclotomic',
    label: 'Pure.Cyclotomic',
    file: 'UALBF/Pure/Cyclotomic.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    row: 1,
    summary: 'Cyclotomic polynomial divisibility, LTE lemma, and primitive prime divisor structure.',
    imports: ['Arithmetic'],
  },
  {
    id: 'Zsigmondy',
    label: 'Pure.Zsigmondy',
    file: 'UALBF/Pure/Zsigmondy.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    row: 2,
    summary: 'Complete 7-sub-lemma formalization of Zsigmondy\'s theorem in Lean 4 / Mathlib.',
    imports: ['Cyclotomic'],
  },
  {
    id: 'Fixed64',
    label: 'Pure.Fixed64',
    file: 'UALBF/Pure/Fixed64.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    row: 3,
    summary: 'Conservative 64-bit fixed-point scaling upper bounds for suffix abundancy checks.',
    imports: [],
  },
  {
    id: 'ABCConjecture',
    label: 'Pure.ABCConjecture',
    file: 'UALBF/Pure/ABCConjecture.lean',
    layer: 'Layer 1: Pure',
    col: 1,
    row: 4,
    summary: 'Conjectural ceiling theorems conditioned on ABCConjectureStatement (disabled in engine).',
    imports: [],
  },
  {
    id: 'BasicProperties',
    label: 'QPN.BasicProperties',
    file: 'UALBF/QPN/BasicProperties.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    row: 0,
    summary: 'Cattaneo (1951): every quasiperfect number is an odd perfect square with odd sigma(N).',
    imports: ['Basic', 'Arithmetic'],
  },
  {
    id: 'Obstruction',
    label: 'QPN.Obstruction',
    file: 'UALBF/QPN/Obstruction.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    row: 1,
    summary: 'Legendre-Cattaneo modulo-8 filter: odd prime factors q of sigma(N) satisfy q = 1 or 3 (mod 8).',
    imports: ['BasicProperties'],
  },
  {
    id: 'TouchardQPN',
    label: 'QPN.TouchardQPN',
    file: 'UALBF/QPN/TouchardQPN.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    row: 2,
    summary: 'Touchard-style congruence: sigma(N) = 3 or 19 (mod 24) and mod-8 screening.',
    imports: ['BasicProperties', 'Obstruction'],
  },
  {
    id: 'PrasadSunitha',
    label: 'QPN.PrasadSunitha',
    file: 'UALBF/QPN/PrasadSunitha.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    row: 3,
    summary: 'Factor lower bounds: omega(N) >= 7 unconditionally (Hagis-Cohen) and >= 15 when gcd(N, 15) = 1.',
    imports: ['BasicProperties'],
  },
  {
    id: 'AbundancyBound',
    label: 'QPN.AbundancyBound',
    file: 'UALBF/QPN/AbundancyBound.lean',
    layer: 'Layer 2: QPN',
    col: 2,
    row: 4,
    summary: 'Integrated abundancy bound N/phi(N) < 2.0442, starvation pruning, and overflow kill soundness.',
    imports: ['BasicProperties', 'PrasadSunitha'],
  },
  {
    id: 'Bipartition',
    label: 'Engine.Bipartition',
    file: 'UALBF/Engine/Bipartition.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    row: 0,
    summary: 'Prefix-suffix coprime multiplicativity and bipartition congruence lemma no_solution_no_qpn.',
    imports: ['Basic'],
  },
  {
    id: 'SieveSoundness',
    label: 'Engine.SieveSoundness',
    file: 'UALBF/Engine/SieveSoundness.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    row: 1,
    summary: 'Soundness of Phase 1 modular sieves (mod 3, 5, 8, 9) and Phase 4 raycast valuation filter.',
    imports: ['Basic', 'Bipartition', 'Obstruction'],
  },
  {
    id: 'CyclotomicGraph',
    label: 'Engine.CyclotomicGraph',
    file: 'UALBF/Engine/CyclotomicGraph.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    row: 2,
    summary: 'Zsigmondy preconditions and cyclotomic prime-divisor inclusion properties for sigma(N).',
    imports: ['Basic', 'Cyclotomic', 'Zsigmondy', 'SieveSoundness'],
  },
  {
    id: 'SearchMonad',
    label: 'Engine.SearchMonad',
    file: 'UALBF/Engine/SearchMonad.lean',
    layer: 'Layer 3: Engine',
    col: 3,
    row: 3,
    summary: 'Pruning rule safety (ruleA_safe, ruleB_safe) and component lower-bound invariants.',
    imports: ['Basic', 'CyclotomicGraph', 'PrasadSunitha'],
  },
  {
    id: 'FFI',
    label: 'FFI & Bridges',
    file: 'UALBF/FFI.lean',
    layer: 'FFI & Cert',
    col: 4,
    row: 1,
    summary: 'C-exported verified U512 arithmetic, modular inverse, and Mod3/Mod5/Mod1155/Touchard FFI bridges.',
    imports: ['Fixed64', 'Arithmetic', 'Cyclotomic', 'SieveSoundness', 'TouchardQPN'],
  },
  {
    id: 'Soundness',
    label: 'Certificate.Soundness',
    file: 'UALBF/Certificate/Soundness.lean',
    layer: 'FFI & Cert',
    col: 4,
    row: 3,
    summary: 'Standalone proof-tree certificate checker soundness (checkCert_sound), removing Rust from the TCB.',
    imports: ['BasicProperties', 'SearchMonad', 'SieveSoundness', 'Bipartition', 'FFI'],
  },
];

const EXTRA_FFI_FILES = new Set([
  'UALBF/FFI.lean',
  'UALBF/FFI_generated.lean',
  'UALBF/Engine/Mod3Bridge.lean',
  'UALBF/Engine/Mod5Bridge.lean',
  'UALBF/Engine/Mod1155Bridge.lean',
  'UALBF/Engine/TouchardBridge.lean',
  'UALBF/Engine/Obstruction.lean',
]);

export function buildLeanProofGraph(): LeanModuleNode[] {
  const manifest = loadProofManifest();
  const checksumByFile = new Map(manifest.proof_files.map((pf) => [pf.file, pf.checksum]));

  return MODULE_SPECS.map((spec) => {
    const theorems = manifest.theorems.filter((t) => {
      if (spec.id === 'FFI') {
        return EXTRA_FFI_FILES.has(t.file);
      }
      return t.file === spec.file;
    });

    return {
      ...spec,
      theorems,
      fileChecksum: checksumByFile.get(spec.file) ?? '',
      sourceUrl: theoremSourceUrl(spec.file),
    };
  });
}
