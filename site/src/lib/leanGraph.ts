import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { loadProofManifest, type TheoremEntry, theoremSourceUrl } from './manifests';

export type ProofLayer = 'Layer 0: Basic' | 'Layer 1: Pure' | 'Layer 2: QPN' | 'Layer 3: Engine' | 'Kernel & Cert';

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

export interface ModuleSpec {
  id: string;
  label: string;
  file: string;
  layer: ProofLayer;
  col: number;
  row: number;
  summary: string;
  imports: string[];
}

interface ModuleOverride {
  id?: string;
  label?: string;
  summary?: string;
  row?: number;
  includeWithoutTheorems?: boolean;
}

export const PROOF_LAYERS: ProofLayer[] = [
  'Layer 0: Basic',
  'Layer 1: Pure',
  'Layer 2: QPN',
  'Layer 3: Engine',
  'Kernel & Cert',
];

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const DEFAULT_LEAN_PROOFS_DIR = path.resolve(__dirname, '../../..');

function resolveLeanProofsDir(): string {
  return process.env.UALBF_LEAN_PROOFS_DIR || DEFAULT_LEAN_PROOFS_DIR;
}

/**
 * Small optional override map for curated display labels, concise summaries,
 * sparse-column row placement, and foundational zero-theorem helper modules.
 * New Lean theorem modules require zero entries here.
 */
const MODULE_OVERRIDES: Record<string, ModuleOverride> = {
  'UALBF/Basic.lean': {
    id: 'Basic',
    label: 'Basic',
    row: 1,
    includeWithoutTheorems: true,
    summary: 'Core definitions: sigma(N), IsQuasiperfect, abundancy_index, ExactValuation, Bipartition.',
  },
  'UALBF/Pure/Cyclotomic.lean': {
    includeWithoutTheorems: true,
    summary: 'Cyclotomic polynomial divisibility, LTE lemma, and primitive prime divisor structure.',
  },
  'UALBF/Pure/DiophantinePower.lean': {
    summary:
      'Z[sqrt(-2)] UFD and q-adic valuation descent solving 2*m^2 + 1 = y^p for all odd primes p (two_mul_sq_add_one_eq_pow_prime), plus exact cube/fifth-power solutions.',
  },
  'UALBF/Pure/ProductMinimization.lean': {
    includeWithoutTheorems: true,
    summary: 'Pure rational threshold and Euler-product-coupled Lagrangian product minimization lemmas over Finset.',
  },
  'UALBF/QPN/SigmaDiophantine.lean': {
    summary:
      'Unconditional universal non-power (qpn_sigma_not_perfect_power), non-prime-power (qpn_sigma_not_prime_power), and omega(sigma(N)) >= 2 (qpn_sigma_omega_ge_two) bounds.',
  },
  'UALBF/QPN/ValuationOrderCore.lean': {
    includeWithoutTheorems: true,
    summary:
      'Zero-Mathlib pure-kernel reflective witness checker and 70-prime improved valuation floor table with Pocklington primality certificates.',
  },
  'UALBF/QPN/SmoothnessStraddleCore.lean': {
    includeWithoutTheorems: true,
    summary:
      'Zero-Mathlib pure-kernel reflective smoothness-straddle core (verifySmoothnessBound, checkSmoothnessSkeleton/Shard) with 70-prime certified valuation floors, O(1) incremental suffix products, early overflow pruning, internal p=3/p=7 straddling, and prefix-sharded rfl verification.',
  },
  'Quasiperfect/Kernel/SigmaSmoothnessCore.lean': {
    includeWithoutTheorems: true,
    summary:
      'Unified zero-Mathlib pure-kernel reflective checker for 280-smooth sigma(p^(r-1)) below per-bucket cutoffs (1048579, 262147, 65539) across all 12 odd primes r in R(Q_{<281}) with 88-shard rfl verification.',
  },
  'Quasiperfect/Kernel/SigmaSmoothnessVerifier.lean': {
    summary:
      'Modular soundness bridge for the 88-shard pure-kernel certificate (sigma_smoothness_281_small_primes) wired into polymorphic RefutationTree via SigmaSmoothnessLeaf.',
  },
  'UALBF/QPN/Div3Omega8Core.lean': {
    includeWithoutTheorems: true,
    summary:
      'Zero-Mathlib pure-kernel 7-prime reflective verifier types and executable sharded checker (checkSkeletonNode, checkDiv3Omega8).',
  },
  'UALBF/Certificate/Soundness.lean': {
    row: 3,
    summary:
      'Standalone proof-tree certificate checker soundness (checkCert_sound, checkShardedCert_sound), keeping external generators outside the TCB.',
  },
  'Quasiperfect/Kernel/Soundness.lean': {
    id: 'Soundness',
    row: 3,
    summary:
      'Standalone proof-tree certificate checker soundness (checkCert_sound, checkShardedCert_sound), keeping external generators outside the TCB.',
  },
  'Quasiperfect/Kernel/RefutationTree/Soundness.lean': {
    id: 'RefutationTreeSoundness',
    summary:
      'Polymorphic RefutationTree soundness theorems (checkRefutationTree_sound, checkShardedRefutationTree_sound) parameterized over per-verifier leaf types.',
  },
  'UALBF/Certificate/WitnessSoundness.lean': {
    row: 5,
    summary:
      'Soundness proofs for pure-Init primality (Pocklington/BLS) and compositeness (divisor/MR) witness checkers.',
  },
};

const LEAN_IMPORT_RE =
  /^\s*import\s+((?:NumberTheory|Quasiperfect|QuasiperfectCerts|Search|UALBF)(?:\.[A-Za-z0-9_']+)+)\b/gm;

function readLeanSource(leanProofsDir: string, relFile: string): string | null {
  const fullPath = path.join(leanProofsDir, relFile);
  if (!fs.existsSync(fullPath)) {
    return null;
  }
  return fs.readFileSync(fullPath, 'utf-8');
}

function parseLeanUalbfImports(source: string): string[] {
  const imports: string[] = [];
  const seen = new Set<string>();
  for (const match of source.matchAll(LEAN_IMPORT_RE)) {
    const modName = match[1];
    if (!seen.has(modName)) {
      seen.add(modName);
      imports.push(modName);
    }
  }
  return imports;
}

function leanModuleToRelFile(modName: string): string {
  return `${modName.replace(/\./g, '/')}.lean`;
}

const CERT_SHARD_RE = /^(QuasiperfectCerts\/[A-Za-z0-9_]+Cert)Shard\d+\.lean$/;
const CERT_ASSEMBLY_RE = /^(QuasiperfectCerts\/[A-Za-z0-9_]+Cert)Assembly\.lean$/;
const KERNEL_CORE_RE = /^(Quasiperfect\/Kernel\/[A-Za-z0-9_]+)Core\.lean$/;

function collectSubmoduleFiles(
  leanProofsDir: string,
  dirRel: string,
  parentFacade: string,
  grouped: Map<string, string>,
): void {
  const fullDir = path.join(leanProofsDir, dirRel);
  if (!fs.existsSync(fullDir)) {
    return;
  }
  for (const entry of fs.readdirSync(fullDir, { withFileTypes: true })) {
    const childRel = `${dirRel}/${entry.name}`;
    if (entry.isDirectory()) {
      collectSubmoduleFiles(leanProofsDir, childRel, parentFacade, grouped);
    } else if (entry.isFile() && entry.name.endsWith('.lean')) {
      grouped.set(childRel, parentFacade);
    }
  }
}

function discoverGroupedShardFiles(leanProofsDir: string): Map<string, string> {
  const grouped = new Map<string, string>();
  const certsDir = path.join(leanProofsDir, 'QuasiperfectCerts');
  if (fs.existsSync(certsDir)) {
    for (const entry of fs.readdirSync(certsDir, { withFileTypes: true })) {
      if (!entry.isFile() || !entry.name.endsWith('.lean')) continue;
      const relFile = `QuasiperfectCerts/${entry.name}`;
      const assemblyMatch = relFile.match(CERT_ASSEMBLY_RE);
      if (assemblyMatch) {
        const certFile = `${assemblyMatch[1]}.lean`;
        if (fs.existsSync(path.join(leanProofsDir, certFile))) {
          grouped.set(relFile, certFile);
        }
        continue;
      }
      const match = relFile.match(CERT_SHARD_RE);
      if (!match) continue;
      const stem = match[1];
      const certFile = `${stem}.lean`;
      const assemblyFile = `${stem}Assembly.lean`;
      if (fs.existsSync(path.join(leanProofsDir, certFile))) {
        grouped.set(relFile, certFile);
      } else if (fs.existsSync(path.join(leanProofsDir, assemblyFile))) {
        grouped.set(relFile, assemblyFile);
      }
    }
  }

  // Group pure-Init Kernel *Core.lean modules under their corresponding *Verifier.lean
  // facade whenever the verifier exists and the Core file is not pinned as a standalone node.
  const kernelDir = path.join(leanProofsDir, 'Quasiperfect/Kernel');
  if (fs.existsSync(kernelDir)) {
    for (const entry of fs.readdirSync(kernelDir, { withFileTypes: true })) {
      if (!entry.isFile() || !entry.name.endsWith('.lean')) continue;
      const relFile = `Quasiperfect/Kernel/${entry.name}`;
      if (MODULE_OVERRIDES[relFile]?.includeWithoutTheorems) continue;
      const coreMatch = relFile.match(KERNEL_CORE_RE);
      if (!coreMatch) continue;
      const verifierFile = `${coreMatch[1]}Verifier.lean`;
      if (fs.existsSync(path.join(leanProofsDir, verifierFile))) {
        grouped.set(relFile, verifierFile);
      }
    }
  }

  // Group decomposed internal helper submodules under their parent facade file
  // (e.g., Quasiperfect/UpperBoundByOmega/**/*.lean -> Quasiperfect/UpperBoundByOmega.lean,
  // Quasiperfect/Kernel/Soundness/**/*.lean -> Quasiperfect/Kernel/Soundness.lean)
  // whenever the parent facade file exists on disk.
  for (const baseDir of ['NumberTheory', 'Quasiperfect', 'Quasiperfect/Kernel']) {
    const absBase = path.join(leanProofsDir, baseDir);
    if (!fs.existsSync(absBase)) continue;
    for (const entry of fs.readdirSync(absBase, { withFileTypes: true })) {
      if (!entry.isDirectory()) continue;
      const parentFacade = `${baseDir}/${entry.name}.lean`;
      if (fs.existsSync(path.join(leanProofsDir, parentFacade))) {
        const canonicalParent = grouped.get(parentFacade) ?? parentFacade;
        collectSubmoduleFiles(leanProofsDir, `${baseDir}/${entry.name}`, canonicalParent, grouped);
      } else if (baseDir === 'Quasiperfect/Kernel' && entry.name.endsWith('Verifier')) {
        const coreFacade = `${baseDir}/${entry.name.slice(0, -'Verifier'.length)}Core.lean`;
        if (fs.existsSync(path.join(leanProofsDir, coreFacade))) {
          const canonicalParent = grouped.get(coreFacade) ?? coreFacade;
          collectSubmoduleFiles(leanProofsDir, `${baseDir}/${entry.name}`, canonicalParent, grouped);
        }
      }
    }
  }

  return grouped;
}

export function inferLayerFromFile(file: string): ProofLayer {
  if (
    file === 'NumberTheory/Basic.lean' ||
    file === 'NumberTheory/Attributes.lean' ||
    file === 'NumberTheory/Constants.lean' ||
    file === 'Quasiperfect/Basic.lean'
  ) {
    return 'Layer 0: Basic';
  }
  if (file.startsWith('NumberTheory/') || file.startsWith('UALBF/Pure/')) return 'Layer 1: Pure';
  if (
    file.startsWith('Quasiperfect/Kernel/') ||
    file.startsWith('QuasiperfectCerts/') ||
    file.startsWith('UALBF/Certificate/')
  ) {
    return 'Kernel & Cert';
  }
  if (file.startsWith('Quasiperfect/') || file.startsWith('UALBF/QPN/')) return 'Layer 2: QPN';
  if (file.startsWith('Search/') || file.startsWith('UALBF/Engine/')) return 'Layer 3: Engine';
  return 'Layer 0: Basic';
}

function extractModuleDocstringSummary(source: string | null, fallbackLabel: string): string {
  if (source) {
    const docMatch = source.match(/\/-!([\s\S]*?)-\//);
    if (docMatch) {
      const cleanedLines = docMatch[1]
        .split(/\r?\n/)
        .map((line) => line.trim())
        .filter((line) => line.length > 0 && !line.startsWith('#') && !line.startsWith('---'));
      const joined = cleanedLines
        .join(' ')
        .replace(/`([^`]+)`/g, '$1')
        .replace(/\*\*([^*]+)\*\*/g, '$1')
        .replace(/\s+/g, ' ')
        .trim();
      if (joined.length > 0) {
        if (joined.length <= 220) {
          return joined;
        }
        const firstSentence = joined.match(/^.{20,210}?[.!?](?:\s|$)/);
        if (firstSentence) {
          return firstSentence[0].trim();
        }
        return `${joined.slice(0, 217).replace(/\s+\S*$/, '')}...`;
      }
    }
  }
  return `Formally verified Lean 4 module ${fallbackLabel}.`;
}

function defaultLabelFromFile(file: string): string {
  return file
    .replace(/^UALBF\//, '')
    .replace(/\.lean$/, '')
    .replace(/\//g, '.');
}

function defaultBaseIdFromFile(file: string): string {
  const normalized = file.replace(/^UALBF\//, '').replace(/\.lean$/, '');
  const parts = normalized.split('/');
  return parts[parts.length - 1] || normalized;
}

function assignCollisionFreeRows(drafts: Array<Omit<ModuleSpec, 'row'> & { preferredRow?: number }>): ModuleSpec[] {
  const usedRowsByCol = new Map<number, Set<number>>();
  const nextRowByCol = new Map<number, number>();

  return drafts.map((draft) => {
    const used = usedRowsByCol.get(draft.col) ?? new Set<number>();
    usedRowsByCol.set(draft.col, used);

    let row: number;
    if (draft.preferredRow !== undefined && !used.has(draft.preferredRow)) {
      row = draft.preferredRow;
    } else {
      row = nextRowByCol.get(draft.col) ?? 0;
      while (used.has(row)) {
        row += 1;
      }
    }
    used.add(row);
    nextRowByCol.set(draft.col, Math.max(nextRowByCol.get(draft.col) ?? 0, row + 1));

    const { preferredRow: _preferredRow, ...rest } = draft;
    return { ...rest, row };
  });
}

function deriveModuleSpecs(leanProofsDir: string, groupedShardFiles: Map<string, string>): ModuleSpec[] {
  const manifest = loadProofManifest();

  const activeFiles = new Set<string>();
  const toCanonicalFile = (relFile: string): string => groupedShardFiles.get(relFile) ?? relFile;
  for (const thm of manifest.theorems) {
    activeFiles.add(toCanonicalFile(thm.file));
  }
  for (const [file, override] of Object.entries(MODULE_OVERRIDES)) {
    if (override.includeWithoutTheorems && fs.existsSync(path.join(leanProofsDir, file))) {
      activeFiles.add(file);
    }
  }

  const shardsByParentFile = new Map<string, string[]>();
  for (const [shardFile, parentFile] of groupedShardFiles.entries()) {
    const list = shardsByParentFile.get(parentFile) ?? [];
    list.push(shardFile);
    shardsByParentFile.set(parentFile, list);
  }
  for (const list of shardsByParentFile.values()) {
    list.sort();
  }

  const sortedFiles = [...activeFiles].sort((a, b) => {
    const colA = PROOF_LAYERS.indexOf(inferLayerFromFile(a));
    const colB = PROOF_LAYERS.indexOf(inferLayerFromFile(b));
    if (colA !== colB) return colA - colB;
    return a.localeCompare(b);
  });

  // Assign unique, deterministic node IDs (disambiguating shared basenames across layers).
  const baseIdCounts = new Map<string, number>();
  for (const file of sortedFiles) {
    const override = MODULE_OVERRIDES[file];
    const candidateId = override?.id ?? defaultBaseIdFromFile(file);
    baseIdCounts.set(candidateId, (baseIdCounts.get(candidateId) ?? 0) + 1);
  }

  const fileToId = new Map<string, string>();
  const usedIds = new Set<string>();
  for (const file of sortedFiles) {
    const override = MODULE_OVERRIDES[file];
    let id = override?.id ?? defaultBaseIdFromFile(file);
    if ((baseIdCounts.get(id) ?? 0) > 1 || usedIds.has(id)) {
      const qualified = file
        .replace(/^UALBF\//, '')
        .replace(/\.lean$/, '')
        .replace(/\//g, '');
      id = qualified;
    }
    usedIds.add(id);
    fileToId.set(file, id);
  }

  const drafts = sortedFiles.map((file) => {
    const override = MODULE_OVERRIDES[file];
    const id = fileToId.get(file) ?? defaultBaseIdFromFile(file);
    const label = override?.label ?? defaultLabelFromFile(file);
    const layer = inferLayerFromFile(file);
    const col = PROOF_LAYERS.indexOf(layer);
    const source = readLeanSource(leanProofsDir, file);
    const summary = override?.summary ?? extractModuleDocstringSummary(source, label);

    const sourceFiles = [file, ...(shardsByParentFile.get(file) ?? [])];
    const importedIds = new Set<string>();
    for (const srcFile of sourceFiles) {
      const srcContent = readLeanSource(leanProofsDir, srcFile);
      if (!srcContent) continue;
      for (const impMod of parseLeanUalbfImports(srcContent)) {
        const impFile = leanModuleToRelFile(impMod);
        const canonicalFile = toCanonicalFile(impFile);
        const targetId = fileToId.get(canonicalFile);
        if (targetId && targetId !== id) {
          importedIds.add(targetId);
        }
      }
    }

    return {
      id,
      label,
      file,
      layer,
      col,
      preferredRow: override?.row,
      summary,
      imports: [...importedIds].sort(),
    };
  });

  return assignCollisionFreeRows(drafts);
}

const LEAN_PROOFS_DIR = resolveLeanProofsDir();
export const GROUPED_SHARD_FILES: Map<string, string> = discoverGroupedShardFiles(LEAN_PROOFS_DIR);
export const MODULE_SPECS: ModuleSpec[] = deriveModuleSpecs(LEAN_PROOFS_DIR, GROUPED_SHARD_FILES);
const MODULE_SPEC_BY_FILE = new Map(MODULE_SPECS.map((spec) => [spec.file, spec]));

export function resolveTheoremModule(file: string): { id: string; label: string; layer: ProofLayer } {
  const canonicalFile = GROUPED_SHARD_FILES.get(file) ?? file;
  const spec = MODULE_SPEC_BY_FILE.get(canonicalFile);
  if (spec) {
    return { id: spec.id, label: spec.label, layer: spec.layer };
  }
  const normalized = canonicalFile.replace(/^UALBF\//, '').replace(/\.lean$/, '');
  const parts = normalized.split('/');
  const id = parts[parts.length - 1] || normalized;
  const label = parts.join('.');
  return { id, label, layer: inferLayerFromFile(canonicalFile) };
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
      .filter((t) => (GROUPED_SHARD_FILES.get(t.file) ?? t.file) === spec.file)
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
