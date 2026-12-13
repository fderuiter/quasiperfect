import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { REPO_BASE_URL, theoremSlug, theoremSourceUrl } from './theoremUtils';

export { REPO_BASE_URL, theoremSlug, theoremSourceUrl };

export interface TheoremEntry {
  name: string;
  file: string;
  status: 'proven' | 'conjectural' | string;
  checksum: string;
  hypothesis_dependency?: string;
}

export interface ProofFileEntry {
  file: string;
  checksum: string;
}

export interface TcbFileEntry {
  file: string;
  checksum: string;
}

export interface GhostPruningBinding {
  lean_theorem: string;
  theorem_hash: string;
}

export interface CrossLanguageBinding {
  section: string;
  lean_symbols: string[];
  lean_files: string[];
  rust_functions: string[];
  rust_files: string[];
  component_hashes: Record<string, string>;
  file_checksums: Record<string, string>;
}

export interface ProofManifest {
  theorems: TheoremEntry[];
  proof_files: ProofFileEntry[];
  bounds_manifest_hash: string;
  ghost_pruning_bindings: Record<string, GhostPruningBinding>;
  cross_language_bindings: CrossLanguageBinding[];
}

export interface TcbManifest {
  verified_logic_hash: string;
  verified_extension_hash: string;
  tcb_files: TcbFileEntry[];
}

export interface Citation {
  author: string;
  year: string;
  title: string;
  identifier: string;
}

export interface OmegaBoundEntry {
  proof_bound: number;
  engine_justified_gap: number;
  justification: string;
  is_axiomatic: boolean;
  citation: Citation;
}

export interface VerifiedMilestone {
  id: string;
  label: string;
  target_log10: number;
  reference: string;
  status: string;
  artifact_url: string | null;
  bundle_sha256: string | null;
  root_sha256: string | null;
  shard_count: number | null;
}

export interface BoundsManifest {
  omega_bounds: Record<string, OmegaBoundEntry>;
  search_bounds: {
    modular_obstructions: { is_axiomatic: boolean };
    target_max_log10: { value: number; is_axiomatic: boolean };
    sieve_limit: { value: number; is_axiomatic: boolean };
    max_exponent: { value: number; is_axiomatic: boolean };
    prefix_stop_threshold: { value: number; is_axiomatic: boolean };
    target_min_log10: { value: number; is_axiomatic: boolean };
    prime_split_threshold: { value: number; is_axiomatic: boolean };
    trial_division_limit: { value: number; is_axiomatic: boolean };
    pollard_rho: { iteration_limit: number; batch_size: number; is_axiomatic: boolean };
    raycast: { chunk_size: number; is_axiomatic: boolean };
  };
  euler_ceiling: {
    num: number;
    den: number;
    div_5_coprime_3: { num: number; den: number };
    div_3: { num: number; den: number };
    is_axiomatic: boolean;
  };
  overflow_threshold: { num: number; den: number; is_axiomatic: boolean };
  miller_rabin_20_base_sufficiency: { is_axiomatic: boolean };
  prime_factor_list: number[];
  static_suffix_bounds: number[];
  static_suffix_bounds_offset: number[][];
  conjectural_bounds: {
    active: boolean;
    conjecture_name: string;
    target_max_log10_ceiling: number;
  };
  crt_obstruction: {
    moduli: number[];
    modulus_product: number;
    is_axiomatic: boolean;
  };
  touchard_mod_24: {
    modulus: number;
    residues: number[];
    is_axiomatic: boolean;
    justification: string;
    citation: Citation;
  };
  lattice_target_penalty_base: number;
  lattice_precision_tolerance: number;
  verified_bounds: {
    highest_verified_log10: number | null;
    milestones: VerifiedMilestone[];
  };
}

export interface PrototypeCaveatsData {
  summary: string;
  items: string[];
}

export function getPrototypeCaveats(bounds: BoundsManifest = loadBoundsManifest()): PrototypeCaveatsData {
  const { target_min_log10, target_max_log10, sieve_limit, max_exponent } = bounds.search_bounds;
  return {
    summary:
      'The Lean 4 library formally verifies the mathematical theorems listed on this site. The Rust search engine is an engineering prototype and does not establish any lower bound on N.',
    items: [
      `Target range 10^${target_min_log10.value} to 10^${target_max_log10.value} is an engineering target of the search engine, not an established lower bound on quasiperfect numbers.`,
      `Search bounds are configured dynamically in bounds_manifest.json (sieve_limit = ${sieve_limit.value} and max_exponent = ${max_exponent.value} derive bounds from the target range and prefix stop threshold), but the engine remains an engineering prototype.`,
      'The CDG "forced cascade" pruning rule reads a Lean theorem about primes dividing sigma(N) as if it forced those primes into N.',
      "Several pruning bounds only account for components present in the engine's own finite component list.",
      'The exact ray-casting stage has never been run to completion; no lower bound on N is claimed by the UALBF engine.',
      'Bipartition lemma no_solution_no_qpn justifies discarding individual suffixes, but does not prove that the engine enumerates every admissible suffix.',
    ],
  };
}

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

function resolveUalbfDir(): string {
  if (process.env.UALBF_PROOF_MANIFEST_PATH) {
    return path.dirname(path.resolve(process.env.UALBF_PROOF_MANIFEST_PATH));
  }
  if (process.env.UALBF_BOUNDS_MANIFEST_PATH) {
    return path.dirname(path.resolve(process.env.UALBF_BOUNDS_MANIFEST_PATH));
  }
  const candidates = [
    path.resolve(__dirname, '../../../ualbf-project'),
    path.resolve(process.cwd(), '../ualbf-project'),
    path.resolve(process.cwd(), 'ualbf-project'),
  ];
  for (const candidate of candidates) {
    if (fs.existsSync(path.join(candidate, 'proof_manifest.json'))) {
      return candidate;
    }
  }
  return candidates[0];
}

function readJsonFile<T>(filename: string, envOverride?: string): T {
  const fullPath = envOverride || path.join(resolveUalbfDir(), filename);
  if (!fs.existsSync(fullPath)) {
    throw new Error(`Required manifest file not found: ${fullPath}`);
  }
  const raw = fs.readFileSync(fullPath, 'utf-8');
  return JSON.parse(raw) as T;
}

let cachedProofManifest: ProofManifest | null = null;
let cachedBoundsManifest: BoundsManifest | null = null;
let cachedTcbManifest: TcbManifest | null = null;

function parseRustStringConstList(source: string, constName: string): string[] {
  const regex = new RegExp(`pub const ${constName}:\\s*&\\[&str\\]\\s*=\\s*&\\[([\\s\\S]*?)\\];`);
  const match = source.match(regex);
  if (!match) {
    throw new Error(`Failed to parse ${constName} from verification-lib/src/tcb.rs`);
  }
  const items: string[] = [];
  for (const m of match[1].matchAll(/"([^"]+)"/g)) {
    items.push(m[1]);
  }
  return items;
}

function walkRustSources(repoRoot: string, dir: string, excluded: Set<string>, outFiles: string[]): void {
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const fullPath = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      walkRustSources(repoRoot, fullPath, excluded, outFiles);
    } else if (entry.isFile() && entry.name.endsWith('.rs')) {
      const relPosix = path.relative(repoRoot, fullPath).split(path.sep).join('/');
      if (!excluded.has(relPosix)) {
        outFiles.push(relPosix);
      }
    }
  }
}

function computeTcbManifestFromDisk(
  ualbfDir: string,
  proofManifestPath?: string,
  boundsManifestPath?: string,
): TcbManifest {
  const tcbRsPath = path.join(ualbfDir, 'verification-lib', 'src', 'tcb.rs');
  if (!fs.existsSync(tcbRsPath)) {
    throw new Error(`Required TCB definition file not found: ${tcbRsPath}`);
  }
  const tcbSource = fs.readFileSync(tcbRsPath, 'utf-8');
  const sourceDirs = parseRustStringConstList(tcbSource, 'CORE_TCB_SOURCE_DIRS');
  const extraFiles = parseRustStringConstList(tcbSource, 'CORE_TCB_EXTRA_FILES');
  const excluded = new Set(parseRustStringConstList(tcbSource, 'CORE_TCB_EXCLUDED_FILES'));
  const extensionFiles = parseRustStringConstList(tcbSource, 'EXTENSION_TCB_FILES');

  const files: string[] = [];
  for (const srcDir of sourceDirs) {
    const absDir = path.join(ualbfDir, srcDir);
    if (!fs.existsSync(absDir) || !fs.statSync(absDir).isDirectory()) {
      throw new Error(`Required TCB source directory not found: ${absDir}`);
    }
    walkRustSources(ualbfDir, absDir, excluded, files);
  }

  const resolveDiskPath = (relPath: string): string => {
    if (relPath === 'proof_manifest.json' && proofManifestPath) return proofManifestPath;
    if (relPath === 'bounds_manifest.json' && boundsManifestPath) return boundsManifestPath;
    return path.join(ualbfDir, relPath);
  };

  for (const extra of extraFiles) {
    const absFile = resolveDiskPath(extra);
    if (!fs.existsSync(absFile) || !fs.statSync(absFile).isFile()) {
      throw new Error(`Required TCB file not found: ${absFile}`);
    }
    files.push(extra);
  }

  const uniqueSorted = Array.from(new Set(files)).sort((a, b) =>
    Buffer.compare(Buffer.from(a, 'utf-8'), Buffer.from(b, 'utf-8')),
  );

  const logicHasher = crypto.createHash('sha256');
  const tcbFiles: TcbFileEntry[] = [];
  const lenBuf = Buffer.alloc(8);

  for (const relPath of uniqueSorted) {
    const content = fs.readFileSync(resolveDiskPath(relPath));
    const pathBytes = Buffer.from(relPath, 'utf-8');
    lenBuf.writeBigUInt64BE(BigInt(pathBytes.length));
    logicHasher.update(lenBuf);
    logicHasher.update(pathBytes);
    lenBuf.writeBigUInt64BE(BigInt(content.length));
    logicHasher.update(lenBuf);
    logicHasher.update(content);

    if (relPath !== 'proof_manifest.json') {
      const checksum = crypto.createHash('sha256').update(content).digest('hex');
      tcbFiles.push({ file: relPath, checksum });
    }
  }

  const extHasher = crypto.createHash('sha256');
  for (const extFile of extensionFiles) {
    extHasher.update(fs.readFileSync(path.join(ualbfDir, 'rust-engine', 'src', extFile)));
  }

  return {
    verified_logic_hash: logicHasher.digest('hex'),
    verified_extension_hash: extHasher.digest('hex'),
    tcb_files: tcbFiles,
  };
}

export function loadTcbManifest(): TcbManifest {
  if (cachedTcbManifest) return cachedTcbManifest;
  const ualbfDir = resolveUalbfDir();
  const tcbManifestPath = process.env.UALBF_TCB_MANIFEST_PATH || path.join(ualbfDir, 'tcb_manifest.json');
  let data: TcbManifest;
  if (fs.existsSync(tcbManifestPath)) {
    data = JSON.parse(fs.readFileSync(tcbManifestPath, 'utf-8')) as TcbManifest;
  } else {
    data = computeTcbManifestFromDisk(
      ualbfDir,
      process.env.UALBF_PROOF_MANIFEST_PATH,
      process.env.UALBF_BOUNDS_MANIFEST_PATH,
    );
  }
  if (typeof data.verified_logic_hash !== 'string' || !data.verified_logic_hash) {
    throw new Error('TCB manifest is missing "verified_logic_hash"');
  }
  if (typeof data.verified_extension_hash !== 'string' || !data.verified_extension_hash) {
    throw new Error('TCB manifest is missing "verified_extension_hash"');
  }
  if (!Array.isArray(data.tcb_files) || data.tcb_files.length === 0) {
    throw new Error('TCB manifest is missing a non-empty "tcb_files" array');
  }
  cachedTcbManifest = data;
  return data;
}

export function loadProofManifest(): ProofManifest {
  if (cachedProofManifest) return cachedProofManifest;
  const data = readJsonFile<ProofManifest>('proof_manifest.json', process.env.UALBF_PROOF_MANIFEST_PATH);
  if (!Array.isArray(data.theorems) || data.theorems.length === 0) {
    throw new Error('proof_manifest.json is missing a non-empty "theorems" array');
  }
  if (!Array.isArray(data.proof_files) || data.proof_files.length === 0) {
    throw new Error('proof_manifest.json is missing a non-empty "proof_files" array');
  }
  if (typeof data.bounds_manifest_hash !== 'string' || !data.bounds_manifest_hash) {
    throw new Error('proof_manifest.json is missing "bounds_manifest_hash"');
  }
  cachedProofManifest = data;
  return data;
}

export function loadBoundsManifest(): BoundsManifest {
  if (cachedBoundsManifest) return cachedBoundsManifest;
  const data = readJsonFile<BoundsManifest>('bounds_manifest.json', process.env.UALBF_BOUNDS_MANIFEST_PATH);
  if (!data.omega_bounds?.prasad_sunitha || !data.omega_bounds.hagis1982) {
    throw new Error('bounds_manifest.json is missing required omega_bounds entries');
  }
  if (!data.search_bounds || !data.euler_ceiling?.div_3 || !data.overflow_threshold) {
    throw new Error('bounds_manifest.json is missing search_bounds, euler_ceiling.div_3, or overflow_threshold');
  }
  if (!data.crt_obstruction || !data.touchard_mod_24 || !data.conjectural_bounds) {
    throw new Error('bounds_manifest.json is missing crt_obstruction, touchard_mod_24, or conjectural_bounds');
  }
  if (!Array.isArray(data.prime_factor_list) || data.prime_factor_list.length === 0) {
    throw new Error('bounds_manifest.json is missing prime_factor_list');
  }
  if (!Array.isArray(data.static_suffix_bounds) || data.static_suffix_bounds.length === 0) {
    throw new Error('bounds_manifest.json is missing static_suffix_bounds');
  }
  if (
    !Array.isArray(data.static_suffix_bounds_offset) ||
    data.static_suffix_bounds_offset.length === 0 ||
    !data.static_suffix_bounds_offset.every((row) => Array.isArray(row) && row.length > 0)
  ) {
    throw new Error('bounds_manifest.json is missing a valid non-empty "static_suffix_bounds_offset" 2D array');
  }
  if (
    !data.verified_bounds ||
    !Array.isArray(data.verified_bounds.milestones) ||
    data.verified_bounds.milestones.length === 0
  ) {
    throw new Error('bounds_manifest.json is missing a non-empty "verified_bounds.milestones" array');
  }
  cachedBoundsManifest = data;
  return data;
}

export function getTheoremByName(name: string): TheoremEntry | undefined {
  return loadProofManifest().theorems.find((t) => t.name === name);
}
