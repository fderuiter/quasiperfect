import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { REPO_BASE_URL, theoremSlug, theoremSourceUrl } from './theoremUtils';

export { REPO_BASE_URL, theoremSlug, theoremSourceUrl };

export interface TheoremEntry {
  name: string;
  module: string;
  target: string;
  file: string;
  status: 'proven' | 'conjectural' | string;
  checksum: string;
  pure_kernel: boolean;
  axioms: string[];
  uses_sorry: boolean;
  uses_of_reduce_bool: boolean;
  custom_axioms: string[];
  hypothesis_dependency?: string;
}

export interface ProofFileEntry {
  file: string;
  checksum: string;
  module_role?: string;
}

export interface TcbFileEntry {
  file: string;
  checksum: string;
}

export interface GhostPruningBinding {
  lean_theorem: string;
  theorem_hash: string;
}

export interface ProofManifest {
  theorems: TheoremEntry[];
  proof_files: ProofFileEntry[];
  bounds_manifest_hash: string;
  ghost_pruning_bindings: Record<string, GhostPruningBinding>;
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
  theorem?: string;
  module?: string;
  pure_kernel?: boolean;
  citation: Citation;
}

export interface VerifiedTheoremRef {
  theorem: string;
  module: string;
  pure_kernel: boolean;
}

export interface VerifiedNatBound extends VerifiedTheoremRef {
  value: number;
}

export interface VerifiedExactNatBound extends VerifiedTheoremRef {
  value_exact: string;
}

export type VerifiedNatOrExactBound = VerifiedNatBound | VerifiedExactNatBound;

export interface VerifiedExactBigIntBound extends VerifiedTheoremRef {
  value_exact: string;
  log10_floor: number;
}

export interface VerifiedSigmaPrimeBound extends VerifiedNatBound {
  equivalent_theorem: string;
}

export interface VerifiedBranchedNatBound extends VerifiedNatBound {
  branches: Record<string, VerifiedNatOrExactBound>;
}

export type VerificationMethod = 'sharded_certificate' | 'analytical_proof' | 'roadmap_target';

const VALID_VERIFICATION_METHODS: ReadonlySet<string> = new Set<VerificationMethod>([
  'sharded_certificate',
  'analytical_proof',
  'roadmap_target',
]);

export interface VerifiedMilestone {
  id: string;
  label: string;
  target_log10: number;
  reference: string;
  status: string;
  verification_method: VerificationMethod;
  artifact_url: string | null;
  bundle_sha256: string | null;
  root_sha256: string | null;
  shard_count: number | null;
}

export interface BoundsManifest {
  omega_bounds: Record<string, OmegaBoundEntry>;
  coprime_partition_omega_bounds: {
    coprime_21: VerifiedNatBound;
    coprime_105: VerifiedNatBound;
    coprime_1155: VerifiedNatBound;
    coprime_15015: VerifiedNatBound;
  };
  analytical_lower_bounds: {
    unconditional: VerifiedExactBigIntBound;
    div_3: VerifiedExactBigIntBound;
    div_5_coprime_3: VerifiedExactBigIntBound;
    div_3_5_17: VerifiedExactBigIntBound;
    coprime_3: VerifiedExactBigIntBound;
    coprime_15: VerifiedExactBigIntBound;
    coprime_21: VerifiedExactBigIntBound;
    coprime_105: VerifiedExactBigIntBound;
    coprime_1155: VerifiedExactBigIntBound;
    coprime_15015: VerifiedExactBigIntBound;
    coprime_15_mod_9_one_or_seven: VerifiedExactBigIntBound;
    coprime_15_mod_27_four_or_twentytwo: VerifiedExactBigIntBound;
    div_5_coprime_3_mod_9_one_or_seven: VerifiedExactBigIntBound;
  };
  prime_factor_bounds: {
    largest_prime_factor_n: VerifiedNatBound;
    second_largest_prime_factor_n: VerifiedNatBound;
    largest_two_prime_factors_product: VerifiedNatBound;
    third_largest_prime_factor_n: VerifiedNatBound;
    largest_three_prime_factors_product: VerifiedNatBound;
    fourth_largest_prime_factor_n: VerifiedNatBound;
    largest_four_prime_factors_product: VerifiedNatBound;
    omega_eq_7_second_prime_upper: VerifiedNatBound;
    omega_eq_7_third_prime_upper: VerifiedNatBound;
    largest_prime_factor_sigma: VerifiedSigmaPrimeBound;
  };
  multiplicity_bounds: {
    big_omega_n: VerifiedBranchedNatBound;
    big_omega_two_n_plus_one: VerifiedBranchedNatBound;
  };
  divisor_count_bounds: {
    tau_n: VerifiedBranchedNatBound;
  };
  omega_upper_bounds: {
    qpn_upper_bound_by_omega: VerifiedTheoremRef;
    qpn_upper_bound_of_omega_le: VerifiedTheoremRef;
    qpn_finite_of_omega_le: VerifiedTheoremRef;
    k7_decimal_digits: number;
    k8_decimal_digits: number;
  };
  structural_bounds: {
    mod_9_head_product_ceilings: {
      base_ge7_251: VerifiedTheoremRef;
      cert_ge7_251: VerifiedTheoremRef;
      not_div_7_ge7_251: VerifiedTheoremRef;
      div_19_ge7_251: VerifiedTheoremRef;
    };
    bhv_ljunggren_bounds: {
      sigma_lpf_six_mul_add_seven: VerifiedTheoremRef;
      odd_val_cattaneo_components_ge_six: VerifiedTheoremRef;
      component_sigma_not_square: VerifiedTheoremRef;
      two_mul_add_one_omega_ge_three_of_tau_ge_four: VerifiedTheoremRef;
    };
  };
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
    div_33: { num: number; den: number };
    coprime_105: { num: number; den: number };
    coprime_3_div_19: { num: number; den: number };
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
    highest_sharded_cert_log10: number | null;
    highest_analytical_log10: number | null;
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
      'The Lean 4 library formally verifies the mathematical theorems and pure-kernel certificates listed on this site. An uncertified bounded search configuration does not establish any lower bound on N.',
    items: [
      `Target range 10^${target_min_log10.value} to 10^${target_max_log10.value} is an engineering search target, not an established lower bound on quasiperfect numbers.`,
      `Search bounds are configured dynamically in manifest.json (sieve_limit = ${sieve_limit.value} and max_exponent = ${max_exponent.value} derive bounds from the target range and prefix stop threshold) and do not constitute a formal proof.`,
      'Several pruning bounds only account for components present in a finite precomputed component list.',
      'The exact ray-casting stage has not been run to completion; only pure-kernel Lean 4 certificates establish certified bounds on N.',
      'Bipartition lemma no_solution_no_qpn justifies discarding individual suffixes, but does not by itself prove that an uncertified search enumerates every admissible suffix.',
    ],
  };
}

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

interface UnifiedManifest extends ProofManifest {
  bounds: BoundsManifest;
}

function resolveRepoRoot(): string {
  if (process.env.UALBF_LEAN_PROOFS_DIR) {
    return path.resolve(process.env.UALBF_LEAN_PROOFS_DIR);
  }
  const candidates = [path.resolve(__dirname, '../../..'), path.resolve(process.cwd(), '..'), process.cwd()];
  for (const candidate of candidates) {
    if (fs.existsSync(path.join(candidate, 'lean-toolchain'))) {
      return candidate;
    }
  }
  return candidates[0];
}

function resolveManifestPath(): string {
  if (process.env.UALBF_MANIFEST_PATH) {
    return path.resolve(process.env.UALBF_MANIFEST_PATH);
  }
  const candidates = [
    path.join(resolveRepoRoot(), 'manifest.json'),
    path.resolve(__dirname, '../../../manifest.json'),
    path.resolve(process.cwd(), '../manifest.json'),
    path.resolve(process.cwd(), 'manifest.json'),
  ];
  for (const candidate of candidates) {
    if (fs.existsSync(candidate)) {
      return candidate;
    }
  }
  return candidates[0];
}

let cachedManifestPath: string | null = null;
let cachedRawManifest: UnifiedManifest | null = null;
let cachedProofManifest: ProofManifest | null = null;
let cachedBoundsManifest: BoundsManifest | null = null;
let cachedTcbManifest: TcbManifest | null = null;

function loadRawManifest(): UnifiedManifest {
  const fullPath = resolveManifestPath();
  if (cachedRawManifest && cachedManifestPath === fullPath) {
    return cachedRawManifest;
  }
  if (!fs.existsSync(fullPath)) {
    throw new Error(`Required manifest file not found: ${fullPath}`);
  }
  const raw = fs.readFileSync(fullPath, 'utf-8');
  cachedRawManifest = JSON.parse(raw) as UnifiedManifest;
  cachedManifestPath = fullPath;
  cachedProofManifest = null;
  cachedBoundsManifest = null;
  cachedTcbManifest = null;
  return cachedRawManifest;
}

const LEAN_TCB_ROOT_FILES = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json'];
const LEAN_TCB_MANIFEST_FILES = ['manifest.json'];

function computeTcbManifestFromDisk(manifestPath: string): TcbManifest {
  const repoRoot = resolveRepoRoot();
  const resolveDiskPath = (relPath: string): string => {
    if (relPath === 'manifest.json') return manifestPath;
    return path.join(repoRoot, relPath);
  };

  const files: string[] = [...LEAN_TCB_ROOT_FILES, ...LEAN_TCB_MANIFEST_FILES];
  for (const relPath of files) {
    const absFile = resolveDiskPath(relPath);
    if (!fs.existsSync(absFile) || !fs.statSync(absFile).isFile()) {
      throw new Error(`Required Lean 4 TCB file not found: ${absFile}`);
    }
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

    const checksum = crypto.createHash('sha256').update(content).digest('hex');
    tcbFiles.push({ file: relPath, checksum });
  }

  const verifiedLogicHash = logicHasher.digest('hex');

  return {
    verified_logic_hash: verifiedLogicHash,
    verified_extension_hash: crypto.createHash('sha256').update(verifiedLogicHash).digest('hex'),
    tcb_files: tcbFiles,
  };
}

export function loadTcbManifest(): TcbManifest {
  const manifestPath = resolveManifestPath();
  if (cachedTcbManifest && cachedManifestPath === manifestPath) return cachedTcbManifest;
  const repoRoot = resolveRepoRoot();
  const tcbManifestPath =
    process.env.UALBF_TCB_MANIFEST_PATH || path.join(repoRoot, 'ualbf-project', 'tcb_manifest.json');
  let data: TcbManifest;
  if (fs.existsSync(tcbManifestPath)) {
    data = JSON.parse(fs.readFileSync(tcbManifestPath, 'utf-8')) as TcbManifest;
  } else {
    data = computeTcbManifestFromDisk(manifestPath);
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
  const raw = loadRawManifest();
  if (cachedProofManifest) return cachedProofManifest;
  const data: ProofManifest = {
    theorems: raw.theorems,
    proof_files: raw.proof_files,
    bounds_manifest_hash: raw.bounds_manifest_hash,
    ghost_pruning_bindings: raw.ghost_pruning_bindings ?? {},
  };
  if (!Array.isArray(data.theorems) || data.theorems.length === 0) {
    throw new Error('manifest.json is missing a non-empty "theorems" array');
  }
  if (!Array.isArray(data.proof_files) || data.proof_files.length === 0) {
    throw new Error('manifest.json is missing a non-empty "proof_files" array');
  }
  if (typeof data.bounds_manifest_hash !== 'string' || !data.bounds_manifest_hash) {
    throw new Error('manifest.json is missing "bounds_manifest_hash"');
  }
  cachedProofManifest = data;
  return data;
}

export function loadBoundsManifest(): BoundsManifest {
  const raw = loadRawManifest();
  if (cachedBoundsManifest) return cachedBoundsManifest;
  const data = raw.bounds;
  if (!data || typeof data !== 'object') {
    throw new Error('manifest.json is missing required "bounds" object');
  }
  if (!data.omega_bounds?.prasad_sunitha || !data.omega_bounds.hagis1982) {
    throw new Error('manifest.json bounds is missing required omega_bounds entries');
  }
  if (
    !data.coprime_partition_omega_bounds?.coprime_21 ||
    !data.analytical_lower_bounds?.unconditional ||
    !data.prime_factor_bounds?.largest_prime_factor_n ||
    !data.multiplicity_bounds?.big_omega_n ||
    !data.divisor_count_bounds?.tau_n ||
    !data.omega_upper_bounds?.qpn_upper_bound_by_omega ||
    typeof data.omega_upper_bounds?.k7_decimal_digits !== 'number' ||
    typeof data.omega_upper_bounds?.k8_decimal_digits !== 'number' ||
    !data.structural_bounds?.mod_9_head_product_ceilings ||
    !data.structural_bounds?.bhv_ljunggren_bounds
  ) {
    throw new Error(
      'manifest.json bounds is missing required MetaM-verified bound sections (coprime_partition_omega_bounds, analytical_lower_bounds, prime_factor_bounds, multiplicity_bounds, divisor_count_bounds, omega_upper_bounds)',
    );
  }
  const isPositiveRational = (val: unknown): val is { num: number; den: number } =>
    Boolean(
      val &&
        typeof val === 'object' &&
        typeof (val as { num?: unknown }).num === 'number' &&
        Number.isInteger((val as { num: number }).num) &&
        (val as { num: number }).num >= 1 &&
        typeof (val as { den?: unknown }).den === 'number' &&
        Number.isInteger((val as { den: number }).den) &&
        (val as { den: number }).den >= 1,
    );
  if (
    !data.search_bounds ||
    !data.euler_ceiling ||
    !isPositiveRational(data.euler_ceiling) ||
    !isPositiveRational(data.euler_ceiling.div_5_coprime_3) ||
    !isPositiveRational(data.euler_ceiling.div_3) ||
    !isPositiveRational(data.euler_ceiling.div_33) ||
    !isPositiveRational(data.euler_ceiling.coprime_105) ||
    !isPositiveRational(data.euler_ceiling.coprime_3_div_19) ||
    !data.overflow_threshold
  ) {
    throw new Error(
      'manifest.json bounds is missing search_bounds, overflow_threshold, or one of the 5 required euler_ceiling rationals (root, div_5_coprime_3, div_3, div_33, coprime_105, coprime_3_div_19)',
    );
  }
  if (!data.crt_obstruction || !data.touchard_mod_24 || !data.conjectural_bounds) {
    throw new Error('manifest.json bounds is missing crt_obstruction, touchard_mod_24, or conjectural_bounds');
  }
  if (!Array.isArray(data.prime_factor_list) || data.prime_factor_list.length === 0) {
    throw new Error('manifest.json bounds is missing prime_factor_list');
  }
  if (!Array.isArray(data.static_suffix_bounds) || data.static_suffix_bounds.length === 0) {
    throw new Error('manifest.json bounds is missing static_suffix_bounds');
  }
  if (
    !Array.isArray(data.static_suffix_bounds_offset) ||
    data.static_suffix_bounds_offset.length === 0 ||
    !data.static_suffix_bounds_offset.every((row) => Array.isArray(row) && row.length > 0)
  ) {
    throw new Error('manifest.json bounds is missing a valid non-empty "static_suffix_bounds_offset" 2D array');
  }
  if (
    !data.verified_bounds ||
    !Array.isArray(data.verified_bounds.milestones) ||
    data.verified_bounds.milestones.length === 0
  ) {
    throw new Error('manifest.json bounds is missing a non-empty "verified_bounds.milestones" array');
  }
  const isNullableInt = (val: unknown): val is number | null =>
    val === null || (typeof val === 'number' && Number.isInteger(val) && val >= 1);
  if (!isNullableInt(data.verified_bounds.highest_sharded_cert_log10)) {
    throw new Error('manifest.json bounds is missing valid "verified_bounds.highest_sharded_cert_log10"');
  }
  if (!isNullableInt(data.verified_bounds.highest_analytical_log10)) {
    throw new Error('manifest.json bounds is missing valid "verified_bounds.highest_analytical_log10"');
  }
  for (const milestone of data.verified_bounds.milestones) {
    if (!VALID_VERIFICATION_METHODS.has(milestone.verification_method)) {
      throw new Error(
        `manifest.json milestone "${milestone.id}" has invalid verification_method "${String(milestone.verification_method)}"`,
      );
    }
  }
  cachedBoundsManifest = data;
  return data;
}

export function getTheoremByName(name: string): TheoremEntry | undefined {
  return loadProofManifest().theorems.find((t) => t.name === name);
}

/** Format a positive decimal integer string in rounded scientific notation (e.g. "1.19714e32"). */
export function formatBigIntScientific(valueExact: string, decimals = 5): string {
  const digits = valueExact.replace(/^0+/, '') || '0';
  if (digits.length <= 1) return digits;
  const exp = digits.length - 1;
  const sigCount = decimals + 1;
  if (digits.length <= sigCount) {
    const padded = digits.padEnd(sigCount, '0');
    return `${padded[0]}.${padded.slice(1)}e${exp}`;
  }
  const head = BigInt(digits.slice(0, sigCount));
  const nextDigit = Number(digits[sigCount]);
  const rounded = nextDigit >= 5 ? head + 1n : head;
  const roundedStr = rounded.toString();
  if (roundedStr.length > sigCount) {
    return `${roundedStr[0]}.${roundedStr.slice(1, sigCount)}e${exp + 1}`;
  }
  return `${roundedStr[0]}.${roundedStr.slice(1)}e${exp}`;
}

/** Format a VerifiedNatOrExactBound with thousands separators (exact BigInt-safe). */
export function formatExactBoundValue(bound: VerifiedNatOrExactBound): string {
  const raw = 'value_exact' in bound ? bound.value_exact : String(bound.value);
  return raw.replace(/\B(?=(\d{3})+(?!\d))/g, ',');
}
