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

export interface TrackedFileEntry {
  file: string;
  checksum: string;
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

export interface RationalBound {
  num: number;
  den: number;
}

export interface VerifiedMilestone {
  id: string;
  label: string;
  target_log10: number;
  reference: string;
  status: 'pending' | 'verified' | string;
  artifact_url: string | null;
  bundle_sha256: string | null;
  root_sha256: string | null;
  shard_count: number | null;
}

export interface VerifiedClaimsBundle {
  schema_version: string;
  provenance: {
    hash_algorithm: string;
    sources: Record<string, string>;
  };
  manifest_hashes: {
    bounds_manifest_hash: string;
    verified_logic_hash: string;
    verified_extension_hash: string;
  };
  theorems: {
    summary: {
      total_count: number;
      verified_count: number;
      proven_count: number;
      conjectural_count: number;
    };
    proven: TheoremEntry[];
    conjectural: TheoremEntry[];
  };
  proof_files: TrackedFileEntry[];
  cross_language_bindings: CrossLanguageBinding[];
  tcb_files: TrackedFileEntry[];
  omega_bounds: Record<string, OmegaBoundEntry>;
  search_bounds: {
    sieve_limit: number;
    max_exponent: number;
    target_min_log10: number;
    target_max_log10: number;
    prefix_stop_threshold: number;
    prime_split_threshold: number;
    trial_division_limit: number;
    pollard_rho: { iteration_limit: number; batch_size: number; is_axiomatic: boolean };
    raycast: { chunk_size: number; is_axiomatic: boolean };
    modular_obstructions: { is_axiomatic: boolean };
  };
  euler_ceiling: {
    num: number;
    den: number;
    div_3: RationalBound;
    div_5_coprime_3: RationalBound;
    is_axiomatic: boolean;
  };
  overflow_threshold: {
    num: number;
    den: number;
    is_axiomatic: boolean;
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
  miller_rabin_20_base_sufficiency: {
    is_axiomatic: boolean;
  };
  prime_factor_list: number[];
  static_suffix_bounds: number[];
  conjectural_bounds: {
    active: boolean;
    conjecture_name: string;
    target_max_log10_ceiling: number;
  };
  verified_bounds: {
    highest_verified_log10: number | null;
    milestones: VerifiedMilestone[];
  };
  arithmetic: {
    uint_type: string;
    int_type: string;
    uint_full_type: string;
    int_full_type: string;
    bit_width: number;
    source_file: string;
  };
  nix_checks: {
    checks: string[];
    count: number;
    source_file: string;
  };
  environment: {
    total_count: number;
    active_count: number;
    deprecated_count: number;
    internal_count: number;
    variables: Record<
      string,
      {
        type: string;
        default: string | number | boolean | null;
        allowed_values: Array<string | number | boolean> | null;
        status: string;
        description: string;
      }
    >;
  };
}

export interface PrototypeCaveatsData {
  summary: string;
  items: string[];
}

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const DEFAULT_SITE_DATA_PATH = path.resolve(__dirname, '../../../site-data/verified_claims.json');

let cachedSiteDataPath: string | null = null;
let cachedSiteDataRaw: string | null = null;
let cachedSiteData: VerifiedClaimsBundle | null = null;

function resolveSiteDataPath(): string {
  return process.env.UALBF_SITE_DATA_PATH || DEFAULT_SITE_DATA_PATH;
}

export function loadVerifiedClaimsRaw(): string {
  const fullPath = resolveSiteDataPath();
  if (cachedSiteDataRaw !== null && cachedSiteDataPath === fullPath) {
    return cachedSiteDataRaw;
  }
  if (!fs.existsSync(fullPath)) {
    throw new Error(`Required verified claims bundle not found: ${fullPath}`);
  }
  const raw = fs.readFileSync(fullPath, 'utf-8');
  cachedSiteDataPath = fullPath;
  cachedSiteDataRaw = raw;
  cachedSiteData = null;
  return raw;
}

export function loadVerifiedClaims(): VerifiedClaimsBundle {
  const fullPath = resolveSiteDataPath();
  if (cachedSiteData !== null && cachedSiteDataPath === fullPath) {
    return cachedSiteData;
  }
  const raw = loadVerifiedClaimsRaw();
  const data = JSON.parse(raw) as VerifiedClaimsBundle;

  if (!data.theorems || !Array.isArray(data.theorems.proven) || data.theorems.proven.length === 0) {
    throw new Error('verified_claims.json is missing a non-empty "theorems.proven" array');
  }
  if (!Array.isArray(data.proof_files) || data.proof_files.length === 0) {
    throw new Error('verified_claims.json is missing a non-empty "proof_files" array');
  }
  if (!Array.isArray(data.tcb_files) || data.tcb_files.length === 0) {
    throw new Error('verified_claims.json is missing a non-empty "tcb_files" array');
  }
  if (!data.manifest_hashes?.verified_logic_hash || !data.manifest_hashes?.bounds_manifest_hash) {
    throw new Error('verified_claims.json is missing required "manifest_hashes" entries');
  }
  if (!data.omega_bounds?.prasad_sunitha || !data.omega_bounds?.hagis1982) {
    throw new Error('verified_claims.json is missing required "omega_bounds" entries');
  }
  if (!data.search_bounds || !data.euler_ceiling?.div_3 || !data.overflow_threshold) {
    throw new Error('verified_claims.json is missing search_bounds, euler_ceiling.div_3, or overflow_threshold');
  }
  if (!data.crt_obstruction || !data.touchard_mod_24 || !data.conjectural_bounds || !data.verified_bounds) {
    throw new Error(
      'verified_claims.json is missing crt_obstruction, touchard_mod_24, conjectural_bounds, or verified_bounds',
    );
  }
  if (!Array.isArray(data.prime_factor_list) || data.prime_factor_list.length === 0) {
    throw new Error('verified_claims.json is missing prime_factor_list');
  }

  cachedSiteData = data;
  return data;
}

export function getAllTheorems(claims: VerifiedClaimsBundle = loadVerifiedClaims()): TheoremEntry[] {
  return [...claims.theorems.proven, ...claims.theorems.conjectural];
}

export function getTheoremByName(name: string): TheoremEntry | undefined {
  return getAllTheorems().find((t) => t.name === name);
}

export function getPrototypeCaveats(claims: VerifiedClaimsBundle = loadVerifiedClaims()): PrototypeCaveatsData {
  const { target_min_log10, target_max_log10, sieve_limit, max_exponent } = claims.search_bounds;
  return {
    summary:
      'The Lean 4 library formally verifies the mathematical theorems listed on this site. The Rust search engine is an engineering prototype and does not establish any lower bound on N.',
    items: [
      `Target range 10^${target_min_log10} to 10^${target_max_log10} is an engineering target of the search engine, not an established lower bound on quasiperfect numbers.`,
      `Search bounds are configured dynamically in bounds_manifest.json (sieve_limit = ${sieve_limit} and max_exponent = ${max_exponent} derive bounds from the target range and prefix stop threshold), but the engine remains an engineering prototype.`,
      'The CDG "forced cascade" pruning rule reads a Lean theorem about primes dividing sigma(N) as if it forced those primes into N.',
      "Several pruning bounds only account for components present in the engine's own finite component list.",
      'The exact ray-casting stage has never been run to completion; no lower bound on N is claimed by the UALBF engine.',
      'Bipartition lemma no_solution_no_qpn justifies discarding individual suffixes, but does not prove that the engine enumerates every admissible suffix.',
    ],
  };
}
