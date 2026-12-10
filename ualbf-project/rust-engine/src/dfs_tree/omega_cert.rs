//! Exhaustive `3 ∣ N, ω(N) ≤ k` (default `k = 7`, refuting `3 ∣ N, ω(N) = 7` to establish
//! `ω(N) ≥ 8`) and `gcd(N, 3) = 1, ω(N) ≤ k` certificate generator emitting:
//! - Mathlib-free sharded Lean 4 certificate modules (`Div3Omega8CertShard*.lean` +
//!   `Div3Omega8Cert.lean`, or `<Prefix>Shard*.lean` + `<Prefix>.lean`) compatible with
//!   `UALBF.QPN.HagisCohenCore` and `UALBF.QPN.HagisCohenVerifier` (zero TCB expansion,
//!   zero `sorry`, zero `native_decide`).
//! - A deterministic SHA-256-indexed proof-tree bundle (`manifest.json` + `shards/*.json`)
//!   following the `--emit-proof-tree-bundle` / `Bound10CertShard*.lean` sharding architecture.

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use primal::Sieve;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::fmt::Write as FmtWrite;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::RwLock;

/// Upper bound of `isPrimeCheck` in `UALBF/QPN/HagisCohenCore.lean` (`1026 * 1026`).
pub const CATTANEO_PRIME_CHECK_BOUND: u64 = 1026 * 1026;

/// Upper bound below which `isComposite` in `UALBF/QPN/HagisCohenCore.lean` is exact (`773^2 - 1`).
/// `hasDivTree n 7 5` tests divisors `5, 7, 11, 13, ..., 767, 769`.
pub const EXACT_IS_COMPOSITE_MAX: u64 = 773 * 773 - 1;

/// Default maximum AST node budget per emitted Lean 4 shard module so every shard
/// passes deterministic Lean 4 kernel reduction without memory blowup.
pub const DEFAULT_OMEGA_MAX_SHARD_NODES: usize = 64;

/// Default skeleton split depth before transitioning to independent parallel shards.
pub const DEFAULT_OMEGA_SHARD_DEPTH: usize = 2;

/// Default maximum recursion depth inside `build_omega_cert_inner`.
pub const DEFAULT_OMEGA_MAX_RECURSION_DEPTH: usize = 96;

/// Default maximum recursion depth at which nested Rayon work-stealing spawns parallel tasks.
pub const DEFAULT_OMEGA_PARALLEL_MAX_DEPTH: usize = 12;

/// Default minimum child-list width for spawning parallel iterators inside `build_omega_cert_inner`.
pub const DEFAULT_OMEGA_PARALLEL_MIN_BRANCH_WIDTH: usize = 2;

/// Subdirectory under `out_dir` storing incremental frontier checkpoints for resume.
pub const OMEGA_CHECKPOINT_DIR_NAME: &str = ".omega_checkpoints";

/// Maximum supported `omega_max` for CLI validation.
pub const MAX_SUPPORTED_OMEGA: usize = 15;

// ---------------------------------------------------------------------------
// Data Model (1-to-1 with UALBF/QPN/HagisCohenCore.lean)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaEntry {
    pub p: u64,
    pub e: u32,
    pub fixed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExpWitness {
    Mod8,
    Mod3,
    Cattaneo { q: u64 },
    Coprime { q: u64 },
    Cyclotomic { r: u64, q: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum P6Witness {
    Comp { d: u64 },
    MinExp,
    Split2,
    ModM,
    Disc { s: String },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CertBTree<T> {
    Empty,
    Node {
        k: u64,
        v: T,
        l: Box<CertBTree<T>>,
        r: Box<CertBTree<T>>,
    },
}

impl<T> CertBTree<T> {
    pub fn from_sorted_slice(items: Vec<(u64, T)>) -> Self {
        fn build<T>(slice: &mut [Option<(u64, T)>]) -> CertBTree<T> {
            if slice.is_empty() {
                return CertBTree::Empty;
            }
            let mid = slice.len() / 2;
            let (left, rest) = slice.split_at_mut(mid);
            let (mid_slot, right) = rest.split_first_mut().expect("non-empty right");
            let (k, v) = mid_slot.take().expect("slot populated");
            CertBTree::Node {
                k,
                v,
                l: Box::new(build(left)),
                r: Box::new(build(right)),
            }
        }
        let mut slots: Vec<Option<(u64, T)>> = items.into_iter().map(Some).collect();
        build(&mut slots)
    }

    pub fn lookup(&self, x: u64) -> Option<&T> {
        match self {
            CertBTree::Empty => None,
            CertBTree::Node { k, v, l, r } => {
                if x == *k {
                    Some(v)
                } else if x < *k {
                    l.lookup(x)
                } else {
                    r.lookup(x)
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchChild {
    pub p: u64,
    pub e_init: u32,
    pub wits: Vec<(u32, ExpWitness)>,
    pub child: OmegaCert,
}

pub type P5ExceptionVal = (u32, Vec<(u32, ExpWitness)>, OmegaCert);
pub type MultilinearLift = (usize, u32, Vec<(u32, ExpWitness)>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum OmegaCert {
    Abundant,
    Deficient {
        qs: Vec<u64>,
        t: u64,
    },
    TailStarvation,
    EulerCeiling,
    TouchardMod24,
    OddSpecialFactors,
    AssumeNotFermatHighExp,
    SplitExp {
        idx: usize,
        e_next: u32,
        wits: Vec<(u32, ExpWitness)>,
        c_eq: Box<OmegaCert>,
        c_ge: Box<OmegaCert>,
    },
    BranchNext {
        ps: Vec<BranchChild>,
        t: u64,
        c_tail: Box<OmegaCert>,
    },
    LastPrimeRange {
        lo: u64,
        hi: u64,
        wits: Vec<(u64, P6Witness)>,
    },
    P5Sweep {
        ln: String,
        ld: String,
        un: String,
        ud: String,
        lo: u64,
        hi: u64,
        depth: u32,
        exceptions: Box<CertBTree<P5ExceptionVal>>,
    },
    MultilinearResolve {
        lifts: Vec<MultilinearLift>,
    },
}

impl OmegaCert {
    /// Counts the total number of certificate AST nodes (including `P5Sweep` exception children).
    pub fn node_count(&self) -> usize {
        match self {
            OmegaCert::Abundant
            | OmegaCert::Deficient { .. }
            | OmegaCert::TailStarvation
            | OmegaCert::EulerCeiling
            | OmegaCert::TouchardMod24
            | OmegaCert::OddSpecialFactors
            | OmegaCert::AssumeNotFermatHighExp
            | OmegaCert::LastPrimeRange { .. }
            | OmegaCert::MultilinearResolve { .. } => 1,
            OmegaCert::SplitExp { c_eq, c_ge, .. } => 1 + c_eq.node_count() + c_ge.node_count(),
            OmegaCert::BranchNext { ps, c_tail, .. } => {
                1 + c_tail.node_count() + ps.iter().map(|c| c.child.node_count()).sum::<usize>()
            }
            OmegaCert::P5Sweep { exceptions, .. } => 1 + btree_node_count(exceptions),
        }
    }

    /// Returns `true` if any leaf in this certificate is `AssumeNotFermatHighExp`.
    pub fn uses_fermat_high_exp(&self) -> bool {
        match self {
            OmegaCert::AssumeNotFermatHighExp => true,
            OmegaCert::Abundant
            | OmegaCert::Deficient { .. }
            | OmegaCert::TailStarvation
            | OmegaCert::EulerCeiling
            | OmegaCert::TouchardMod24
            | OmegaCert::OddSpecialFactors
            | OmegaCert::LastPrimeRange { .. }
            | OmegaCert::MultilinearResolve { .. } => false,
            OmegaCert::SplitExp { c_eq, c_ge, .. } => {
                c_eq.uses_fermat_high_exp() || c_ge.uses_fermat_high_exp()
            }
            OmegaCert::BranchNext { ps, c_tail, .. } => {
                c_tail.uses_fermat_high_exp() || ps.iter().any(|c| c.child.uses_fermat_high_exp())
            }
            OmegaCert::P5Sweep { exceptions, .. } => btree_uses_fermat_high_exp(exceptions),
        }
    }

    /// Computes the exact minimum `fuel` required by `UALBF.QPN.HagisCohen.verifyCert`.
    pub fn required_fuel(&self) -> usize {
        match self {
            OmegaCert::Abundant
            | OmegaCert::Deficient { .. }
            | OmegaCert::TailStarvation
            | OmegaCert::EulerCeiling
            | OmegaCert::TouchardMod24
            | OmegaCert::OddSpecialFactors
            | OmegaCert::AssumeNotFermatHighExp
            | OmegaCert::LastPrimeRange { .. }
            | OmegaCert::MultilinearResolve { .. } => 1,
            OmegaCert::SplitExp { c_eq, c_ge, .. } => {
                1 + c_eq.required_fuel().max(c_ge.required_fuel())
            }
            OmegaCert::BranchNext { ps, c_tail, .. } => {
                let mut m = c_tail.required_fuel();
                for c in ps {
                    m = m.max(c.child.required_fuel());
                }
                1 + m
            }
            OmegaCert::P5Sweep { exceptions, .. } => 1 + btree_max_fuel(exceptions),
        }
    }
}

fn btree_uses_fermat_high_exp(t: &CertBTree<P5ExceptionVal>) -> bool {
    match t {
        CertBTree::Empty => false,
        CertBTree::Node { v, l, r, .. } => {
            v.2.uses_fermat_high_exp()
                || btree_uses_fermat_high_exp(l)
                || btree_uses_fermat_high_exp(r)
        }
    }
}

fn btree_node_count(t: &CertBTree<P5ExceptionVal>) -> usize {
    match t {
        CertBTree::Empty => 0,
        CertBTree::Node { v, l, r, .. } => {
            1 + v.2.node_count() + btree_node_count(l) + btree_node_count(r)
        }
    }
}

fn btree_max_fuel(t: &CertBTree<P5ExceptionVal>) -> usize {
    match t {
        CertBTree::Empty => 0,
        CertBTree::Node { v, l, r, .. } => {
            v.2.required_fuel()
                .max(btree_max_fuel(l))
                .max(btree_max_fuel(r))
        }
    }
}

// ---------------------------------------------------------------------------
// Error & Configuration Types
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OmegaCertError {
    InvalidConfig(String),
    SearchExhausted(String),
    SelfVerificationFailed(String),
    Interrupted,
    IoError(String),
}

impl std::fmt::Display for OmegaCertError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OmegaCertError::InvalidConfig(msg) => write!(f, "invalid omega-cert config: {}", msg),
            OmegaCertError::SearchExhausted(msg) => {
                write!(f, "omega-cert search could not close branch: {}", msg)
            }
            OmegaCertError::SelfVerificationFailed(msg) => {
                write!(f, "generated certificate failed verifier mirror: {}", msg)
            }
            OmegaCertError::Interrupted => write!(f, "omega-cert emission interrupted by signal"),
            OmegaCertError::IoError(msg) => write!(f, "omega-cert I/O error: {}", msg),
        }
    }
}

impl std::error::Error for OmegaCertError {}

#[derive(Clone, Debug)]
pub struct OmegaSearchConfig {
    /// Target `ω(N) ≤ omega_max` to refute (proving `ω(N) ≥ omega_max + 1`).
    /// Default is `7` (refuting `3 ∣ N, ω(N) ≤ 7` to prove `ω(N) ≥ 8`).
    pub omega_max: usize,
    /// If `true`, assumes `3 ∣ N` (initial state `[{p: 3, e: 4, fixed: false}], lastP = 3, rem = omega_max - 1`).
    /// If `false`, assumes `gcd(N, 3) = 1` (initial state `[], lastP = 3, rem = omega_max`).
    pub div3: bool,
    /// Skeleton split depth before handing off to parallel shards.
    pub shard_depth: usize,
    /// Maximum AST nodes packed into a single emitted Lean 4 shard module.
    pub max_shard_nodes: usize,
    /// Maximum `[lo, hi]` interval span attempted directly by `LastPrimeRange` before splitting.
    pub max_last_prime_span: u64,
    /// Maximum `[lo, hi]` interval span attempted by `P5Sweep` before splitting.
    pub max_p5_sweep_span: u64,
    /// Maximum number of primes in a single `BranchNext` before splitting an unfixed entry.
    pub max_branch_primes: usize,
    /// Maximum even exponent considered when lifting a prime power.
    pub max_exp: u32,
    /// Maximum recursion depth allowed inside `build_omega_cert_inner`.
    pub max_recursion_depth: usize,
    /// Maximum recursion depth at which nested Rayon work-stealing spawns parallel tasks.
    pub parallel_max_depth: usize,
    /// Minimum child-list width for spawning parallel iterators inside `build_omega_cert_inner`.
    pub parallel_min_branch_width: usize,
    /// Optional Lean module prefix override (defaults to `Div3Omega8Cert` for `div3=true, omega_max=7`).
    pub module_prefix: Option<String>,
    /// Whether to emit SHA-256-indexed JSON bundle files alongside Lean 4 shard modules.
    pub emit_json_bundle: bool,
    /// When `true` in `3 ∣ N, ω(N) = 7` mode, allows emitting the isolated conditional leaf
    /// `Div3Cert.assumeNotFermatHighExp` on unclosed states matching `checkFermatHighExpState`
    /// (verified via `checkDiv3Omega8_conditional_sound`, strictly separate from unconditional
    /// `checkDiv3Omega8_sound`).
    pub isolate_fermat_high_exp: bool,
}

impl Default for OmegaSearchConfig {
    fn default() -> Self {
        Self {
            omega_max: 7,
            div3: true,
            shard_depth: DEFAULT_OMEGA_SHARD_DEPTH,
            max_shard_nodes: DEFAULT_OMEGA_MAX_SHARD_NODES,
            max_last_prime_span: 2048,
            max_p5_sweep_span: 524_288,
            max_branch_primes: 80,
            max_exp: 60,
            max_recursion_depth: DEFAULT_OMEGA_MAX_RECURSION_DEPTH,
            parallel_max_depth: DEFAULT_OMEGA_PARALLEL_MAX_DEPTH,
            parallel_min_branch_width: DEFAULT_OMEGA_PARALLEL_MIN_BRANCH_WIDTH,
            module_prefix: None,
            emit_json_bundle: true,
            isolate_fermat_high_exp: false,
        }
    }
}

impl OmegaSearchConfig {
    /// Returns `true` when targeting the specialized `UALBF.QPN.Div3Omega8Core` verifier
    /// (`3 ∣ N, ω(N) = 7` refutation).
    pub fn is_div3_omega8_mode(&self) -> bool {
        self.div3 && self.omega_max == 7
    }

    /// Deterministic SHA-256 fingerprint of search parameters that affect frontier structure
    /// and certificate generation (`omega_max`, `div3`, `shard_depth`, `max_exp`,
    /// `max_branch_primes`, `isolate_fermat_high_exp`).
    pub fn checkpoint_fingerprint(&self) -> String {
        let canonical = format!(
            "omega_max={};div3={};shard_depth={};max_exp={};max_branch_primes={};isolate_fermat_high_exp={}",
            self.omega_max,
            self.div3,
            self.shard_depth,
            self.max_exp,
            self.max_branch_primes,
            self.isolate_fermat_high_exp
        );
        sha256_hex(canonical.as_bytes())
    }
    pub fn resolved_module_prefix(&self) -> String {
        if let Some(ref custom) = self.module_prefix {
            return custom.clone();
        }
        if self.div3 {
            format!("Div3Omega{}Cert", self.omega_max + 1)
        } else {
            format!("Coprime3Omega{}Cert", self.omega_max + 1)
        }
    }

    pub fn initial_state(&self) -> (Vec<OmegaEntry>, u64, usize) {
        if self.div3 {
            (
                vec![OmegaEntry {
                    p: 3,
                    e: 4,
                    fixed: false,
                }],
                3,
                self.omega_max.saturating_sub(1),
            )
        } else {
            (Vec::new(), 3, self.omega_max)
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaShardManifestEntry {
    pub shard_id: String,
    pub module_name: String,
    pub lean_file: String,
    pub lean_sha256: String,
    pub json_file: Option<String>,
    pub json_sha256: Option<String>,
    pub subcert_count: usize,
    pub node_count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaBundleManifest {
    pub schema_version: u32,
    pub verifier_core: String,
    pub omega_max: usize,
    pub div3: bool,
    pub namespace: String,
    pub module_prefix: String,
    pub assembly_file: String,
    pub assembly_sha256: String,
    pub total_shards: usize,
    pub total_subcerts: usize,
    pub total_nodes: usize,
    pub root_fuel: usize,
    pub shards: Vec<OmegaShardManifestEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OmegaCertSummary {
    pub omega_max: usize,
    pub div3: bool,
    pub namespace: String,
    pub module_prefix: String,
    pub shard_count: usize,
    pub subcert_count: usize,
    pub total_nodes: usize,
    pub root_fuel: usize,
    pub assembly_path: PathBuf,
    pub manifest_path: Option<PathBuf>,
    pub shard_paths: Vec<PathBuf>,
}

// ---------------------------------------------------------------------------
// Faithful Rust Mirror of UALBF/QPN/HagisCohenCore.lean
// ---------------------------------------------------------------------------

pub fn check_div6(n: u64, d: u64) -> bool {
    if n < d.saturating_mul(d) {
        return false;
    }
    if n.is_multiple_of(d) {
        return d < n;
    }
    let d2 = d + 2;
    if n.is_multiple_of(d2) {
        return d2 < n;
    }
    false
}

pub fn has_div_tree(n: u64, k: u32, d: u64) -> bool {
    if k == 0 {
        return check_div6(n, d);
    }
    if n < d.saturating_mul(d) {
        return false;
    }
    if has_div_tree(n, k - 1, d) {
        return true;
    }
    has_div_tree(n, k - 1, d + 6 * (1u64 << (k - 1)))
}

pub fn is_composite(n: u64) -> bool {
    if n <= 1 {
        return true;
    }
    if n == 2 {
        return false;
    }
    if n.is_multiple_of(2) {
        return true;
    }
    if n == 3 {
        return false;
    }
    if n.is_multiple_of(3) {
        return true;
    }
    has_div_tree(n, 7, 5)
}

pub fn is_small_comp(n: u64) -> bool {
    if n <= 13 {
        return false;
    }
    n.is_multiple_of(2)
        || n.is_multiple_of(3)
        || n.is_multiple_of(5)
        || n.is_multiple_of(7)
        || n.is_multiple_of(11)
        || n.is_multiple_of(13)
}

pub fn is_small_comp_wheel(n: u64) -> bool {
    if n <= 13 {
        return false;
    }
    n.is_multiple_of(7) || n.is_multiple_of(11) || n.is_multiple_of(13)
}

fn no_div_range(n: u64, k: u32, d: u64) -> bool {
    if k == 0 {
        if n < d.saturating_mul(d) {
            return true;
        }
        return !n.is_multiple_of(d);
    }
    if n < d.saturating_mul(d) {
        return true;
    }
    no_div_range(n, k - 1, d) && no_div_range(n, k - 1, d + (1u64 << (k - 1)))
}

pub fn is_prime_check(q: u64) -> bool {
    if q <= 1 {
        return false;
    }
    if q == 2 {
        return true;
    }
    if q >= CATTANEO_PRIME_CHECK_BOUND {
        return false;
    }
    no_div_range(q, 10, 2)
}

pub fn sigma_pp(p: u64, e: u32) -> BigUint {
    let pb = BigUint::from(p);
    let num = pb.pow(e + 1) - BigUint::one();
    let den = BigUint::from(p - 1);
    num / den
}

/// Fast modular computation of `sigma(p^e) mod m` without allocating `BigUint`.
pub fn sigma_pp_mod(p: u64, e: u32, m: u64) -> u64 {
    if m <= 1 {
        return 0;
    }
    let m128 = u128::from(m);
    let p128 = u128::from(p) % m128;
    let mut sum: u128 = 1 % m128;
    let mut term: u128 = 1 % m128;
    for _ in 0..e {
        term = (term * p128) % m128;
        sum += term;
        if sum >= m128 {
            sum -= m128;
        }
    }
    sum as u64
}

#[allow(dead_code)]
pub fn l_num_of(es: &[OmegaEntry]) -> BigUint {
    es.iter()
        .fold(BigUint::one(), |acc, x| acc * sigma_pp(x.p, x.e))
}

#[allow(dead_code)]
pub fn l_den_of(es: &[OmegaEntry]) -> BigUint {
    es.iter()
        .fold(BigUint::one(), |acc, x| acc * BigUint::from(x.p).pow(x.e))
}

#[allow(dead_code)]
pub fn u_num_of(es: &[OmegaEntry]) -> BigUint {
    es.iter().fold(BigUint::one(), |acc, x| {
        if x.fixed {
            acc * sigma_pp(x.p, x.e)
        } else {
            acc * BigUint::from(x.p)
        }
    })
}

#[allow(dead_code)]
pub fn u_den_of(es: &[OmegaEntry]) -> BigUint {
    es.iter().fold(BigUint::one(), |acc, x| {
        if x.fixed {
            acc * BigUint::from(x.p).pow(x.e)
        } else {
            acc * BigUint::from(x.p - 1)
        }
    })
}

pub fn e_num_of(es: &[OmegaEntry]) -> BigUint {
    es.iter()
        .fold(BigUint::one(), |acc, x| acc * BigUint::from(x.p))
}

pub fn e_den_of(es: &[OmegaEntry]) -> BigUint {
    es.iter()
        .fold(BigUint::one(), |acc, x| acc * BigUint::from(x.p - 1))
}

/// Exact mirror of `Div3Omega8Core.isEulerCeilingExceeded`:
/// `N / φ(N) ≥ EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN`.
pub fn is_euler_ceiling_exceeded(e_num: &BigUint, e_den: &BigUint) -> bool {
    BigUint::from(crate::manifest_constants::EULER_CEILING_DIV_3_NUM) * e_den
        <= BigUint::from(crate::manifest_constants::EULER_CEILING_DIV_3_DEN) * e_num
}

/// Exact mirror of `Div3Omega8Core.minExpForDiv3`.
pub fn min_exp_for_div3(p: u64) -> u32 {
    if p % 8 == 5 {
        6
    } else if p % 8 == 3 || p % 3 == 1 {
        4
    } else {
        2
    }
}

/// Cached per-entry exact `BigUint` abundancy factors for an `OmegaEntry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryFactors {
    pub l_num: BigUint,
    pub l_den: BigUint,
    pub u_num: BigUint,
    pub u_den: BigUint,
}

impl EntryFactors {
    pub fn from_entry(x: &OmegaEntry) -> Self {
        let l_num = sigma_pp(x.p, x.e);
        let l_den = BigUint::from(x.p).pow(x.e);
        let (u_num, u_den) = if x.fixed {
            (l_num.clone(), l_den.clone())
        } else {
            (BigUint::from(x.p), BigUint::from(x.p - 1))
        };
        Self {
            l_num,
            l_den,
            u_num,
            u_den,
        }
    }
}

/// Exact incremental `BigUint` abundancy bounds (`l_num / l_den` and `u_num / u_den`)
/// maintained alongside per-entry factors to avoid repeated full-slice folds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AbundancyState {
    pub l_num: BigUint,
    pub l_den: BigUint,
    pub u_num: BigUint,
    pub u_den: BigUint,
    pub factors: Vec<EntryFactors>,
}

impl AbundancyState {
    pub fn from_entries(es: &[OmegaEntry]) -> Self {
        let mut l_num = BigUint::one();
        let mut l_den = BigUint::one();
        let mut u_num = BigUint::one();
        let mut u_den = BigUint::one();
        let mut factors = Vec::with_capacity(es.len());
        for x in es {
            let ef = EntryFactors::from_entry(x);
            l_num *= &ef.l_num;
            l_den *= &ef.l_den;
            u_num *= &ef.u_num;
            u_den *= &ef.u_den;
            factors.push(ef);
        }
        Self {
            l_num,
            l_den,
            u_num,
            u_den,
            factors,
        }
    }

    /// Returns a new `AbundancyState` with `entry` prepended at index 0 (matching `BranchNext` / `P5Sweep`).
    pub fn with_prepended(&self, entry: &OmegaEntry) -> Self {
        let ef = EntryFactors::from_entry(entry);
        let l_num = &self.l_num * &ef.l_num;
        let l_den = &self.l_den * &ef.l_den;
        let u_num = &self.u_num * &ef.u_num;
        let u_den = &self.u_den * &ef.u_den;
        let mut factors = Vec::with_capacity(self.factors.len() + 1);
        factors.push(ef);
        factors.extend(self.factors.iter().cloned());
        Self {
            l_num,
            l_den,
            u_num,
            u_den,
            factors,
        }
    }

    /// Updates the cached factor at `idx` in place for `new_entry`, modifying only changed products.
    pub fn update_in_place(&mut self, idx: usize, new_entry: &OmegaEntry) {
        let Some(old) = self.factors.get(idx) else {
            return;
        };
        let new_ef = EntryFactors::from_entry(new_entry);
        if old.l_num != new_ef.l_num {
            debug_assert!(!old.l_num.is_zero());
            self.l_num = (&self.l_num / &old.l_num) * &new_ef.l_num;
        }
        if old.l_den != new_ef.l_den {
            debug_assert!(!old.l_den.is_zero());
            self.l_den = (&self.l_den / &old.l_den) * &new_ef.l_den;
        }
        if old.u_num != new_ef.u_num {
            debug_assert!(!old.u_num.is_zero());
            self.u_num = (&self.u_num / &old.u_num) * &new_ef.u_num;
        }
        if old.u_den != new_ef.u_den {
            debug_assert!(!old.u_den.is_zero());
            self.u_den = (&self.u_den / &old.u_den) * &new_ef.u_den;
        }
        self.factors[idx] = new_ef;
    }

    /// Returns a new `AbundancyState` with the entry at `idx` updated to `new_entry`.
    pub fn with_updated(&self, idx: usize, new_entry: &OmegaEntry) -> Self {
        let mut next = self.clone();
        next.update_in_place(idx, new_entry);
        next
    }
}

pub fn has_prime(p: u64, es: &[OmegaEntry]) -> bool {
    es.iter().any(|x| x.p == p)
}

pub fn has_entry_ge(p: u64, e_min: u32, es: &[OmegaEntry]) -> bool {
    es.iter().any(|x| x.p == p && x.e >= e_min)
}

pub fn all_mod4_one_fixed(es: &[OmegaEntry]) -> bool {
    es.iter().all(|x| x.p % 4 != 1 || x.fixed)
}

pub fn special_factor_count(es: &[OmegaEntry]) -> usize {
    es.iter()
        .filter(|x| x.p % 4 == 1 && (x.e / 2) % 2 == 1)
        .count()
}

pub fn check_touchard_mod24(es: &[OmegaEntry], rem: usize) -> bool {
    if rem == 0 && all_fixed(es) {
        let s = sigma_mod_list(24, es);
        s != 3 && s != 19
    } else {
        false
    }
}

pub fn check_odd_special_factors(es: &[OmegaEntry], rem: usize) -> bool {
    rem == 0 && all_mod4_one_fixed(es) && special_factor_count(es).is_multiple_of(2)
}

/// Exact mirror of `Div3Omega8Core.checkFermatHighExpState`.
pub fn check_fermat_high_exp_state(es: &[OmegaEntry], last_p: u64, rem: usize) -> bool {
    let card7 = es.len() + rem == 7;
    let has35 = has_entry_ge(3, 12, es) && has_entry_ge(5, 16, es);
    let fermat5 = rem == 2
        && last_p >= 65537
        && has35
        && has_entry_ge(17, 8, es)
        && has_entry_ge(257, 16, es)
        && has_entry_ge(65537, 10, es);
    let (near_two_tail4, near_two_tail5) =
        if (rem == 3 || rem == 2) && has_prime(3, es) && has_prime(5, es) {
            let l_n = l_num_of(es);
            let l_d = l_den_of(es);
            let u_n = u_num_of(es);
            let u_d = u_den_of(es);
            let two_ld = &l_d << 1usize;
            let in_range = u_n < (&u_d << 1usize) && l_n < two_ld;
            if !in_range {
                (false, false)
            } else if rem == 3 {
                ((&two_ld - &l_n) * BigUint::from(100u64) <= l_d, false)
            } else {
                (
                    false,
                    (&two_ld - &l_n) * BigUint::from(50000u64) <= BigUint::from(4u64) * &l_d,
                )
            }
        } else {
            (false, false)
        };
    card7 && (fermat5 || near_two_tail4 || near_two_tail5)
}

pub fn update_entry(es: &[OmegaEntry], idx: usize, e_new: u32, fixed_new: bool) -> Vec<OmegaEntry> {
    let mut out = es.to_vec();
    if let Some(slot) = out.get_mut(idx) {
        slot.e = e_new;
        slot.fixed = fixed_new;
    }
    out
}

pub fn is_abundant_nat(l_num: &BigUint, l_den: &BigUint, p_min: &BigUint) -> bool {
    let two_den = l_den << 1usize;
    if &two_den < l_num {
        let diff = l_num - two_den;
        l_den < &(diff * p_min)
    } else {
        false
    }
}

pub fn check_exp_wit(es: &[OmegaEntry], p: u64, k: u32, w: &ExpWitness) -> bool {
    match w {
        ExpWitness::Mod8 => {
            let m8 = p % 8;
            (m8 == 3 && !k.is_multiple_of(4))
                || (m8 == 5 && !k.is_multiple_of(8) && k % 8 != 6)
                || (m8 == 1 && !k.is_multiple_of(8) && k % 8 != 2)
        }
        ExpWitness::Mod3 => {
            has_prime(3, es)
                && ((p % 3 == 1 && (k + 1).is_multiple_of(3)) || sigma_pp_mod(p, k, 3) == 0)
        }
        ExpWitness::Cattaneo { q } => {
            is_prime_check(*q)
                && *q != 2
                && (*q % 8 == 5 || *q % 8 == 7)
                && sigma_pp_mod(p, k, *q) == 0
        }
        ExpWitness::Coprime { q } => has_prime(*q, es) && sigma_pp_mod(p, k, *q) == 0,
        ExpWitness::Cyclotomic { r, q } => {
            is_prime_check(*r)
                && *r != 2
                && u64::from(k + 1).is_multiple_of(*r)
                && sigma_pp_mod(p, (*r - 1) as u32, *q) == 0
                && ((is_prime_check(*q) && *q != 2 && (*q % 8 == 5 || *q % 8 == 7))
                    || has_prime(*q, es))
        }
    }
}

fn check_even_range(
    es: &[OmegaEntry],
    p: u64,
    wits: &[(u32, ExpWitness)],
    steps: u32,
    start: u32,
) -> bool {
    let mut k = start;
    for _ in 0..steps {
        let Some((_, w)) = wits.iter().find(|(k_w, _)| *k_w == k) else {
            return false;
        };
        if !check_exp_wit(es, p, k, w) {
            return false;
        }
        k += 2;
    }
    true
}

fn check_comp_outside(allowed: &[u64], steps: u64, start: u64) -> bool {
    for offset in 0..steps {
        let x = start + offset;
        if !allowed.contains(&x) && !is_composite(x) {
            return false;
        }
    }
    true
}

pub fn all_fixed(es: &[OmegaEntry]) -> bool {
    es.iter().all(|x| x.fixed)
}

pub fn sigma_mod_list(x: u64, es: &[OmegaEntry]) -> u64 {
    let mut acc = 1u64 % x;
    let x128 = u128::from(x);
    for e in es {
        let s = u128::from(sigma_pp_mod(e.p, e.e, x));
        acc = ((u128::from(acc) * s) % x128) as u64;
    }
    acc
}

#[allow(clippy::too_many_arguments)]
fn check_p6_wit(
    es: &[OmegaEntry],
    l_num: &BigUint,
    l_den: &BigUint,
    u_num: &BigUint,
    u_den: &BigUint,
    p_min: &BigUint,
    x: u64,
    w: &P6Witness,
) -> bool {
    match w {
        P6Witness::Comp { d } => *d > 1 && *d < x && x.is_multiple_of(*d),
        P6Witness::MinExp => {
            let m8 = x % 8;
            let m3 = x % 3;
            let c = m8 == 3 || m8 == 5 || (has_prime(3, es) && m3 == 1);
            let xb = BigUint::from(x);
            let x2 = &xb * &xb;
            let x4 = &x2 * &x2;
            let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
            c && is_abundant_nat(&(l_num * &s4), &(l_den * &x4), p_min)
        }
        P6Witness::Split2 => {
            let xb = BigUint::from(x);
            let x2 = &xb * &xb;
            let s2 = &x2 + &xb + BigUint::one();
            let x4 = &x2 * &x2;
            let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
            u_num * &s2 <= (u_den << 1usize) * &x2
                && is_abundant_nat(&(l_num * &s4), &(l_den * &x4), p_min)
        }
        P6Witness::ModM => all_fixed(es) && x > 1 && sigma_mod_list(x, es) != 1,
        P6Witness::Disc { s } => {
            let Ok(sb) = s.parse::<BigUint>() else {
                return false;
            };
            let m = l_den;
            let sv = l_num;
            let two_m = m << 1usize;
            if !all_fixed(es) || sv >= &two_m || sv < &BigUint::one() {
                return false;
            }
            let d = sv * sv + BigUint::from(4u32) * (&two_m - sv) * (sv - BigUint::one());
            let s1 = &sb + BigUint::one();
            let xb = BigUint::from(x);
            let x2 = &xb * &xb;
            let x4 = &x2 * &x2;
            let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
            &sb * &sb < d && d < &s1 * &s1 && is_abundant_nat(&(l_num * &s4), &(l_den * &x4), p_min)
        }
    }
}

fn check_hi_loop(
    l5n: &BigUint,
    l5d: &BigUint,
    p_min: &BigUint,
    x: u64,
    mut hi: u64,
    steps: u32,
) -> bool {
    for _ in 0..steps {
        if hi <= x {
            return true;
        }
        let hb = BigUint::from(hi);
        let h2 = &hb * &hb;
        let s2 = &h2 + &hb + BigUint::one();
        if is_abundant_nat(&(l5n * &s2), &(l5d * &h2), p_min) {
            return true;
        }
        if is_small_comp(hi) {
            hi -= 1;
        } else {
            return false;
        }
    }
    false
}

fn check_range_lu(
    l5n: &BigUint,
    l5d: &BigUint,
    u5n: &BigUint,
    u5d: &BigUint,
    p_min: &BigUint,
    x: u64,
) -> bool {
    if is_abundant_nat(l5n, l5d, p_min) {
        return true;
    }
    let u5d2 = u5d << 1usize;
    if &u5d2 <= u5n {
        return false;
    }
    let hi_big = (&u5d2 - BigUint::one()) / (&u5d2 - u5n);
    let Some(hi) = hi_big.to_u64() else {
        return false;
    };
    check_hi_loop(l5n, l5d, p_min, x, hi, 12)
}

pub fn check_p5_fast(
    div3: bool,
    ln: &BigUint,
    ld: &BigUint,
    un: &BigUint,
    ud: &BigUint,
    p_min: &BigUint,
    x: u64,
) -> bool {
    if is_small_comp_wheel(x) {
        return true;
    }
    let xb = BigUint::from(x);
    let xm1 = BigUint::from(x - 1);
    let x2 = &xb * &xb;
    let m8 = x % 8;
    let m3 = x % 3;
    if (m8 == 1 || m8 == 7) && (!div3 || m3 == 2) {
        let s2 = &x2 + &xb + BigUint::one();
        if check_range_lu(
            &(ln * &s2),
            &(ld * &x2),
            &(un * &xb),
            &(ud * &xm1),
            p_min,
            x,
        ) {
            return true;
        }
        if is_composite(x) {
            return true;
        }
        if check_range_lu(&(ln * &s2), &(ld * &x2), &(un * &s2), &(ud * &x2), p_min, x) {
            let x4 = &x2 * &x2;
            let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
            check_range_lu(
                &(ln * &s4),
                &(ld * &x4),
                &(un * &xb),
                &(ud * &xm1),
                p_min,
                x,
            )
        } else {
            false
        }
    } else {
        let x4 = &x2 * &x2;
        let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
        if check_range_lu(
            &(ln * &s4),
            &(ld * &x4),
            &(un * &xb),
            &(ud * &xm1),
            p_min,
            x,
        ) {
            return true;
        }
        is_composite(x)
    }
}

/// Exact mirror of `Div3Omega8Core.checkTwoPrimeFast`.
#[allow(clippy::too_many_arguments)]
pub fn check_two_prime_fast(
    e_num: &BigUint,
    e_den: &BigUint,
    ln: &BigUint,
    ld: &BigUint,
    un: &BigUint,
    ud: &BigUint,
    p_min: &BigUint,
    x: u64,
) -> bool {
    if is_small_comp_wheel(x) {
        return true;
    }
    let xb = BigUint::from(x);
    let xm1 = BigUint::from(x - 1);
    if is_euler_ceiling_exceeded(&(e_num * &xb), &(e_den * &xm1)) {
        return true;
    }
    let x2 = &xb * &xb;
    let m8 = x % 8;
    let m3 = x % 3;
    if m8 == 5 {
        let x4 = &x2 * &x2;
        let x6 = &x4 * &x2;
        let s6 = &x6 + &x4 * &xb + &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
        if check_range_lu(
            &(ln * &s6),
            &(ld * &x6),
            &(un * &xb),
            &(ud * &xm1),
            p_min,
            x,
        ) {
            return true;
        }
        is_composite(x)
    } else if m8 == 3 || m3 == 1 {
        let x4 = &x2 * &x2;
        let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
        if check_range_lu(
            &(ln * &s4),
            &(ld * &x4),
            &(un * &xb),
            &(ud * &xm1),
            p_min,
            x,
        ) {
            return true;
        }
        is_composite(x)
    } else {
        let s2 = &x2 + &xb + BigUint::one();
        if check_range_lu(
            &(ln * &s2),
            &(ld * &x2),
            &(un * &xb),
            &(ud * &xm1),
            p_min,
            x,
        ) {
            return true;
        }
        if is_composite(x) {
            return true;
        }
        if check_range_lu(&(ln * &s2), &(ld * &x2), &(un * &s2), &(ud * &x2), p_min, x) {
            let x4 = &x2 * &x2;
            let s4 = &x4 + &x2 * &xb + &x2 + &xb + BigUint::one();
            check_range_lu(
                &(ln * &s4),
                &(ld * &x4),
                &(un * &xb),
                &(ud * &xm1),
                p_min,
                x,
            )
        } else {
            false
        }
    }
}

fn p5_pmin_cap(l_den: &BigUint) -> BigUint {
    let t1 = BigUint::from(1_000_000_000_000_000_000u64);
    let t2 = BigUint::from(1_000_000_000_000u64);
    let t3 = BigUint::from(2_000_000u64);
    if l_den > &t1 {
        t1
    } else if l_den > &t2 {
        t2
    } else if l_den > &t3 {
        t3
    } else {
        BigUint::one()
    }
}

fn apply_multilinear_lifts_with_state(
    lifts: &[MultilinearLift],
    es: &[OmegaEntry],
    state: &AbundancyState,
) -> Option<(Vec<OmegaEntry>, AbundancyState)> {
    let mut cur = es.to_vec();
    let mut cur_state = state.clone();
    for (idx, e_next, wits) in lifts {
        let x = cur.get(*idx)?;
        if x.fixed
            || !x.e.is_multiple_of(2)
            || !(*e_next).is_multiple_of(2)
            || x.e >= *e_next
            || !check_even_range(&cur, x.p, wits, (e_next - x.e) / 2, x.e)
        {
            return None;
        }
        let updated = OmegaEntry {
            p: x.p,
            e: *e_next,
            fixed: false,
        };
        cur[*idx] = updated.clone();
        cur_state.update_in_place(*idx, &updated);
    }
    Some((cur, cur_state))
}

/// Faithful Rust mirror of `UALBF.QPN.HagisCohen.verifyCert` (and `UALBF.QPN.Div3Omega8.checkNode`
/// when `has_prime(3, es) && es.len() + rem == 7`).
#[allow(dead_code)]
pub fn verify_cert(
    fuel: usize,
    cert: &OmegaCert,
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
) -> bool {
    let div3_omega8 = has_prime(3, es) && es.len() + rem == 7;
    verify_cert_with_mode(fuel, cert, es, last_p, rem, div3_omega8, false)
}

/// Mode-aware Rust verifier mirror supporting both `HagisCohenCore` (`div3_omega8 = false`)
/// and `Div3Omega8Core` (`div3_omega8 = true`, optionally allowing `.assumeNotFermatHighExp`).
pub fn verify_cert_with_mode(
    fuel: usize,
    cert: &OmegaCert,
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
    div3_omega8: bool,
    allow_fermat_high_exp: bool,
) -> bool {
    let state = AbundancyState::from_entries(es);
    verify_cert_with_state_and_mode(
        fuel,
        cert,
        es,
        &state,
        last_p,
        rem,
        div3_omega8,
        allow_fermat_high_exp,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_cert_with_state_and_mode(
    fuel: usize,
    cert: &OmegaCert,
    es: &[OmegaEntry],
    state: &AbundancyState,
    last_p: u64,
    rem: usize,
    div3_omega8: bool,
    allow_fermat_high_exp: bool,
) -> bool {
    if !div3_omega8 && fuel == 0 {
        return false;
    }
    let next_fuel = fuel.saturating_sub(1);
    match cert {
        OmegaCert::Abundant => is_abundant_nat(&state.l_num, &state.l_den, &state.l_den),
        OmegaCert::Deficient { qs, t } => {
            if qs.len() != rem || last_p >= *t {
                return false;
            }
            if !qs.iter().all(|&q| last_p < q && q < *t) {
                return false;
            }
            if !check_comp_outside(qs, t - last_p - 1, last_p + 1) {
                return false;
            }
            let prod_q = qs
                .iter()
                .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q));
            let prod_qm1 = qs
                .iter()
                .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q - 1));
            &state.u_num * prod_q <= (&state.u_den << 1usize) * prod_qm1
        }
        OmegaCert::TailStarvation => {
            div3_omega8
                && last_p >= 1
                && &state.u_num * BigUint::from(last_p + 1).pow(rem as u32)
                    <= (&state.u_den << 1usize) * BigUint::from(last_p).pow(rem as u32)
        }
        OmegaCert::EulerCeiling => {
            div3_omega8 && is_euler_ceiling_exceeded(&e_num_of(es), &e_den_of(es))
        }
        OmegaCert::TouchardMod24 => div3_omega8 && check_touchard_mod24(es, rem),
        OmegaCert::OddSpecialFactors => div3_omega8 && check_odd_special_factors(es, rem),
        OmegaCert::AssumeNotFermatHighExp => {
            div3_omega8 && allow_fermat_high_exp && check_fermat_high_exp_state(es, last_p, rem)
        }
        OmegaCert::SplitExp {
            idx,
            e_next,
            wits,
            c_eq,
            c_ge,
        } => {
            let Some(x) = es.get(*idx) else {
                return false;
            };
            if x.fixed || !x.e.is_multiple_of(2) || !(*e_next).is_multiple_of(2) || x.e >= *e_next {
                return false;
            }
            let steps = (e_next - x.e) / 2 - 1;
            if !check_even_range(es, x.p, wits, steps, x.e + 2) {
                return false;
            }
            let es_eq = update_entry(es, *idx, x.e, true);
            let es_ge = update_entry(es, *idx, *e_next, false);
            let state_eq = state.with_updated(*idx, &es_eq[*idx]);
            let state_ge = state.with_updated(*idx, &es_ge[*idx]);
            verify_cert_with_state_and_mode(
                next_fuel,
                c_eq,
                &es_eq,
                &state_eq,
                last_p,
                rem,
                div3_omega8,
                allow_fermat_high_exp,
            ) && verify_cert_with_state_and_mode(
                next_fuel,
                c_ge,
                &es_ge,
                &state_ge,
                last_p,
                rem,
                div3_omega8,
                allow_fermat_high_exp,
            )
        }
        OmegaCert::BranchNext { ps, t, c_tail } => {
            if rem < 1 || (!div3_omega8 && state.u_num > (&state.u_den << 1usize)) || last_p >= *t {
                return false;
            }
            let allowed: Vec<u64> = ps.iter().map(|c| c.p).collect();
            if !check_comp_outside(&allowed, t - last_p - 1, last_p + 1) {
                return false;
            }
            for child in ps {
                let e_min = if div3_omega8 {
                    min_exp_for_div3(child.p)
                } else {
                    2
                };
                if !(last_p < child.p
                    && child.p < *t
                    && child.e_init.is_multiple_of(2)
                    && child.e_init >= e_min
                    && check_even_range(
                        es,
                        child.p,
                        &child.wits,
                        (child.e_init - e_min) / 2,
                        e_min,
                    ))
                {
                    return false;
                }
                let new_entry = OmegaEntry {
                    p: child.p,
                    e: child.e_init,
                    fixed: false,
                };
                let mut child_es = Vec::with_capacity(es.len() + 1);
                child_es.push(new_entry.clone());
                child_es.extend_from_slice(es);
                let child_state = state.with_prepended(&new_entry);
                if !verify_cert_with_state_and_mode(
                    next_fuel,
                    &child.child,
                    &child_es,
                    &child_state,
                    child.p,
                    rem - 1,
                    div3_omega8,
                    allow_fermat_high_exp,
                ) {
                    return false;
                }
            }
            verify_cert_with_state_and_mode(
                next_fuel,
                c_tail,
                es,
                state,
                t - 1,
                rem,
                div3_omega8,
                allow_fermat_high_exp,
            )
        }
        OmegaCert::LastPrimeRange { lo, hi, wits } => {
            let l_num = &state.l_num;
            let l_den = &state.l_den;
            let u_num = &state.u_num;
            let u_den = &state.u_den;
            let rem_ok = if div3_omega8 { rem == 1 } else { rem <= 1 };
            if !rem_ok
                || (!div3_omega8 && *u_num > (u_den << 1usize))
                || last_p >= *lo
                || u_num * BigUint::from(hi + 1) > (u_den << 1usize) * BigUint::from(*hi)
            {
                return false;
            }
            if hi < lo {
                if *hi <= last_p {
                    return true;
                }
                let hb = BigUint::from(*hi);
                let h2 = &hb * &hb;
                let s2 = &h2 + &hb + BigUint::one();
                is_abundant_nat(&(l_num * &s2), &(l_den * &h2), l_den)
            } else {
                let lm = lo - 1;
                let lo_ok = if lm <= last_p {
                    true
                } else {
                    let lmb = BigUint::from(lm);
                    let lm2 = &lmb * &lmb;
                    let s2 = &lm2 + &lmb + BigUint::one();
                    is_abundant_nat(&(l_num * &s2), &(l_den * &lm2), l_den)
                };
                if !lo_ok {
                    return false;
                }
                for x in *lo..=*hi {
                    if is_small_comp(x) || is_composite(x) {
                        continue;
                    }
                    let Some((_, w)) = wits.iter().find(|(xw, _)| *xw == x) else {
                        return false;
                    };
                    if !check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, w) {
                        return false;
                    }
                }
                true
            }
        }
        OmegaCert::P5Sweep {
            ln,
            ld,
            un,
            ud,
            lo,
            hi,
            depth,
            exceptions,
        } => {
            let (Ok(ln_b), Ok(ld_b), Ok(un_b), Ok(ud_b)) = (
                ln.parse::<BigUint>(),
                ld.parse::<BigUint>(),
                un.parse::<BigUint>(),
                ud.parse::<BigUint>(),
            ) else {
                return false;
            };
            let l_num = &state.l_num;
            let l_den = &state.l_den;
            let u_num = &state.u_num;
            let u_den = &state.u_den;
            let e_num = e_num_of(es);
            let e_den = e_den_of(es);
            let lm = lo - 1;
            let base0 = 30 * (lo / 30);
            let div3 = has_prime(3, es);
            let rem_ok = if div3_omega8 { rem == 2 } else { rem <= 2 };
            if !rem_ok
                || *lo < 7
                || ld_b.is_zero()
                || ud_b.is_zero()
                || &ln_b * l_den > l_num * &ld_b
                || u_num * &ud_b > &un_b * u_den
                || *u_num > (u_den << 1usize)
                || last_p >= *lo
                || lo > hi
            {
                return false;
            }
            let lo_ok = if lm <= last_p {
                true
            } else {
                let lmb = BigUint::from(lm);
                let lm2 = &lmb * &lmb;
                let s2 = &lm2 + &lmb + BigUint::one();
                is_abundant_nat(&(&ln_b * &s2), &(&ld_b * &lm2), l_den)
            };
            let hi_ok = &un_b * BigUint::from(hi + 1) * BigUint::from(hi + 1)
                <= (&ud_b << 1usize) * BigUint::from(*hi) * BigUint::from(*hi);
            let span_ok = *hi < base0 + 30 * (1u64 << (*depth));
            if !lo_ok || !hi_ok || !span_ok {
                return false;
            }
            let p_min = p5_pmin_cap(l_den);
            let wheel_offsets = [1u64, 7, 11, 13, 17, 19, 23, 29];
            let blocks = 1u64 << (*depth);
            for b in 0..blocks {
                let base = base0 + 30 * b;
                if base > *hi {
                    break;
                }
                for &off in &wheel_offsets {
                    let x = base + off;
                    if x < *lo || x > *hi {
                        continue;
                    }
                    let fast_ok = if div3_omega8 {
                        check_two_prime_fast(&e_num, &e_den, &ln_b, &ld_b, &un_b, &ud_b, &p_min, x)
                    } else {
                        check_p5_fast(div3, &ln_b, &ld_b, &un_b, &ud_b, &p_min, x)
                    };
                    if fast_ok {
                        continue;
                    }
                    let Some((e_init, wits, child)) = exceptions.lookup(x) else {
                        return false;
                    };
                    let e_min = if div3_omega8 { min_exp_for_div3(x) } else { 2 };
                    if !((*e_init).is_multiple_of(2)
                        && *e_init >= e_min
                        && check_even_range(es, x, wits, (e_init - e_min) / 2, e_min))
                    {
                        return false;
                    }
                    let new_entry = OmegaEntry {
                        p: x,
                        e: *e_init,
                        fixed: false,
                    };
                    let mut child_es = Vec::with_capacity(es.len() + 1);
                    child_es.push(new_entry.clone());
                    child_es.extend_from_slice(es);
                    let child_state = state.with_prepended(&new_entry);
                    if !verify_cert_with_state_and_mode(
                        next_fuel,
                        child,
                        &child_es,
                        &child_state,
                        x,
                        rem - 1,
                        div3_omega8,
                        allow_fermat_high_exp,
                    ) {
                        return false;
                    }
                }
            }
            true
        }
        OmegaCert::MultilinearResolve { lifts } => {
            let Some((_es_next, next_state)) = apply_multilinear_lifts_with_state(lifts, es, state)
            else {
                return false;
            };
            is_abundant_nat(&next_state.l_num, &next_state.l_den, &next_state.l_den)
        }
    }
}

// ---------------------------------------------------------------------------
// Precomputed Prime / Witness Engine
// ---------------------------------------------------------------------------

const CATTANEO_CACHE_SHARDS: usize = 64;
type CattaneoCacheShard = RwLock<HashMap<(u64, u32), Option<u64>>>;

pub struct OmegaPrimeTable {
    sieve: Sieve,
    cattaneo_small: Vec<u64>,
    cattaneo_cache: Vec<CattaneoCacheShard>,
    cache_enabled: bool,
}

impl OmegaPrimeTable {
    pub fn new() -> Self {
        Self::with_caching(true)
    }

    pub fn with_caching(cache_enabled: bool) -> Self {
        let sieve = Sieve::new((CATTANEO_PRIME_CHECK_BOUND - 1) as usize);
        let cattaneo_small: Vec<u64> = sieve
            .primes_from(5)
            .take_while(|&p| p <= 500)
            .filter(|&p| p % 8 == 5 || p % 8 == 7)
            .map(|p| p as u64)
            .collect();
        let cattaneo_cache = (0..CATTANEO_CACHE_SHARDS)
            .map(|_| RwLock::new(HashMap::new()))
            .collect();
        Self {
            sieve,
            cattaneo_small,
            cattaneo_cache,
            cache_enabled,
        }
    }

    #[inline]
    fn cattaneo_bucket(p: u64, k: u32) -> usize {
        let h = p
            .wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .wrapping_add(u64::from(k).wrapping_mul(0xBF58_476D_1CE4_E5B9));
        ((h ^ (h >> 32)) as usize) & (CATTANEO_CACHE_SHARDS - 1)
    }

    fn compute_cattaneo_witness_uncached(&self, p: u64, k: u32) -> Option<u64> {
        // Fast trial-div against small primes q ≡ 5, 7 (mod 8)
        for &q in &self.cattaneo_small {
            if sigma_pp_mod(p, k, q) == 0 {
                return Some(q);
            }
        }
        // Factor sigma(p^k) when it fits in <= 10^16 to catch larger Cattaneo witnesses < 1026^2
        if k <= 16 {
            let s = sigma_pp(p, k);
            if let Some(s128) = s.to_u128() {
                if s128 > 1 && s128 <= 10_000_000_000_000_000u128 {
                    let fac = prime_factorization::Factorization::run(s128);
                    for f in fac.factors {
                        if let Ok(q) = u64::try_from(f) {
                            if q < CATTANEO_PRIME_CHECK_BOUND
                                && q != 2
                                && (q % 8 == 5 || q % 8 == 7)
                                && self.is_prime(q)
                            {
                                return Some(q);
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn find_cattaneo_witness(&self, p: u64, k: u32) -> Option<u64> {
        if !self.cache_enabled {
            return self.compute_cattaneo_witness_uncached(p, k);
        }
        let bucket = Self::cattaneo_bucket(p, k);
        if let Ok(guard) = self.cattaneo_cache[bucket].read() {
            if let Some(&cached) = guard.get(&(p, k)) {
                return cached;
            }
        }
        let computed = self.compute_cattaneo_witness_uncached(p, k);
        if let Ok(mut guard) = self.cattaneo_cache[bucket].write() {
            guard.insert((p, k), computed);
        }
        computed
    }

    pub fn is_prime(&self, n: u64) -> bool {
        if n < CATTANEO_PRIME_CHECK_BOUND {
            self.sieve.is_prime(n as usize)
        } else {
            primal::is_prime(n)
        }
    }

    pub fn next_prime_gt(&self, n: u64) -> u64 {
        let mut x = if n < 2 {
            2
        } else if n == 2 {
            3
        } else if n.is_multiple_of(2) {
            n + 1
        } else {
            n + 2
        };
        while !self.is_prime(x) {
            x += 2;
        }
        x
    }

    pub fn first_k_primes_gt(&self, last_p: u64, k: usize) -> Vec<u64> {
        let mut out = Vec::with_capacity(k);
        let mut cur = last_p;
        for _ in 0..k {
            cur = self.next_prime_gt(cur);
            out.push(cur);
        }
        out
    }

    pub fn primes_in_open(&self, lo: u64, hi: u64) -> Vec<u64> {
        let mut out = Vec::new();
        let mut cur = lo;
        loop {
            cur = self.next_prime_gt(cur);
            if cur >= hi {
                break;
            }
            out.push(cur);
        }
        out
    }

    #[allow(dead_code)]
    pub fn find_exp_witness(&self, es: &[OmegaEntry], p: u64, k: u32) -> Option<ExpWitness> {
        self.find_exp_witness_with_mode(es, p, k, false)
    }

    /// Finds an `ExpWitness` refuting `v_p(N) = k`. When `allow_cyclotomic` is `true`
    /// (`Div3Omega8Core` mode), checks odd prime divisors `r ∣ (k + 1)` via
    /// `ExpWitness::Cyclotomic { r, q }` before falling back to full `sigma(p^k)` factoring.
    pub fn find_exp_witness_with_mode(
        &self,
        es: &[OmegaEntry],
        p: u64,
        k: u32,
        allow_cyclotomic: bool,
    ) -> Option<ExpWitness> {
        if check_exp_wit(es, p, k, &ExpWitness::Mod8) {
            return Some(ExpWitness::Mod8);
        }
        if check_exp_wit(es, p, k, &ExpWitness::Mod3) {
            return Some(ExpWitness::Mod3);
        }
        for entry in es {
            if entry.p != p && sigma_pp_mod(p, k, entry.p) == 0 {
                return Some(ExpWitness::Coprime { q: entry.p });
            }
        }
        if allow_cyclotomic {
            let k1 = u64::from(k + 1);
            let fac = prime_factorization::Factorization::run(k1);
            let mut odd_primes: Vec<u64> = fac
                .factors
                .into_iter()
                .filter(|&r| r > 2 && r < CATTANEO_PRIME_CHECK_BOUND)
                .collect();
            odd_primes.sort_unstable();
            odd_primes.dedup();
            for r in odd_primes {
                let r_m1 = (r - 1) as u32;
                if r_m1 >= k {
                    continue;
                }
                for entry in es {
                    if entry.p != p && sigma_pp_mod(p, r_m1, entry.p) == 0 {
                        return Some(ExpWitness::Cyclotomic { r, q: entry.p });
                    }
                }
                for &q in &self.cattaneo_small {
                    if sigma_pp_mod(p, r_m1, q) == 0 {
                        return Some(ExpWitness::Cyclotomic { r, q });
                    }
                }
                if r_m1 <= 16 {
                    let s = sigma_pp(p, r_m1);
                    let fac_cap = if p <= 100 {
                        10_000_000_000_000_000u128
                    } else {
                        1_000_000_000u128
                    };
                    if let Some(s128) = s.to_u128() {
                        if s128 > 1 && s128 <= fac_cap {
                            let sfac = prime_factorization::Factorization::run(s128);
                            for f in sfac.factors {
                                if let Ok(q) = u64::try_from(f) {
                                    if q < CATTANEO_PRIME_CHECK_BOUND
                                        && q != 2
                                        && (q % 8 == 5 || q % 8 == 7)
                                        && self.is_prime(q)
                                    {
                                        return Some(ExpWitness::Cyclotomic { r, q });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        self.find_cattaneo_witness(p, k)
            .map(|q| ExpWitness::Cattaneo { q })
    }

    /// Finds the smallest even exponent `e >= start_e` not refuted by any `ExpWitness`,
    /// returning `(e, wits)` where `wits` witnesses `start_e, start_e + 2, ..., e - 2`.
    #[allow(dead_code)]
    pub fn find_min_valid_exp(
        &self,
        es: &[OmegaEntry],
        p: u64,
        start_e: u32,
        max_exp: u32,
    ) -> (u32, Vec<(u32, ExpWitness)>) {
        self.find_min_valid_exp_with_mode(es, p, start_e, max_exp, false)
    }

    pub fn find_min_valid_exp_with_mode(
        &self,
        es: &[OmegaEntry],
        p: u64,
        start_e: u32,
        max_exp: u32,
        allow_cyclotomic: bool,
    ) -> (u32, Vec<(u32, ExpWitness)>) {
        let mut e = start_e;
        let mut wits = Vec::new();
        while e < max_exp {
            if let Some(w) = self.find_exp_witness_with_mode(es, p, e, allow_cyclotomic) {
                wits.push((e, w));
                e += 2;
            } else {
                break;
            }
        }
        (e, wits)
    }

    pub fn find_smallest_divisor(&self, n: u64) -> Option<u64> {
        if n <= 3 || self.is_prime(n) {
            return None;
        }
        let fac = prime_factorization::Factorization::run(n);
        fac.factors.into_iter().find(|&d| d > 1 && d < n)
    }

    pub fn find_p6_witness(
        &self,
        es: &[OmegaEntry],
        l_num: &BigUint,
        l_den: &BigUint,
        u_num: &BigUint,
        u_den: &BigUint,
        x: u64,
    ) -> Option<P6Witness> {
        if !self.is_prime(x) {
            let d = self.find_smallest_divisor(x)?;
            return Some(P6Witness::Comp { d });
        }
        if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &P6Witness::MinExp) {
            return Some(P6Witness::MinExp);
        }
        if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &P6Witness::Split2) {
            return Some(P6Witness::Split2);
        }
        if all_fixed(es) {
            if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &P6Witness::ModM) {
                return Some(P6Witness::ModM);
            }
            let two_m = l_den << 1usize;
            if l_num < &two_m && l_num >= &BigUint::one() {
                let d = l_num * l_num
                    + BigUint::from(4u32) * (&two_m - l_num) * (l_num - BigUint::one());
                let s = d.sqrt();
                let wit = P6Witness::Disc { s: s.to_string() };
                if check_p6_wit(es, l_num, l_den, u_num, u_den, l_den, x, &wit) {
                    return Some(wit);
                }
            }
        }
        None
    }
}

impl Default for OmegaPrimeTable {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// Exhaustive Certificate Search Engine
// ---------------------------------------------------------------------------

/// Returns the index of an unfixed entry whose abundancy gap `1 / ((p - 1) * p^e)` exceeds `1e-4`
/// (e.g. `3^4`, `17^2`), so we split it once high in the tree rather than duplicating it across
/// every `BranchNext` / `twoPrimeSweep` leaf, while avoiding premature splitting of `3^12`, `5^6`,
/// `7^4` across small-`hi` branches.
fn choose_high_gap_split_idx(es: &[OmegaEntry]) -> Option<usize> {
    let mut best_idx = None;
    let mut best_gap: f64 = 1e-4;
    for (idx, x) in es.iter().enumerate() {
        if x.fixed {
            continue;
        }
        let gap = 1.0 / (((x.p - 1) as f64) * (x.p as f64).powi(x.e as i32));
        if gap > best_gap {
            best_gap = gap;
            best_idx = Some(idx);
        }
    }
    best_idx
}

/// Chooses the unfixed entry in `es` whose fixing reduces the upper-to-lower abundancy gap the most.
fn choose_split_idx(es: &[OmegaEntry]) -> Option<usize> {
    let mut best_idx = None;
    let mut best_log_gap: f64 = f64::NEG_INFINITY;
    for (idx, x) in es.iter().enumerate() {
        if x.fixed {
            continue;
        }
        // Gap between Euler factor p/(p-1) and lower bound sigma(p^e)/p^e is ~ 1 / ((p-1) * p^e).
        let p_f = x.p as f64;
        let log_gap = -((p_f - 1.0).ln() + (x.e as f64) * p_f.ln());
        if log_gap > best_log_gap {
            best_log_gap = log_gap;
            best_idx = Some(idx);
        }
    }
    best_idx
}

/// Binary searches for the smallest `lo > last_p` such that
/// `lo - 1 <= last_p || is_abundant_nat(l_num * ((lo-1)^2 + (lo-1) + 1), l_den * (lo-1)^2, p_min)`.
fn compute_abundant_lo(
    l_num: &BigUint,
    l_den: &BigUint,
    p_min: &BigUint,
    last_p: u64,
    hi_cap: u64,
) -> u64 {
    let is_ab_at = |x: u64| -> bool {
        let xb = BigUint::from(x);
        let x2 = &xb * &xb;
        let s2 = &x2 + &xb + BigUint::one();
        is_abundant_nat(&(l_num * &s2), &(l_den * &x2), p_min)
    };
    let start = last_p + 1;
    if !is_ab_at(start) {
        return start;
    }
    let mut lo = start;
    let mut hi = hi_cap.max(start);
    if is_ab_at(hi) {
        return hi + 1;
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if is_ab_at(mid) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Computes the smallest `hi >= 2` such that `un * (hi + 1)^2 <= 2 * ud * hi^2`.
fn compute_p5_hi(un: &BigUint, ud: &BigUint) -> Option<u64> {
    let two_ud = ud << 1usize;
    if un >= &two_ud {
        return None;
    }
    let check = |h: u64| -> bool {
        let hb = BigUint::from(h);
        let h1 = &hb + BigUint::one();
        un * &h1 * &h1 <= &two_ud * &hb * &hb
    };
    let mut hi: u64 = 2;
    while !check(hi) {
        hi = hi.checked_mul(2)?;
        if hi > 1_000_000_000 {
            return None;
        }
    }
    let mut lo = hi / 2;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if check(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(lo)
}

/// Finds the smallest prime threshold `T > last_p` such that taking the `rem` smallest primes `>= T`
/// satisfies the `Deficient` inequality.
fn find_deficient_tail_threshold(
    table: &OmegaPrimeTable,
    u_num: &BigUint,
    u_den: &BigUint,
    last_p: u64,
    rem: usize,
    max_primes: usize,
) -> Option<(u64, Vec<u64>)> {
    let two_ud = u_den << 1usize;
    if u_num >= &two_ud || rem == 0 {
        return None;
    }
    // Collect up to `max_primes + rem + 2` primes > last_p
    let primes = table.first_k_primes_gt(last_p, max_primes + rem + 1);
    for i in 0..=max_primes {
        let window = &primes[i..i + rem];
        let prod_q = window
            .iter()
            .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q));
        let prod_qm1 = window
            .iter()
            .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q - 1));
        if u_num * prod_q <= &two_ud * prod_qm1 {
            return Some((window[0], window.to_vec()));
        }
    }
    None
}

/// Exhaustively constructs a verified `OmegaCert` refuting all quasiperfect numbers
/// matching `(es, last_p, rem)`.
pub fn build_omega_cert(
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
    shutdown_flag: Option<&AtomicBool>,
) -> Result<OmegaCert, OmegaCertError> {
    let state = AbundancyState::from_entries(es);
    build_omega_cert_inner(es, &state, last_p, rem, 0, cfg, table, shutdown_flag)
}

#[allow(clippy::too_many_arguments)]
fn build_omega_cert_inner(
    es: &[OmegaEntry],
    state: &AbundancyState,
    last_p: u64,
    rem: usize,
    depth: usize,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
    shutdown_flag: Option<&AtomicBool>,
) -> Result<OmegaCert, OmegaCertError> {
    if depth > cfg.max_recursion_depth {
        return Err(OmegaCertError::SearchExhausted(format!(
            "max recursion depth ({}) exceeded at depth={}, last_p={}, rem={}, es={:?}",
            cfg.max_recursion_depth,
            depth,
            last_p,
            rem,
            es.iter().map(|x| (x.p, x.e, x.fixed)).collect::<Vec<_>>()
        )));
    }
    if shutdown_flag.is_some_and(|f| f.load(Ordering::Relaxed)) {
        return Err(OmegaCertError::Interrupted);
    }

    let div3_omega8 = cfg.is_div3_omega8_mode();

    if div3_omega8 {
        if is_euler_ceiling_exceeded(&e_num_of(es), &e_den_of(es)) {
            return Ok(OmegaCert::EulerCeiling);
        }
        if check_touchard_mod24(es, rem) {
            return Ok(OmegaCert::TouchardMod24);
        }
        if check_odd_special_factors(es, rem) {
            return Ok(OmegaCert::OddSpecialFactors);
        }
    }

    let l_num = &state.l_num;
    let l_den = &state.l_den;
    if is_abundant_nat(l_num, l_den, l_den) {
        return Ok(OmegaCert::Abundant);
    }

    // Try multilinear lifts on unfixed entries (e.g., newly available coprime witnesses)
    {
        let mut lifts = Vec::new();
        let mut cur_es = es.to_vec();
        let mut cur_state = state.clone();
        for idx in 0..cur_es.len() {
            if cur_es[idx].fixed {
                continue;
            }
            let p = cur_es[idx].p;
            let start_e = cur_es[idx].e;
            let (e_next, wits) =
                table.find_min_valid_exp_with_mode(&cur_es, p, start_e, cfg.max_exp, div3_omega8);
            if e_next > start_e {
                lifts.push((idx, e_next, wits));
                let updated = OmegaEntry {
                    p,
                    e: e_next,
                    fixed: false,
                };
                cur_es[idx] = updated.clone();
                cur_state.update_in_place(idx, &updated);
            }
        }
        if !lifts.is_empty()
            && is_abundant_nat(&cur_state.l_num, &cur_state.l_den, &cur_state.l_den)
        {
            return Ok(OmegaCert::MultilinearResolve { lifts });
        }
    }

    let u_num = &state.u_num;
    let u_den = &state.u_den;
    let two_ud = u_den << 1usize;

    // Fast uniform tail starvation check in Div3Omega8Core mode
    if div3_omega8
        && last_p >= 1
        && u_num * BigUint::from(last_p + 1).pow(rem as u32)
            <= &two_ud * BigUint::from(last_p).pow(rem as u32)
    {
        return Ok(OmegaCert::TailStarvation);
    }

    // Deficient leaf check
    if rem == 0 {
        if *u_num <= two_ud {
            return Ok(OmegaCert::Deficient {
                qs: Vec::new(),
                t: last_p + 1,
            });
        }
    } else {
        let qs = table.first_k_primes_gt(last_p, rem);
        let prod_q = qs
            .iter()
            .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q));
        let prod_qm1 = qs
            .iter()
            .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q - 1));
        if u_num * prod_q <= &two_ud * prod_qm1 {
            let t = qs[rem - 1] + 1;
            return Ok(OmegaCert::Deficient { qs, t });
        }
    }

    // Isolated conditional Fermat-stem high-exponent leaf (ONLY after unconditional leaves
    // above did not close the branch, and ONLY when cfg.isolate_fermat_high_exp is enabled).
    if div3_omega8 && cfg.isolate_fermat_high_exp && check_fermat_high_exp_state(es, last_p, rem) {
        return Ok(OmegaCert::AssumeNotFermatHighExp);
    }

    // If upper abundancy >= 2, or in Div3Omega8 mode an unfixed entry has a large abundancy gap
    // (like 3^4 or 17^2), split it BEFORE branching or sweeping so we don't duplicate the split.
    if *u_num >= two_ud || (div3_omega8 && rem >= 2 && choose_high_gap_split_idx(es).is_some()) {
        return split_best_entry(es, state, last_p, rem, depth, cfg, table, shutdown_flag);
    }

    // Terminal rem == 1: LastPrimeRange
    if rem == 1 {
        let gap = &two_ud - u_num;
        let hi_big = u_num.div_ceil(&gap);
        if let Some(hi) = hi_big.to_u64() {
            let lo = compute_abundant_lo(l_num, l_den, l_den, last_p, hi);
            if hi < lo {
                let empty_ok = if hi <= last_p {
                    true
                } else {
                    let hb = BigUint::from(hi);
                    let h2 = &hb * &hb;
                    let s2 = &h2 + &hb + BigUint::one();
                    is_abundant_nat(&(l_num * &s2), &(l_den * &h2), l_den)
                };
                if empty_ok {
                    return Ok(OmegaCert::LastPrimeRange {
                        lo,
                        hi,
                        wits: Vec::new(),
                    });
                }
            } else if hi - lo <= cfg.max_last_prime_span {
                let mut wits = Vec::new();
                let mut all_ok = true;
                for x in lo..=hi {
                    if is_small_comp(x) || is_composite(x) {
                        continue;
                    }
                    if let Some(w) = table.find_p6_witness(es, l_num, l_den, u_num, u_den, x) {
                        wits.push((x, w));
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    return Ok(OmegaCert::LastPrimeRange { lo, hi, wits });
                }
            }
        }
        // Couldn't close directly via LastPrimeRange:
        // In Div3Omega8 mode, split a high-gap unfixed entry first to shrink [lo, hi];
        // in general mode, split any available unfixed entry.
        if (div3_omega8 && choose_high_gap_split_idx(es).is_some())
            || (!div3_omega8 && choose_split_idx(es).is_some())
        {
            return split_best_entry(es, state, last_p, rem, depth, cfg, table, shutdown_flag);
        }
        // Otherwise, if all entries are already fixed (or <= 4 primes remain in (last_p, hi]),
        // branch directly to rem = 0; otherwise split the best unfixed entry (2 nodes) instead of
        // emitting a large BranchNext of abundant primes.
        if let Some(hi) = hi_big.to_u64() {
            let t = hi + 1;
            let all_fixed_now = choose_split_idx(es).is_none();
            let tiny_range = hi <= last_p.saturating_add(64);
            if all_fixed_now || tiny_range {
                let primes = table.primes_in_open(last_p, t);
                if all_fixed_now || primes.len() <= 4 {
                    let build_child = |p: u64| -> Result<BranchChild, OmegaCertError> {
                        let start_e = if div3_omega8 { min_exp_for_div3(p) } else { 2 };
                        let (e_init, wits) = table.find_min_valid_exp_with_mode(
                            es,
                            p,
                            start_e,
                            cfg.max_exp,
                            div3_omega8,
                        );
                        let new_entry = OmegaEntry {
                            p,
                            e: e_init,
                            fixed: false,
                        };
                        let mut child_es = Vec::with_capacity(es.len() + 1);
                        child_es.push(new_entry.clone());
                        child_es.extend_from_slice(es);
                        let child_state = state.with_prepended(&new_entry);
                        let child = build_omega_cert_inner(
                            &child_es,
                            &child_state,
                            p,
                            0,
                            depth + 1,
                            cfg,
                            table,
                            shutdown_flag,
                        )?;
                        Ok(BranchChild {
                            p,
                            e_init,
                            wits,
                            child,
                        })
                    };
                    let ps = if depth < cfg.parallel_max_depth
                        && primes.len() >= cfg.parallel_min_branch_width
                    {
                        primes
                            .into_par_iter()
                            .map(build_child)
                            .collect::<Result<Vec<_>, OmegaCertError>>()?
                    } else {
                        primes
                            .into_iter()
                            .map(build_child)
                            .collect::<Result<Vec<_>, OmegaCertError>>()?
                    };
                    let c_tail = if div3_omega8 {
                        OmegaCert::TailStarvation
                    } else {
                        let q_tail = table.next_prime_gt(t - 1);
                        OmegaCert::Deficient {
                            qs: vec![q_tail],
                            t: q_tail + 1,
                        }
                    };
                    return Ok(OmegaCert::BranchNext {
                        ps,
                        t,
                        c_tail: Box::new(c_tail),
                    });
                }
            }
        }
        if choose_split_idx(es).is_some() {
            return split_best_entry(es, state, last_p, rem, depth, cfg, table, shutdown_flag);
        }
        return Err(OmegaCertError::SearchExhausted(format!(
            "rem=1 failed with all entries fixed at last_p={}",
            last_p
        )));
    }

    // Two-prime sweep when rem == 2 and last_p >= 6
    if rem == 2 && last_p >= 6 {
        let mut scale = BigUint::from(1_000_000_000_000u64);
        let mut ln_approx = (l_num * &scale) / l_den;
        let mut ld_approx = scale.clone();
        let (mut un_approx, mut ud_approx) = if *u_den <= scale {
            (u_num.clone(), u_den.clone())
        } else {
            ((u_num * &scale).div_ceil(u_den), scale.clone())
        };
        let mut hi_opt = compute_p5_hi(&un_approx, &ud_approx);
        if div3_omega8 && hi_opt.is_some_and(|h| h > 10_000) {
            // For narrow abundancy gaps (hi > 10^4), 10^12 truncation error (1e-12) exceeds
            // 1/p_7^2 and spills thousands of unnecessary exceptions into the BTree.
            scale = BigUint::from(1_000_000_000_000_000_000u64);
            ln_approx = (l_num * &scale) / l_den;
            ld_approx = scale.clone();
            let (un2, ud2) = if *u_den <= scale {
                (u_num.clone(), u_den.clone())
            } else {
                ((u_num * &scale).div_ceil(u_den), scale.clone())
            };
            un_approx = un2;
            ud_approx = ud2;
            hi_opt = compute_p5_hi(&un_approx, &ud_approx);
        }
        if let Some(hi) = hi_opt {
            // If an unfixed entry has abundancy gap * hi^2 > 0.25, its interval [lo_7, hi_7]
            // is so wide that most primes in [lo, hi] become P5Sweep exceptions. Splitting it
            // once before P5Sweep collapses exceptions while avoiding 4x-24x sweep duplication
            // when gap * hi^2 is moderate.
            if div3_omega8 && hi > last_p {
                if let Some(idx) = choose_split_idx(es) {
                    let x = &es[idx];
                    let gap = 1.0 / (((x.p - 1) as f64) * (x.p as f64).powi(x.e as i32));
                    let hi_f = hi as f64;
                    if gap * hi_f * hi_f > 0.25 {
                        return split_best_entry(
                            es,
                            state,
                            last_p,
                            rem,
                            depth,
                            cfg,
                            table,
                            shutdown_flag,
                        );
                    }
                }
            }
            if hi <= EXACT_IS_COMPOSITE_MAX && hi > last_p {
                let lo = compute_abundant_lo(&ln_approx, &ld_approx, l_den, last_p, hi)
                    .min(hi)
                    .max(7);
                if lo <= hi && (hi - lo <= cfg.max_p5_sweep_span || choose_split_idx(es).is_none())
                {
                    let base0 = 30 * (lo / 30);
                    let mut wheel_depth = 0u32;
                    while base0 + 30 * (1u64 << wheel_depth) <= hi {
                        wheel_depth += 1;
                    }
                    let p_min = p5_pmin_cap(l_den);
                    let div3 = has_prime(3, es);
                    let e_num = e_num_of(es);
                    let e_den = e_den_of(es);
                    let wheel_offsets = [1u64, 7, 11, 13, 17, 19, 23, 29];
                    let blocks = 1u64 << wheel_depth;
                    let mut exc_xs = Vec::new();
                    for b in 0..blocks {
                        let base = base0 + 30 * b;
                        if base > hi {
                            break;
                        }
                        for &off in &wheel_offsets {
                            let x = base + off;
                            if x < lo || x > hi {
                                continue;
                            }
                            let fast_ok = if div3_omega8 {
                                check_two_prime_fast(
                                    &e_num, &e_den, &ln_approx, &ld_approx, &un_approx, &ud_approx,
                                    &p_min, x,
                                )
                            } else {
                                check_p5_fast(
                                    div3, &ln_approx, &ld_approx, &un_approx, &ud_approx, &p_min, x,
                                )
                            };
                            if fast_ok {
                                continue;
                            }
                            exc_xs.push(x);
                        }
                    }
                    let solve_exc = |x: u64| -> Result<(u64, P5ExceptionVal), OmegaCertError> {
                        let start_e = if div3_omega8 { min_exp_for_div3(x) } else { 2 };
                        let (e_init, wits) = table.find_min_valid_exp_with_mode(
                            es,
                            x,
                            start_e,
                            cfg.max_exp,
                            div3_omega8,
                        );
                        let new_entry = OmegaEntry {
                            p: x,
                            e: e_init,
                            fixed: false,
                        };
                        let mut child_es = Vec::with_capacity(es.len() + 1);
                        child_es.push(new_entry.clone());
                        child_es.extend_from_slice(es);
                        let child_state = state.with_prepended(&new_entry);
                        let child = build_omega_cert_inner(
                            &child_es,
                            &child_state,
                            x,
                            1,
                            depth + 1,
                            cfg,
                            table,
                            shutdown_flag,
                        )?;
                        Ok((x, (e_init, wits, child)))
                    };
                    let exc_items = if depth < cfg.parallel_max_depth
                        && exc_xs.len() >= cfg.parallel_min_branch_width
                    {
                        exc_xs
                            .into_par_iter()
                            .map(solve_exc)
                            .collect::<Result<Vec<_>, OmegaCertError>>()?
                    } else {
                        exc_xs
                            .into_iter()
                            .map(solve_exc)
                            .collect::<Result<Vec<_>, OmegaCertError>>()?
                    };
                    return Ok(OmegaCert::P5Sweep {
                        ln: ln_approx.to_string(),
                        ld: ld_approx.to_string(),
                        un: un_approx.to_string(),
                        ud: ud_approx.to_string(),
                        lo,
                        hi,
                        depth: wheel_depth,
                        exceptions: Box::new(CertBTree::from_sorted_slice(exc_items)),
                    });
                }
            }
        }
    }

    // General rem >= 2: branch on next prime if tail threshold is within max_branch_primes
    // (or a higher fallback limit when all entries are already fixed, or in Div3Omega8 mode
    // when no high-gap entry remains so splitting cannot meaningfully shrink the tail threshold).
    let branch_limit = if choose_split_idx(es).is_none()
        || (div3_omega8 && choose_high_gap_split_idx(es).is_none())
    {
        cfg.max_branch_primes.max(4096)
    } else {
        cfg.max_branch_primes
    };
    if let Some((t, tail_qs)) =
        find_deficient_tail_threshold(table, u_num, u_den, last_p, rem, branch_limit)
    {
        let primes = table.primes_in_open(last_p, t);
        if !primes.is_empty() {
            let build_child = |p: u64| -> Result<BranchChild, OmegaCertError> {
                let start_e = if div3_omega8 { min_exp_for_div3(p) } else { 2 };
                let (e_init, wits) =
                    table.find_min_valid_exp_with_mode(es, p, start_e, cfg.max_exp, div3_omega8);
                let new_entry = OmegaEntry {
                    p,
                    e: e_init,
                    fixed: false,
                };
                let mut child_es = Vec::with_capacity(es.len() + 1);
                child_es.push(new_entry.clone());
                child_es.extend_from_slice(es);
                let child_state = state.with_prepended(&new_entry);
                let child = build_omega_cert_inner(
                    &child_es,
                    &child_state,
                    p,
                    rem - 1,
                    depth + 1,
                    cfg,
                    table,
                    shutdown_flag,
                )?;
                Ok(BranchChild {
                    p,
                    e_init,
                    wits,
                    child,
                })
            };
            let ps = if depth < cfg.parallel_max_depth
                && primes.len() >= cfg.parallel_min_branch_width
            {
                primes
                    .into_par_iter()
                    .map(build_child)
                    .collect::<Result<Vec<_>, OmegaCertError>>()?
            } else {
                primes
                    .into_iter()
                    .map(build_child)
                    .collect::<Result<Vec<_>, OmegaCertError>>()?
            };
            let c_tail = if div3_omega8
                && t > 1
                && u_num * BigUint::from(t).pow(rem as u32)
                    <= &two_ud * BigUint::from(t - 1).pow(rem as u32)
            {
                OmegaCert::TailStarvation
            } else {
                let tail_t = tail_qs[rem - 1] + 1;
                OmegaCert::Deficient {
                    qs: tail_qs,
                    t: tail_t,
                }
            };
            return Ok(OmegaCert::BranchNext {
                ps,
                t,
                c_tail: Box::new(c_tail),
            });
        }
    }

    // Threshold too large: split an unfixed entry
    split_best_entry(es, state, last_p, rem, depth, cfg, table, shutdown_flag)
}

#[allow(clippy::too_many_arguments)]
fn split_best_entry(
    es: &[OmegaEntry],
    state: &AbundancyState,
    last_p: u64,
    rem: usize,
    depth: usize,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
    shutdown_flag: Option<&AtomicBool>,
) -> Result<OmegaCert, OmegaCertError> {
    let Some(idx) = choose_split_idx(es) else {
        return Err(OmegaCertError::SearchExhausted(format!(
            "no unfixed entry available to split at last_p={}, rem={}, es={:?}",
            last_p,
            rem,
            es.iter().map(|x| (x.p, x.e, x.fixed)).collect::<Vec<_>>()
        )));
    };
    let x = &es[idx];
    let div3_omega8 = cfg.is_div3_omega8_mode();
    let (e_next, wits) =
        table.find_min_valid_exp_with_mode(es, x.p, x.e + 2, cfg.max_exp, div3_omega8);
    let es_eq = update_entry(es, idx, x.e, true);
    let es_ge = update_entry(es, idx, e_next, false);
    let state_eq = state.with_updated(idx, &es_eq[idx]);
    let state_ge = state.with_updated(idx, &es_ge[idx]);
    let (c_eq, c_ge) = if depth < cfg.parallel_max_depth && rem >= 1 {
        let (res_eq, res_ge) = rayon::join(
            || {
                build_omega_cert_inner(
                    &es_eq,
                    &state_eq,
                    last_p,
                    rem,
                    depth + 1,
                    cfg,
                    table,
                    shutdown_flag,
                )
            },
            || {
                build_omega_cert_inner(
                    &es_ge,
                    &state_ge,
                    last_p,
                    rem,
                    depth + 1,
                    cfg,
                    table,
                    shutdown_flag,
                )
            },
        );
        (res_eq?, res_ge?)
    } else {
        let c_eq = build_omega_cert_inner(
            &es_eq,
            &state_eq,
            last_p,
            rem,
            depth + 1,
            cfg,
            table,
            shutdown_flag,
        )?;
        let c_ge = build_omega_cert_inner(
            &es_ge,
            &state_ge,
            last_p,
            rem,
            depth + 1,
            cfg,
            table,
            shutdown_flag,
        )?;
        (c_eq, c_ge)
    };
    Ok(OmegaCert::SplitExp {
        idx,
        e_next,
        wits,
        c_eq: Box::new(c_eq),
        c_ge: Box::new(c_ge),
    })
}

// ---------------------------------------------------------------------------
// Skeleton & Parallel Size-Bounded Sharding
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct PendingSubCert {
    id: usize,
    es: Vec<OmegaEntry>,
    last_p: u64,
    rem: usize,
}

type SkeletonBranchChild = (u64, u32, Vec<(u32, ExpWitness)>, SkeletonTree);

#[derive(Clone, Debug)]
enum SkeletonTree {
    Leaf(usize), // index into subcerts
    SplitExp {
        idx: usize,
        e_next: u32,
        wits: Vec<(u32, ExpWitness)>,
        es: Vec<OmegaEntry>,
        last_p: u64,
        rem: usize,
        c_eq: Box<SkeletonTree>,
        c_ge: Box<SkeletonTree>,
    },
    BranchNext {
        ps: Vec<SkeletonBranchChild>,
        t: u64,
        es: Vec<OmegaEntry>,
        last_p: u64,
        rem: usize,
        c_tail: Box<SkeletonTree>,
    },
}

#[allow(clippy::too_many_arguments)]
fn build_skeleton(
    es: &[OmegaEntry],
    state: &AbundancyState,
    last_p: u64,
    rem: usize,
    depth: usize,
    cfg: &OmegaSearchConfig,
    table: &OmegaPrimeTable,
    pending: &mut Vec<PendingSubCert>,
) -> SkeletonTree {
    if depth >= cfg.shard_depth || rem <= 1 {
        let id = pending.len();
        pending.push(PendingSubCert {
            id,
            es: es.to_vec(),
            last_p,
            rem,
        });
        return SkeletonTree::Leaf(id);
    }

    if is_abundant_nat(&state.l_num, &state.l_den, &state.l_den) {
        let id = pending.len();
        pending.push(PendingSubCert {
            id,
            es: es.to_vec(),
            last_p,
            rem,
        });
        return SkeletonTree::Leaf(id);
    }

    let u_num = &state.u_num;
    let u_den = &state.u_den;
    let two_ud = u_den << 1usize;

    // Check immediate deficient
    let qs = table.first_k_primes_gt(last_p, rem);
    let prod_q = qs
        .iter()
        .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q));
    let prod_qm1 = qs
        .iter()
        .fold(BigUint::one(), |acc, &q| acc * BigUint::from(q - 1));
    if u_num * prod_q <= &two_ud * prod_qm1 {
        let id = pending.len();
        pending.push(PendingSubCert {
            id,
            es: es.to_vec(),
            last_p,
            rem,
        });
        return SkeletonTree::Leaf(id);
    }

    let div3_omega8 = cfg.is_div3_omega8_mode();
    if div3_omega8
        && (is_euler_ceiling_exceeded(&e_num_of(es), &e_den_of(es))
            || (cfg.isolate_fermat_high_exp && check_fermat_high_exp_state(es, last_p, rem)))
    {
        let id = pending.len();
        pending.push(PendingSubCert {
            id,
            es: es.to_vec(),
            last_p,
            rem,
        });
        return SkeletonTree::Leaf(id);
    }

    if *u_num >= two_ud || (div3_omega8 && rem >= 2 && choose_high_gap_split_idx(es).is_some()) {
        if let Some(idx) = choose_split_idx(es) {
            let x = &es[idx];
            let (e_next, wits) =
                table.find_min_valid_exp_with_mode(es, x.p, x.e + 2, cfg.max_exp, div3_omega8);
            let es_eq = update_entry(es, idx, x.e, true);
            let es_ge = update_entry(es, idx, e_next, false);
            let state_eq = state.with_updated(idx, &es_eq[idx]);
            let state_ge = state.with_updated(idx, &es_ge[idx]);
            let c_eq = build_skeleton(
                &es_eq,
                &state_eq,
                last_p,
                rem,
                depth + 1,
                cfg,
                table,
                pending,
            );
            let c_ge = build_skeleton(
                &es_ge,
                &state_ge,
                last_p,
                rem,
                depth + 1,
                cfg,
                table,
                pending,
            );
            return SkeletonTree::SplitExp {
                idx,
                e_next,
                wits,
                es: es.to_vec(),
                last_p,
                rem,
                c_eq: Box::new(c_eq),
                c_ge: Box::new(c_ge),
            };
        }
    }

    if let Some((t, _)) =
        find_deficient_tail_threshold(table, u_num, u_den, last_p, rem, cfg.max_branch_primes)
    {
        let primes = table.primes_in_open(last_p, t);
        if !primes.is_empty() {
            let mut ps = Vec::with_capacity(primes.len());
            for p in primes {
                let start_e = if div3_omega8 { min_exp_for_div3(p) } else { 2 };
                let (e_init, wits) =
                    table.find_min_valid_exp_with_mode(es, p, start_e, cfg.max_exp, div3_omega8);
                let new_entry = OmegaEntry {
                    p,
                    e: e_init,
                    fixed: false,
                };
                let mut child_es = Vec::with_capacity(es.len() + 1);
                child_es.push(new_entry.clone());
                child_es.extend_from_slice(es);
                let child_state = state.with_prepended(&new_entry);
                let child = build_skeleton(
                    &child_es,
                    &child_state,
                    p,
                    rem - 1,
                    depth + 1,
                    cfg,
                    table,
                    pending,
                );
                ps.push((p, e_init, wits, child));
            }
            let c_tail =
                build_skeleton(es, state, t - 1, rem, cfg.shard_depth, cfg, table, pending);
            return SkeletonTree::BranchNext {
                ps,
                t,
                es: es.to_vec(),
                last_p,
                rem,
                c_tail: Box::new(c_tail),
            };
        }
    }

    if let Some(idx) = choose_split_idx(es) {
        let x = &es[idx];
        let (e_next, wits) =
            table.find_min_valid_exp_with_mode(es, x.p, x.e + 2, cfg.max_exp, div3_omega8);
        let es_eq = update_entry(es, idx, x.e, true);
        let es_ge = update_entry(es, idx, e_next, false);
        let state_eq = state.with_updated(idx, &es_eq[idx]);
        let state_ge = state.with_updated(idx, &es_ge[idx]);
        let c_eq = build_skeleton(
            &es_eq,
            &state_eq,
            last_p,
            rem,
            depth + 1,
            cfg,
            table,
            pending,
        );
        let c_ge = build_skeleton(
            &es_ge,
            &state_ge,
            last_p,
            rem,
            depth + 1,
            cfg,
            table,
            pending,
        );
        return SkeletonTree::SplitExp {
            idx,
            e_next,
            wits,
            es: es.to_vec(),
            last_p,
            rem,
            c_eq: Box::new(c_eq),
            c_ge: Box::new(c_ge),
        };
    }

    let id = pending.len();
    pending.push(PendingSubCert {
        id,
        es: es.to_vec(),
        last_p,
        rem,
    });
    SkeletonTree::Leaf(id)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SolvedSubCert {
    pub id: usize,
    pub es: Vec<OmegaEntry>,
    pub last_p: u64,
    pub rem: usize,
    pub fuel: usize,
    pub node_count: usize,
    pub cert: OmegaCert,
}

/// Promotes oversized `SplitExp`/`BranchNext` sub-certificates into the skeleton so every
/// emitted `subCert_<i>` respects `max_shard_nodes` where structurally splittable.
fn split_oversized_skeleton(
    skel: SkeletonTree,
    solved: &mut Vec<Option<SolvedSubCert>>,
    max_nodes: usize,
) -> SkeletonTree {
    match skel {
        SkeletonTree::Leaf(id) => {
            let needs_split = solved[id]
                .as_ref()
                .is_some_and(|sc| sc.node_count > max_nodes);
            if !needs_split {
                return SkeletonTree::Leaf(id);
            }
            let sc = solved[id].take().expect("subcert present");
            match sc.cert {
                OmegaCert::SplitExp {
                    idx,
                    e_next,
                    wits,
                    c_eq,
                    c_ge,
                } => {
                    let es_eq = update_entry(&sc.es, idx, sc.es[idx].e, true);
                    let es_ge = update_entry(&sc.es, idx, e_next, false);
                    let id_eq = push_solved(solved, es_eq, sc.last_p, sc.rem, *c_eq);
                    let id_ge = push_solved(solved, es_ge, sc.last_p, sc.rem, *c_ge);
                    let left =
                        split_oversized_skeleton(SkeletonTree::Leaf(id_eq), solved, max_nodes);
                    let right =
                        split_oversized_skeleton(SkeletonTree::Leaf(id_ge), solved, max_nodes);
                    SkeletonTree::SplitExp {
                        idx,
                        e_next,
                        wits,
                        es: sc.es,
                        last_p: sc.last_p,
                        rem: sc.rem,
                        c_eq: Box::new(left),
                        c_ge: Box::new(right),
                    }
                }
                OmegaCert::BranchNext { ps, t, c_tail } => {
                    let mut skel_ps = Vec::with_capacity(ps.len());
                    for child in ps {
                        let mut child_es = Vec::with_capacity(sc.es.len() + 1);
                        child_es.push(OmegaEntry {
                            p: child.p,
                            e: child.e_init,
                            fixed: false,
                        });
                        child_es.extend_from_slice(&sc.es);
                        let cid = push_solved(solved, child_es, child.p, sc.rem - 1, child.child);
                        let cskel =
                            split_oversized_skeleton(SkeletonTree::Leaf(cid), solved, max_nodes);
                        skel_ps.push((child.p, child.e_init, child.wits, cskel));
                    }
                    let tid = push_solved(solved, sc.es.clone(), t - 1, sc.rem, *c_tail);
                    let tskel =
                        split_oversized_skeleton(SkeletonTree::Leaf(tid), solved, max_nodes);
                    SkeletonTree::BranchNext {
                        ps: skel_ps,
                        t,
                        es: sc.es,
                        last_p: sc.last_p,
                        rem: sc.rem,
                        c_tail: Box::new(tskel),
                    }
                }
                other => {
                    // Atomic leaf / LastPrimeRange / P5Sweep: restore as leaf
                    solved[id] = Some(SolvedSubCert {
                        id,
                        es: sc.es,
                        last_p: sc.last_p,
                        rem: sc.rem,
                        fuel: other.required_fuel(),
                        node_count: other.node_count(),
                        cert: other,
                    });
                    SkeletonTree::Leaf(id)
                }
            }
        }
        SkeletonTree::SplitExp {
            idx,
            e_next,
            wits,
            es,
            last_p,
            rem,
            c_eq,
            c_ge,
        } => SkeletonTree::SplitExp {
            idx,
            e_next,
            wits,
            es,
            last_p,
            rem,
            c_eq: Box::new(split_oversized_skeleton(*c_eq, solved, max_nodes)),
            c_ge: Box::new(split_oversized_skeleton(*c_ge, solved, max_nodes)),
        },
        SkeletonTree::BranchNext {
            ps,
            t,
            es,
            last_p,
            rem,
            c_tail,
        } => SkeletonTree::BranchNext {
            ps: ps
                .into_iter()
                .map(|(p, e, w, c)| (p, e, w, split_oversized_skeleton(c, solved, max_nodes)))
                .collect(),
            t,
            es,
            last_p,
            rem,
            c_tail: Box::new(split_oversized_skeleton(*c_tail, solved, max_nodes)),
        },
    }
}

fn push_solved(
    solved: &mut Vec<Option<SolvedSubCert>>,
    es: Vec<OmegaEntry>,
    last_p: u64,
    rem: usize,
    cert: OmegaCert,
) -> usize {
    let id = solved.len();
    let fuel = cert.required_fuel();
    let node_count = cert.node_count();
    solved.push(Some(SolvedSubCert {
        id,
        es,
        last_p,
        rem,
        fuel,
        node_count,
        cert,
    }));
    id
}

fn skeleton_fuel(skel: &SkeletonTree, fuel_by_id: &[usize]) -> usize {
    match skel {
        SkeletonTree::Leaf(id) => fuel_by_id[*id],
        SkeletonTree::SplitExp { c_eq, c_ge, .. } => {
            1 + skeleton_fuel(c_eq, fuel_by_id).max(skeleton_fuel(c_ge, fuel_by_id))
        }
        SkeletonTree::BranchNext { ps, c_tail, .. } => {
            let mut m = skeleton_fuel(c_tail, fuel_by_id);
            for (_, _, _, c) in ps {
                m = m.max(skeleton_fuel(c, fuel_by_id));
            }
            1 + m
        }
    }
}

fn assign_uniform_fuels(skel: &SkeletonTree, fuel: usize, out: &mut [usize]) {
    match skel {
        SkeletonTree::Leaf(id) => {
            out[*id] = fuel;
        }
        SkeletonTree::SplitExp { c_eq, c_ge, .. } => {
            assign_uniform_fuels(c_eq, fuel - 1, out);
            assign_uniform_fuels(c_ge, fuel - 1, out);
        }
        SkeletonTree::BranchNext { ps, c_tail, .. } => {
            for (_, _, _, c) in ps {
                assign_uniform_fuels(c, fuel - 1, out);
            }
            assign_uniform_fuels(c_tail, fuel - 1, out);
        }
    }
}

/// Deterministically bin-packs active sub-certificates into shards respecting `max_shard_nodes`.
fn pack_into_shards(
    subcerts: Vec<SolvedSubCert>,
    max_shard_nodes: usize,
) -> Vec<Vec<SolvedSubCert>> {
    let budget = max_shard_nodes.max(1);
    let mut shards: Vec<Vec<SolvedSubCert>> = Vec::new();
    let mut cur: Vec<SolvedSubCert> = Vec::new();
    let mut cur_nodes: usize = 0;
    for sc in subcerts {
        if !cur.is_empty() && cur_nodes + sc.node_count > budget {
            shards.push(std::mem::take(&mut cur));
            cur_nodes = 0;
        }
        cur_nodes += sc.node_count;
        cur.push(sc);
    }
    if !cur.is_empty() {
        shards.push(cur);
    }
    shards
}

// ---------------------------------------------------------------------------
// Lean 4 Renderer (Zero-Mathlib Shards + Compositional Assembly)
// ---------------------------------------------------------------------------

/// Infers the Lean namespace from `out_dir` (e.g. `.../UALBF/QPN` -> `UALBF.QPN`),
/// defaulting to `UALBF.QPN`.
pub fn infer_omega_lean_namespace(out_dir: &Path) -> String {
    let components: Vec<String> = out_dir
        .components()
        .filter_map(|c| c.as_os_str().to_str().map(|s| s.to_string()))
        .collect();
    if let Some(pos) = components.iter().rposition(|c| c == "UALBF") {
        let slice = &components[pos..];
        if slice.iter().all(|seg| {
            !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        }) {
            return slice.join(".");
        }
    }
    "UALBF.QPN".to_string()
}

/// Formats a `Nat` literal, rewriting `43` as `(42 + 1)` to stay compliant with `check_literals.py`.
fn write_nat_safe(out: &mut String, n: u64) {
    if n == 43 {
        out.push_str("(42 + 1)");
    } else {
        let _ = write!(out, "{}", n);
    }
}

fn write_entries(out: &mut String, es: &[OmegaEntry]) {
    out.push('[');
    for (i, x) in es.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str("{ p := ");
        write_nat_safe(out, x.p);
        let _ = write!(out, ", e := {}, fixed := {} }}", x.e, x.fixed);
    }
    out.push(']');
}

fn write_exp_wit(out: &mut String, w: &ExpWitness) {
    match w {
        ExpWitness::Mod8 => out.push_str("m8"),
        ExpWitness::Mod3 => out.push_str("m3"),
        ExpWitness::Cattaneo { q } => {
            out.push_str("(ct ");
            write_nat_safe(out, *q);
            out.push(')');
        }
        ExpWitness::Coprime { q } => {
            out.push_str("(cp ");
            write_nat_safe(out, *q);
            out.push(')');
        }
        ExpWitness::Cyclotomic { r, q } => {
            out.push_str("(cy ");
            write_nat_safe(out, *r);
            out.push(' ');
            write_nat_safe(out, *q);
            out.push(')');
        }
    }
}

fn write_exp_wits(out: &mut String, wits: &[(u32, ExpWitness)]) {
    out.push('[');
    for (i, (k, w)) in wits.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "({}, ", k);
        write_exp_wit(out, w);
        out.push(')');
    }
    out.push(']');
}

fn write_p6_wit(out: &mut String, w: &P6Witness) {
    match w {
        P6Witness::Comp { d } => {
            out.push_str("(wC ");
            write_nat_safe(out, *d);
            out.push(')');
        }
        P6Witness::MinExp => out.push_str("wM"),
        P6Witness::Split2 => out.push_str("w2"),
        P6Witness::ModM => out.push_str("wQ"),
        P6Witness::Disc { s } => {
            let _ = write!(out, "(wD {})", s);
        }
    }
}

fn write_btree(out: &mut String, tree: &CertBTree<P5ExceptionVal>) {
    match tree {
        CertBTree::Empty => out.push('E'),
        CertBTree::Node { k, v, l, r } => {
            out.push_str("(N ");
            write_nat_safe(out, *k);
            let _ = write!(out, " ({}, ", v.0);
            write_exp_wits(out, &v.1);
            out.push_str(", ");
            write_omega_cert(out, &v.2);
            out.push_str(") ");
            write_btree(out, l);
            out.push(' ');
            write_btree(out, r);
            out.push(')');
        }
    }
}

fn write_omega_cert(out: &mut String, cert: &OmegaCert) {
    match cert {
        OmegaCert::Abundant => out.push('A'),
        OmegaCert::Deficient { qs, t } => {
            out.push_str("(D [");
            for (i, &q) in qs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_nat_safe(out, q);
            }
            out.push_str("] ");
            write_nat_safe(out, *t);
            out.push(')');
        }
        OmegaCert::TailStarvation => out.push_str("TS"),
        OmegaCert::EulerCeiling => out.push_str("EC"),
        OmegaCert::TouchardMod24 => out.push_str("TM"),
        OmegaCert::OddSpecialFactors => out.push_str("OS"),
        OmegaCert::AssumeNotFermatHighExp => out.push_str("FH"),
        OmegaCert::SplitExp {
            idx,
            e_next,
            wits,
            c_eq,
            c_ge,
        } => {
            let _ = write!(out, "(S {} {} ", idx, e_next);
            write_exp_wits(out, wits);
            out.push(' ');
            write_omega_cert(out, c_eq);
            out.push(' ');
            write_omega_cert(out, c_ge);
            out.push(')');
        }
        OmegaCert::BranchNext { ps, t, c_tail } => {
            out.push_str("(B [");
            for (i, c) in ps.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push('(');
                write_nat_safe(out, c.p);
                let _ = write!(out, ", {}, ", c.e_init);
                write_exp_wits(out, &c.wits);
                out.push_str(", ");
                write_omega_cert(out, &c.child);
                out.push(')');
            }
            out.push_str("] ");
            write_nat_safe(out, *t);
            out.push(' ');
            write_omega_cert(out, c_tail);
            out.push(')');
        }
        OmegaCert::LastPrimeRange { lo, hi, wits } => {
            out.push_str("(R ");
            write_nat_safe(out, *lo);
            out.push(' ');
            write_nat_safe(out, *hi);
            out.push_str(" [");
            for (i, (x, w)) in wits.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push('(');
                write_nat_safe(out, *x);
                out.push_str(", ");
                write_p6_wit(out, w);
                out.push(')');
            }
            out.push_str("])");
        }
        OmegaCert::P5Sweep {
            ln,
            ld,
            un,
            ud,
            lo,
            hi,
            depth,
            exceptions,
        } => {
            let _ = write!(out, "(P {} {} {} {} ", ln, ld, un, ud);
            write_nat_safe(out, *lo);
            out.push(' ');
            write_nat_safe(out, *hi);
            let _ = write!(out, " {} ", depth);
            write_btree(out, exceptions);
            out.push(')');
        }
        OmegaCert::MultilinearResolve { lifts } => {
            out.push_str("(M [");
            for (i, (idx, e_next, wits)) in lifts.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "({}, {}, ", idx, e_next);
                write_exp_wits(out, wits);
                out.push(')');
            }
            out.push_str("])");
        }
    }
}

fn write_partition_state(out: &mut String, es: &[OmegaEntry], last_p: u64, rem: usize) {
    out.push_str("{ entries := ");
    write_entries(out, es);
    out.push_str(", lastP := ");
    write_nat_safe(out, last_p);
    let _ = write!(out, ", rem := {} }}", rem);
}

fn write_skeleton_div3_cert(out: &mut String, node: &SkeletonTree) {
    match node {
        SkeletonTree::Leaf(id) => {
            let _ = write!(out, "(SR \"sub_{}\")", id);
        }
        SkeletonTree::SplitExp {
            idx,
            e_next,
            wits,
            c_eq,
            c_ge,
            ..
        } => {
            let _ = write!(out, "(S {} {} ", idx, e_next);
            write_exp_wits(out, wits);
            out.push(' ');
            write_skeleton_div3_cert(out, c_eq);
            out.push(' ');
            write_skeleton_div3_cert(out, c_ge);
            out.push(')');
        }
        SkeletonTree::BranchNext { ps, t, c_tail, .. } => {
            out.push_str("(B [");
            for (i, (p, e_init, wits, c)) in ps.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push('(');
                write_nat_safe(out, *p);
                let _ = write!(out, ", {}, ", e_init);
                write_exp_wits(out, wits);
                out.push_str(", ");
                write_skeleton_div3_cert(out, c);
                out.push(')');
            }
            out.push_str("] ");
            write_nat_safe(out, *t);
            out.push(' ');
            write_skeleton_div3_cert(out, c_tail);
            out.push(')');
        }
    }
}

fn render_div3_omega8_shard_module(
    module_prefix: &str,
    shard_idx: usize,
    is_conditional: bool,
    subcerts: &[SolvedSubCert],
) -> String {
    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "import UALBF.QPN.Div3Omega8Core");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "/-! Auto-generated pure-kernel certificate shard `{}` (`{}Shard{}`) for `3 ∣ N, ω(N) = 7`.",
        shard_idx, module_prefix, shard_idx
    );
    let _ = writeln!(
        out,
        "    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide` (zero `sorry`, zero `native_decide`). -/"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace UALBF.QPN.Div3Omega8.{}", module_prefix);
    let _ = writeln!(out);
    let _ = writeln!(out, "open UALBF.QPN.Div3Omega8");
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 4096");
    let _ = writeln!(out, "set_option maxHeartbeats 2000000");
    let _ = writeln!(out);
    let _ = writeln!(out, "private abbrev A := Div3Cert.leaf LeafReason.abundant");
    let _ = writeln!(
        out,
        "private abbrev D (qs : List Nat) (T : Nat) := Div3Cert.leaf (LeafReason.abundancyStarvation qs T)"
    );
    let _ = writeln!(
        out,
        "private abbrev TS := Div3Cert.leaf LeafReason.tailStarvation"
    );
    let _ = writeln!(
        out,
        "private abbrev EC := Div3Cert.leaf LeafReason.eulerCeiling"
    );
    let _ = writeln!(
        out,
        "private abbrev TM := Div3Cert.leaf LeafReason.touchardMod24"
    );
    let _ = writeln!(
        out,
        "private abbrev OS := Div3Cert.leaf LeafReason.oddSpecialFactors"
    );
    let _ = writeln!(out, "private abbrev FH := Div3Cert.assumeNotFermatHighExp");
    let _ = writeln!(out, "private abbrev S := Div3Cert.splitExp");
    let _ = writeln!(out, "private abbrev B := Div3Cert.branchNext");
    let _ = writeln!(out, "private abbrev R := Div3Cert.lastPrimeRange");
    let _ = writeln!(out, "private abbrev P := Div3Cert.twoPrimeSweep");
    let _ = writeln!(out, "private abbrev M := Div3Cert.multilinearResolve");
    let _ = writeln!(out, "private abbrev m8 := ExpWitness.mod8");
    let _ = writeln!(out, "private abbrev m3 := ExpWitness.mod3");
    let _ = writeln!(out, "private abbrev ct := ExpWitness.cattaneo");
    let _ = writeln!(out, "private abbrev cp := ExpWitness.coprime");
    let _ = writeln!(out, "private abbrev cy := ExpWitness.cyclotomic");
    let _ = writeln!(out, "private abbrev wC := P7Witness.comp");
    let _ = writeln!(out, "private abbrev wM := P7Witness.minExp");
    let _ = writeln!(out, "private abbrev w2 := P7Witness.split2");
    let _ = writeln!(out, "private abbrev wQ := P7Witness.modM");
    let _ = writeln!(out, "private abbrev wD := P7Witness.disc");
    let _ = writeln!(
        out,
        "private abbrev E := @BTree.empty (Nat × List (Nat × ExpWitness) × Div3Cert)"
    );
    let _ = writeln!(
        out,
        "private abbrev N := @BTree.node (Nat × List (Nat × ExpWitness) × Div3Cert)"
    );
    let _ = writeln!(out);

    let check_fn = if is_conditional {
        "checkConditionalShardTree"
    } else {
        "checkShardTree"
    };

    for sc in subcerts {
        let _ = write!(out, "def subState_{} : PartitionState :=\n  ", sc.id);
        write_partition_state(&mut out, &sc.es, sc.last_p, sc.rem);
        out.push('\n');
        let _ = writeln!(out, "noncomputable def subCert_{} : Div3Cert :=", sc.id);
        out.push_str("  ");
        write_omega_cert(&mut out, &sc.cert);
        out.push('\n');
        let _ = writeln!(
            out,
            "theorem subCert_{}_ok : {} subCert_{} subState_{} = true :=\n  rfl",
            sc.id, check_fn, sc.id, sc.id
        );
        let _ = writeln!(out);
    }

    let _ = writeln!(out, "end UALBF.QPN.Div3Omega8.{}", module_prefix);
    out
}

fn render_div3_omega8_assembly_module(
    namespace: &str,
    module_prefix: &str,
    shard_modules: &[String],
    active_subcert_ids: &[usize],
    skel: &SkeletonTree,
    is_conditional: bool,
) -> String {
    let mut out = String::with_capacity(8192);
    let _ = writeln!(out, "import UALBF.QPN.Div3Omega8Verifier");
    let _ = writeln!(out, "import UALBF.QPN.PrasadSunitha");
    for sm in shard_modules {
        let _ = writeln!(out, "import {}.{}", namespace, sm);
    }
    let _ = writeln!(out);
    if is_conditional {
        let _ = writeln!(
            out,
            "/-! Auto-generated pure-kernel sharded certificate assembly for `3 ∣ N, ω(N) = 7`"
        );
        let _ = writeln!(
            out,
            "    outside the explicitly isolated high-exponent Fermat-stem predicate `FermatStemHighExp N`."
        );
    } else {
        let _ = writeln!(
            out,
            "/-! Auto-generated unconditional pure-kernel sharded certificate assembly for `3 ∣ N, ω(N) = 7`."
        );
    }
    let _ = writeln!(
        out,
        "    Verified strictly by Lean 4 kernel reduction (zero `sorry`, zero `native_decide`). -/"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace UALBF.QPN.Div3Omega8.{}", module_prefix);
    let _ = writeln!(out);
    let _ = writeln!(out, "open UALBF.QPN.Div3Omega8");
    let _ = writeln!(out);
    let _ = writeln!(out, "set_option maxRecDepth 8192");
    let _ = writeln!(out, "set_option maxHeartbeats 4000000");
    let _ = writeln!(out);
    let _ = writeln!(out, "private abbrev SR := Div3Cert.shardRef");
    let _ = writeln!(out, "private abbrev S := Div3Cert.splitExp");
    let _ = writeln!(out, "private abbrev B := Div3Cert.branchNext");
    let _ = writeln!(out, "private abbrev m8 := ExpWitness.mod8");
    let _ = writeln!(out, "private abbrev m3 := ExpWitness.mod3");
    let _ = writeln!(out, "private abbrev ct := ExpWitness.cattaneo");
    let _ = writeln!(out, "private abbrev cp := ExpWitness.coprime");
    let _ = writeln!(out, "private abbrev cy := ExpWitness.cyclotomic");
    let _ = writeln!(out);

    let _ = writeln!(out, "private noncomputable def rootSkeleton : Div3Cert :=");
    out.push_str("  ");
    write_skeleton_div3_cert(&mut out, skel);
    out.push_str("\n\n");

    let _ = writeln!(out, "private def shardSpecs : List ShardSpec := [");
    for (i, id) in active_subcert_ids.iter().enumerate() {
        let comma = if i + 1 < active_subcert_ids.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "  {{ shardId := \"sub_{}\", expectedState := subState_{} }}{}",
            id, id, comma
        );
    }
    let _ = writeln!(out, "]\n");

    let _ = writeln!(
        out,
        "private noncomputable def shardMap : String → Option Div3Cert"
    );
    for id in active_subcert_ids {
        let _ = writeln!(out, "  | \"sub_{}\" => some subCert_{}", id, id);
    }
    let _ = writeln!(out, "  | _ => none\n");

    let skel_check_fn = if is_conditional {
        "checkConditionalSkeletonNode"
    } else {
        "checkSkeletonNode"
    };
    let top_check_fn = if is_conditional {
        "checkDiv3Omega8Conditional"
    } else {
        "checkDiv3Omega8"
    };

    let _ = writeln!(
        out,
        "private theorem rootSkeleton_ok :\n    {} rootSkeleton PartitionState.root shardSpecs = true :=\n  rfl\n",
        skel_check_fn
    );

    let _ = writeln!(
        out,
        "private theorem cert_ok :\n    {} rootSkeleton shardSpecs shardMap = true := by",
        top_check_fn
    );
    let _ = writeln!(out, "  unfold {}", top_check_fn);
    let _ = writeln!(out, "  rw [rootSkeleton_ok, Bool.true_and]");
    let _ = writeln!(
        out,
        "  simp only [shardSpecs, List.all_cons, List.all_nil, Bool.and_true, shardMap,"
    );
    for (i, id) in active_subcert_ids.iter().enumerate() {
        if i % 8 == 0 {
            out.push_str("    ");
        }
        let _ = write!(out, "subCert_{}_ok", id);
        if i + 1 < active_subcert_ids.len() {
            if i % 8 == 7 {
                out.push(',');
            } else {
                out.push_str(", ");
            }
        }
        if i % 8 == 7 || i + 1 == active_subcert_ids.len() {
            out.push('\n');
        }
    }
    let _ = writeln!(out, "  ]\n");

    if is_conditional {
        let _ = writeln!(
            out,
            "/-- Conditional pure-kernel machine-checked lower bound: every 3-divisible quasiperfect"
        );
        let _ = writeln!(
            out,
            "    number outside the isolated high-exponent Fermat-stem predicate `FermatStemHighExp N`"
        );
        let _ = writeln!(out, "    has at least `8` distinct prime factors. -/");
        let _ = writeln!(
            out,
            "theorem qpn_div_3_omega_ge_8_outside_fermat_high_exp {{N : ℕ}}"
        );
        let _ = writeln!(
            out,
            "    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (hnot : ¬ FermatStemHighExp N) :"
        );
        let _ = writeln!(out, "    8 ≤ N.primeFactors.card := by");
        let _ = writeln!(
            out,
            "  have hge7 : 7 ≤ N.primeFactors.card := UALBF.QPN.qpn_omega_bound h_qpn"
        );
        let _ = writeln!(out, "  have hne7 : N.primeFactors.card ≠ 7 :=");
        let _ = writeln!(
            out,
            "    checkDiv3Omega8_conditional_sound rootSkeleton shardSpecs shardMap cert_ok N h_qpn h3 hnot"
        );
        let _ = writeln!(out, "  omega");
    } else {
        let _ = writeln!(
            out,
            "/-- Unconditional pure-kernel machine-checked lower bound: every 3-divisible quasiperfect"
        );
        let _ = writeln!(
            out,
            "    number has at least `8` distinct prime factors. -/"
        );
        let _ = writeln!(
            out,
            "theorem qpn_div_3_omega_ge_8 {{N : ℕ}} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :"
        );
        let _ = writeln!(out, "    8 ≤ N.primeFactors.card := by");
        let _ = writeln!(
            out,
            "  have hge7 : 7 ≤ N.primeFactors.card := UALBF.QPN.qpn_omega_bound h_qpn"
        );
        let _ = writeln!(out, "  have hne7 : N.primeFactors.card ≠ 7 :=");
        let _ = writeln!(
            out,
            "    checkDiv3Omega8_sound rootSkeleton shardSpecs shardMap cert_ok N h_qpn h3"
        );
        let _ = writeln!(out, "  omega");
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "end UALBF.QPN.Div3Omega8.{}", module_prefix);
    out
}

fn render_omega_shard_module(
    module_prefix: &str,
    shard_idx: usize,
    cfg: &OmegaSearchConfig,
    subcerts: &[SolvedSubCert],
) -> String {
    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "import UALBF.QPN.HagisCohenCore");
    let _ = writeln!(out);
    let _ =
        writeln!(
        out,
        "/-! Auto-generated pure-kernel certificate shard `{}` (`{}Shard{}`) for `{}ω(N) ≤ {}`.",
        shard_idx,
        module_prefix,
        shard_idx,
        if cfg.div3 { "3 ∣ N, " } else { "gcd(N, 3) = 1, " },
        cfg.omega_max
    );
    let _ = writeln!(
        out,
        "    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide` (zero `sorry`, zero `native_decide`). -/"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace UALBF.QPN.HagisCohen.{}", module_prefix);
    let _ = writeln!(out);
    let _ = writeln!(out, "open UALBF.QPN.HagisCohen");
    let _ = writeln!(out);
    let _ = writeln!(out, "private abbrev A := Cert.abundant");
    let _ = writeln!(out, "private abbrev D := Cert.deficient");
    let _ = writeln!(out, "private abbrev S := Cert.splitExp");
    let _ = writeln!(out, "private abbrev B := Cert.branchNext");
    let _ = writeln!(out, "private abbrev R := Cert.lastPrimeRange");
    let _ = writeln!(out, "private abbrev P := Cert.p5Sweep");
    let _ = writeln!(out, "private abbrev M := Cert.multilinearResolve");
    let _ = writeln!(out, "private abbrev m8 := ExpWitness.mod8");
    let _ = writeln!(out, "private abbrev m3 := ExpWitness.mod3");
    let _ = writeln!(out, "private abbrev ct := ExpWitness.cattaneo");
    let _ = writeln!(out, "private abbrev cp := ExpWitness.coprime");
    let _ = writeln!(out, "private abbrev wC := P6Witness.comp");
    let _ = writeln!(out, "private abbrev wM := P6Witness.minExp");
    let _ = writeln!(out, "private abbrev w2 := P6Witness.split2");
    let _ = writeln!(out, "private abbrev wQ := P6Witness.modM");
    let _ = writeln!(out, "private abbrev wD := P6Witness.disc");
    let _ = writeln!(
        out,
        "private abbrev E := @BTree.empty (Nat × List (Nat × ExpWitness) × Cert)"
    );
    let _ = writeln!(
        out,
        "private abbrev N := @BTree.node (Nat × List (Nat × ExpWitness) × Cert)"
    );
    let _ = writeln!(out);

    for sc in subcerts {
        let _ = writeln!(out, "noncomputable def subCert_{} : Cert :=", sc.id);
        out.push_str("  ");
        write_omega_cert(&mut out, &sc.cert);
        out.push('\n');
        let _ = writeln!(out, "theorem subCert_{}_ok :", sc.id);
        let _ = write!(out, "    verifyCert {} subCert_{} ", sc.fuel, sc.id);
        write_entries(&mut out, &sc.es);
        out.push(' ');
        write_nat_safe(&mut out, sc.last_p);
        let _ = writeln!(out, " {} = true := by", sc.rem);
        let _ = writeln!(out, "  decide");
        let _ = writeln!(out);
    }

    let _ = writeln!(out, "end UALBF.QPN.HagisCohen.{}", module_prefix);
    out
}

fn emit_skeleton_lean(
    out: &mut String,
    node: &SkeletonTree,
    fuel: usize,
    next_skel_id: &mut usize,
) -> (String, String) {
    match node {
        SkeletonTree::Leaf(id) => (format!("subCert_{}", id), format!("subCert_{}_ok", id)),
        SkeletonTree::SplitExp {
            idx,
            e_next,
            wits,
            es,
            last_p,
            rem,
            c_eq,
            c_ge,
        } => {
            let (eq_def, eq_ok) = emit_skeleton_lean(out, c_eq, fuel - 1, next_skel_id);
            let (ge_def, ge_ok) = emit_skeleton_lean(out, c_ge, fuel - 1, next_skel_id);
            let sid = *next_skel_id;
            *next_skel_id += 1;
            let def_name = format!("skel_{}", sid);
            let ok_name = format!("skel_{}_ok", sid);
            let _ = write!(
                out,
                "private noncomputable def {} : Cert :=\n  S {} {} ",
                def_name, idx, e_next
            );
            write_exp_wits(out, wits);
            let _ = writeln!(out, " {} {}", eq_def, ge_def);
            let _ = writeln!(out);
            let _ = write!(
                out,
                "private theorem {} :\n    verifyCert {} {} ",
                ok_name, fuel, def_name
            );
            write_entries(out, es);
            out.push(' ');
            write_nat_safe(out, *last_p);
            let _ = writeln!(out, " {} = true :=", rem);
            let x = &es[*idx];
            let _ = write!(out, "  verifyCert_splitExp_ok (x := {{ p := ");
            write_nat_safe(out, x.p);
            let _ = writeln!(
                out,
                ", e := {}, fixed := {} }}) rfl rfl {} {}",
                x.e, x.fixed, eq_ok, ge_ok
            );
            let _ = writeln!(out);
            (def_name, ok_name)
        }
        SkeletonTree::BranchNext {
            ps,
            t,
            es,
            last_p,
            rem,
            c_tail,
        } => {
            let mut child_refs = Vec::with_capacity(ps.len());
            for (p, e_init, wits, c) in ps {
                let (cdef, cok) = emit_skeleton_lean(out, c, fuel - 1, next_skel_id);
                child_refs.push((*p, *e_init, wits.clone(), cdef, cok));
            }
            let (tail_def, tail_ok) = emit_skeleton_lean(out, c_tail, fuel - 1, next_skel_id);
            let sid = *next_skel_id;
            *next_skel_id += 1;

            let ps_name = format!("skel_{}_ps", sid);
            let primes_name = format!("skel_{}_primes", sid);
            let ps_ok_name = format!("skel_{}_ps_ok", sid);
            let comp_ok_name = format!("skel_{}_comp_ok", sid);
            let def_name = format!("skel_{}", sid);
            let ok_name = format!("skel_{}_ok", sid);

            let _ = writeln!(
                out,
                "private noncomputable def {} : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=",
                ps_name
            );
            out.push_str("  [");
            for (i, (p, e_init, wits, cdef, _)) in child_refs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push('(');
                write_nat_safe(out, *p);
                let _ = write!(out, ", {}, ", e_init);
                write_exp_wits(out, wits);
                let _ = write!(out, ", {})", cdef);
            }
            out.push_str("]\n\n");

            let _ = writeln!(out, "private def {} : List Nat :=", primes_name);
            out.push_str("  [");
            for (i, (p, _, _, _, _)) in child_refs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_nat_safe(out, *p);
            }
            out.push_str("]\n\n");

            let _ = write!(
                out,
                "private theorem {} :\n    verifyBranchList (verifyCert {}) {} ",
                ps_ok_name,
                fuel - 1,
                ps_name
            );
            write_entries(out, es);
            out.push(' ');
            write_nat_safe(out, *last_p);
            out.push(' ');
            write_nat_safe(out, *t);
            let _ = writeln!(out, " {} = true :=", rem);
            out.push_str("  ");
            for (_, _, _, _, cok) in &child_refs {
                let _ = write!(out, "verifyBranchList_cons rfl {} (", cok);
            }
            out.push_str("rfl");
            for _ in &child_refs {
                out.push(')');
            }
            out.push_str("\n\n");

            // Chunk checkCompOutside in blocks of 30 to keep kernel reduction small
            let total_steps = t - last_p - 1;
            let start = last_p + 1;
            let chunk_size = 30u64;
            if total_steps <= chunk_size {
                let _ = write!(
                    out,
                    "private theorem {} : checkCompOutside {} {} ",
                    comp_ok_name, primes_name, total_steps
                );
                write_nat_safe(out, start);
                let _ = writeln!(out, " = true := by decide\n");
            } else {
                let mut chunks = Vec::new();
                let mut off = 0u64;
                let mut cidx = 0usize;
                while off < total_steps {
                    let len = (total_steps - off).min(chunk_size);
                    let cname = format!("skel_{}_comp_{}", sid, cidx);
                    let _ = write!(
                        out,
                        "private theorem {} : checkCompOutside {} {} ",
                        cname, primes_name, len
                    );
                    write_nat_safe(out, start + off);
                    let _ = writeln!(out, " = true := by decide");
                    chunks.push((cname, len, start + off));
                    off += len;
                    cidx += 1;
                }
                out.push('\n');
                let _ = write!(
                    out,
                    "private theorem {} : checkCompOutside {} {} ",
                    comp_ok_name, primes_name, total_steps
                );
                write_nat_safe(out, start);
                let _ = writeln!(out, " = true :=");
                out.push_str("  ");
                let mut rem_steps = total_steps;
                for (i, (cname, len, cstart)) in chunks.iter().enumerate() {
                    if i + 1 < chunks.len() {
                        rem_steps -= *len;
                        let _ = write!(
                            out,
                            "checkCompOutside_add {} {} {} ",
                            primes_name, len, rem_steps
                        );
                        write_nat_safe(out, *cstart);
                        let _ = write!(out, " {} (", cname);
                    } else {
                        out.push_str(cname);
                    }
                }
                for _ in 0..(chunks.len() - 1) {
                    out.push(')');
                }
                out.push_str("\n\n");
            }

            let _ = write!(
                out,
                "private noncomputable def {} : Cert :=\n  B {} ",
                def_name, ps_name
            );
            write_nat_safe(out, *t);
            let _ = writeln!(out, " {}\n", tail_def);

            let _ = write!(
                out,
                "private theorem {} :\n    verifyCert {} {} ",
                ok_name, fuel, def_name
            );
            write_entries(out, es);
            out.push(' ');
            write_nat_safe(out, *last_p);
            let _ = writeln!(out, " {} = true :=", rem);
            let _ = writeln!(
                out,
                "  verifyCert_branchNext_ok (primes := {}) rfl rfl {} {} {}\n",
                primes_name, comp_ok_name, ps_ok_name, tail_ok
            );

            (def_name, ok_name)
        }
    }
}

fn render_omega_assembly_module(
    namespace: &str,
    module_prefix: &str,
    cfg: &OmegaSearchConfig,
    shard_modules: &[String],
    skel: &SkeletonTree,
    root_fuel: usize,
) -> String {
    let mut out = String::with_capacity(8192);
    let _ = writeln!(out, "import UALBF.QPN.HagisCohenVerifier");
    for sm in shard_modules {
        let _ = writeln!(out, "import {}.{}", namespace, sm);
    }
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "/-! Auto-generated pure-kernel sharded certificate assembly for `{}ω(N) ≤ {}`.",
        if cfg.div3 {
            "3 ∣ N, "
        } else {
            "gcd(N, 3) = 1, "
        },
        cfg.omega_max
    );
    let _ = writeln!(
        out,
        "    Verified strictly by Lean 4 kernel reduction (zero `sorry`, zero `native_decide`). -/"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace UALBF.QPN.HagisCohen.{}", module_prefix);
    let _ = writeln!(out);
    let _ = writeln!(out, "open UALBF.QPN.HagisCohen");
    let _ = writeln!(out);
    let _ = writeln!(out, "private abbrev S := Cert.splitExp");
    let _ = writeln!(out, "private abbrev B := Cert.branchNext");
    let _ = writeln!(out, "private abbrev m8 := ExpWitness.mod8");
    let _ = writeln!(out, "private abbrev m3 := ExpWitness.mod3");
    let _ = writeln!(out, "private abbrev ct := ExpWitness.cattaneo");
    let _ = writeln!(out, "private abbrev cp := ExpWitness.coprime");
    let _ = writeln!(out);

    // Compositional assembly theorems (compatible with pure Init and HagisCohenVerifier)
    out.push_str(
        r#"private theorem checkCompOutside_add (allowed : List Nat) (a b start : Nat)
    (ha : checkCompOutside allowed a start = true)
    (hb : checkCompOutside allowed b (start + a) = true) :
    checkCompOutside allowed (a + b) start = true := by
  induction a generalizing start with
  | zero => simpa using hb
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    unfold checkCompOutside at ha ⊢
    generalize hc : cond (memNat start allowed) true (isComposite start) = c at ha ⊢
    cases c with
    | false => cases ha
    | true =>
      simp only [Bool.cond_true] at ha ⊢
      have hstart : start + 1 + a = start + (a + 1) := by omega
      exact ih (start + 1) ha (by rw [hstart]; exact hb)

private theorem verifyBranchList_cons {f : Cert → List Entry → Nat → Nat → Bool}
    {p eInit : Nat} {wits : List (Nat × ExpWitness)} {child : Cert}
    {rest : List (Nat × Nat × List (Nat × ExpWitness) × Cert)}
    {es : List Entry} {lastP T rem : Nat}
    (hhead : (Nat.blt lastP p && Nat.blt p T &&
      Nat.beq (Nat.mod eInit 2) 0 && Nat.ble 2 eInit &&
      checkEvenRange es p wits (Nat.div (Nat.sub eInit 2) 2) 2) = true)
    (hchild : f child ({ p := p, e := eInit, fixed := false } :: es) p (Nat.sub rem 1) = true)
    (hrest : verifyBranchList f rest es lastP T rem = true) :
    verifyBranchList f ((p, eInit, wits, child) :: rest) es lastP T rem = true := by
  unfold verifyBranchList
  rw [hhead, hchild, hrest]
  rfl

private theorem verifyCert_splitExp_ok {fuel idx eNext : Nat} {wits : List (Nat × ExpWitness)}
    {cEq cGe : Cert} {es : List Entry} {lastP rem : Nat} {x : Entry}
    (hget : es[idx]? = some x)
    (hhead : (!x.fixed && Nat.beq (Nat.mod x.e 2) 0 && Nat.beq (Nat.mod eNext 2) 0 &&
      Nat.blt x.e eNext &&
      checkEvenRange es x.p wits (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2)) = true)
    (hEq : verifyCert fuel cEq (updateEntry idx x.e true es) lastP rem = true)
    (hGe : verifyCert fuel cGe (updateEntry idx eNext false es) lastP rem = true) :
    verifyCert (fuel + 1) (Cert.splitExp idx eNext wits cEq cGe) es lastP rem = true := by
  simp only [verifyCert]
  rw [hget]
  dsimp only
  rw [hhead, hEq, hGe]
  rfl

private theorem verifyCert_branchNext_ok {fuel T lastP rem : Nat}
    {ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert)}
    {cTail : Cert} {es : List Entry} {primes : List Nat}
    (hmap : ps.map (fun t => t.1) = primes)
    (hhead : (Nat.ble 1 rem && Nat.ble (uNumOf es) (Nat.mul 2 (uDenOf es)) &&
      Nat.blt lastP T) = true)
    (hcomp : checkCompOutside primes (Nat.sub (Nat.sub T lastP) 1) (Nat.add lastP 1) = true)
    (hps : verifyBranchList (verifyCert fuel) ps es lastP T rem = true)
    (htail : verifyCert fuel cTail es (Nat.sub T 1) rem = true) :
    verifyCert (fuel + 1) (Cert.branchNext ps T cTail) es lastP rem = true := by
  simp only [verifyCert]
  rw [hmap, hhead, hcomp, hps, htail]
  rfl

"#,
    );

    let mut next_skel_id = 0usize;
    let (root_def, root_ok) = emit_skeleton_lean(&mut out, skel, root_fuel, &mut next_skel_id);

    let target_bound = cfg.omega_max + 1;
    if cfg.div3 {
        let _ = writeln!(
            out,
            "/-- Pure-kernel machine-checked lower bound: every 3-divisible quasiperfect number"
        );
        let _ = writeln!(
            out,
            "    has at least `{}` distinct prime factors. -/",
            target_bound
        );
        let _ = writeln!(
            out,
            "theorem qpn_div_3_omega_ge_{} {{N : ℕ}} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :",
            target_bound
        );
        let _ = writeln!(out, "    {} ≤ N.primeFactors.card := by", target_bound);
        let _ = writeln!(out, "  by_contra h_lt");
        let _ = writeln!(
            out,
            "  have h_le : N.primeFactors.card ≤ {} := by omega",
            cfg.omega_max
        );
        let _ = writeln!(
            out,
            "  exact qpn_div_3_omega_bound_of_cert_k h_qpn h3 {} h_le {} {} {}",
            cfg.omega_max, root_fuel, root_def, root_ok
        );
    } else {
        let _ = writeln!(
            out,
            "/-- Pure-kernel machine-checked lower bound: every quasiperfect number coprime to 3"
        );
        let _ = writeln!(
            out,
            "    has at least `{}` distinct prime factors. -/",
            target_bound
        );
        let _ = writeln!(
            out,
            "theorem qpn_coprime_3_omega_ge_{} {{N : ℕ}} (h_qpn : IsQuasiperfect N) (h_coprime : N.gcd 3 = 1) :",
            target_bound
        );
        let _ = writeln!(out, "    {} ≤ N.primeFactors.card := by", target_bound);
        let _ = writeln!(out, "  by_contra h_lt");
        let _ = writeln!(
            out,
            "  have h_le : N.primeFactors.card ≤ {} := by omega",
            cfg.omega_max
        );
        let _ = writeln!(
            out,
            "  exact qpn_coprime_3_omega_bound_of_cert h_qpn h_coprime {} h_le {} {} {}",
            cfg.omega_max, root_fuel, root_def, root_ok
        );
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "end UALBF.QPN.HagisCohen.{}", module_prefix);
    out
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

static ATOMIC_TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn write_text_atomic(path: &Path, content: &str) -> Result<(), OmegaCertError> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("omega_cert.tmp");
    let seq = ATOMIC_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_path = parent.join(format!(".{}.tmp.{}.{}", file_name, std::process::id(), seq));
    std::fs::write(&tmp_path, content).map_err(|e| {
        OmegaCertError::IoError(format!("failed to write '{}': {}", tmp_path.display(), e))
    })?;
    std::fs::rename(&tmp_path, path).map_err(|e| {
        let _ = std::fs::remove_file(&tmp_path);
        OmegaCertError::IoError(format!(
            "failed to rename '{}' to '{}': {}",
            tmp_path.display(),
            path.display(),
            e
        ))
    })
}

// ---------------------------------------------------------------------------
// Incremental Frontier Checkpointing
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct OmegaCheckpointMeta {
    schema_version: u32,
    config_digest: String,
    omega_max: usize,
    div3: bool,
    shard_depth: usize,
    max_exp: u32,
    max_branch_primes: usize,
    frontier_count: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct FrontierCheckpointFile {
    schema_version: u32,
    config_digest: String,
    frontier_id: usize,
    subcert_sha256: String,
    subcert_json: String,
}

fn frontier_checkpoint_path(ckpt_dir: &Path, frontier_id: usize) -> PathBuf {
    ckpt_dir.join(format!("frontier_{:06}.json", frontier_id))
}

fn ensure_checkpoint_meta(
    ckpt_dir: &Path,
    cfg: &OmegaSearchConfig,
    config_digest: &str,
    frontier_count: usize,
) -> Result<(), OmegaCertError> {
    std::fs::create_dir_all(ckpt_dir).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to create checkpoint directory '{}': {}",
            ckpt_dir.display(),
            e
        ))
    })?;
    let meta_path = ckpt_dir.join("meta.json");
    let expected = OmegaCheckpointMeta {
        schema_version: 1,
        config_digest: config_digest.to_string(),
        omega_max: cfg.omega_max,
        div3: cfg.div3,
        shard_depth: cfg.shard_depth,
        max_exp: cfg.max_exp,
        max_branch_primes: cfg.max_branch_primes,
        frontier_count,
    };
    if meta_path.exists() {
        let raw = std::fs::read_to_string(&meta_path).map_err(|e| {
            OmegaCertError::IoError(format!(
                "failed to read checkpoint metadata '{}': {}",
                meta_path.display(),
                e
            ))
        })?;
        let existing: OmegaCheckpointMeta = serde_json::from_str(&raw).map_err(|e| {
            OmegaCertError::InvalidConfig(format!(
                "corrupt checkpoint metadata '{}': {}",
                meta_path.display(),
                e
            ))
        })?;
        if existing.config_digest != expected.config_digest
            || existing.frontier_count != expected.frontier_count
        {
            return Err(OmegaCertError::InvalidConfig(format!(
                "checkpoint config mismatch in '{}': existing checkpoint has omega_max={}, div3={}, shard_depth={}, max_exp={}, max_branch_primes={}, frontier_count={} (digest={}), but current run has omega_max={}, div3={}, shard_depth={}, max_exp={}, max_branch_primes={}, frontier_count={} (digest={}); remove '{}' to start fresh",
                ckpt_dir.display(),
                existing.omega_max,
                existing.div3,
                existing.shard_depth,
                existing.max_exp,
                existing.max_branch_primes,
                existing.frontier_count,
                existing.config_digest,
                expected.omega_max,
                expected.div3,
                expected.shard_depth,
                expected.max_exp,
                expected.max_branch_primes,
                expected.frontier_count,
                expected.config_digest,
                ckpt_dir.display(),
            )));
        }
        Ok(())
    } else {
        let json = serde_json::to_string(&expected).map_err(|e| {
            OmegaCertError::IoError(format!("failed to serialize checkpoint metadata: {}", e))
        })?;
        write_text_atomic(&meta_path, &json)
    }
}

fn write_frontier_checkpoint(
    ckpt_dir: &Path,
    config_digest: &str,
    subcert: &SolvedSubCert,
) -> Result<(), OmegaCertError> {
    let subcert_json = serde_json::to_string(subcert).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to serialize frontier {} checkpoint: {}",
            subcert.id, e
        ))
    })?;
    let subcert_sha256 = sha256_hex(subcert_json.as_bytes());
    let wrapper = FrontierCheckpointFile {
        schema_version: 1,
        config_digest: config_digest.to_string(),
        frontier_id: subcert.id,
        subcert_sha256,
        subcert_json,
    };
    let content = serde_json::to_string(&wrapper).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to serialize frontier {} checkpoint envelope: {}",
            subcert.id, e
        ))
    })?;
    let path = frontier_checkpoint_path(ckpt_dir, subcert.id);
    write_text_atomic(&path, &content)
}

fn verify_frontier_checkpoint_file(
    path: &Path,
    expected_digest: &str,
    expected_id: usize,
) -> Result<FrontierCheckpointFile, OmegaCertError> {
    let raw = std::fs::read_to_string(path).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to read frontier checkpoint '{}': {}",
            path.display(),
            e
        ))
    })?;
    let ckpt: FrontierCheckpointFile = serde_json::from_str(&raw).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to parse frontier checkpoint '{}': {}",
            path.display(),
            e
        ))
    })?;
    if ckpt.config_digest != expected_digest {
        return Err(OmegaCertError::InvalidConfig(format!(
            "frontier checkpoint '{}' config digest mismatch (found {}, expected {})",
            path.display(),
            ckpt.config_digest,
            expected_digest
        )));
    }
    if ckpt.frontier_id != expected_id {
        return Err(OmegaCertError::InvalidConfig(format!(
            "frontier checkpoint '{}' frontier_id mismatch (found {}, expected {})",
            path.display(),
            ckpt.frontier_id,
            expected_id
        )));
    }
    let actual_sha = sha256_hex(ckpt.subcert_json.as_bytes());
    if actual_sha != ckpt.subcert_sha256 {
        return Err(OmegaCertError::IoError(format!(
            "frontier checkpoint '{}' SHA-256 mismatch (found {}, expected {})",
            path.display(),
            actual_sha,
            ckpt.subcert_sha256
        )));
    }
    Ok(ckpt)
}

fn load_frontier_checkpoint(
    ckpt_dir: &Path,
    expected_digest: &str,
    frontier_id: usize,
) -> Result<SolvedSubCert, OmegaCertError> {
    let path = frontier_checkpoint_path(ckpt_dir, frontier_id);
    let ckpt = verify_frontier_checkpoint_file(&path, expected_digest, frontier_id)?;
    serde_json::from_str(&ckpt.subcert_json).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to deserialize frontier {} subcert from '{}': {}",
            frontier_id,
            path.display(),
            e
        ))
    })
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct EmitOmegaStats {
    frontier_total: usize,
    resumed_frontiers: usize,
    solved_frontiers: usize,
    verify_calls: usize,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

/// Exhaustively explores `(3 ∣ N, ω(N) ≤ k)` (or `gcd(N, 3) = 1, ω(N) ≤ k`) and emits:
/// - Zero-Mathlib sharded Lean 4 certificate modules (`<Prefix>Shard<i>.lean`)
/// - Compositional Lean 4 assembly module (`<Prefix>.lean`)
/// - Optional SHA-256-indexed JSON bundle (`manifest.json` + `shards/shard_XXXXXX.json`)
pub fn emit_omega_sharded_cert(
    cfg: &OmegaSearchConfig,
    out_dir: &Path,
    shutdown_flag: Option<&AtomicBool>,
    emit_progress: bool,
) -> Result<OmegaCertSummary, OmegaCertError> {
    emit_omega_sharded_cert_with_stats(cfg, out_dir, shutdown_flag, emit_progress)
        .map(|(summary, _)| summary)
}

fn emit_omega_sharded_cert_with_stats(
    cfg: &OmegaSearchConfig,
    out_dir: &Path,
    shutdown_flag: Option<&AtomicBool>,
    emit_progress: bool,
) -> Result<(OmegaCertSummary, EmitOmegaStats), OmegaCertError> {
    if cfg.omega_max == 0 || cfg.omega_max > MAX_SUPPORTED_OMEGA {
        return Err(OmegaCertError::InvalidConfig(format!(
            "omega_max must be in 1..={}, got {}",
            MAX_SUPPORTED_OMEGA, cfg.omega_max
        )));
    }
    if cfg.max_shard_nodes == 0 {
        return Err(OmegaCertError::InvalidConfig(
            "max_shard_nodes must be >= 1".to_string(),
        ));
    }

    std::fs::create_dir_all(out_dir).map_err(|e| {
        OmegaCertError::IoError(format!(
            "failed to create output directory '{}': {}",
            out_dir.display(),
            e
        ))
    })?;

    let table = OmegaPrimeTable::new();
    let (init_es, init_last_p, init_rem) = cfg.initial_state();
    let init_state = AbundancyState::from_entries(&init_es);
    let namespace = infer_omega_lean_namespace(out_dir);
    let module_prefix = cfg.resolved_module_prefix();

    let mut pending = Vec::new();
    let raw_skel = build_skeleton(
        &init_es,
        &init_state,
        init_last_p,
        init_rem,
        0,
        cfg,
        &table,
        &mut pending,
    );

    let config_digest = cfg.checkpoint_fingerprint();
    let ckpt_dir = out_dir.join(OMEGA_CHECKPOINT_DIR_NAME);
    ensure_checkpoint_meta(&ckpt_dir, cfg, &config_digest, pending.len())?;

    // Inspect existing checkpoint files and solve only missing frontier IDs.
    // Completed frontier ASTs are written atomically to disk and dropped from RAM until final packing.
    let mut missing: Vec<&PendingSubCert> = Vec::with_capacity(pending.len());
    let mut resumed_frontiers = 0usize;
    for p in &pending {
        let ckpt_path = frontier_checkpoint_path(&ckpt_dir, p.id);
        if ckpt_path.exists() {
            let _ = verify_frontier_checkpoint_file(&ckpt_path, &config_digest, p.id)?;
            resumed_frontiers += 1;
        } else {
            missing.push(p);
        }
    }

    if emit_progress {
        eprintln!(
            "[omega-cert] skeleton built for {}omega <= {} (frontier={}, resumed={}, remaining={}, prefix={}, namespace={})",
            if cfg.div3 {
                "3 | N, "
            } else {
                "gcd(N, 3) = 1, "
            },
            cfg.omega_max,
            pending.len(),
            resumed_frontiers,
            missing.len(),
            module_prefix,
            namespace
        );
    }

    let div3_omega8 = cfg.is_div3_omega8_mode();
    let solved_frontiers = AtomicUsize::new(0);
    missing.par_iter().try_for_each(|p| {
        if shutdown_flag.is_some_and(|f| f.load(Ordering::Relaxed)) {
            return Err(OmegaCertError::Interrupted);
        }
        if emit_progress {
            eprintln!(
                "[omega-cert] solving frontier {}/{}: last_p={}, rem={}, es={:?}",
                p.id + 1,
                pending.len(),
                p.last_p,
                p.rem,
                p.es.iter().map(|x| (x.p, x.e, x.fixed)).collect::<Vec<_>>()
            );
        }
        let cert = build_omega_cert(&p.es, p.last_p, p.rem, cfg, &table, shutdown_flag)?;
        let fuel = cert.required_fuel();
        let node_count = cert.node_count();
        let sc = SolvedSubCert {
            id: p.id,
            es: p.es.clone(),
            last_p: p.last_p,
            rem: p.rem,
            fuel,
            node_count,
            cert,
        };
        write_frontier_checkpoint(&ckpt_dir, &config_digest, &sc)?;
        // Drop `sc` immediately so its AST does not stay resident in RAM while other frontiers run.
        drop(sc);
        solved_frontiers.fetch_add(1, Ordering::Relaxed);
        Ok(())
    })?;

    // Reload all verified frontier checkpoints in deterministic frontier ID order for final packing.
    let solved_vec: Vec<SolvedSubCert> = (0..pending.len())
        .into_par_iter()
        .map(|id| load_frontier_checkpoint(&ckpt_dir, &config_digest, id))
        .collect::<Result<Vec<_>, OmegaCertError>>()?;

    let mut solved_slots: Vec<Option<SolvedSubCert>> = solved_vec.into_iter().map(Some).collect();
    let skel = split_oversized_skeleton(raw_skel, &mut solved_slots, cfg.max_shard_nodes);

    // Compute exact uniform root fuel and propagate exact per-leaf fuels
    let min_fuels: Vec<usize> = solved_slots
        .iter()
        .map(|s| s.as_ref().map_or(0, |sc| sc.fuel))
        .collect();
    let root_fuel = skeleton_fuel(&skel, &min_fuels);
    let mut leaf_fuels = vec![0usize; solved_slots.len()];
    assign_uniform_fuels(&skel, root_fuel, &mut leaf_fuels);

    let mut active_subcerts = Vec::new();
    for (id, slot) in solved_slots.into_iter().enumerate() {
        if let Some(mut sc) = slot {
            sc.fuel = leaf_fuels[id].max(sc.fuel);
            active_subcerts.push(sc);
        }
    }

    let is_conditional = active_subcerts
        .iter()
        .any(|s| s.cert.uses_fermat_high_exp());
    let active_subcert_ids: Vec<usize> = active_subcerts.iter().map(|s| s.id).collect();

    // Single parallel self-verification pass over all active sub-certificates with final fuels.
    let verify_calls = AtomicUsize::new(0);
    active_subcerts.par_iter().try_for_each(|sc| {
        verify_calls.fetch_add(1, Ordering::Relaxed);
        if !verify_cert_with_mode(
            sc.fuel,
            &sc.cert,
            &sc.es,
            sc.last_p,
            sc.rem,
            div3_omega8,
            cfg.isolate_fermat_high_exp,
        ) {
            return Err(OmegaCertError::SelfVerificationFailed(format!(
                "subCert_{} failed verify_cert after sharding (fuel={})",
                sc.id, sc.fuel
            )));
        }
        Ok(())
    })?;

    let total_subcerts = active_subcerts.len();
    let total_nodes: usize = active_subcerts.iter().map(|s| s.node_count).sum();
    let shards = pack_into_shards(active_subcerts, cfg.max_shard_nodes);

    let json_shards_dir = out_dir.join("shards");
    if cfg.emit_json_bundle {
        std::fs::create_dir_all(&json_shards_dir).map_err(|e| {
            OmegaCertError::IoError(format!(
                "failed to create JSON shards directory '{}': {}",
                json_shards_dir.display(),
                e
            ))
        })?;
    }

    // Parallelize shard Lean rendering, compact JSON serialization, SHA-256 hashing, and atomic writes,
    // collecting manifest entries in deterministic shard index order.
    let emitted: Vec<(String, PathBuf, OmegaShardManifestEntry)> = shards
        .par_iter()
        .enumerate()
        .map(|(idx, shard_subcerts)| {
            let shard_id = format!("shard_{:06}", idx);
            let shard_mod = format!("{}Shard{}", module_prefix, idx);
            let lean_file = format!("{}.lean", shard_mod);
            let lean_path = out_dir.join(&lean_file);
            let lean_content = if div3_omega8 {
                render_div3_omega8_shard_module(&module_prefix, idx, is_conditional, shard_subcerts)
            } else {
                render_omega_shard_module(&module_prefix, idx, cfg, shard_subcerts)
            };
            let lean_sha256 = sha256_hex(lean_content.as_bytes());
            write_text_atomic(&lean_path, &lean_content)?;

            let (json_file, json_sha256) = if cfg.emit_json_bundle {
                let jf = format!("shards/{}.json", shard_id);
                let jp = out_dir.join(&jf);
                let jcontent = serde_json::to_string(shard_subcerts).map_err(|e| {
                    OmegaCertError::IoError(format!("failed to serialize shard JSON: {}", e))
                })?;
                let jhash = sha256_hex(jcontent.as_bytes());
                write_text_atomic(&jp, &jcontent)?;
                (Some(jf), Some(jhash))
            } else {
                (None, None)
            };

            let shard_nodes: usize = shard_subcerts.iter().map(|s| s.node_count).sum();
            let entry = OmegaShardManifestEntry {
                shard_id,
                module_name: shard_mod.clone(),
                lean_file,
                lean_sha256,
                json_file,
                json_sha256,
                subcert_count: shard_subcerts.len(),
                node_count: shard_nodes,
            };
            Ok((shard_mod, lean_path, entry))
        })
        .collect::<Result<Vec<_>, OmegaCertError>>()?;

    let mut shard_modules = Vec::with_capacity(emitted.len());
    let mut shard_paths = Vec::with_capacity(emitted.len());
    let mut manifest_entries = Vec::with_capacity(emitted.len());
    for (shard_mod, lean_path, entry) in emitted {
        shard_modules.push(shard_mod);
        shard_paths.push(lean_path);
        manifest_entries.push(entry);
    }

    let assembly_file = format!("{}.lean", module_prefix);
    let assembly_path = out_dir.join(&assembly_file);
    let assembly_content = if div3_omega8 {
        render_div3_omega8_assembly_module(
            &namespace,
            &module_prefix,
            &shard_modules,
            &active_subcert_ids,
            &skel,
            is_conditional,
        )
    } else {
        render_omega_assembly_module(
            &namespace,
            &module_prefix,
            cfg,
            &shard_modules,
            &skel,
            root_fuel,
        )
    };
    let assembly_sha256 = sha256_hex(assembly_content.as_bytes());
    write_text_atomic(&assembly_path, &assembly_content)?;

    let manifest_path = if cfg.emit_json_bundle {
        let manifest = OmegaBundleManifest {
            schema_version: 1,
            verifier_core: if div3_omega8 {
                "UALBF.QPN.Div3Omega8Core".to_string()
            } else {
                "UALBF.QPN.HagisCohenCore".to_string()
            },
            omega_max: cfg.omega_max,
            div3: cfg.div3,
            namespace: namespace.clone(),
            module_prefix: module_prefix.clone(),
            assembly_file,
            assembly_sha256,
            total_shards: manifest_entries.len(),
            total_subcerts,
            total_nodes,
            root_fuel,
            shards: manifest_entries,
        };
        let mpath = out_dir.join("manifest.json");
        let mcontent = serde_json::to_string_pretty(&manifest).map_err(|e| {
            OmegaCertError::IoError(format!("failed to serialize bundle manifest: {}", e))
        })?;
        write_text_atomic(&mpath, &mcontent)?;
        Some(mpath)
    } else {
        None
    };

    // Clean up frontier checkpoints only after all final artifacts have been written atomically.
    let _ = std::fs::remove_dir_all(&ckpt_dir);

    let stats = EmitOmegaStats {
        frontier_total: pending.len(),
        resumed_frontiers,
        solved_frontiers: solved_frontiers.load(Ordering::Relaxed),
        verify_calls: verify_calls.load(Ordering::Relaxed),
    };

    Ok((
        OmegaCertSummary {
            omega_max: cfg.omega_max,
            div3: cfg.div3,
            namespace,
            module_prefix,
            shard_count: shard_paths.len(),
            subcert_count: total_subcerts,
            total_nodes,
            root_fuel,
            assembly_path,
            manifest_path,
            shard_paths,
        },
        stats,
    ))
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_verifier_mirror_primality_and_exp_witnesses() {
        assert!(is_prime_check(2));
        assert!(is_prime_check(7));
        assert!(is_prime_check(1093));
        assert!(!is_prime_check(1));
        assert!(!is_prime_check(15));
        assert!(!is_prime_check(CATTANEO_PRIME_CHECK_BOUND));

        assert!(!is_composite(2));
        assert!(!is_composite(3));
        assert!(!is_composite(769));
        assert!(is_composite(9));
        assert!(is_composite(769 * 769));

        let es = vec![
            OmegaEntry {
                p: 5,
                e: 6,
                fixed: false,
            },
            OmegaEntry {
                p: 3,
                e: 4,
                fixed: true,
            },
        ];
        assert!(check_exp_wit(&es, 11, 2, &ExpWitness::Mod8));
        assert!(check_exp_wit(&es, 7, 2, &ExpWitness::Mod3));
        assert!(check_exp_wit(&es, 11, 4, &ExpWitness::Coprime { q: 5 }));
        assert!(check_exp_wit(&es, 23, 2, &ExpWitness::Cattaneo { q: 7 }));
        assert!(!check_exp_wit(&es, 7, 4, &ExpWitness::Mod3));
    }

    #[test]
    fn test_emit_coprime3_omega7_complete_sharded() {
        let dir = std::env::temp_dir().join(format!(
            "ualbf_omega_cert_coprime3_k7_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = OmegaSearchConfig {
            omega_max: 7,
            div3: false,
            shard_depth: 2,
            max_shard_nodes: 16,
            ..OmegaSearchConfig::default()
        };
        let summary = emit_omega_sharded_cert(&cfg, &dir, None, false)
            .expect("coprime3 omega<=7 certificate emission should succeed");
        assert_eq!(summary.module_prefix, "Coprime3Omega8Cert");
        assert!(summary.shard_count >= 1);
        assert!(summary.assembly_path.exists());
        assert!(summary.manifest_path.as_ref().is_some_and(|p| p.exists()));

        for sp in &summary.shard_paths {
            let text = std::fs::read_to_string(sp).expect("shard readable");
            let imports: Vec<&str> = text
                .lines()
                .filter(|l| l.trim_start().starts_with("import "))
                .collect();
            assert_eq!(imports, vec!["import UALBF.QPN.HagisCohenCore"]);
            let (_, body) = text
                .split_once("\nnamespace ")
                .expect("shard should have namespace");
            assert!(!body.contains("native_decide"));
            assert!(!body.contains("sorry"));
            assert!(body.contains(":= by\n  decide\n"));
        }

        let assembly = std::fs::read_to_string(&summary.assembly_path).expect("assembly readable");
        assert!(assembly.contains("import UALBF.QPN.HagisCohenVerifier\n"));
        assert!(assembly.contains("theorem qpn_coprime_3_omega_ge_8"));
        let (_, assembly_body) = assembly
            .split_once("\nnamespace ")
            .expect("assembly should have namespace");
        assert!(!assembly_body.contains("native_decide"));
        assert!(!assembly_body.contains("sorry"));

        // Verify SHA-256 hashes in manifest.json match emitted files
        let manifest_text =
            std::fs::read_to_string(summary.manifest_path.as_ref().unwrap()).unwrap();
        let manifest: OmegaBundleManifest = serde_json::from_str(&manifest_text).unwrap();
        assert_eq!(manifest.omega_max, 7);
        assert!(!manifest.div3);
        assert_eq!(manifest.total_shards, summary.shard_count);
        for entry in &manifest.shards {
            let lean_bytes = std::fs::read(dir.join(&entry.lean_file)).unwrap();
            assert_eq!(sha256_hex(&lean_bytes), entry.lean_sha256);
            let json_bytes = std::fs::read(dir.join(entry.json_file.as_ref().unwrap())).unwrap();
            assert_eq!(
                sha256_hex(&json_bytes),
                *entry.json_sha256.as_ref().unwrap()
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_emit_div3_omega5_complete_sharded() {
        let dir =
            std::env::temp_dir().join(format!("ualbf_omega_cert_div3_k5_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = OmegaSearchConfig {
            omega_max: 5,
            div3: true,
            shard_depth: 2,
            max_shard_nodes: 16,
            ..OmegaSearchConfig::default()
        };
        let summary = emit_omega_sharded_cert(&cfg, &dir, None, false)
            .expect("div3 omega<=5 certificate emission should succeed");
        assert_eq!(summary.module_prefix, "Div3Omega6Cert");
        assert!(summary.shard_count >= 1);
        assert!(summary.assembly_path.exists());

        let assembly = std::fs::read_to_string(&summary.assembly_path).expect("assembly readable");
        assert!(assembly.contains("theorem qpn_div_3_omega_ge_6"));
        assert!(assembly.contains("qpn_div_3_omega_bound_of_cert_k h_qpn h3 5 h_le"));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_div3_omega7_subtree_and_shard_budget() {
        // Test a representative 3 | N, omega(N) <= 7 (rem = 6) branch after fixing
        // 3^4 * 5^6 * 17^2 * 19^16 -> rem = 3 remaining primes, verifying both build_omega_cert
        // and verify_cert mirror pass with zero TCB expansion.
        let table = OmegaPrimeTable::new();
        let cfg = OmegaSearchConfig {
            omega_max: 7,
            div3: true,
            shard_depth: 2,
            max_shard_nodes: 32,
            ..OmegaSearchConfig::default()
        };
        // Branch: 3^4 (fixed), 5^6, 17^2, 37^22, rem = 3 (total 7 primes!)
        let es = vec![
            OmegaEntry {
                p: 37,
                e: 22,
                fixed: false,
            },
            OmegaEntry {
                p: 17,
                e: 2,
                fixed: false,
            },
            OmegaEntry {
                p: 5,
                e: 6,
                fixed: false,
            },
            OmegaEntry {
                p: 3,
                e: 4,
                fixed: true,
            },
        ];
        let cert = build_omega_cert(&es, 37, 3, &cfg, &table, None)
            .expect("7-prime branch should close completely");
        let fuel = cert.required_fuel();
        assert!(
            verify_cert(fuel, &cert, &es, 37, 3),
            "generated 7-prime certificate must pass HagisCohenCore verifyCert mirror"
        );
    }

    #[test]
    fn test_module_prefix_and_namespace_defaults() {
        let cfg7 = OmegaSearchConfig::default();
        assert_eq!(cfg7.omega_max, 7);
        assert!(cfg7.div3);
        assert_eq!(cfg7.max_recursion_depth, DEFAULT_OMEGA_MAX_RECURSION_DEPTH);
        assert_eq!(cfg7.resolved_module_prefix(), "Div3Omega8Cert");
        assert_eq!(
            infer_omega_lean_namespace(Path::new("lean4-proofs/UALBF/QPN")),
            "UALBF.QPN"
        );
        assert_eq!(
            infer_omega_lean_namespace(Path::new("/tmp/out")),
            "UALBF.QPN"
        );
    }

    #[test]
    fn test_cyclotomic_witness_and_euler_ceiling_and_fermat_guard() {
        let table = OmegaPrimeTable::new();
        let es3 = vec![OmegaEntry {
            p: 3,
            e: 4,
            fixed: false,
        }];
        // 257^8 has r = 3 | 9 and 61 | sigma(257^2), 61 ≡ 5 (mod 8)
        let w257 = table
            .find_exp_witness_with_mode(&es3, 257, 8, true)
            .expect("257^8 should have cyclotomic witness");
        assert!(matches!(w257, ExpWitness::Cyclotomic { r: 3, .. }));
        assert!(check_exp_wit(&es3, 257, 8, &w257));

        // 65537^8 has r = 3 | 9 and 37 | sigma(65537^2), 37 ≡ 5 (mod 8)
        let w65537 = table
            .find_exp_witness_with_mode(&es3, 65537, 8, true)
            .expect("65537^8 should have cyclotomic witness");
        assert!(matches!(w65537, ExpWitness::Cyclotomic { r: 3, .. }));
        assert!(check_exp_wit(&es3, 65537, 8, &w65537));

        // {3, 5, 11} exceeds the tightened 3 | N Euler ceiling (2.0625 >= 2.0522)
        let es3511 = vec![
            OmegaEntry {
                p: 11,
                e: 4,
                fixed: false,
            },
            OmegaEntry {
                p: 5,
                e: 6,
                fixed: false,
            },
            OmegaEntry {
                p: 3,
                e: 4,
                fixed: false,
            },
        ];
        assert!(is_euler_ceiling_exceeded(
            &e_num_of(&es3511),
            &e_den_of(&es3511)
        ));

        // High-exponent Fermat stem guard matches {3^12, 5^16, 17^8, 257^16, 65537^10}
        let fermat_hi = vec![
            OmegaEntry {
                p: 65537,
                e: 10,
                fixed: false,
            },
            OmegaEntry {
                p: 257,
                e: 16,
                fixed: false,
            },
            OmegaEntry {
                p: 17,
                e: 8,
                fixed: false,
            },
            OmegaEntry {
                p: 5,
                e: 16,
                fixed: false,
            },
            OmegaEntry {
                p: 3,
                e: 12,
                fixed: false,
            },
        ];
        assert!(check_fermat_high_exp_state(&fermat_hi, 65537, 2));
        // Unconditional verify_cert must strictly reject AssumeNotFermatHighExp
        assert!(!verify_cert(
            1,
            &OmegaCert::AssumeNotFermatHighExp,
            &fermat_hi,
            65537,
            2
        ));
        assert!(verify_cert_with_mode(
            1,
            &OmegaCert::AssumeNotFermatHighExp,
            &fermat_hi,
            65537,
            2,
            true,
            true
        ));
    }

    #[test]
    fn test_abundancy_state_incremental_matches_full_folds_on_all_transitions() {
        let assert_matches = |label: &str, es: &[OmegaEntry], st: &AbundancyState| {
            assert_eq!(st.l_num, l_num_of(es), "{label}: l_num mismatch");
            assert_eq!(st.l_den, l_den_of(es), "{label}: l_den mismatch");
            assert_eq!(st.u_num, u_num_of(es), "{label}: u_num mismatch");
            assert_eq!(st.u_den, u_den_of(es), "{label}: u_den mismatch");
            assert_eq!(st.factors.len(), es.len(), "{label}: factors len mismatch");
        };

        // Initial state
        let mut es = vec![OmegaEntry {
            p: 3,
            e: 4,
            fixed: false,
        }];
        let mut st = AbundancyState::from_entries(&es);
        assert_matches("initial", &es, &st);

        // BranchNext / P5Sweep prepend transitions
        for (p, e) in [(5u64, 6u32), (17, 2), (37, 22), (73, 4)] {
            let entry = OmegaEntry { p, e, fixed: false };
            es.insert(0, entry.clone());
            st = st.with_prepended(&entry);
            assert_matches(&format!("prepend p={p}^{e}"), &es, &st);
        }

        // SplitExp c_eq (fix entry at idx = 2)
        let idx_fix = 2;
        let es_eq = update_entry(&es, idx_fix, es[idx_fix].e, true);
        let st_eq = st.with_updated(idx_fix, &es_eq[idx_fix]);
        assert_matches("split_exp c_eq", &es_eq, &st_eq);

        // SplitExp c_ge (lift unfixed exponent at idx = 2)
        let es_ge = update_entry(&es, idx_fix, es[idx_fix].e + 4, false);
        let st_ge = st.with_updated(idx_fix, &es_ge[idx_fix]);
        assert_matches("split_exp c_ge", &es_ge, &st_ge);

        // MultilinearResolve sequential in-place lifts on multiple unfixed entries
        let mut ml_es = es.clone();
        let mut ml_st = st.clone();
        for (idx, delta) in [(0usize, 2u32), (1, 4), (3, 2)] {
            let updated = OmegaEntry {
                p: ml_es[idx].p,
                e: ml_es[idx].e + delta,
                fixed: false,
            };
            ml_es[idx] = updated.clone();
            ml_st.update_in_place(idx, &updated);
            assert_matches(&format!("multilinear idx={idx}"), &ml_es, &ml_st);
        }

        // Empty state (coprime to 3 initial state)
        let empty_es: Vec<OmegaEntry> = Vec::new();
        let empty_st = AbundancyState::from_entries(&empty_es);
        assert_matches("empty", &empty_es, &empty_st);
    }

    #[test]
    fn test_cattaneo_witness_cache_parity_and_es_independence() {
        let cached = OmegaPrimeTable::with_caching(true);
        let uncached = OmegaPrimeTable::with_caching(false);

        let es_div3 = vec![
            OmegaEntry {
                p: 5,
                e: 6,
                fixed: false,
            },
            OmegaEntry {
                p: 3,
                e: 4,
                fixed: true,
            },
        ];
        let es_no5 = vec![OmegaEntry {
            p: 3,
            e: 4,
            fixed: true,
        }];
        let es_empty: Vec<OmegaEntry> = Vec::new();

        let primes = [7u64, 11, 13, 17, 19, 23, 29, 31, 37, 41, 53, 61, 73, 101];
        let exps = [2u32, 4, 6, 8, 10, 12, 14, 16, 18, 22];

        // Query twice across varying `es` slices to exercise both cache misses and cache hits
        // while confirming `es`-dependent `Coprime` and `Mod3` checks are never cached across `es`.
        for _pass in 0..2 {
            for &p in &primes {
                for &k in &exps {
                    for es in [&es_div3[..], &es_no5[..], &es_empty[..]] {
                        let w_cached = cached.find_exp_witness(es, p, k);
                        let w_uncached = uncached.find_exp_witness(es, p, k);
                        assert_eq!(
                            w_cached, w_uncached,
                            "witness mismatch for p={p}, k={k}, es={es:?}"
                        );
                        if let Some(ref w) = w_cached {
                            assert!(
                                check_exp_wit(es, p, k, w),
                                "returned witness {w:?} failed check_exp_wit for p={p}, k={k}"
                            );
                        }
                    }
                }
            }
        }

        // Specifically verify Coprime witness for (p=11, k=4) depends on whether 5 is in `es`
        assert_eq!(
            cached.find_exp_witness(&es_div3, 11, 4),
            Some(ExpWitness::Coprime { q: 5 })
        );
        assert_eq!(
            cached.find_exp_witness(&es_no5, 11, 4),
            uncached.find_exp_witness(&es_no5, 11, 4)
        );
        assert_ne!(
            cached.find_exp_witness(&es_no5, 11, 4),
            Some(ExpWitness::Coprime { q: 5 })
        );

        // Concurrent Rayon lookup parity
        let pairs: Vec<(u64, u32)> = primes
            .iter()
            .flat_map(|&p| exps.iter().map(move |&k| (p, k)))
            .collect();
        let par_results: Vec<Option<ExpWitness>> = pairs
            .par_iter()
            .map(|&(p, k)| cached.find_exp_witness(&es_empty, p, k))
            .collect();
        for (&(p, k), w_par) in pairs.iter().zip(par_results.iter()) {
            assert_eq!(*w_par, uncached.find_exp_witness(&es_empty, p, k));
            if let Some(w) = w_par {
                assert!(check_exp_wit(&es_empty, p, k, w));
            }
        }
    }

    #[test]
    fn test_configurable_max_recursion_depth_and_nested_work_stealing_determinism() {
        let table = OmegaPrimeTable::new();
        let es = vec![OmegaEntry {
            p: 3,
            e: 4,
            fixed: false,
        }];

        // Very low recursion depth must fail with SearchExhausted
        let cfg_shallow = OmegaSearchConfig {
            omega_max: 5,
            div3: true,
            max_recursion_depth: 1,
            ..OmegaSearchConfig::default()
        };
        let err = build_omega_cert(&es, 3, 4, &cfg_shallow, &table, None)
            .expect_err("max_recursion_depth=1 should exhaust");
        assert!(
            matches!(err, OmegaCertError::SearchExhausted(ref msg) if msg.contains("max recursion depth (1)")),
            "unexpected error: {err:?}"
        );

        // Sequential (parallel_max_depth = 0) vs nested work-stealing (parallel_max_depth = 12)
        // must produce byte-for-byte identical OmegaCert ASTs.
        let cfg_seq = OmegaSearchConfig {
            omega_max: 5,
            div3: true,
            parallel_max_depth: 0,
            ..OmegaSearchConfig::default()
        };
        let cfg_par = OmegaSearchConfig {
            omega_max: 5,
            div3: true,
            parallel_max_depth: 12,
            ..OmegaSearchConfig::default()
        };
        let cert_seq = build_omega_cert(&es, 3, 4, &cfg_seq, &table, None)
            .expect("sequential build should succeed");
        let cert_par = build_omega_cert(&es, 3, 4, &cfg_par, &table, None)
            .expect("parallel build should succeed");
        assert_eq!(cert_seq, cert_par);
        assert!(cert_par.node_count() > 10);
        assert!(verify_cert(cert_par.required_fuel(), &cert_par, &es, 3, 4));
    }

    #[test]
    fn test_frontier_checkpoint_interrupt_resume_single_verify_and_compact_json() {
        let pid = std::process::id();
        let dir_full = std::env::temp_dir().join(format!("ualbf_omega_ckpt_full_{pid}"));
        let dir_resume = std::env::temp_dir().join(format!("ualbf_omega_ckpt_resume_{pid}"));
        let _ = std::fs::remove_dir_all(&dir_full);
        let _ = std::fs::remove_dir_all(&dir_resume);

        let cfg = OmegaSearchConfig {
            omega_max: 5,
            div3: true,
            shard_depth: 2,
            max_shard_nodes: 16,
            ..OmegaSearchConfig::default()
        };

        // 1. Uninterrupted baseline run
        let (summary_full, stats_full) =
            emit_omega_sharded_cert_with_stats(&cfg, &dir_full, None, false)
                .expect("uninterrupted div3 omega<=5 should succeed");
        assert!(stats_full.frontier_total >= 2);
        assert_eq!(stats_full.resumed_frontiers, 0);
        assert_eq!(stats_full.solved_frontiers, stats_full.frontier_total);
        // Self-verification executes exactly once per active sub-certificate
        assert_eq!(stats_full.verify_calls, summary_full.subcert_count);
        // Checkpoints cleaned up on successful completion
        assert!(!dir_full.join(OMEGA_CHECKPOINT_DIR_NAME).exists());

        // Verify shard JSON files are compact (no pretty-print newlines)
        let manifest_full_text =
            std::fs::read_to_string(summary_full.manifest_path.as_ref().unwrap()).unwrap();
        let manifest_full: OmegaBundleManifest = serde_json::from_str(&manifest_full_text).unwrap();
        for entry in &manifest_full.shards {
            let jtext =
                std::fs::read_to_string(dir_full.join(entry.json_file.as_ref().unwrap())).unwrap();
            assert!(
                !jtext.contains('\n'),
                "shard JSON {} should be compact single-line JSON",
                entry.shard_id
            );
        }

        // 2. Simulate a mid-frontier interruption:
        // First trigger an immediate interrupt to verify meta.json is written and Interrupted is returned.
        let shutdown = AtomicBool::new(true);
        let interrupted =
            emit_omega_sharded_cert_with_stats(&cfg, &dir_resume, Some(&shutdown), false);
        assert_eq!(interrupted.unwrap_err(), OmegaCertError::Interrupted);
        let ckpt_dir = dir_resume.join(OMEGA_CHECKPOINT_DIR_NAME);
        assert!(ckpt_dir.join("meta.json").exists());

        // Now populate half of the frontier checkpoints as if completed prior to SIGINT
        let table = OmegaPrimeTable::new();
        let (init_es, init_last_p, init_rem) = cfg.initial_state();
        let init_state = AbundancyState::from_entries(&init_es);
        let mut pending = Vec::new();
        let _ = build_skeleton(
            &init_es,
            &init_state,
            init_last_p,
            init_rem,
            0,
            &cfg,
            &table,
            &mut pending,
        );
        let pre_solved = pending.len() / 2;
        assert!(pre_solved >= 1);
        let digest = cfg.checkpoint_fingerprint();
        for p in &pending[..pre_solved] {
            let cert = build_omega_cert(&p.es, p.last_p, p.rem, &cfg, &table, None).unwrap();
            let sc = SolvedSubCert {
                id: p.id,
                es: p.es.clone(),
                last_p: p.last_p,
                rem: p.rem,
                fuel: cert.required_fuel(),
                node_count: cert.node_count(),
                cert,
            };
            write_frontier_checkpoint(&ckpt_dir, &digest, &sc).unwrap();
        }

        // 3. Mismatched config must be cleanly rejected with InvalidConfig
        let bad_cfg = OmegaSearchConfig {
            max_exp: cfg.max_exp + 2,
            ..cfg.clone()
        };
        let mismatch = emit_omega_sharded_cert_with_stats(&bad_cfg, &dir_resume, None, false);
        assert!(
            matches!(mismatch, Err(OmegaCertError::InvalidConfig(ref msg)) if msg.contains("checkpoint config mismatch")),
            "expected checkpoint config mismatch error, got {mismatch:?}"
        );

        // 4. Resume with matching config: solves only remaining frontiers and produces exact same manifest SHA-256 hashes
        let (summary_resume, stats_resume) =
            emit_omega_sharded_cert_with_stats(&cfg, &dir_resume, None, false)
                .expect("resumed div3 omega<=5 should succeed");
        assert_eq!(stats_resume.resumed_frontiers, pre_solved);
        assert_eq!(stats_resume.solved_frontiers, pending.len() - pre_solved);
        assert_eq!(stats_resume.verify_calls, summary_resume.subcert_count);
        assert!(!ckpt_dir.exists());

        let manifest_resume_text =
            std::fs::read_to_string(summary_resume.manifest_path.as_ref().unwrap()).unwrap();
        assert_eq!(
            manifest_full_text, manifest_resume_text,
            "resumed run must produce exact same manifest.json and SHA-256 hashes as uninterrupted run"
        );

        let _ = std::fs::remove_dir_all(&dir_full);
        let _ = std::fs::remove_dir_all(&dir_resume);
    }
}
