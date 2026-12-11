use crate::math::factorization::PrimalityCertificate;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::OpenOptions;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// Complete prime-power factorization witness for a composite suffix root `z`
/// matching `UALBF.Certificate.FactorizationWitness` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CertFactorizationWitness {
    pub z: String,
    pub factors: Vec<(u64, u32)>,
    pub prime_certs: Vec<PrimalityCertificate>,
}

fn is_zero_u32(v: &u32) -> bool {
    *v == 0
}

/// Sound leaf refutation reason matching `UALBF.Certificate.LeafReason` in Lean 4.
/// Unsound or unproven prune rules (such as `cdg_forced_cascade` or `ruleB_pruning`)
/// are intentionally excluded from this type.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CertLeafReason {
    TargetBound,
    SieveMod8 {
        p: u64,
        e: u32,
        q: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        q_cert: Option<PrimalityCertificate>,
    },
    SieveMod3 {
        p: u64,
        e: u32,
    },
    SieveMod5 {
        p: u64,
        e: u32,
    },
    TouchardMod24 {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        z_witness: Option<CertFactorizationWitness>,
    },
    TouchardMod72 {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        z_witness: Option<CertFactorizationWitness>,
    },
    Mod5Reachability {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        z_witness: Option<CertFactorizationWitness>,
    },
    SpecialFactorParity {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        z_witness: Option<CertFactorizationWitness>,
    },
    Mod16Conservation {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        z_witness: Option<CertFactorizationWitness>,
    },
    PrasadSunitha {
        prime_limit: u64,
        components: Vec<u64>,
    },
    EulerCeiling,
    #[serde(rename = "coprime3_omega8")]
    Coprime3Omega8 {
        prime_limit: u64,
        components: Vec<u64>,
    },
    #[serde(rename = "div3_omega7")]
    Div3Omega7 {
        prime_limit: u64,
        components: Vec<u64>,
    },
    Mod8ExpBound {
        p: u64,
        e: u32,
    },
    SuffixCongruence,
    DirectCheck {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        z_witness: Option<CertFactorizationWitness>,
    },
    AbundancyOverflow,
    AbundancyStarvation {
        k_max: u32,
    },
    AbundancyTailBound {
        k_max: u32,
    },
    PrefixSigmaCoprime {
        d: u64,
    },
    LastPrimeDiscriminant,
    SinglePrimeQuadratic,
    TwoPrimeTerminal {
        p_max: u64,
    },
}

/// Child entry for a `split_bipartition` node associating odd suffix root `z`
/// (`N_R = z^2`) with its refutation subtree.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CertBipartitionChild {
    pub z: u64,
    pub tree: CertTreeNode,
}

/// Child entry for a `split_min_prime` node associating the smallest unassigned
/// odd prime factor `p` (`p^2 | N`) with its refutation subtree.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CertMinPrimeChild {
    pub p: u64,
    pub tree: CertTreeNode,
}

/// Inductive proof-tree node matching `UALBF.Certificate.CertTree` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
#[serde(tag = "node", rename_all = "snake_case")]
pub enum CertTreeNode {
    Leaf {
        reason: CertLeafReason,
    },
    SplitPrimePower {
        p: u64,
        e: u32,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        p_cert: Option<PrimalityCertificate>,
        not_div: Box<CertTreeNode>,
        exact: Box<CertTreeNode>,
        higher: Box<CertTreeNode>,
    },
    SplitMinPrime {
        p_max: u64,
        no_more: Box<CertTreeNode>,
        children: Vec<CertMinPrimeChild>,
        tail: Box<CertTreeNode>,
    },
    BranchNextPrime {
        p_max: u64,
        no_more: Box<CertTreeNode>,
        children: Vec<CertMinPrimeChild>,
        tail: Box<CertTreeNode>,
    },
    SplitBipartition {
        z_max: u64,
        children: Vec<CertBipartitionChild>,
    },
    ShardRef {
        shard_id: String,
    },
}

/// Serialized branch context matching `UALBF.Certificate.BranchCtx` in Lean 4.
/// Lists (`exact_vals`, `excluded`, `higher_divs`) preserve Lean 4 prepend order
/// so structural equality `spec.expectedCtx == ctx` succeeds directly.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CertBranchCtx {
    pub exact_vals: Vec<(u64, u32)>,
    pub prefix_prod: String,
    pub sigma_prefix: String,
    pub excluded: Vec<u64>,
    pub higher_divs: Vec<(u64, u32)>,
    pub min_prime: u64,
    pub fixed_suffix: Option<u64>,
}

/// Shard descriptor in `bundle_manifest.json` matching `UALBF.Certificate.ShardSpec`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeShardSpec {
    pub shard_id: String,
    pub file: String,
    pub sha256: String,
    pub expected_ctx: CertBranchCtx,
    #[serde(default, skip_serializing_if = "is_zero_u32")]
    pub level: u32,
}

/// Sharded bundle manifest matching `UALBF.Certificate.BundleManifest` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeBundleManifest {
    pub bound: String,
    pub root_file: String,
    pub root_sha256: String,
    pub shards: Vec<ProofTreeShardSpec>,
}

/// Individual shard file matching `UALBF.Certificate.ShardFile` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeShardFile {
    pub shard_id: String,
    pub bound: String,
    pub ctx: CertBranchCtx,
    pub tree: CertTreeNode,
}

/// Standalone proof-tree certificate file matching `UALBF.Certificate.CertFile` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeCertificate {
    pub bound: String,
    pub tree: CertTreeNode,
}

pub(crate) static TEMP_FILE_SEQ: AtomicU64 = AtomicU64::new(0);

struct ProofTreeTempFileGuard {
    path: PathBuf,
    committed: bool,
}

impl Drop for ProofTreeTempFileGuard {
    fn drop(&mut self) {
        if !self.committed {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

fn resolve_proof_tree_output_target(file_path: &str) -> std::io::Result<(&Path, &Path, String)> {
    if file_path.is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "output path must not be empty",
        ));
    }
    if file_path.ends_with('/') || file_path.ends_with(std::path::MAIN_SEPARATOR) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("output path '{}' refers to a directory", file_path),
        ));
    }
    let path = Path::new(file_path);
    let filename = path
        .file_name()
        .and_then(|f| f.to_str())
        .ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("output path '{}' does not specify a file name", file_path),
            )
        })?
        .to_string();
    if path.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("output path '{}' is a directory", file_path),
        ));
    }
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    if !parent.exists() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("parent directory '{}' does not exist", parent.display()),
        ));
    }
    if !parent.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("parent path '{}' is not a directory", parent.display()),
        ));
    }
    Ok((path, parent, filename))
}

fn next_sibling_temp_path(parent: &Path, filename: &str, tag: &str) -> PathBuf {
    let seq = TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
    parent.join(format!(
        ".{}.{}.{}.{}",
        filename,
        tag,
        std::process::id(),
        seq
    ))
}

/// Validates that `file_path` is a writable target file location before expensive
/// proof-tree generation begins: checks that `file_path` is not a directory, its
/// parent directory exists, and creating/removing a sibling temporary file succeeds.
pub fn preflight_proof_tree_output_path(file_path: &str) -> std::io::Result<()> {
    let (_path, parent, filename) = resolve_proof_tree_output_target(file_path)?;
    let probe_path = next_sibling_temp_path(parent, &filename, "probe");
    let _guard = ProofTreeTempFileGuard {
        path: probe_path.clone(),
        committed: false,
    };
    let probe_file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe_path)?;
    drop(probe_file);
    Ok(())
}

/// Deterministically writes a `ProofTreeCertificate` as canonical JSON to `file_path`
/// using atomic sibling temp-file staging, `sync_all`, and `std::fs::rename`.
pub fn write_proof_tree_certificate(
    file_path: &str,
    cert: &ProofTreeCertificate,
) -> std::io::Result<()> {
    let (path, parent, filename) = resolve_proof_tree_output_target(file_path)?;
    let json = serde_json::to_string_pretty(cert)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    let temp_path = next_sibling_temp_path(parent, &filename, "tmp");
    let mut guard = ProofTreeTempFileGuard {
        path: temp_path.clone(),
        committed: false,
    };

    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temp_path)?;
        file.write_all(json.as_bytes())?;
        file.write_all(b"\n")?;
        file.sync_all()?;
    }

    std::fs::rename(&temp_path, path)?;
    guard.committed = true;
    Ok(())
}

/// Validates and initializes a sharded proof-tree bundle output directory (`out_dir` and
/// `out_dir/shards`), probing writability via temporary files before search begins.
pub fn preflight_proof_tree_bundle_dir(out_dir: &Path) -> std::io::Result<PathBuf> {
    if out_dir.as_os_str().is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "bundle output directory must not be empty",
        ));
    }
    if out_dir.exists() && !out_dir.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "bundle output path '{}' already exists and is not a directory",
                out_dir.display()
            ),
        ));
    }
    let shards_dir = out_dir.join("shards");
    if shards_dir.exists() && !shards_dir.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "bundle shards path '{}' already exists and is not a directory",
                shards_dir.display()
            ),
        ));
    }
    std::fs::create_dir_all(&shards_dir)?;

    for (dir, label) in [
        (out_dir, "bundle_manifest.json"),
        (&shards_dir, "shard.json"),
    ] {
        let probe_path = next_sibling_temp_path(dir, label, "probe");
        let _guard = ProofTreeTempFileGuard {
            path: probe_path.clone(),
            committed: false,
        };
        let probe_file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&probe_path)?;
        drop(probe_file);
    }

    Ok(out_dir.to_path_buf())
}

fn write_json_atomic_with_sha256_impl<T: Serialize>(
    file_path: &Path,
    value: &T,
    pretty: bool,
    sync: bool,
) -> std::io::Result<String> {
    let path_str = file_path.to_str().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("non-UTF-8 output path '{}'", file_path.display()),
        )
    })?;
    let (path, parent, filename) = resolve_proof_tree_output_target(path_str)?;
    let mut bytes = if pretty {
        serde_json::to_string_pretty(value)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?
            .into_bytes()
    } else {
        serde_json::to_vec(value)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?
    };
    bytes.push(b'\n');

    let digest_hex = hex::encode(Sha256::digest(&bytes));

    let temp_path = next_sibling_temp_path(parent, &filename, "tmp");
    let mut guard = ProofTreeTempFileGuard {
        path: temp_path.clone(),
        committed: false,
    };

    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temp_path)?;
        file.write_all(&bytes)?;
        if sync {
            file.sync_all()?;
        }
    }

    std::fs::rename(&temp_path, path)?;
    guard.committed = true;
    Ok(digest_hex)
}

/// Atomically writes `value` as pretty-printed JSON with a trailing newline to `file_path`,
/// syncing the file before rename, and returns the lowercase hex SHA-256 digest of the exact
/// bytes written to disk.
pub fn write_json_atomic_with_sha256<T: Serialize>(
    file_path: &Path,
    value: &T,
) -> std::io::Result<String> {
    write_json_atomic_with_sha256_impl(file_path, value, true, true)
}

/// Atomically writes a shard `value` as compact JSON (`serde_json::to_vec`) with a trailing
/// newline to `file_path`, skipping per-shard `sync_all()` so callers can perform a single
/// batched directory sync via `sync_directory` after parallel shard emission completes.
pub fn write_shard_json_atomic_with_sha256<T: Serialize>(
    file_path: &Path,
    value: &T,
) -> std::io::Result<String> {
    write_json_atomic_with_sha256_impl(file_path, value, false, false)
}

/// Atomically writes pre-serialized shard bytes to `file_path`, verifying and returning
/// the lowercase hex SHA-256 digest of the exact bytes written to disk.
pub fn write_raw_shard_bytes_atomic(file_path: &Path, bytes: &[u8]) -> std::io::Result<String> {
    let path_str = file_path.to_str().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("non-UTF-8 output path '{}'", file_path.display()),
        )
    })?;
    let (path, parent, filename) = resolve_proof_tree_output_target(path_str)?;
    let digest_hex = hex::encode(Sha256::digest(bytes));

    let temp_path = next_sibling_temp_path(parent, &filename, "tmp");
    let mut guard = ProofTreeTempFileGuard {
        path: temp_path.clone(),
        committed: false,
    };

    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temp_path)?;
        file.write_all(bytes)?;
    }

    std::fs::rename(&temp_path, path)?;
    guard.committed = true;
    Ok(digest_hex)
}

/// Flushes directory metadata to disk after batched file writes.
pub fn sync_directory(dir: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        let dir_file = std::fs::File::open(dir)?;
        dir_file.sync_all()?;
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
    }
    Ok(())
}
