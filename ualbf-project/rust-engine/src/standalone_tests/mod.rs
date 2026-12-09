mod checkpoint_resume;
mod durability_and_errors;
mod sidecar_and_retries;

use super::*;
use sha2::{Digest, Sha256};

pub(super) fn sample_handshake() -> HandshakeConfig {
    HandshakeConfig {
        target_min_log10: 37,
        target_max_log10: 43,
        sieve_limit: 500,
        max_exponent: 4,
        prefix_stop: 1_000_000,
        proof_mode: "axiomatic".to_string(),
        manifest_hash: "manifest_abc123".to_string(),
        verified_logic_hash: "logic_def456".to_string(),
    }
}

pub(super) fn sample_units(n: usize) -> Vec<RangeWorkUnit> {
    (0..n)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![(i as u64) * 2 + 3],
            end_bound: vec![(i as u64) * 2 + 5],
        })
        .collect()
}

pub(super) fn sha256_file(path: &Path) -> String {
    let bytes = std::fs::read(path).expect("file must exist for hashing");
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    hex::encode(hasher.finalize())
}

struct TempTestDir(PathBuf);

impl TempTestDir {
    pub(super) fn new(label: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ualbf_standalone_{}_{}_{}",
            label,
            std::process::id(),
            id
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempTestDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
