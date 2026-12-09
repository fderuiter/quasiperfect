pub mod backbone;
pub mod biguint_verify;
pub mod events;
pub mod ffi_boundary;
pub mod obstruction;
pub mod sidecar_resolver;

use clap::Parser;

mod cert_modes;
mod certificate;
mod checkpoint;
mod cli;
mod dfs_tree;
mod distributed;
mod distributed_sidecar;
mod lean_ffi;
// Constants shared with Lean 4 proofs and bounds_manifest.json.
#[allow(dead_code)]
mod manifest_constants;
pub mod math;
mod math_utils;
mod orchestration;
mod policy;
mod profile;
pub mod proof_tree_io;
pub mod pruning_dispatch;
mod raycast;
pub mod residue;
// Auto-generated from schema_manifest.json.
#[allow(dead_code, unused_imports, clippy::clone_on_copy)]
mod schema_generated;
mod sieve;
mod standalone;
mod startup;
pub mod state;
pub mod trace;
mod types;
// Proc-macro generates multi-argument pruning bound functions from bounds_manifest.json.
#[allow(clippy::too_many_arguments)]
mod universal_bounds;
mod worker_receipt;

#[cfg(feature = "lattice")]
pub mod lattice;

#[cfg(test)]
pub(crate) use certificate::{compute_sidecar_hash, resolve_merged_sidecar_and_hash};
pub use certificate::{validate_certificate_readiness, VerificationProfile};

use crate::cli::EngineCli;

pub fn validate_suffix_bounds_sequence(suffix_abundance: &[u128]) -> Result<(), String> {
    let expected_k0 = 1u128 << 64;
    if suffix_abundance.is_empty() {
        return Err(
            "FATAL: Loaded bounds sequence is empty! Boundary value verification cannot proceed."
                .to_string(),
        );
    }

    if suffix_abundance[0] != expected_k0 {
        return Err(format!(
            "FATAL: Initial boundary value does not match the expected core model fixed-point limit!\n\
             Expected (expected_k0): {}\n\
             Actual: {}",
            expected_k0, suffix_abundance[0]
        ));
    }

    if suffix_abundance.len() > 1 {
        let expected_k1 = (1u128 << 64) * 3 / 2;
        if suffix_abundance[1] != expected_k1 {
            return Err(format!(
                "FATAL: Boundary value suffix_abundance[1] does not match the expected core model fixed-point limit!\n\
                 Expected (expected_k1): {}\n\
                 Actual: {}",
                expected_k1, suffix_abundance[1]
            ));
        }
    }

    for k in 1..suffix_abundance.len() {
        if suffix_abundance[k] < suffix_abundance[k - 1] {
            return Err(format!(
                "FATAL: Monotonicity violation detected in FFI bounds sequence!\n\
                 suffix_abundance[{}] ({}) is less than suffix_abundance[{}] ({})",
                k,
                suffix_abundance[k],
                k - 1,
                suffix_abundance[k - 1]
            ));
        }
    }

    Ok(())
}

pub fn validate_suffix_bounds_offset_table(offset_rows: &[Vec<u128>]) -> Result<(), String> {
    let expected_k0 = 1u128 << 64;
    if offset_rows.is_empty() {
        return Err(
            "FATAL: Loaded offset suffix bounds table is empty! Boundary value verification cannot proceed."
                .to_string(),
        );
    }

    for (offset, row) in offset_rows.iter().enumerate() {
        if row.is_empty() {
            return Err(format!(
                "FATAL: Offset suffix bounds row {} is empty!",
                offset
            ));
        }

        if row[0] != expected_k0 {
            return Err(format!(
                "FATAL: Offset row {} initial boundary value does not match 2^64!\n\
                 Expected: {}\n\
                 Actual: {}",
                offset, expected_k0, row[0]
            ));
        }

        if row.len() > 1 {
            if let Some(&p) = crate::dfs_tree::bounds::OFFSET_TABLE_PRIMES.get(offset) {
                let p_u = p as u128;
                let expected_k1 = (expected_k0 * p_u + p_u - 2) / (p_u - 1);
                if row[1] != expected_k1 {
                    return Err(format!(
                        "FATAL: Offset row {} (p={}) boundary value row[1] does not match expected Q64.64 scaleBoundCeil!\n\
                         Expected: {}\n\
                         Actual: {}",
                        offset, p, expected_k1, row[1]
                    ));
                }
            }
        }

        for k in 1..row.len() {
            if row[k] < row[k - 1] {
                return Err(format!(
                    "FATAL: Monotonicity violation detected in offset suffix bounds row {}!\n\
                     row[{}] ({}) is less than row[{}] ({})",
                    offset,
                    k,
                    row[k],
                    k - 1,
                    row[k - 1]
                ));
            }
        }

        if offset > 0 {
            let prev_row = &offset_rows[offset - 1];
            let shared_len = row.len().min(prev_row.len());
            for k in 0..shared_len {
                if row[k] > prev_row[k] {
                    return Err(format!(
                        "FATAL: Cross-row ordering violation in offset suffix bounds between rows {} and {} at k={}!\n\
                         row[{}][{}] ({}) exceeds row[{}][{}] ({})",
                        offset - 1,
                        offset,
                        k,
                        offset,
                        k,
                        row[k],
                        offset - 1,
                        k,
                        prev_row[k]
                    ));
                }
            }
        }
    }

    Ok(())
}

const PROOF_TREE_USAGE_HINT: &str =
    "Usage: ualbf_engine --emit-proof-tree <BOUND> <OUT_PATH> (example: ualbf_engine --emit-proof-tree 1000 target/proof_tree_1000.json)";

pub(crate) const PROOF_TREE_BUNDLE_USAGE_HINT: &str =
    "Usage: ualbf_engine --emit-proof-tree-bundle <BOUND> <OUT_DIR> [--shard-depth <DEPTH>] (example: ualbf_engine --emit-proof-tree-bundle 10000 target/bundle_10000 --shard-depth 2)";

pub(crate) const LEAN_CERT_USAGE_HINT: &str =
    "Usage: ualbf_engine --emit-lean-cert <BOUND> <OUT_DIR> [--shard-depth <DEPTH>] (example: ualbf_engine --emit-lean-cert 10000000000 lean4-proofs/UALBF/Certificate --shard-depth 2)";

fn parse_proof_tree_bound(raw: &str) -> Result<u128, String> {
    let max_bound = dfs_tree::PROOF_TREE_MAX_BOUND;
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "Invalid --emit-proof-tree bound '{}': BOUND must be a non-negative base-10 integer in 0..={} (10^18).\n{}",
            raw, max_bound, PROOF_TREE_USAGE_HINT
        ));
    }
    let bound = raw.parse::<u128>().map_err(|_| {
        format!(
            "Invalid --emit-proof-tree bound '{}': exceeds the maximum supported safe bound of {} (10^18).\n{}",
            raw, max_bound, PROOF_TREE_USAGE_HINT
        )
    })?;
    if bound > max_bound {
        return Err(format!(
            "Invalid --emit-proof-tree bound '{}': exceeds the maximum supported safe bound of {} (10^18).\n{}",
            raw, max_bound, PROOF_TREE_USAGE_HINT
        ));
    }
    Ok(bound)
}

pub(crate) fn parse_proof_tree_bundle_bound(
    raw: &str,
    flag_name: &str,
    usage_hint: &str,
) -> Result<types::Uint, String> {
    let max_bound = dfs_tree::proof_tree_bundle_max_bound();
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "Invalid {} bound '{}': BOUND must be a non-negative base-10 integer in 0..=10^{}.\n{}",
            flag_name,
            raw,
            dfs_tree::PROOF_TREE_BUNDLE_MAX_LOG10,
            usage_hint
        ));
    }
    let bound = types::Uint::from_str_radix(raw, 10).map_err(|_| {
        format!(
            "Invalid {} bound '{}': exceeds the maximum supported sharded bound of 10^{}.\n{}",
            flag_name,
            raw,
            dfs_tree::PROOF_TREE_BUNDLE_MAX_LOG10,
            usage_hint
        )
    })?;
    if bound > max_bound {
        return Err(format!(
            "Invalid {} bound '{}': exceeds the maximum supported sharded bound of 10^{}.\n{}",
            flag_name,
            raw,
            dfs_tree::PROOF_TREE_BUNDLE_MAX_LOG10,
            usage_hint
        ));
    }
    Ok(bound)
}

/// Program entry point that runs the full UALBF engine, performs the verified search,
/// and optionally emits a signed formal certificate.
fn main() {
    let cli = EngineCli::parse();
    orchestration::run_engine(cli);
}

#[cfg(test)]
#[path = "main_tests.rs"]
mod tests;
