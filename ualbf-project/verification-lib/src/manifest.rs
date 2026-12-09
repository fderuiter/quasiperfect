use serde::Deserialize;
use std::collections::HashMap;
use std::fmt;

/// Canonical list of Rust pruning assumptions that must be bound to proven Lean 4 theorems
/// in `proof_manifest.json`'s `ghost_pruning_bindings`.
pub const REQUIRED_GHOST_FUNCTIONS: &[&str] = &[
    "ruleA_safe",
    "ruleB_safe",
    "ruleA_pruning",
    "ruleB_pruning",
    "check_starvation_kill",
    "check_abundancy_overflow",
    "check_cdg_forced_kill",
    "lean_abundancy_starvation_theorem",
    "verify_starvation_pruning",
    "is_starved",
    "is_cdg_forced_pruned",
    "lemma_sigma_multiplicative",
    "lemma_coprime_implies_multiplicative_nonlinear",
    "lemma_coprime_implies_multiplicative",
    "lemma_disjoint_by_construction",
    "prasad_sunitha_bound_satisfied",
    "verify_prasad_sunitha",
    "screen_mod_8",
    "reachability_soundness",
    "is_valid_mod_8",
    "passes_raycast_sieve_spec",
    "verified_passes_raycast_sieve",
    "zsigmondy_preconditions_satisfied",
    "proof_verify_zsigmondy_preconditions",
    "lemma_composite_has_prime_factor_le_sqrt",
    "lemma_smallest_factor_is_prime",
    "lemma_modpow_mod_divisibility",
    "lemma_modpow_add_mul",
    "lemma_order_exists",
    "lemma_order_prime_factor",
    "lemma_divisibility_bounds",
    "lemma_fermat_little_theorem",
    "lemma_order_le_p_minus_1",
    "lemma_square_comparison_contradiction",
    "lemma_f_squared_gt_n_minus_1",
    "lemma_pocklington_certificate",
    "lemma_divisibility_transitive",
    "scale_bound_ceil",
];

#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct Theorem {
    pub name: String,
    pub file: String,
    pub status: String,
    pub checksum: String,
    #[serde(default)]
    pub hypothesis_dependency: Option<String>,
}

#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct GhostBinding {
    pub lean_theorem: String,
    pub theorem_hash: String,
}

#[derive(Deserialize, Debug, Clone)]
pub struct ProofManifest {
    pub theorems: Vec<Theorem>,
    #[serde(default)]
    pub verified_logic_hash: String,
    #[serde(default)]
    pub verified_extension_hash: String,
    pub ghost_pruning_bindings: Option<HashMap<String, GhostBinding>>,
    #[serde(default)]
    pub proof_files: Vec<serde_json::Value>,
    pub bounds_manifest_hash: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ManifestValidationError {
    BoundsHashMismatch {
        manifest_hash: String,
        expected_hash: String,
    },
    MissingConjecturalDependency {
        theorem: String,
        file: String,
    },
    IncompleteTheorem {
        theorem: String,
        file: String,
        status: String,
    },
    MissingGhostPruningBindings,
    MissingGhostBinding {
        function: String,
    },
    UnknownGhostTheorem {
        function: String,
        lean_theorem: String,
    },
    IncompleteGhostTheorem {
        function: String,
        lean_theorem: String,
        status: String,
    },
    GhostTheoremHashMismatch {
        function: String,
        lean_theorem: String,
        expected: String,
        found: String,
    },
}

impl fmt::Display for ManifestValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ManifestValidationError::BoundsHashMismatch {
                manifest_hash,
                expected_hash,
            } => write!(
                f,
                "FATAL: Configuration mismatch. The proof manifest bounds hash ('{}') does not match current bounds_manifest.json hash ('{}').",
                manifest_hash, expected_hash
            ),
            ManifestValidationError::MissingConjecturalDependency { theorem, file } => write!(
                f,
                "FATAL: Conjectural theorem '{}' in '{}' lacks required 'hypothesis_dependency'. Compilation halted.",
                theorem, file
            ),
            ManifestValidationError::IncompleteTheorem {
                theorem,
                file,
                status,
            } => write!(
                f,
                "FATAL: Theorem '{}' in '{}' is incomplete (status: {}). Compilation halted.",
                theorem, file, status
            ),
            ManifestValidationError::MissingGhostPruningBindings => write!(
                f,
                "FATAL: proof_manifest.json is missing required 'ghost_pruning_bindings' field!"
            ),
            ManifestValidationError::MissingGhostBinding { function } => write!(
                f,
                "FATAL: Search pruning assumption '{}' lacks a matching Lean 4 manifest entry in ghost_pruning_bindings!",
                function
            ),
            ManifestValidationError::UnknownGhostTheorem {
                function,
                lean_theorem,
            } => write!(
                f,
                "FATAL: Search pruning assumption '{}' references unknown Lean theorem '{}'!",
                function, lean_theorem
            ),
            ManifestValidationError::IncompleteGhostTheorem {
                function,
                lean_theorem,
                status,
            } => write!(
                f,
                "FATAL: Lean theorem '{}' bound to pruning assumption '{}' is incomplete (status: {}). Compilation halted.",
                lean_theorem, function, status
            ),
            ManifestValidationError::GhostTheoremHashMismatch {
                function,
                lean_theorem,
                expected,
                found,
            } => write!(
                f,
                "FATAL: SHA-256 hash mismatch for Lean theorem '{}' bound to pruning assumption '{}'! Expected: '{}', Found in binding: '{}'",
                lean_theorem, function, expected, found
            ),
        }
    }
}

impl std::error::Error for ManifestValidationError {}

pub fn parse_proof_manifest(content: &str) -> Result<ProofManifest, serde_json::Error> {
    serde_json::from_str(content)
}

/// Validates a parsed `ProofManifest` using a strict allowlist:
/// - `bounds_manifest_hash` must match `current_bounds_manifest_hash`.
/// - Every theorem must have status `"proven"`, or status `"conjectural"` with a non-empty
///   trimmed `hypothesis_dependency`.
/// - `ghost_pruning_bindings` must be present and bind every entry in `REQUIRED_GHOST_FUNCTIONS`
///   to a `"proven"` theorem whose checksum matches `theorem_hash`.
pub fn validate_proof_manifest(
    proof_manifest: &ProofManifest,
    current_bounds_manifest_hash: &str,
) -> Result<(), ManifestValidationError> {
    if proof_manifest.bounds_manifest_hash != current_bounds_manifest_hash {
        return Err(ManifestValidationError::BoundsHashMismatch {
            manifest_hash: proof_manifest.bounds_manifest_hash.clone(),
            expected_hash: current_bounds_manifest_hash.to_string(),
        });
    }

    for thm in &proof_manifest.theorems {
        if thm.status == "conjectural" {
            if thm
                .hypothesis_dependency
                .as_ref()
                .is_none_or(|s| s.trim().is_empty())
            {
                return Err(ManifestValidationError::MissingConjecturalDependency {
                    theorem: thm.name.clone(),
                    file: thm.file.clone(),
                });
            }
        } else if thm.status != "proven" {
            return Err(ManifestValidationError::IncompleteTheorem {
                theorem: thm.name.clone(),
                file: thm.file.clone(),
                status: thm.status.clone(),
            });
        }
    }

    let bindings = proof_manifest
        .ghost_pruning_bindings
        .as_ref()
        .ok_or(ManifestValidationError::MissingGhostPruningBindings)?;

    let thm_map: HashMap<String, &Theorem> = proof_manifest
        .theorems
        .iter()
        .map(|t| (t.name.clone(), t))
        .collect();

    for fn_name in REQUIRED_GHOST_FUNCTIONS {
        let binding =
            bindings
                .get(*fn_name)
                .ok_or_else(|| ManifestValidationError::MissingGhostBinding {
                    function: (*fn_name).to_string(),
                })?;

        let target_thm = thm_map.get(&binding.lean_theorem).ok_or_else(|| {
            ManifestValidationError::UnknownGhostTheorem {
                function: (*fn_name).to_string(),
                lean_theorem: binding.lean_theorem.clone(),
            }
        })?;

        if target_thm.status != "proven" {
            return Err(ManifestValidationError::IncompleteGhostTheorem {
                function: (*fn_name).to_string(),
                lean_theorem: target_thm.name.clone(),
                status: target_thm.status.clone(),
            });
        }

        if target_thm.checksum != binding.theorem_hash {
            return Err(ManifestValidationError::GhostTheoremHashMismatch {
                function: (*fn_name).to_string(),
                lean_theorem: target_thm.name.clone(),
                expected: target_thm.checksum.clone(),
                found: binding.theorem_hash.clone(),
            });
        }
    }

    Ok(())
}
