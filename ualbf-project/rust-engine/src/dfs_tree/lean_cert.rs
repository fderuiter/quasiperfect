use crate::dfs_tree::proof_tree::{
    build_proof_tree_node, build_skeleton_node, CertBranchState, ProofTreeBuildCtx, ProofTreeError,
};
use crate::proof_tree_io::{CertBranchCtx, CertLeafReason, CertTreeNode};
use crate::types::Uint;
use rayon::prelude::*;
use std::fmt::Write as FmtWrite;
use std::path::{Path, PathBuf};

/// Summary of a successfully emitted sharded Lean 4 certificate module suite.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanCertSummary {
    pub bound: String,
    pub module_prefix: String,
    pub namespace: String,
    pub shard_count: usize,
    pub assembly_path: PathBuf,
    pub shard_paths: Vec<PathBuf>,
}

/// Detects whether `bound` is an exact power of 10 (`10^k`, `k >= 1`) and returns `Some(k)`.
pub fn exact_power_of_ten(bound: Uint) -> Option<u32> {
    let s = bound.to_string();
    let bytes = s.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'1' && bytes[1..].iter().all(|&b| b == b'0') {
        Some((bytes.len() - 1) as u32)
    } else {
        None
    }
}

/// Derives the Lean module prefix (e.g. `Bound10Cert` for `10^10`) from `bound`.
pub fn lean_cert_module_prefix(bound: Uint) -> String {
    if let Some(exp) = exact_power_of_ten(bound) {
        format!("Bound{}Cert", exp)
    } else {
        format!("Bound{}Cert", bound)
    }
}

/// Infers the Lean namespace prefix from `out_dir` (e.g. `.../UALBF/Certificate` ->
/// `UALBF.Certificate`), defaulting to `UALBF.Certificate`.
pub fn infer_lean_namespace(out_dir: &Path) -> String {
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
    "UALBF.Certificate".to_string()
}

fn write_nat_list(out: &mut String, xs: &[u64]) {
    out.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}", x);
    }
    out.push(']');
}

fn write_pair_list(out: &mut String, xs: &[(u64, u32)]) {
    out.push('[');
    for (i, (a, b)) in xs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "({}, {})", a, b);
    }
    out.push(']');
}

fn write_branch_ctx(out: &mut String, ctx: &CertBranchCtx, indent: usize) {
    let pad = " ".repeat(indent);
    let _ = writeln!(out, "{}{{ exactVals := ", pad);
    out.pop(); // remove trailing newline
    write_pair_list(out, &ctx.exact_vals);
    let _ = writeln!(out);
    let _ = writeln!(out, "{}  prefixProd := {}", pad, ctx.prefix_prod);
    let _ = writeln!(out, "{}  sigmaPrefix := {}", pad, ctx.sigma_prefix);
    let _ = write!(out, "{}  excluded := ", pad);
    write_nat_list(out, &ctx.excluded);
    let _ = writeln!(out);
    let _ = write!(out, "{}  higherDivs := ", pad);
    write_pair_list(out, &ctx.higher_divs);
    let _ = writeln!(out);
    let _ = writeln!(out, "{}  minPrime := {}", pad, ctx.min_prime);
    match ctx.fixed_suffix {
        None => {
            let _ = write!(out, "{}  fixedSuffix := none }}", pad);
        }
        Some(z) => {
            let _ = write!(out, "{}  fixedSuffix := some {} }}", pad, z);
        }
    }
}

pub(crate) fn write_leaf_reason(out: &mut String, reason: &CertLeafReason) {
    match reason {
        CertLeafReason::TargetBound => out.push_str(".targetBound"),
        CertLeafReason::SieveMod8 { p, e, q } => {
            let _ = write!(out, "(.sieveMod8 {} {} {})", p, e, q);
        }
        CertLeafReason::SieveMod3 { p, e } => {
            let _ = write!(out, "(.sieveMod3 {} {})", p, e);
        }
        CertLeafReason::SieveMod5 { p, e } => {
            let _ = write!(out, "(.sieveMod5 {} {})", p, e);
        }
        CertLeafReason::TouchardMod24 => out.push_str(".touchardMod24"),
        CertLeafReason::TouchardMod72 => out.push_str(".touchardMod72"),
        CertLeafReason::Mod5Reachability => out.push_str(".mod5Reachability"),
        CertLeafReason::SpecialFactorParity => out.push_str(".specialFactorParity"),
        CertLeafReason::PrasadSunitha {
            prime_limit,
            components,
        } => {
            let _ = write!(out, "(.prasadSunitha {} ", prime_limit);
            write_nat_list(out, components);
            out.push(')');
        }
        CertLeafReason::EulerCeiling => out.push_str(".eulerCeiling"),
        CertLeafReason::Coprime3Omega8 {
            prime_limit,
            components,
        } => {
            let _ = write!(out, "(.coprime3Omega8 {} ", prime_limit);
            write_nat_list(out, components);
            out.push(')');
        }
        CertLeafReason::Div3Omega7 {
            prime_limit,
            components,
        } => {
            let _ = write!(out, "(.div3Omega7 {} ", prime_limit);
            write_nat_list(out, components);
            out.push(')');
        }
        CertLeafReason::Mod8ExpBound { p, e } => {
            let _ = write!(out, "(.mod8ExpBound {} {})", p, e);
        }
        CertLeafReason::SuffixCongruence => out.push_str(".suffixCongruence"),
        CertLeafReason::DirectCheck => out.push_str(".directCheck"),
        CertLeafReason::AbundancyOverflow => out.push_str(".abundancyOverflow"),
        CertLeafReason::AbundancyStarvation { qs, threshold } => {
            out.push_str("(.abundancyStarvation ");
            write_nat_list(out, qs);
            let _ = write!(out, " {})", threshold);
        }
        CertLeafReason::AbundancyTailBound { qs, threshold } => {
            out.push_str("(.abundancyTailBound ");
            write_nat_list(out, qs);
            let _ = write!(out, " {})", threshold);
        }
        CertLeafReason::PrefixSigmaCoprime { d } => {
            let _ = write!(out, "(.prefixSigmaCoprime {})", d);
        }
        CertLeafReason::LastPrimeDiscriminant => out.push_str(".lastPrimeDiscriminant"),
        CertLeafReason::SinglePrimeQuadratic => out.push_str(".singlePrimeQuadratic"),
        CertLeafReason::TwoPrimeTerminal { p_lo, p_hi } => {
            let _ = write!(out, "(.twoPrimeTerminal {} {})", p_lo, p_hi);
        }
        CertLeafReason::ThreePrimeTerminal { p_lo, p_hi } => {
            let _ = write!(out, "(.threePrimeTerminal {} {})", p_lo, p_hi);
        }
    }
}

fn write_cert_tree(out: &mut String, node: &CertTreeNode, indent: usize) {
    let pad = " ".repeat(indent);
    match node {
        CertTreeNode::Leaf { reason } => {
            let _ = write!(out, "{}(.leaf ", pad);
            write_leaf_reason(out, reason);
            out.push(')');
        }
        CertTreeNode::ShardRef { shard_id } => {
            let _ = write!(out, "{}(.shardRef \"{}\")", pad, shard_id);
        }
        CertTreeNode::SplitPrimePower {
            p,
            e,
            not_div,
            exact,
            higher,
        } => {
            let _ = writeln!(out, "{}(.splitPrimePower {} {}", pad, p, e);
            write_cert_tree(out, not_div, indent + 2);
            out.push('\n');
            write_cert_tree(out, exact, indent + 2);
            out.push('\n');
            write_cert_tree(out, higher, indent + 2);
            out.push(')');
        }
        CertTreeNode::SplitMinPrime {
            p_max,
            no_more,
            children,
            tail,
        } => {
            let _ = writeln!(out, "{}(.splitMinPrime {}", pad, p_max);
            write_cert_tree(out, no_more, indent + 2);
            out.push('\n');
            if children.is_empty() {
                let _ = writeln!(out, "{}  []", pad);
            } else {
                let _ = writeln!(out, "{}  [", pad);
                for (i, child) in children.iter().enumerate() {
                    let _ = writeln!(out, "{}    ({},", pad, child.p);
                    write_cert_tree(out, &child.tree, indent + 6);
                    if i + 1 < children.len() {
                        out.push_str("),\n");
                    } else {
                        out.push_str(")\n");
                    }
                }
                let _ = writeln!(out, "{}  ]", pad);
            }
            write_cert_tree(out, tail, indent + 2);
            out.push(')');
        }
        CertTreeNode::BranchNextPrime {
            p_max,
            no_more,
            children,
            tail,
        } => {
            let _ = writeln!(out, "{}(.branchNextPrime {}", pad, p_max);
            write_cert_tree(out, no_more, indent + 2);
            out.push('\n');
            if children.is_empty() {
                let _ = writeln!(out, "{}  []", pad);
            } else {
                let _ = writeln!(out, "{}  [", pad);
                for (i, child) in children.iter().enumerate() {
                    let _ = writeln!(out, "{}    ({},", pad, child.p);
                    write_cert_tree(out, &child.tree, indent + 6);
                    if i + 1 < children.len() {
                        out.push_str("),\n");
                    } else {
                        out.push_str(")\n");
                    }
                }
                let _ = writeln!(out, "{}  ]", pad);
            }
            write_cert_tree(out, tail, indent + 2);
            out.push(')');
        }
        CertTreeNode::SplitBipartition { z_max, children } => {
            let _ = writeln!(out, "{}(.splitBipartition {}", pad, z_max);
            if children.is_empty() {
                let _ = write!(out, "{}  []", pad);
            } else {
                let _ = writeln!(out, "{}  [", pad);
                for (i, child) in children.iter().enumerate() {
                    let _ = writeln!(out, "{}    ({},", pad, child.z);
                    write_cert_tree(out, &child.tree, indent + 6);
                    if i + 1 < children.len() {
                        out.push_str("),\n");
                    } else {
                        out.push_str(")\n");
                    }
                }
                let _ = write!(out, "{}  ]", pad);
            }
            out.push(')');
        }
    }
}

fn render_shard_module(
    namespace: &str,
    shard_module_name: &str,
    shard_id: &str,
    bound_str: &str,
    ctx: &CertBranchCtx,
    tree: &CertTreeNode,
) -> String {
    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "import UALBF.Certificate.Core");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "/-! Auto-generated pure-kernel certificate shard `{}` for `N ≤ {}`.",
        shard_id, bound_str
    );
    let _ = writeln!(
        out,
        "    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide`. -/"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {}.{}", namespace, shard_module_name);
    let _ = writeln!(out);
    let _ = writeln!(out, "open UALBF.Certificate");
    let _ = writeln!(out);
    let _ = writeln!(out, "def shardCtx : BranchCtx :=");
    write_branch_ctx(&mut out, ctx, 2);
    let _ = writeln!(out);
    let _ = writeln!(out);
    let _ = writeln!(out, "def shardTree : CertTree :=");
    write_cert_tree(&mut out, tree, 2);
    let _ = writeln!(out);
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem shard_ok : checkShardTree shardTree shardCtx {} = true := by",
        bound_str
    );
    let _ = writeln!(out, "  decide");
    let _ = writeln!(out);
    let _ = writeln!(out, "end {}.{}", namespace, shard_module_name);
    out
}

fn render_assembly_module(
    namespace: &str,
    module_prefix: &str,
    bound: Uint,
    skeleton: &CertTreeNode,
    shards: &[(String, String)], // (shard_id, shard_module_name)
) -> String {
    let bound_str = bound.to_string();
    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "import UALBF.Certificate.Soundness");
    for (_, shard_mod) in shards {
        let _ = writeln!(out, "import {}.{}", namespace, shard_mod);
    }
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "/-! Auto-generated pure-kernel sharded certificate assembly for `N ≤ {}`.",
        bound_str
    );
    let _ = writeln!(
        out,
        "    Verified strictly by Lean 4 kernel `decide` (zero `native_decide`, zero `sorry`). -/"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace {}.{}", namespace, module_prefix);
    let _ = writeln!(out);
    let _ = writeln!(out, "open UALBF.Certificate");
    let _ = writeln!(out, "open UALBF.Certificate.Soundness");
    let _ = writeln!(out);
    let _ = writeln!(out, "def skeleton : CertTree :=");
    write_cert_tree(&mut out, skeleton, 2);
    let _ = writeln!(out);
    let _ = writeln!(out);
    if shards.is_empty() {
        let _ = writeln!(out, "def shardSpecs : List ShardSpec := []");
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "def shardMap : String → Option CertTree := fun _ => none"
        );
    } else {
        let _ = writeln!(out, "def shardSpecs : List ShardSpec :=");
        for (i, (shard_id, shard_mod)) in shards.iter().enumerate() {
            let lead = if i == 0 { "  [ " } else { "    " };
            let _ = writeln!(out, "{}{{ shardId := \"{}\"", lead, shard_id);
            let _ = writeln!(out, "      file := \"{}.lean\"", shard_mod);
            let _ = writeln!(out, "      sha256 := \"\"");
            let tail = if i + 1 < shards.len() { " }," } else { " } ]" };
            let _ = writeln!(
                out,
                "      expectedCtx := {}.{}.shardCtx{}",
                namespace, shard_mod, tail
            );
        }
        let _ = writeln!(out);
        let _ = writeln!(out, "def shardMap : String → Option CertTree");
        for (shard_id, shard_mod) in shards {
            let _ = writeln!(
                out,
                "  | \"{}\" => some {}.{}.shardTree",
                shard_id, namespace, shard_mod
            );
        }
        let _ = writeln!(out, "  | _ => none");
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "theorem skeleton_ok :");
    let _ = writeln!(
        out,
        "    checkSkeletonNode skeleton BranchCtx.root {} shardSpecs = true := by",
        bound_str
    );
    let _ = writeln!(out, "  decide");
    let _ = writeln!(out);
    let _ = writeln!(out, "theorem sharded_ok :");
    let _ = writeln!(
        out,
        "    checkShardedCert skeleton {} shardSpecs shardMap = true := by",
        bound_str
    );
    let _ = writeln!(out, "  unfold checkShardedCert");
    let _ = writeln!(out, "  rw [skeleton_ok]");
    match shards.len() {
        0 => {
            let _ = writeln!(out, "  rfl");
        }
        1 => {
            let _ = writeln!(
                out,
                "  simp only [shardSpecs, shardMap, List.all_cons, List.all_nil, Bool.true_and, Bool.and_true]"
            );
            let _ = writeln!(out, "  exact {}.{}.shard_ok", namespace, shards[0].1);
        }
        _ => {
            let _ = writeln!(
                out,
                "  simp only [shardSpecs, shardMap, List.all_cons, List.all_nil, Bool.true_and, Bool.and_true]"
            );
            let _ = write!(out, "  rw [");
            for (i, (_, shard_mod)) in shards.iter().enumerate() {
                if i > 0 {
                    out.push_str(",\n    ");
                }
                let _ = write!(out, "{}.{}.shard_ok", namespace, shard_mod);
            }
            let _ = writeln!(out, "]");
            let _ = writeln!(out, "  rfl");
        }
    }
    let _ = writeln!(out);
    if let Some(exp) = exact_power_of_ten(bound) {
        let _ = writeln!(
            out,
            "/-- Pure-kernel machine-checked lower bound: no quasiperfect number `N ≤ 10^{}` exists. -/",
            exp
        );
        let _ = writeln!(
            out,
            "theorem no_qpn_le_10_{} : ∀ N ≤ 10 ^ {}, ¬ IsQuasiperfect N :=",
            exp, exp
        );
        let _ = writeln!(
            out,
            "  checkShardedCert_sound skeleton {} shardSpecs shardMap sharded_ok",
            bound_str
        );
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "/-- Pure-kernel machine-checked lower bound: no quasiperfect number `N < 10^{}` exists. -/",
            exp
        );
        let _ = writeln!(
            out,
            "theorem no_qpn_lt_10_{} : ∀ N < 10 ^ {}, ¬ IsQuasiperfect N :=",
            exp, exp
        );
        let _ = writeln!(
            out,
            "  fun N hN => no_qpn_le_10_{} N (Nat.le_of_lt hN)",
            exp
        );
    } else {
        let _ = writeln!(
            out,
            "/-- Pure-kernel machine-checked lower bound: no quasiperfect number `N ≤ {}` exists. -/",
            bound_str
        );
        let _ = writeln!(
            out,
            "theorem no_qpn_le_{} : ∀ N ≤ {}, ¬ IsQuasiperfect N :=",
            bound_str, bound_str
        );
        let _ = writeln!(
            out,
            "  checkShardedCert_sound skeleton {} shardSpecs shardMap sharded_ok",
            bound_str
        );
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "/-- Pure-kernel machine-checked lower bound: no quasiperfect number `N < {}` exists. -/",
            bound_str
        );
        let _ = writeln!(
            out,
            "theorem no_qpn_lt_{} : ∀ N < {}, ¬ IsQuasiperfect N :=",
            bound_str, bound_str
        );
        let _ = writeln!(
            out,
            "  fun N hN => no_qpn_le_{} N (Nat.le_of_lt hN)",
            bound_str
        );
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "end {}.{}", namespace, module_prefix);
    out
}

fn write_text_atomic(path: &Path, content: &str) -> Result<(), ProofTreeError> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("lean_cert.lean");
    let tmp_path = parent.join(format!(".{}.tmp.{}", file_name, std::process::id()));
    std::fs::write(&tmp_path, content).map_err(|e| ProofTreeError::IoError {
        message: format!("failed to write '{}': {}", tmp_path.display(), e),
    })?;
    std::fs::rename(&tmp_path, path).map_err(|e| {
        let _ = std::fs::remove_file(&tmp_path);
        ProofTreeError::IoError {
            message: format!(
                "failed to atomically rename '{}' to '{}': {}",
                tmp_path.display(),
                path.display(),
                e
            ),
        }
    })
}

/// Deterministically emits a sharded pure-kernel Lean 4 certificate module suite into `out_dir`:
/// - Zero-Mathlib shard modules `<Prefix>Shard<i>.lean` (importing only `UALBF.Certificate.Core`)
/// - Assembly module `<Prefix>.lean` (importing `UALBF.Certificate.Soundness` + all shards)
pub fn emit_lean_sharded_cert(
    bound: Uint,
    out_dir: &Path,
    shard_depth: usize,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<LeanCertSummary, ProofTreeError> {
    std::fs::create_dir_all(out_dir).map_err(|e| ProofTreeError::IoError {
        message: format!(
            "failed to create Lean certificate output directory '{}': {}",
            out_dir.display(),
            e
        ),
    })?;

    let namespace = infer_lean_namespace(out_dir);
    let module_prefix = lean_cert_module_prefix(bound);
    let bound_str = bound.to_string();

    let mut skeleton_ctx = ProofTreeBuildCtx::new(shutdown_flag, emit_progress);
    let mut next_shard_idx = 0usize;
    let mut pending_shards = Vec::new();
    let skeleton_tree = build_skeleton_node(
        &CertBranchState::root(),
        bound,
        0,
        shard_depth,
        &mut next_shard_idx,
        &mut pending_shards,
        &mut skeleton_ctx,
    )?;

    if emit_progress {
        eprintln!(
            "[lean-cert] skeleton built for N <= {} (shards={}, prefix={}, namespace={})",
            bound_str,
            pending_shards.len(),
            module_prefix,
            namespace
        );
    }

    let shard_results: Vec<(String, String, PathBuf)> = pending_shards
        .par_iter()
        .enumerate()
        .map(|(idx, pending)| {
            let mut local_ctx = ProofTreeBuildCtx::new(shutdown_flag, false);
            let subtree = build_proof_tree_node(&pending.state, bound, &mut local_ctx)?;
            let expected_ctx = pending.state.to_cert_branch_ctx();
            let shard_mod = format!("{}Shard{}", module_prefix, idx);
            let shard_path = out_dir.join(format!("{}.lean", shard_mod));
            let content = render_shard_module(
                &namespace,
                &shard_mod,
                &pending.shard_id,
                &bound_str,
                &expected_ctx,
                &subtree,
            );
            write_text_atomic(&shard_path, &content)?;
            Ok((pending.shard_id.clone(), shard_mod, shard_path))
        })
        .collect::<Result<Vec<_>, ProofTreeError>>()?;

    let shard_meta: Vec<(String, String)> = shard_results
        .iter()
        .map(|(id, m, _)| (id.clone(), m.clone()))
        .collect();
    let shard_paths: Vec<PathBuf> = shard_results.into_iter().map(|(_, _, p)| p).collect();

    let assembly_path = out_dir.join(format!("{}.lean", module_prefix));
    let assembly_content = render_assembly_module(
        &namespace,
        &module_prefix,
        bound,
        &skeleton_tree,
        &shard_meta,
    );
    write_text_atomic(&assembly_path, &assembly_content)?;

    Ok(LeanCertSummary {
        bound: bound_str,
        module_prefix,
        namespace,
        shard_count: shard_paths.len(),
        assembly_path,
        shard_paths,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::UintExt;

    #[test]
    fn test_exact_power_of_ten_and_prefix() {
        assert_eq!(exact_power_of_ten(Uint::from_u64(10_000_000_000)), Some(10));
        assert_eq!(exact_power_of_ten(Uint::from_u64(1000)), Some(3));
        assert_eq!(exact_power_of_ten(Uint::from_u64(1)), None);
        assert_eq!(exact_power_of_ten(Uint::from_u64(105)), None);
        assert_eq!(
            lean_cert_module_prefix(Uint::from_u64(10_000_000_000)),
            "Bound10Cert"
        );
        assert_eq!(lean_cert_module_prefix(Uint::from_u64(500)), "Bound500Cert");
    }

    #[test]
    fn test_infer_lean_namespace() {
        assert_eq!(
            infer_lean_namespace(Path::new("lean4-proofs/UALBF/Certificate")),
            "UALBF.Certificate"
        );
        assert_eq!(
            infer_lean_namespace(Path::new("/tmp/custom_out")),
            "UALBF.Certificate"
        );
    }

    #[test]
    fn test_emit_lean_sharded_cert_b10_zero_mathlib_shards() {
        let dir = std::env::temp_dir().join(format!("ualbf_lean_cert_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let summary = emit_lean_sharded_cert(Uint::from_u64(10_000_000_000), &dir, 4, None, false)
            .expect("emit_lean_sharded_cert should succeed for B=10");

        assert_eq!(summary.bound, "10000000000");
        assert_eq!(summary.module_prefix, "Bound10Cert");
        assert!(summary.shard_count >= 1);
        assert!(summary.assembly_path.exists());

        for shard_path in &summary.shard_paths {
            let text = std::fs::read_to_string(shard_path).expect("shard file should be readable");
            let import_lines: Vec<&str> = text
                .lines()
                .filter(|line| line.trim_start().starts_with("import "))
                .collect();
            assert_eq!(import_lines, vec!["import UALBF.Certificate.Core"]);
            assert!(!text.contains("native_decide"));
            assert!(!text.contains("sorry"));
            assert!(text.contains("theorem shard_ok : checkShardTree shardTree shardCtx 10000000000 = true := by\n  decide\n"));
        }

        let assembly =
            std::fs::read_to_string(&summary.assembly_path).expect("assembly should be readable");
        assert!(assembly.contains("import UALBF.Certificate.Soundness\n"));
        assert!(assembly.contains("theorem no_qpn_lt_10_10 : ∀ N < 10 ^ 10, ¬ IsQuasiperfect N :="));
        let (_, assembly_body) = assembly
            .split_once("\nnamespace ")
            .expect("assembly should have namespace declaration");
        assert!(!assembly_body.contains("native_decide"));
        assert!(!assembly_body.contains("sorry"));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
