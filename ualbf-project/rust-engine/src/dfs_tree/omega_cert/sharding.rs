//! Skeleton construction, oversized subtree splitting, fuel propagation, and shard bin-packing.

use super::config::OmegaSearchConfig;
use super::model::{AbundancyState, ExpWitness, OmegaCert, OmegaEntry};
use super::prime_table::OmegaPrimeTable;
use super::search::{classify_branch_step, BranchDecision};
use super::verifier::{prepend_entry, update_entry};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug)]
pub(crate) struct PendingSubCert {
    pub id: usize,
    pub es: Vec<OmegaEntry>,
    pub last_p: u64,
    pub rem: usize,
}

pub(crate) type SkeletonBranchChild = (u64, u32, Vec<(u32, ExpWitness)>, SkeletonTree);

#[derive(Clone, Debug)]
pub(crate) enum SkeletonTree {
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

pub(crate) fn push_pending_leaf(
    pending: &mut Vec<PendingSubCert>,
    es: &[OmegaEntry],
    last_p: u64,
    rem: usize,
) -> SkeletonTree {
    let id = pending.len();
    pending.push(PendingSubCert {
        id,
        es: es.to_vec(),
        last_p,
        rem,
    });
    SkeletonTree::Leaf(id)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_skeleton(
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
        return push_pending_leaf(pending, es, last_p, rem);
    }

    match classify_branch_step(es, state, last_p, rem, cfg, table, false) {
        BranchDecision::Split(plan) => {
            let plan = *plan;
            let c_eq = build_skeleton(
                &plan.es_eq,
                &plan.state_eq,
                last_p,
                rem,
                depth + 1,
                cfg,
                table,
                pending,
            );
            let c_ge = build_skeleton(
                &plan.es_ge,
                &plan.state_ge,
                last_p,
                rem,
                depth + 1,
                cfg,
                table,
                pending,
            );
            SkeletonTree::SplitExp {
                idx: plan.idx,
                e_next: plan.e_next,
                wits: plan.wits,
                es: es.to_vec(),
                last_p,
                rem,
                c_eq: Box::new(c_eq),
                c_ge: Box::new(c_ge),
            }
        }
        BranchDecision::BranchNext { t, candidates, .. } => {
            let mut ps = Vec::with_capacity(candidates.len());
            for cand in candidates {
                let child = build_skeleton(
                    &cand.child_es,
                    &cand.child_state,
                    cand.p,
                    rem - 1,
                    depth + 1,
                    cfg,
                    table,
                    pending,
                );
                ps.push((cand.p, cand.e_init, cand.wits, child));
            }
            let c_tail = push_pending_leaf(pending, es, t - 1, rem);
            SkeletonTree::BranchNext {
                ps,
                t,
                es: es.to_vec(),
                last_p,
                rem,
                c_tail: Box::new(c_tail),
            }
        }
        BranchDecision::Abundant
        | BranchDecision::Deficient { .. }
        | BranchDecision::NoSplitAvailable
        | BranchDecision::MultilinearResolve { .. }
        | BranchDecision::TerminalRem1
        | BranchDecision::SweepRem2 => push_pending_leaf(pending, es, last_p, rem),
    }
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
pub(crate) fn split_oversized_skeleton(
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
                        let child_es = prepend_entry(&sc.es, child.p, child.e_init);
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

pub(crate) fn skeleton_fuel(skel: &SkeletonTree, fuel_by_id: &[usize]) -> usize {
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

pub(crate) fn assign_uniform_fuels(skel: &SkeletonTree, fuel: usize, out: &mut [usize]) {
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
pub(crate) fn pack_into_shards(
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
