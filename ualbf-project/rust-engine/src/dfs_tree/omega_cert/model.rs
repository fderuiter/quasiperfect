//! Data model mirroring `UALBF/QPN/HagisCohenCore.lean` one-to-one.

use serde::{Deserialize, Serialize};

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
            | OmegaCert::LastPrimeRange { .. }
            | OmegaCert::MultilinearResolve { .. } => 1,
            OmegaCert::SplitExp { c_eq, c_ge, .. } => 1 + c_eq.node_count() + c_ge.node_count(),
            OmegaCert::BranchNext { ps, c_tail, .. } => {
                1 + c_tail.node_count() + ps.iter().map(|c| c.child.node_count()).sum::<usize>()
            }
            OmegaCert::P5Sweep { exceptions, .. } => 1 + btree_node_count(exceptions),
        }
    }

    /// Computes the exact minimum `fuel` required by `UALBF.QPN.HagisCohen.verifyCert`.
    pub fn required_fuel(&self) -> usize {
        match self {
            OmegaCert::Abundant
            | OmegaCert::Deficient { .. }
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
