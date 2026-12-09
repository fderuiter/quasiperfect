//! Data model mirroring `UALBF/QPN/HagisCohenCore.lean` one-to-one.

use super::verifier::sigma_pp;
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaEntry {
    pub p: u64,
    pub e: u32,
    pub fixed: bool,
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
