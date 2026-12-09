// AUTO-GENERATED from schema_manifest.json. DO NOT EDIT.

pub const EXPORTED_SCHEMA_MANIFEST_HASH: &str =
    "d21baf13d18fefe70bcfe847daa7a881b20e0e80b3b133094319e7b3a83e2e0b";

use crate::state::BitSet;
use crate::types::Uint;
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

#[derive(Clone, Debug)]
pub struct Prefix {
    pub n_l: Uint,
    pub s_l: Uint,
    pub last_idx: usize,
    pub factors: Vec<u64>,
    pub sigma_factors: Vec<Uint>,
    pub sigma_factors_u64: Vec<u64>,
    pub active_mask: BitSet,
    pub sigma_mod24: u32,
}

#[derive(Serialize, Deserialize, Debug)]
pub struct SerializedPrefix {
    pub n_l: String,
    pub s_l: String,
    pub last_idx: usize,
    pub factors: Vec<u64>,
    pub sigma_factors: Vec<String>,
    pub sigma_factors_u64: Vec<u64>,
    pub active_mask: Vec<u64>,
    pub sigma_mod24: u32,
}

impl SerializedPrefix {
    pub fn from_prefix(p: &Prefix) -> Self {
        Self {
            n_l: p.n_l.to_string(),
            s_l: p.s_l.to_string(),
            last_idx: p.last_idx.clone(),
            factors: p.factors.clone(),
            sigma_factors: p.sigma_factors.iter().map(|x| x.to_string()).collect(),
            sigma_factors_u64: p.sigma_factors_u64.clone(),
            active_mask: p.active_mask.blocks.clone(),
            sigma_mod24: p.sigma_mod24.clone(),
        }
    }

    pub fn to_prefix(&self) -> Prefix {
        Prefix {
            n_l: Uint::from_str_radix(&self.n_l, 10).unwrap(),
            s_l: Uint::from_str_radix(&self.s_l, 10).unwrap(),
            last_idx: self.last_idx.clone(),
            factors: self.factors.clone(),
            sigma_factors: self
                .sigma_factors
                .iter()
                .map(|x| Uint::from_str_radix(x, 10).unwrap())
                .collect(),
            sigma_factors_u64: self.sigma_factors_u64.clone(),
            active_mask: BitSet::from_blocks(self.active_mask.clone()),
            sigma_mod24: self.sigma_mod24.clone(),
        }
    }
}

#[repr(C)]
#[derive(Clone, Debug)]
pub struct PrefixTransport {
    pub n_l: crate::lean_ffi::U512Data,
    pub s_l: crate::lean_ffi::U512Data,
    pub last_idx: usize,
    pub factors: *const u64,
    pub factors_len: usize,
    pub sigma_factors: *const crate::lean_ffi::U512Data,
    pub sigma_factors_len: usize,
    pub sigma_factors_u64: *const u64,
    pub sigma_factors_u64_len: usize,
    pub active_mask: *const u64,
    pub active_mask_len: usize,
    pub sigma_mod24: u32,
}

impl Prefix {
    pub fn to_transport(&self) -> PrefixTransport {
        PrefixTransport {
            n_l: {
                let bytes = self.n_l.to_le_bytes();
                crate::lean_ffi::bytes_to_words::<
                    { crate::lean_ffi::LIMB_COUNT * 8 },
                    { crate::lean_ffi::LIMB_COUNT },
                >(&bytes)
            },
            s_l: {
                let bytes = self.s_l.to_le_bytes();
                crate::lean_ffi::bytes_to_words::<
                    { crate::lean_ffi::LIMB_COUNT * 8 },
                    { crate::lean_ffi::LIMB_COUNT },
                >(&bytes)
            },
            last_idx: self.last_idx.clone(),
            factors: self.factors.as_ptr(),
            factors_len: self.factors.len(),
            sigma_factors: self.sigma_factors.as_ptr() as *const _,
            sigma_factors_len: self.sigma_factors.len(),
            sigma_factors_u64: self.sigma_factors_u64.as_ptr(),
            sigma_factors_u64_len: self.sigma_factors_u64.len(),
            active_mask: self.active_mask.as_ptr(),
            active_mask_len: self.active_mask.len(),
            sigma_mod24: self.sigma_mod24.clone(),
        }
    }
}

const _: () = {
    assert!(core::mem::offset_of!(PrefixTransport, n_l) == 0);
    assert!(core::mem::offset_of!(PrefixTransport, s_l) == 64);
    assert!(core::mem::offset_of!(PrefixTransport, last_idx) == 128);
    assert!(core::mem::offset_of!(PrefixTransport, factors) == 136);
    assert!(core::mem::offset_of!(PrefixTransport, factors_len) == 144);
    assert!(core::mem::offset_of!(PrefixTransport, sigma_factors) == 152);
    assert!(core::mem::offset_of!(PrefixTransport, sigma_factors_len) == 160);
    assert!(core::mem::offset_of!(PrefixTransport, sigma_factors_u64) == 168);
    assert!(core::mem::offset_of!(PrefixTransport, sigma_factors_u64_len) == 176);
    assert!(core::mem::offset_of!(PrefixTransport, active_mask) == 184);
    assert!(core::mem::offset_of!(PrefixTransport, active_mask_len) == 192);
    assert!(core::mem::offset_of!(PrefixTransport, sigma_mod24) == 200);
    assert!(core::mem::size_of::<PrefixTransport>() == 208);
};
