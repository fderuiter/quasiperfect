// AUTO-GENERATED from schema_manifest.json. DO NOT EDIT.

pub const EXPORTED_SCHEMA_MANIFEST_HASH: &str =
    "026af890bdfd00f42bc668309a671dd0771116fb860bb79a81cbd933a68c37e1";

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
    pub sigma_mod72: u8,
    pub sigma_mod5: u8,
    pub special_factor_parity: u8,
    pub euler_num: Uint,
    pub euler_den: Uint,
    pub euler_overflowed: bool,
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
    pub sigma_mod72: u8,
    pub sigma_mod5: u8,
    pub special_factor_parity: u8,
    pub euler_num: String,
    pub euler_den: String,
    pub euler_overflowed: bool,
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
            sigma_mod72: p.sigma_mod72.clone(),
            sigma_mod5: p.sigma_mod5.clone(),
            special_factor_parity: p.special_factor_parity.clone(),
            euler_num: p.euler_num.to_string(),
            euler_den: p.euler_den.to_string(),
            euler_overflowed: p.euler_overflowed.clone(),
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
            sigma_mod72: self.sigma_mod72.clone(),
            sigma_mod5: self.sigma_mod5.clone(),
            special_factor_parity: self.special_factor_parity.clone(),
            euler_num: Uint::from_str_radix(&self.euler_num, 10).unwrap(),
            euler_den: Uint::from_str_radix(&self.euler_den, 10).unwrap(),
            euler_overflowed: self.euler_overflowed.clone(),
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
    pub sigma_mod72: u8,
    pub sigma_mod5: u8,
    pub special_factor_parity: u8,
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
            sigma_mod72: self.sigma_mod72.clone(),
            sigma_mod5: self.sigma_mod5.clone(),
            special_factor_parity: self.special_factor_parity.clone(),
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
    assert!(core::mem::offset_of!(PrefixTransport, sigma_mod72) == 204);
    assert!(core::mem::offset_of!(PrefixTransport, sigma_mod5) == 205);
    assert!(core::mem::offset_of!(PrefixTransport, special_factor_parity) == 206);
    assert!(core::mem::size_of::<PrefixTransport>() == 208);
};

#[derive(Clone, Debug)]
pub struct SidecarEvent {
    pub event: String,
    pub p: String,
    pub pow: u32,
}

#[derive(Serialize, Deserialize, Debug)]
pub struct SerializedSidecarEvent {
    pub event: String,
    pub p: String,
    pub pow: u32,
}

impl SerializedSidecarEvent {
    pub fn from_sidecarevent(p: &SidecarEvent) -> Self {
        Self {
            event: p.event.clone(),
            p: p.p.clone(),
            pow: p.pow.clone(),
        }
    }

    pub fn to_sidecarevent(&self) -> SidecarEvent {
        SidecarEvent {
            event: self.event.clone(),
            p: self.p.clone(),
            pow: self.pow.clone(),
        }
    }
}
