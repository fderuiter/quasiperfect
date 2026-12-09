use crate::schema_generated::Prefix;
use crate::types::Uint;
use smallvec::SmallVec;

#[derive(Clone, Debug, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub struct BitSet {
    pub blocks: Vec<u64>,
}

impl BitSet {
    pub fn new() -> Self {
        Self { blocks: Vec::new() }
    }

    pub fn from_blocks(blocks: Vec<u64>) -> Self {
        Self { blocks }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            blocks: Vec::with_capacity(capacity),
        }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.blocks.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.blocks.is_empty()
    }

    #[inline(always)]
    pub fn as_ptr(&self) -> *const u64 {
        self.blocks.as_ptr()
    }

    #[inline(always)]
    pub fn as_mut_ptr(&mut self) -> *mut u64 {
        self.blocks.as_mut_ptr()
    }

    /// Returns `true` if bit `idx` is set in this bitset, or `false` if cleared or out of bounds.
    #[inline(always)]
    pub fn contains(&self, idx: usize) -> bool {
        let word = idx / 64;
        if word >= self.blocks.len() {
            return false;
        }
        (self.blocks[word] & (1u64 << (idx % 64))) != 0
    }

    /// Returns the smallest bit index `>= start` that is set in this bitset,
    /// scanning at word granularity using `trailing_zeros`.
    #[inline(always)]
    pub fn next_set_bit(&self, start: usize) -> Option<usize> {
        let mut word_idx = start / 64;
        if word_idx >= self.blocks.len() {
            return None;
        }
        let bit_offset = start % 64;
        let mut word = self.blocks[word_idx] & (!0u64 << bit_offset);
        loop {
            if word != 0 {
                return Some(word_idx * 64 + word.trailing_zeros() as usize);
            }
            word_idx += 1;
            if word_idx >= self.blocks.len() {
                return None;
            }
            word = self.blocks[word_idx];
        }
    }

    /// Performs in-place bitwise AND with `mask`, recording cleared bits (diff) in `undo_diff`.
    #[inline(always)]
    pub fn intersect_with_undo(&mut self, mask: &[u64], undo_diff: &mut SmallVec<[u64; 16]>) {
        undo_diff.clear();
        let len = self.blocks.len().min(mask.len());
        for k in 0..len {
            let cleared = self.blocks[k] & !mask[k];
            undo_diff.push(cleared);
            self.blocks[k] &= mask[k];
        }
    }

    /// Reverts a previous `intersect_with_undo` operation by ORing back cleared bits.
    #[inline(always)]
    pub fn undo_intersect(&mut self, undo_diff: &[u64]) {
        let len = self.blocks.len().min(undo_diff.len());
        for k in 0..len {
            self.blocks[k] |= undo_diff[k];
        }
    }
}

impl std::ops::Deref for BitSet {
    type Target = [u64];
    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        &self.blocks
    }
}

impl std::ops::DerefMut for BitSet {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.blocks
    }
}

impl From<Vec<u64>> for BitSet {
    fn from(blocks: Vec<u64>) -> Self {
        Self { blocks }
    }
}

impl From<BitSet> for Vec<u64> {
    fn from(bs: BitSet) -> Self {
        bs.blocks
    }
}

pub struct PrefixStateSnapshot {
    pub n_l: Uint,
    pub s_l: Uint,
    pub last_idx: usize,
    pub factors_len: usize,
    pub sigma_factors_len: usize,
    pub sigma_factors_u64_len: usize,
    pub active_mask_diff: SmallVec<[u64; 16]>,
    pub sigma_mod24: u32,
    pub sigma_mod72: u8,
    pub sigma_mod5: u8,
    pub special_factor_parity: u8,
}

impl Prefix {
    /// Captures the current state into a lightweight snapshot and intersects `active_mask` in-place
    /// with `mask_to_apply`, recording the cleared bits for zero-allocation undo.
    pub fn capture_state_and_intersect(&mut self, mask_to_apply: &[u64]) -> PrefixStateSnapshot {
        let mut active_mask_diff = SmallVec::new();
        self.active_mask
            .intersect_with_undo(mask_to_apply, &mut active_mask_diff);
        PrefixStateSnapshot {
            n_l: self.n_l,
            s_l: self.s_l,
            last_idx: self.last_idx,
            factors_len: self.factors.len(),
            sigma_factors_len: self.sigma_factors.len(),
            sigma_factors_u64_len: self.sigma_factors_u64.len(),
            active_mask_diff,
            sigma_mod24: self.sigma_mod24,
            sigma_mod72: self.sigma_mod72,
            sigma_mod5: self.sigma_mod5,
            special_factor_parity: self.special_factor_parity,
        }
    }

    /// Captures the current state of the prefix into a lightweight snapshot without mutating bitset.
    #[cfg(test)]
    pub fn capture_state(&self) -> PrefixStateSnapshot {
        PrefixStateSnapshot {
            n_l: self.n_l,
            s_l: self.s_l,
            last_idx: self.last_idx,
            factors_len: self.factors.len(),
            sigma_factors_len: self.sigma_factors.len(),
            sigma_factors_u64_len: self.sigma_factors_u64.len(),
            active_mask_diff: SmallVec::new(),
            sigma_mod24: self.sigma_mod24,
            sigma_mod72: self.sigma_mod72,
            sigma_mod5: self.sigma_mod5,
            special_factor_parity: self.special_factor_parity,
        }
    }

    /// Restores the prefix state from a snapshot, truncating vectors and reverting bitset mutations in-place.
    pub fn restore_state(&mut self, snap: &PrefixStateSnapshot) {
        self.n_l = snap.n_l;
        self.s_l = snap.s_l;
        self.last_idx = snap.last_idx;
        self.factors.truncate(snap.factors_len);
        self.sigma_factors.truncate(snap.sigma_factors_len);
        self.sigma_factors_u64.truncate(snap.sigma_factors_u64_len);
        self.active_mask.undo_intersect(&snap.active_mask_diff);
        self.sigma_mod24 = snap.sigma_mod24;
        self.sigma_mod72 = snap.sigma_mod72;
        self.sigma_mod5 = snap.sigma_mod5;
        self.special_factor_parity = snap.special_factor_parity;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::UintExt;

    #[test]
    fn test_prefix_capture_and_restore_state() {
        let mut prefix = Prefix {
            n_l: Uint::from_u64(100),
            s_l: Uint::from_u64(200),
            last_idx: 5,
            factors: vec![3, 5, 7],
            sigma_factors: vec![Uint::from_u64(13), Uint::from_u64(31)],
            sigma_factors_u64: vec![13, 31],
            active_mask: BitSet::from_blocks(vec![0b101, 0b010]),
            sigma_mod24: 1,
            sigma_mod72: 49,
            sigma_mod5: 3,
            special_factor_parity: 1,
        };

        let snap = prefix.capture_state_and_intersect(&[0b001, 0b010]);

        // Check captured snapshot metadata
        assert_eq!(snap.n_l, Uint::from_u64(100));
        assert_eq!(snap.s_l, Uint::from_u64(200));
        assert_eq!(snap.last_idx, 5);
        assert_eq!(snap.factors_len, 3);
        assert_eq!(snap.sigma_factors_len, 2);
        assert_eq!(snap.sigma_factors_u64_len, 2);
        assert_eq!(snap.active_mask_diff.as_slice(), &[0b100, 0b000]);
        assert_eq!(prefix.active_mask.blocks, vec![0b001, 0b010]);
        assert_eq!(snap.sigma_mod24, 1);
        assert_eq!(snap.sigma_mod72, 49);
        assert_eq!(snap.sigma_mod5, 3);
        assert_eq!(snap.special_factor_parity, 1);

        // Mutate prefix state
        prefix.n_l = Uint::from_u64(999);
        prefix.s_l = Uint::from_u64(888);
        prefix.last_idx = 42;
        prefix.factors.push(11);
        prefix.factors.push(13);
        prefix.sigma_factors.push(Uint::from_u64(57));
        prefix.sigma_factors_u64.push(57);
        prefix.sigma_mod24 = 17;
        prefix.sigma_mod72 = 65;
        prefix.sigma_mod5 = 4;
        prefix.special_factor_parity = 0;

        // Restore state
        prefix.restore_state(&snap);

        // Assert restored values
        assert_eq!(prefix.n_l, Uint::from_u64(100));
        assert_eq!(prefix.s_l, Uint::from_u64(200));
        assert_eq!(prefix.last_idx, 5);
        assert_eq!(prefix.factors, vec![3, 5, 7]);
        assert_eq!(
            prefix.sigma_factors,
            vec![Uint::from_u64(13), Uint::from_u64(31)]
        );
        assert_eq!(prefix.sigma_factors_u64, vec![13, 31]);
        assert_eq!(prefix.active_mask.blocks, vec![0b101, 0b010]);
        assert_eq!(prefix.sigma_mod24, 1);
        assert_eq!(prefix.sigma_mod72, 49);
        assert_eq!(prefix.sigma_mod5, 3);
        assert_eq!(prefix.special_factor_parity, 1);
    }

    #[test]
    fn test_prefix_to_transport_non_null_ptrs() {
        let prefix_empty = Prefix {
            n_l: Uint::from_u64(100),
            s_l: Uint::from_u64(200),
            last_idx: 0,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: BitSet::new(),
            sigma_mod24: 0,
            sigma_mod72: 0,
            sigma_mod5: 0,
            special_factor_parity: 0,
        };
        let transport_empty = prefix_empty.to_transport();
        assert!(!transport_empty.sigma_factors.is_null());
        assert_eq!(transport_empty.sigma_factors_len, 0);

        let prefix_nonempty = Prefix {
            n_l: Uint::from_u64(100),
            s_l: Uint::from_u64(200),
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u64(13)],
            sigma_factors_u64: vec![13],
            active_mask: BitSet::from_blocks(vec![1]),
            sigma_mod24: 1,
            sigma_mod72: 1,
            sigma_mod5: 1,
            special_factor_parity: 0,
        };
        let transport_nonempty = prefix_nonempty.to_transport();
        assert!(!transport_nonempty.sigma_factors.is_null());
        assert_eq!(transport_nonempty.sigma_factors_len, 1);
    }

    #[test]
    fn test_bitset_methods() {
        let bs_empty = BitSet::new();
        assert!(bs_empty.is_empty());
        assert_eq!(bs_empty.len(), 0);

        let bs_cap = BitSet::with_capacity(16);
        assert!(bs_cap.is_empty());
        assert_eq!(bs_cap.len(), 0);

        let mut bs = BitSet::from_blocks(vec![0b1111, 0b1010]);
        assert!(!bs.is_empty());
        assert_eq!(bs.len(), 2);

        assert!(!bs.as_ptr().is_null());
        assert!(!bs.as_mut_ptr().is_null());

        // Deref & DerefMut
        assert_eq!(bs[0], 0b1111);
        bs[0] = 0b1100;
        assert_eq!(bs[0], 0b1100);

        // Conversions
        let vec_blocks: Vec<u64> = vec![1, 2, 3];
        let bs_converted: BitSet = vec_blocks.into();
        assert_eq!(bs_converted.len(), 3);
        let back_vec: Vec<u64> = bs_converted.into();
        assert_eq!(back_vec, vec![1, 2, 3]);

        // Prefix capture_state
        let prefix = Prefix {
            n_l: Uint::from_u64(10),
            s_l: Uint::from_u64(20),
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u64(4)],
            sigma_factors_u64: vec![4],
            active_mask: BitSet::from_blocks(vec![0b111]),
            sigma_mod24: 0,
            sigma_mod72: 0,
            sigma_mod5: 0,
            special_factor_parity: 0,
        };
        let snap = prefix.capture_state();
        assert_eq!(snap.n_l, Uint::from_u64(10));
        assert!(snap.active_mask_diff.is_empty());
    }

    #[test]
    fn test_bitset_contains_and_next_set_bit() {
        let empty = BitSet::new();
        assert!(!empty.contains(0));
        assert_eq!(empty.next_set_bit(0), None);

        let all_zero = BitSet::from_blocks(vec![0, 0, 0]);
        assert!(!all_zero.contains(0));
        assert!(!all_zero.contains(128));
        assert_eq!(all_zero.next_set_bit(0), None);

        // Bits set: 0, 5, 63 in word 0; none in word 1; 128 and 191 in word 2.
        let bs = BitSet::from_blocks(vec![
            (1u64 << 0) | (1u64 << 5) | (1u64 << 63),
            0,
            (1u64 << 0) | (1u64 << 63),
        ]);

        assert!(bs.contains(0));
        assert!(!bs.contains(1));
        assert!(bs.contains(5));
        assert!(bs.contains(63));
        assert!(!bs.contains(64));
        assert!(bs.contains(128));
        assert!(bs.contains(191));
        assert!(!bs.contains(192));

        assert_eq!(bs.next_set_bit(0), Some(0));
        assert_eq!(bs.next_set_bit(1), Some(5));
        assert_eq!(bs.next_set_bit(5), Some(5));
        assert_eq!(bs.next_set_bit(6), Some(63));
        assert_eq!(bs.next_set_bit(63), Some(63));
        // Skips empty middle word (64..128)
        assert_eq!(bs.next_set_bit(64), Some(128));
        assert_eq!(bs.next_set_bit(128), Some(128));
        assert_eq!(bs.next_set_bit(129), Some(191));
        assert_eq!(bs.next_set_bit(191), Some(191));
        assert_eq!(bs.next_set_bit(192), None);
        assert_eq!(bs.next_set_bit(1024), None);
    }
}
