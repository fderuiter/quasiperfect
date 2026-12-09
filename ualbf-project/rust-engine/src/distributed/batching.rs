use crate::math::factorization::CompositenessWitness;
use crate::sidecar_resolver::UnresolvedCandidateRecord;

use super::protocol::Message;

/// Pure byte-budgeted chunk builder that accumulates items into batches without
/// exceeding `max_bytes` per non-empty batch.
pub(super) struct ByteBudgetBatcher<B> {
    max_bytes: usize,
    cur_bytes: usize,
    current: B,
    completed: Vec<B>,
}

impl<B: Default> ByteBudgetBatcher<B> {
    pub(super) fn new(max_bytes: usize) -> Self {
        Self {
            max_bytes,
            cur_bytes: 0,
            current: B::default(),
            completed: Vec::new(),
        }
    }

    pub(super) fn push<F>(&mut self, item_bytes: usize, insert: F)
    where
        F: FnOnce(&mut B),
    {
        if self.cur_bytes > 0 && self.cur_bytes.saturating_add(item_bytes) > self.max_bytes {
            self.completed.push(std::mem::take(&mut self.current));
            self.cur_bytes = 0;
        }
        insert(&mut self.current);
        self.cur_bytes = self.cur_bytes.saturating_add(item_bytes);
    }

    pub(super) fn finish<P>(mut self, is_non_empty: P) -> Vec<B>
    where
        P: FnOnce(&B) -> bool,
    {
        if is_non_empty(&self.current) {
            self.completed.push(self.current);
        }
        self.completed
    }
}

/// Splits lattice and compositeness witnesses into byte-budgeted `Message::WitnessBatch` frames.
pub(super) fn build_witness_batches(
    work_unit_id: usize,
    attempt_id: u64,
    lattice_witnesses: Vec<serde_json::Value>,
    compositeness_witnesses: Vec<CompositenessWitness>,
    max_batch_bytes: usize,
) -> Vec<Message> {
    if lattice_witnesses.is_empty() && compositeness_witnesses.is_empty() {
        return Vec::new();
    }

    let mut batcher: ByteBudgetBatcher<(Vec<serde_json::Value>, Vec<CompositenessWitness>)> =
        ByteBudgetBatcher::new(max_batch_bytes);

    for lw in lattice_witnesses {
        let sz = serde_json::to_vec(&lw).map(|v| v.len()).unwrap_or(128);
        batcher.push(sz, |(lat, _)| lat.push(lw));
    }

    for cw in compositeness_witnesses {
        let sz = serde_json::to_vec(&cw).map(|v| v.len()).unwrap_or(64);
        batcher.push(sz, |(_, comp)| comp.push(cw));
    }

    batcher
        .finish(|(lat, comp)| !lat.is_empty() || !comp.is_empty())
        .into_iter()
        .map(
            |(lattice_witnesses, compositeness_witnesses)| Message::WitnessBatch {
                work_unit_id,
                attempt_id,
                lattice_witnesses,
                compositeness_witnesses,
            },
        )
        .collect()
}

/// Splits unresolved sidecar candidate records into byte-budgeted `Message::SidecarBatch` frames.
pub(super) fn build_sidecar_batches(
    work_unit_id: usize,
    attempt_id: u64,
    candidates: Vec<UnresolvedCandidateRecord>,
    max_batch_bytes: usize,
) -> Vec<Message> {
    if candidates.is_empty() {
        return Vec::new();
    }

    let mut batcher: ByteBudgetBatcher<Vec<UnresolvedCandidateRecord>> =
        ByteBudgetBatcher::new(max_batch_bytes);

    for rec in candidates {
        let sz = serde_json::to_vec(&rec).map(|v| v.len()).unwrap_or(128);
        batcher.push(sz, |batch| batch.push(rec));
    }

    batcher
        .finish(|batch| !batch.is_empty())
        .into_iter()
        .map(|candidates| Message::SidecarBatch {
            work_unit_id,
            attempt_id,
            candidates,
        })
        .collect()
}
