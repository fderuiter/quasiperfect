use crate::math::factorization::CompositenessWitness;
use crate::sidecar_resolver::UnresolvedCandidateRecord;
use std::io::Write;

#[cfg(test)]
use super::protocol::Message;

/// Pure byte-budgeted chunk builder that accumulates items into batches without
/// exceeding `max_bytes` per non-empty batch.
#[cfg(test)]
pub(super) struct ByteBudgetBatcher<B> {
    max_bytes: usize,
    cur_bytes: usize,
    current: B,
    completed: Vec<B>,
}

#[cfg(test)]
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
#[cfg(test)]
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
#[cfg(test)]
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

/// Serializes lattice and compositeness witnesses in a single pass into pre-encoded
/// `Message::WitnessBatch` JSON payloads bounded by `target_chunk_bytes`.
pub(super) fn encode_witness_batches_with<F>(
    work_unit_id: usize,
    attempt_id: u64,
    lattice_witnesses: &[serde_json::Value],
    compositeness_witnesses: &[CompositenessWitness],
    target_chunk_bytes: usize,
    mut emit: F,
) -> std::io::Result<()>
where
    F: FnMut(&[u8]) -> std::io::Result<()>,
{
    if lattice_witnesses.is_empty() && compositeness_witnesses.is_empty() {
        return Ok(());
    }

    const LATTICE_ONLY_SUFFIX: &[u8] = b"],\"compositeness_witnesses\":[]}}";
    const MID_SEPARATOR: &[u8] = b"],\"compositeness_witnesses\":[";
    const FINAL_SUFFIX: &[u8] = b"]}}";

    let mut frame_buf = Vec::with_capacity(target_chunk_bytes.min(64 * 1024));
    let mut item_buf = Vec::with_capacity(256);

    let write_lattice_header = |buf: &mut Vec<u8>| {
        buf.clear();
        let _ = write!(
            buf,
            "{{\"WitnessBatch\":{{\"work_unit_id\":{},\"attempt_id\":{},\"lattice_witnesses\":[",
            work_unit_id, attempt_id
        );
    };
    let write_comp_header = |buf: &mut Vec<u8>| {
        buf.clear();
        let _ = write!(
            buf,
            "{{\"WitnessBatch\":{{\"work_unit_id\":{},\"attempt_id\":{},\"lattice_witnesses\":[],\"compositeness_witnesses\":[",
            work_unit_id, attempt_id
        );
    };

    let mut lattice_count = 0usize;
    let mut comp_count = 0usize;

    if !lattice_witnesses.is_empty() {
        write_lattice_header(&mut frame_buf);
        for lw in lattice_witnesses {
            item_buf.clear();
            serde_json::to_writer(&mut item_buf, lw)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e.to_string()))?;
            let comma = usize::from(lattice_count > 0);
            if lattice_count > 0
                && frame_buf.len() + comma + item_buf.len() + LATTICE_ONLY_SUFFIX.len()
                    > target_chunk_bytes
            {
                frame_buf.extend_from_slice(LATTICE_ONLY_SUFFIX);
                emit(&frame_buf)?;
                write_lattice_header(&mut frame_buf);
                lattice_count = 0;
            }
            if lattice_count > 0 {
                frame_buf.push(b',');
            }
            frame_buf.extend_from_slice(&item_buf);
            lattice_count += 1;
        }
        frame_buf.extend_from_slice(MID_SEPARATOR);
    } else {
        write_comp_header(&mut frame_buf);
    }

    for cw in compositeness_witnesses {
        item_buf.clear();
        serde_json::to_writer(&mut item_buf, cw)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e.to_string()))?;
        let comma = usize::from(comp_count > 0);
        if (lattice_count > 0 || comp_count > 0)
            && frame_buf.len() + comma + item_buf.len() + FINAL_SUFFIX.len() > target_chunk_bytes
        {
            frame_buf.extend_from_slice(FINAL_SUFFIX);
            emit(&frame_buf)?;
            write_comp_header(&mut frame_buf);
            lattice_count = 0;
            comp_count = 0;
        }
        if comp_count > 0 {
            frame_buf.push(b',');
        }
        frame_buf.extend_from_slice(&item_buf);
        comp_count += 1;
    }

    if lattice_count > 0 || comp_count > 0 {
        frame_buf.extend_from_slice(FINAL_SUFFIX);
        emit(&frame_buf)?;
    }
    Ok(())
}

/// Serializes unresolved sidecar candidate records in a single pass into pre-encoded
/// `Message::SidecarBatch` JSON payloads bounded by `target_chunk_bytes`.
pub(super) fn encode_sidecar_batches_with<F>(
    work_unit_id: usize,
    attempt_id: u64,
    candidates: &[UnresolvedCandidateRecord],
    target_chunk_bytes: usize,
    mut emit: F,
) -> std::io::Result<()>
where
    F: FnMut(&[u8]) -> std::io::Result<()>,
{
    if candidates.is_empty() {
        return Ok(());
    }

    const FINAL_SUFFIX: &[u8] = b"]}}";

    let mut frame_buf = Vec::with_capacity(target_chunk_bytes.min(64 * 1024));
    let mut item_buf = Vec::with_capacity(256);

    let write_header = |buf: &mut Vec<u8>| {
        buf.clear();
        let _ = write!(
            buf,
            "{{\"SidecarBatch\":{{\"work_unit_id\":{},\"attempt_id\":{},\"candidates\":[",
            work_unit_id, attempt_id
        );
    };

    write_header(&mut frame_buf);
    let mut count = 0usize;

    for rec in candidates {
        item_buf.clear();
        serde_json::to_writer(&mut item_buf, rec)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e.to_string()))?;
        let comma = usize::from(count > 0);
        if count > 0
            && frame_buf.len() + comma + item_buf.len() + FINAL_SUFFIX.len() > target_chunk_bytes
        {
            frame_buf.extend_from_slice(FINAL_SUFFIX);
            emit(&frame_buf)?;
            write_header(&mut frame_buf);
            count = 0;
        }
        if count > 0 {
            frame_buf.push(b',');
        }
        frame_buf.extend_from_slice(&item_buf);
        count += 1;
    }

    if count > 0 {
        frame_buf.extend_from_slice(FINAL_SUFFIX);
        emit(&frame_buf)?;
    }
    Ok(())
}
