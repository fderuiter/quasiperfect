use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};

/// Return the deterministic staged/committed sidecar JSONL path for a given work unit.
pub fn committed_sidecar_path(staging_dir: &Path, work_unit_id: usize) -> PathBuf {
    staging_dir.join(format!("committed_unit_{}_sidecar.jsonl", work_unit_id))
}

/// Atomically write a unit's unresolved candidate records as deterministic JSONL
/// (`SearchEvent::UnresolvedCandidate` per line) using write-rename with an
/// attempt-scoped temporary filename, optionally fsyncing the file before rename.
pub fn write_sidecar_records_atomic_with_sync(
    dest: &Path,
    attempt_id: u64,
    records: &[crate::sidecar_resolver::UnresolvedCandidateRecord],
    sync: bool,
) -> std::io::Result<()> {
    let mut sorted = records.to_vec();
    sorted.sort();
    sorted.dedup();

    let tmp_path = PathBuf::from(format!(
        "{}.attempt_{}.tmp",
        dest.to_string_lossy(),
        attempt_id
    ));
    let write_res = (|| -> std::io::Result<()> {
        {
            let file = std::fs::File::create(&tmp_path)?;
            let mut writer = BufWriter::new(file);
            for rec in sorted {
                let event = crate::events::SearchEvent::UnresolvedCandidate {
                    n_l: rec.n_l,
                    z: rec.z,
                    required_s_r: rec.required_s_r,
                    reason: rec.reason,
                };
                let line = serde_json::to_string(&event)
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
                writer.write_all(line.as_bytes())?;
                writer.write_all(b"\n")?;
            }
            writer.flush()?;
            if sync {
                writer.get_ref().sync_all()?;
            }
        }
        std::fs::rename(&tmp_path, dest)?;
        Ok(())
    })();
    if write_res.is_err() {
        let _ = std::fs::remove_file(&tmp_path);
    }
    write_res
}

/// Atomically write a unit's unresolved candidate records as deterministic JSONL
/// (`SearchEvent::UnresolvedCandidate` per line) using write-fsync-rename with an
/// attempt-scoped temporary filename.
pub fn write_sidecar_records_atomic(
    dest: &Path,
    attempt_id: u64,
    records: &[crate::sidecar_resolver::UnresolvedCandidateRecord],
) -> std::io::Result<()> {
    write_sidecar_records_atomic_with_sync(dest, attempt_id, records, true)
}

/// Deterministically merge Phase 1 `SearchEvent::Overflow` entries already present in
/// `output_path` with all committed per-unit sidecar files ordered by `work_unit_id`,
/// writing the canonical JSONL atomically to `output_path`.
pub fn merge_committed_sidecars(
    sidecar_paths: &[(usize, String)],
    output_path: &str,
) -> std::io::Result<()> {
    let mut overflow_lines: Vec<String> = Vec::new();
    if Path::new(output_path).exists() {
        let existing = std::fs::File::open(output_path)?;
        let reader = BufReader::new(existing);
        for line_res in reader.lines() {
            let line = line_res?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Ok(ev @ crate::events::SearchEvent::Overflow { .. }) =
                serde_json::from_str::<crate::events::SearchEvent>(trimmed)
            {
                let canonical = serde_json::to_string(&ev)
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
                overflow_lines.push(canonical);
            }
        }
    }
    overflow_lines.sort();
    overflow_lines.dedup();

    let mut sorted_paths = sidecar_paths.to_vec();
    sorted_paths.sort_by_key(|(unit_id, _)| *unit_id);

    let tmp_path = format!("{}.tmp", output_path);
    {
        let out_file = std::fs::File::create(&tmp_path)?;
        let mut writer = BufWriter::new(out_file);
        for line in &overflow_lines {
            writer.write_all(line.as_bytes())?;
            writer.write_all(b"\n")?;
        }
        for (_, path_str) in &sorted_paths {
            let p = Path::new(path_str);
            if !p.exists() {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::NotFound,
                    format!("Committed sidecar artifact missing: '{}'", path_str),
                ));
            }
            let in_file = std::fs::File::open(p)?;
            let reader = BufReader::new(in_file);
            for line_res in reader.lines() {
                let line = line_res?;
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    writer.write_all(trimmed.as_bytes())?;
                    writer.write_all(b"\n")?;
                }
            }
        }
        writer.flush()?;
        writer.get_ref().sync_all()?;
    }
    std::fs::rename(&tmp_path, output_path)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::SearchEvent;
    use crate::sidecar_resolver::UnresolvedCandidateRecord;
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            static COUNTER: AtomicU64 = AtomicU64::new(0);
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "ualbf_dist_sidecar_mod_{}_{}_{}",
                label,
                std::process::id(),
                id
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn test_write_and_merge_committed_sidecars_deterministic_and_fail_closed() {
        let tmp = TempDir::new("merge");
        let unit2_path = committed_sidecar_path(&tmp.0, 2);
        let unit0_path = committed_sidecar_path(&tmp.0, 0);

        // Write duplicate/unsorted records for unit 2 and unit 0
        let rec_b = UnresolvedCandidateRecord {
            n_l: "25".to_string(),
            z: "49".to_string(),
            required_s_r: "7".to_string(),
            reason: "r_b".to_string(),
        };
        let rec_a = UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: "15".to_string(),
            required_s_r: "1".to_string(),
            reason: "r_a".to_string(),
        };
        write_sidecar_records_atomic(&unit2_path, 1, &[rec_b.clone(), rec_a.clone(), rec_b])
            .unwrap();
        write_sidecar_records_atomic(&unit0_path, 2, &[rec_a]).unwrap();

        // Seed Phase 1 overflow line (with duplicate) and a stale non-overflow line
        let output_path = tmp.0.join("merged_sidecar.jsonl");
        let overflow = serde_json::to_string(&SearchEvent::Overflow {
            p: "12345".to_string(),
            pow: 2,
        })
        .unwrap();
        fs::write(
            &output_path,
            format!("{}\n{}\nnot-json-ignored\n", overflow, overflow),
        )
        .unwrap();

        // Pass units out of order to verify deterministic sort by work_unit_id
        merge_committed_sidecars(
            &[
                (2, unit2_path.to_string_lossy().into_owned()),
                (0, unit0_path.to_string_lossy().into_owned()),
            ],
            output_path.to_str().unwrap(),
        )
        .unwrap();

        let lines: Vec<String> = fs::read_to_string(&output_path)
            .unwrap()
            .lines()
            .map(|s| s.to_string())
            .collect();
        // 1 deduplicated overflow + 1 record from unit 0 + 2 deduplicated records from unit 2
        assert_eq!(lines.len(), 4);
        assert!(lines[0].contains("\"p\":\"12345\""));
        assert!(lines[1].contains("\"reason\":\"r_a\""));
        assert!(lines[2].contains("\"reason\":\"r_b\""));
        assert!(lines[3].contains("\"reason\":\"r_a\""));

        // Missing committed sidecar must fail closed with NotFound
        let missing_path = tmp.0.join("does_not_exist.jsonl");
        let err = merge_committed_sidecars(
            &[(99, missing_path.to_string_lossy().into_owned())],
            output_path.to_str().unwrap(),
        )
        .unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::NotFound);
    }
}
