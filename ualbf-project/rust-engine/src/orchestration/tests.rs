use super::certificate_emit::format_sharded_bundle_summary;
use super::init_config::write_starter_config_file;
use super::reporter::{run_buffered_reporter_loop, STDOUT_REPORTER_MAX_BATCH};
use crate::events::{send_event, SearchEvent};
use crate::{dfs_tree, policy};
use std::fs;
use std::io::{self, Write};
use std::sync::{Arc, Mutex};

#[derive(Clone, Default)]
struct CountingWriterState {
    bytes: Vec<u8>,
    flush_count: usize,
}

struct SharedCountingWriter {
    state: Arc<Mutex<CountingWriterState>>,
}

impl Write for SharedCountingWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.state.lock().unwrap().bytes.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.state.lock().unwrap().flush_count += 1;
        Ok(())
    }
}

#[test]
fn test_buffered_reporter_batches_flushes_and_delivers_all_critical_events() {
    let state = Arc::new(Mutex::new(CountingWriterState::default()));
    let capacity = 8;
    let (tx, rx) = crossbeam_channel::bounded::<SearchEvent>(capacity);

    // Pre-fill bounded channel with a burst of droppable progress events beyond capacity.
    for i in 0..64 {
        send_event(
            &tx,
            SearchEvent::StatusUpdate {
                c: i,
                total_weight_scaled: 100,
                comp: 1,
                pr: 0,
                active_str: "3".to_string(),
                prefixes: i,
                ap: 0,
            },
        );
    }
    assert_eq!(
        rx.len(),
        capacity,
        "Bounded reporter channel must cap queued progress events at capacity"
    );

    let writer_state = Arc::clone(&state);
    let handle = std::thread::spawn(move || {
        run_buffered_reporter_loop(
            rx,
            || SharedCountingWriter {
                state: Arc::clone(&writer_state),
            },
            STDOUT_REPORTER_MAX_BATCH,
        );
    });

    let critical_events = vec![
        SearchEvent::SearchScope {
            target_min_log10: 37,
            target_max_log10: 43,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
            exhaustive: true,
            omitted_tail_coverage: Some(true),
        },
        SearchEvent::Phase {
            phase: 2,
            name: "DFS".to_string(),
        },
        SearchEvent::Candidate {
            len: 2,
            factors_str: "225".to_string(),
            rem_str: String::new(),
        },
        SearchEvent::Overflow {
            p: "7".to_string(),
            pow: 2,
        },
        SearchEvent::UnresolvedCandidate {
            n_l: "9".to_string(),
            z: "5".to_string(),
            required_s_r: "19".to_string(),
            reason: "budget".to_string(),
        },
        SearchEvent::DFSInterrupted {
            total_branches: 10,
            ap: 1,
            rp: 2,
            bp: 0,
            math_interruptions: 1,
            error_metadata: "interrupted".to_string(),
            range: crate::distributed::RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            },
        },
        SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 2,
            bp: 0,
            math_interruptions: 0,
            range: crate::distributed::RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            },
        },
        SearchEvent::Done {
            target_min_log10: 37,
            target_max_log10: 43,
            elapsed_ms: 42,
            exhaustive: true,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
        },
    ];

    for event in critical_events {
        send_event(&tx, event);
    }

    drop(tx);
    handle.join().expect("Reporter thread must join cleanly");

    let guard = state.lock().unwrap();
    let output = String::from_utf8(guard.bytes.clone()).unwrap();
    let parsed: Vec<SearchEvent> = output
        .lines()
        .map(|line| serde_json::from_str::<SearchEvent>(line).unwrap())
        .collect();

    // At least the 8 pre-filled StatusUpdates + all 8 critical events were written.
    assert!(parsed.len() >= 16);
    // Batched flushing must perform strictly fewer flushes than individual events.
    assert!(
        guard.flush_count < parsed.len(),
        "Expected batched flushing ({} flushes for {} events)",
        guard.flush_count,
        parsed.len()
    );

    assert!(parsed
        .iter()
        .any(|e| matches!(e, SearchEvent::SearchScope { .. })));
    assert!(parsed
        .iter()
        .any(|e| matches!(e, SearchEvent::Phase { .. })));
    assert!(parsed
        .iter()
        .any(|e| matches!(e, SearchEvent::Candidate { .. })));
    assert!(parsed
        .iter()
        .any(|e| matches!(e, SearchEvent::Overflow { .. })));
    assert!(parsed
        .iter()
        .any(|e| matches!(e, SearchEvent::UnresolvedCandidate { .. })));
    assert!(parsed
        .iter()
        .any(|e| matches!(e, SearchEvent::DFSInterrupted { .. })));
    assert!(parsed
        .iter()
        .any(|e| matches!(e, SearchEvent::DFSComplete { .. })));
    assert!(parsed.iter().any(|e| matches!(e, SearchEvent::Done { .. })));
}

#[test]
fn test_write_starter_config_file_creates_new_and_refuses_overwrite() {
    let dir = std::env::temp_dir().join(format!(
        "ualbf_test_init_config_write_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    let target = dir.join("starter.json");
    let starter_json = policy::ConfigFile::starter_for_mode("standalone")
        .to_json_pretty()
        .expect("starter config should serialize");

    write_starter_config_file(&target, &starter_json)
        .expect("writing starter config to new path should succeed");
    let written = fs::read_to_string(&target).unwrap();
    assert_eq!(written, format!("{}\n", starter_json));

    let err = write_starter_config_file(&target, r#"{"mode": "worker"}"#)
        .expect_err("writing to an existing path must fail");
    assert!(
        err.contains("Refusing to overwrite existing configuration file"),
        "Unexpected error message: {}",
        err
    );
    assert_eq!(
        fs::read_to_string(&target).unwrap(),
        format!("{}\n", starter_json),
        "Existing configuration file must remain untouched"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_format_sharded_bundle_summary_emits_telemetry() {
    let summary = dfs_tree::ShardedBundleSummary {
        bound: "10000".to_string(),
        shard_count: 2,
        total_nodes: 10,
        total_leaves: 6,
        eliminated_branches: 25,
        manifest_path: std::path::PathBuf::from("/tmp/bundle/bundle_manifest.json"),
        root_sha256: "abc123".to_string(),
        manifest_sha256: "def456".to_string(),
    };
    let rendered = format_sharded_bundle_summary(&summary);
    assert!(rendered.contains("shards=2"));
    assert!(rendered.contains("total_nodes=10"));
    assert!(rendered.contains("total_leaves=6"));
    assert!(rendered.contains("eliminated_branches=25"));
    assert!(rendered.contains("compression_ratio=2.50"));
    assert!(rendered.contains("root_sha256=abc123"));
    assert!(rendered.contains("manifest_sha256=def456"));
}
