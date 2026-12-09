#[allow(unused_imports)]
use super::checkpoint::*;
#[allow(unused_imports)]
use super::controller::*;
#[allow(unused_imports)]
use super::protocol::*;
#[allow(unused_imports)]
use super::worker::*;
use super::*;
use crate::math::factorization::CompositenessWitness;
use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use std::fs;

/// Panic-safe RAII temporary directory for distributed tests.
/// Automatically removes the directory and all nested checkpoint/trace/staging artifacts on Drop.
struct TempTestDir {
    path: PathBuf,
}

impl TempTestDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path =
            std::env::temp_dir().join(format!("ualbf_distributed_{}_{}_{}", prefix, pid, id));
        fs::create_dir_all(&path).expect("failed to create temporary test directory");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn path_str(&self, name: &str) -> String {
        self.path.join(name).to_string_lossy().into_owned()
    }
}

impl Drop for TempTestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn test_temp_test_dir_cleans_up_on_panic() {
    let created_path = Arc::new(Mutex::new(None::<PathBuf>));
    let path_slot = Arc::clone(&created_path);
    let result = std::panic::catch_unwind(move || {
        let tmp = TempTestDir::new("panic_cleanup");
        let file_path = tmp.path_str("checkpoint.json");
        fs::write(&file_path, "{}").unwrap();
        assert!(Path::new(&file_path).exists());
        *path_slot.lock().unwrap() = Some(tmp.path.clone());
        panic!("simulated test failure");
    });
    assert!(result.is_err());
    let dir_path = created_path.lock().unwrap().clone().unwrap();
    assert!(
        !dir_path.exists(),
        "TempTestDir must remove its directory even when a test panics"
    );
}

fn test_handshake_config() -> HandshakeConfig {
    HandshakeConfig::default_from_policy()
}

fn connect_and_handshake(
    addr: &str,
    token: &str,
    cfg: &HandshakeConfig,
) -> (TcpStream, Arc<Mutex<TcpStream>>) {
    let client = TcpStream::connect(addr).unwrap();
    let mut reader = client.try_clone().unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));
    perform_worker_handshake(&mut reader, &stream_mutex, token, cfg).unwrap();
    (reader, stream_mutex)
}

#[test]
fn test_save_and_load_checkpoint_unified() {
    let tmp = TempTestDir::new("unified");
    let temp_path = tmp.path_str("test_checkpoint_unified.json");

    let p1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1, 2],
        end_bound: vec![3, 4],
    };
    let p2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5, 6],
        end_bound: vec![7, 8],
    };
    let a1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![9, 10],
        end_bound: vec![11, 12],
    };

    // Create a dummy active_workers mapping and test parsing
    let schema = CheckpointSchema {
        active: vec![a1.clone()],
        pending: vec![p1.clone(), p2.clone()],
        completed: vec![],
        retries: vec![],
        committed_units: vec![],
        next_attempt_id: 1,
        handshake_config: None,
    };

    let json = serde_json::to_string(&schema).unwrap();
    fs::write(&temp_path, json).unwrap();

    // Load it back
    let default_units = vec![];
    let (loaded, completed, _retries, ok) = load_checkpoint_or_fallback(&temp_path, default_units);
    assert!(ok);
    assert!(completed.is_empty());
    // It should have: pending + active.
    // Since active is put at the end of the queue (pop priority): [p1, p2, a1]
    assert_eq!(loaded.len(), 3);
    assert_eq!(loaded[0].start_bound, vec![1, 2]);
    assert_eq!(loaded[1].start_bound, vec![5, 6]);
    assert_eq!(loaded[2].start_bound, vec![9, 10]); // Recovered active task priority!
}

#[test]
fn test_load_checkpoint_legacy_fallback() {
    let tmp = TempTestDir::new("legacy");
    let temp_path = tmp.path_str("test_checkpoint_legacy.json");

    let p1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1, 2],
        end_bound: vec![3, 4],
    };
    let p2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5, 6],
        end_bound: vec![7, 8],
    };

    let legacy_data = vec![p1, p2];
    let json = serde_json::to_string(&legacy_data).unwrap();
    fs::write(&temp_path, json).unwrap();

    // Load it back
    let default_units = vec![];
    let (loaded, completed, _retries, ok) = load_checkpoint_or_fallback(&temp_path, default_units);
    assert!(ok);
    assert!(completed.is_empty());
    assert_eq!(loaded.len(), 2);
    assert_eq!(loaded[0].start_bound, vec![1, 2]);
    assert_eq!(loaded[1].start_bound, vec![5, 6]);
}

#[test]
fn test_load_checkpoint_corrupt_fallback() {
    let tmp = TempTestDir::new("corrupt");
    let temp_path = tmp.path_str("test_checkpoint_corrupt.json");

    fs::write(&temp_path, "{invalid_json: true").unwrap();

    let p_default = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![99],
        end_bound: vec![100],
    };
    let default_units = vec![p_default.clone()];

    let (loaded, completed, _retries, ok) = load_checkpoint_or_fallback(&temp_path, default_units);
    assert!(!ok); // Rejected corrupt JSON
    assert!(completed.is_empty());
    assert_eq!(loaded.len(), 1);
    assert_eq!(loaded[0].start_bound, vec![99]);
}

#[test]
fn test_save_checkpoint_atomic() {
    let tmp = TempTestDir::new("atomic");
    let temp_path = tmp.path_str("test_checkpoint_atomic.json");

    let p1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1, 2],
        end_bound: vec![3, 4],
    };
    let a1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5, 6],
        end_bound: vec![7, 8],
    };
    let c1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![9, 10],
        end_bound: vec![11, 12],
    };

    let queue = vec![p1];
    let mut active_workers = HashMap::new();
    active_workers.insert(
        42,
        ActiveWorkerState {
            work_unit_id: 1,
            attempt_id: 1,
            active_task: a1,
            last_heartbeat: Instant::now(),
        },
    );

    let mut completed_set = HashSet::new();
    completed_set.insert(c1.clone());

    let mut retries = HashMap::new();
    retries.insert(c1, 1);

    save_checkpoint(
        &temp_path,
        &queue,
        &active_workers,
        &completed_set,
        &retries,
        &HashMap::new(),
        1,
    );

    // Verify test_checkpoint_atomic.json exists and contains correct content
    assert!(std::path::Path::new(&temp_path).exists());
    let content = fs::read_to_string(&temp_path).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.pending.len(), 1);
    assert_eq!(schema.active.len(), 1);
    assert_eq!(schema.completed.len(), 1);
    assert_eq!(schema.pending[0].start_bound, vec![1, 2]);
    assert_eq!(schema.active[0].start_bound, vec![5, 6]);
    assert_eq!(schema.completed[0].start_bound, vec![9, 10]);
}

#[test]
fn test_framing_length_prefix_roundtrip() {
    let msg = Message::RequestWork;
    let mut buf = Vec::new();
    write_framed_msg(&mut buf, &msg).unwrap();

    // Verify length prefix
    assert!(buf.len() > 4);
    let len_bytes: [u8; 4] = buf[..4].try_into().unwrap();
    let payload_len = u32::from_be_bytes(len_bytes) as usize;
    assert_eq!(payload_len, buf.len() - 4);

    // Read framed payload
    let mut cursor = std::io::Cursor::new(buf);
    let recv: Message = recv_message(&mut cursor).unwrap();
    match recv {
        Message::RequestWork => {}
        _ => panic!("Unexpected message type"),
    }
}

#[test]
fn test_coalesced_and_fragmented_frames() {
    let msg1 = Message::RequestWork;
    let msg2 = Message::Heartbeat;
    let msg3 = Message::WorkUnit(Some(WorkAssignment {
        work_unit_id: 7,
        attempt_id: 2,
        range: RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1, 2, 3],
            end_bound: vec![4, 5, 6],
        },
    }));

    let mut buf = Vec::new();
    write_framed_msg(&mut buf, &msg1).unwrap();
    write_framed_msg(&mut buf, &msg2).unwrap();
    write_framed_msg(&mut buf, &msg3).unwrap();

    let mut cursor = std::io::Cursor::new(buf);

    let r1: Message = recv_message(&mut cursor).unwrap();
    match r1 {
        Message::RequestWork => {}
        _ => panic!("Expected RequestWork"),
    }

    let r2: Message = recv_message(&mut cursor).unwrap();
    match r2 {
        Message::Heartbeat => {}
        _ => panic!("Expected Heartbeat"),
    }

    let r3: Message = recv_message(&mut cursor).unwrap();
    match r3 {
        Message::WorkUnit(Some(assignment)) => {
            assert_eq!(assignment.work_unit_id, 7);
            assert_eq!(assignment.attempt_id, 2);
            assert_eq!(assignment.range.start_bound, vec![1, 2, 3]);
            assert_eq!(assignment.range.end_bound, vec![4, 5, 6]);
        }
        _ => panic!("Expected WorkUnit"),
    }
}

#[test]
fn test_max_frame_bound_exceeded() {
    let mut buf = Vec::new();
    // Claim length = 17 MB (exceeds 16 MB limit)
    let huge_len: u32 = 17 * 1024 * 1024;
    buf.extend_from_slice(&huge_len.to_be_bytes());
    buf.extend_from_slice(&[0u8; 100]); // Dummy bytes

    let mut cursor = std::io::Cursor::new(buf);
    let res = read_framed_payload(&mut cursor);
    assert!(res.is_err());
    let err = res.unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("exceeds max frame limit"));
}

#[test]
fn test_corrupt_payload_graceful_error() {
    let mut buf = Vec::new();
    let payload = b"invalid json content {";
    let len_bytes = (payload.len() as u32).to_be_bytes();
    buf.extend_from_slice(&len_bytes);
    buf.extend_from_slice(payload);

    let mut cursor = std::io::Cursor::new(buf);
    let res: std::io::Result<Message> = recv_message(&mut cursor);
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().kind(), std::io::ErrorKind::InvalidData);
}

#[test]
fn test_tcp_controller_worker_end_to_end() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let local_addr = listener.local_addr().unwrap();

    let server_thread = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut reader = stream.try_clone().unwrap();
        let stream_mutex = Arc::new(Mutex::new(stream));

        // Receive RequestWork
        let msg: Message = recv_message(&mut reader).unwrap();
        match msg {
            Message::RequestWork => {}
            _ => panic!("Expected RequestWork"),
        }

        // Send WorkUnit
        let unit = WorkAssignment {
            work_unit_id: 0,
            attempt_id: 1,
            range: RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![10],
                end_bound: vec![20],
            },
        };
        send_message(&stream_mutex, &Message::WorkUnit(Some(unit))).unwrap();

        // Receive Event
        let msg2: Message = recv_message(&mut reader).unwrap();
        match msg2 {
            Message::Event(_) | Message::Heartbeat => {}
            _ => panic!("Expected Event or Heartbeat"),
        }
    });

    let client_stream = TcpStream::connect(local_addr).unwrap();
    let mut client_reader = client_stream.try_clone().unwrap();
    let client_mutex = Arc::new(Mutex::new(client_stream));

    // Send RequestWork
    send_message(&client_mutex, &Message::RequestWork).unwrap();

    // Recv WorkUnit
    let resp: Message = recv_message(&mut client_reader).unwrap();
    match resp {
        Message::WorkUnit(Some(assignment)) => {
            assert_eq!(assignment.range.start_bound, vec![10]);
            assert_eq!(assignment.range.end_bound, vec![20]);
        }
        _ => panic!("Expected WorkUnit"),
    }

    // Send Event
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::Phase {
            phase: 1,
            name: "Test".to_string(),
        }),
    )
    .unwrap();

    server_thread.join().unwrap();
}

#[test]
fn test_concurrent_mutex_writes() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let local_addr = listener.local_addr().unwrap();

    let num_threads = 10;
    let msgs_per_thread = 50;

    let server_thread = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut reader = stream.try_clone().unwrap();

        let total_expected = num_threads * msgs_per_thread;
        let mut received = 0;
        while received < total_expected {
            let msg: Message = recv_message(&mut reader).unwrap();
            match msg {
                Message::Heartbeat => received += 1,
                _ => panic!("Expected Heartbeat message"),
            }
        }
        assert_eq!(received, total_expected);
    });

    let client_stream = TcpStream::connect(local_addr).unwrap();
    let client_mutex = Arc::new(Mutex::new(client_stream));

    let mut handles = Vec::new();
    for _ in 0..num_threads {
        let mutex_clone = Arc::clone(&client_mutex);
        handles.push(thread::spawn(move || {
            for _ in 0..msgs_per_thread {
                send_message(&mutex_clone, &Message::Heartbeat).unwrap();
            }
        }));
    }

    for h in handles {
        h.join().unwrap();
    }

    server_thread.join().unwrap();
}

#[test]
fn test_run_controller_telemetry_and_ranges() {
    let _tmp = TempTestDir::new("telemetry");
    let checkpoint = _tmp.path_str("checkpoint_test_telemetry.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let unit2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![2],
        end_bound: vec![3],
    };

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![unit1, unit2], &checkpoint_clone)
    });

    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client_reader).unwrap();
    let work1 = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 5,
            rp: 2,
            bp: 1,
            math_interruptions: 1,
            range: work1.clone(),
        }),
    )
    .unwrap();

    // Task was re-queued due to math_interruptions > 0; request it again and complete it
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1_retry: Message = recv_message(&mut client_reader).unwrap();
    let work1_retry = match msg1_retry {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 5,
            rp: 3,
            bp: 1,
            math_interruptions: 0,
            range: work1_retry,
        }),
    )
    .unwrap();

    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client_reader).unwrap();
    let work2 = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 100,
            ap: 10,
            rp: 5,
            bp: 2,
            math_interruptions: 3,
            range: work2.clone(),
        }),
    )
    .unwrap();

    // Task was re-queued due to math_interruptions > 0; request it again and complete it
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2_retry: Message = recv_message(&mut client_reader).unwrap();
    let work2_retry = match msg2_retry {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 100,
            ap: 10,
            rp: 5,
            bp: 2,
            math_interruptions: 0,
            range: work2_retry,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 150);
    assert_eq!(telemetry.abundance_pruned, 15);
    assert_eq!(telemetry.raycast_pruned, 8);
    assert_eq!(telemetry.boundary_pruned, 3);
    assert_eq!(telemetry.math_interruptions, 0);
    assert_eq!(ranges.len(), 2);
}

#[test]
fn test_duplicate_work_request_requeues_task() {
    let _tmp = TempTestDir::new("duplicate");
    let checkpoint = _tmp.path_str("checkpoint_test_duplicate.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10],
        end_bound: vec![20],
    };
    let unit2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![20],
        end_bound: vec![30],
    };

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![unit1, unit2], &checkpoint_clone)
    });

    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    // First RequestWork
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client_reader).unwrap();
    let _first_work = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit on first request"),
    };

    // Send duplicate RequestWork before completing first_work
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client_reader).unwrap();
    let replacement_work = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit on duplicate request"),
    };

    // Complete the replacement work unit
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: replacement_work,
        }),
    )
    .unwrap();

    // Request and complete the remaining work unit
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg3: Message = recv_message(&mut client_reader).unwrap();
    let final_work = match msg3 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit on final request"),
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: final_work,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 100);
    assert_eq!(ranges.len(), 2);
}

#[test]
fn test_lagging_worker_event_rejection() {
    let _tmp = TempTestDir::new("lagging");
    let checkpoint = _tmp.path_str("checkpoint_test_lagging.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10],
        end_bound: vec![20],
    };

    let addr_clone = addr.clone();
    let unit1_clone = unit1.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![unit1_clone], &checkpoint_clone)
    });

    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client_reader).unwrap();
    let real_work = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    // Client attempts to report completion for an invalid / non-matching range [99, 100]
    let invalid_work = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![99],
        end_bound: vec![100],
    };

    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 50,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: invalid_work,
        }),
    )
    .unwrap();

    thread::sleep(Duration::from_millis(50));

    // Now report completion with the valid matching range so controller can finish
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 100,
            ap: 5,
            rp: 2,
            bp: 1,
            math_interruptions: 0,
            range: real_work,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 100);
    assert_eq!(ranges.len(), 1);
    assert_eq!(ranges[0], unit1);
}

#[test]
fn test_requeued_task_completion_deduplication() {
    let _tmp = TempTestDir::new("dedup");
    let checkpoint = _tmp.path_str("checkpoint_test_dedup.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![100],
        end_bound: vec![200],
    };
    let unit2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![200],
        end_bound: vec![300],
    };

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(
            &addr_clone,
            vec![unit1.clone(), unit2.clone()],
            &checkpoint_clone,
        )
    });

    thread::sleep(Duration::from_millis(50));

    // Client 1 connects and requests work
    let (mut client1_reader, client1_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client1_mutex, &Message::RequestWork).unwrap();
    let msg1: Message = recv_message(&mut client1_reader).unwrap();
    let work_assigned_to_c1 = match msg1 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    // Client 1 closes connection without completing (task is recovered by controller)
    drop(client1_reader);
    drop(client1_mutex);

    thread::sleep(Duration::from_millis(50));

    // Client 2 connects and requests work (gets recovered task)
    let (mut client2_reader, client2_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    send_message(&client2_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client2_reader).unwrap();
    let work_assigned_to_c2_first = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };
    assert_eq!(work_assigned_to_c1, work_assigned_to_c2_first);

    // Client 2 completes first task
    send_message(
        &client2_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 150,
            ap: 10,
            rp: 5,
            bp: 2,
            math_interruptions: 0,
            range: work_assigned_to_c2_first.clone(),
        }),
    )
    .unwrap();

    // Client 2 requests second task
    send_message(&client2_mutex, &Message::RequestWork).unwrap();
    let msg3: Message = recv_message(&mut client2_reader).unwrap();
    let work_assigned_to_c2_second = match msg3 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };

    // Client 2 completes second task
    send_message(
        &client2_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 250,
            ap: 20,
            rp: 10,
            bp: 4,
            math_interruptions: 0,
            range: work_assigned_to_c2_second,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 400);
    assert_eq!(ranges.len(), 2);
}

#[test]
fn test_bounded_task_requeue_on_dfs_interrupted() {
    let _tmp = TempTestDir::new("interrupted");
    let checkpoint = _tmp.path_str("checkpoint_test_interrupted.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10, 20],
        end_bound: vec![30, 40],
    };
    let work_units = vec![u1.clone()];

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, work_units, &checkpoint_clone)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    // 1st request -> work unit assigned
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg: Message = recv_message(&mut client_reader).unwrap();
    let task1 = match msg {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };
    assert_eq!(task1, u1);

    // 1st result -> DFSInterrupted
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSInterrupted {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 1,
            error_metadata: "Evaluation interruption".to_string(),
            range: task1.clone(),
        }),
    )
    .unwrap();

    thread::sleep(Duration::from_millis(50));

    // 2nd request -> task re-queued and reassigned
    send_message(&client_mutex, &Message::RequestWork).unwrap();
    let msg2: Message = recv_message(&mut client_reader).unwrap();
    let task2 = match msg2 {
        Message::WorkUnit(Some(u)) => u.range,
        _ => panic!("Expected WorkUnit"),
    };
    assert_eq!(task2, u1);

    // 2nd result -> DFSComplete
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 20,
            ap: 2,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: task2,
        }),
    )
    .unwrap();

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(is_complete);
    assert_eq!(telemetry.total_branches, 20);
    assert_eq!(telemetry.abundance_pruned, 2);
    assert_eq!(telemetry.math_interruptions, 0);
    assert_eq!(ranges.len(), 1);
}

#[test]
fn test_bounded_task_requeue_exceed_max_retries() {
    let _tmp = TempTestDir::new("exceed");
    let checkpoint = _tmp.path_str("checkpoint_test_exceed.json");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![100, 200],
        end_bound: vec![300, 400],
    };
    let work_units = vec![u1.clone()];

    let addr_clone = addr.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, work_units, &checkpoint_clone)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut client_reader, client_mutex) =
        connect_and_handshake(&addr, "", &test_handshake_config());

    // Attempt 1..=4 interruptions (exceeding DEFAULT_MAX_RETRIES = 3)
    for i in 1..=4 {
        send_message(&client_mutex, &Message::RequestWork).unwrap();
        let msg: Message = recv_message(&mut client_reader).unwrap();
        let task = match msg {
            Message::WorkUnit(Some(u)) => u.range,
            _ => panic!("Expected WorkUnit on attempt {}", i),
        };
        assert_eq!(task, u1);

        send_message(
            &client_mutex,
            &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                total_branches: 5,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 1,
                error_metadata: "Persistent evaluation error".to_string(),
                range: task,
            }),
        )
        .unwrap();

        thread::sleep(Duration::from_millis(50));
    }

    let (telemetry, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(!is_complete);
    assert_eq!(telemetry.math_interruptions, 4);
    assert!(ranges.is_empty()); // Range was NOT completed
}

#[test]
fn test_run_controller_incomplete_run_returns_false() {
    let tmp = TempTestDir::new("incomplete");
    let checkpoint = tmp.path_str("checkpoint.json");

    // 1. Test total_units == 0 returns is_complete == false
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let (_, _, is_complete_empty) =
        run_controller_with_checkpoint(&addr, vec![], &checkpoint).unwrap();
    assert!(!is_complete_empty);

    // 2. Test invalid bind address returns error
    let unit1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let bind_res =
        run_controller_with_checkpoint("invalid_address:99999", vec![unit1], &checkpoint);
    assert!(bind_res.is_err());

    // 3. Test partial checkpoint resumption returns error on invalid address
    let unit_done = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![10],
        end_bound: vec![20],
    };
    let unit_pending = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![20],
        end_bound: vec![30],
    };
    save_checkpoint(
        &checkpoint,
        std::slice::from_ref(&unit_pending),
        &HashMap::new(),
        &HashSet::from([unit_done.clone()]),
        &HashMap::new(),
        &HashMap::new(),
        1,
    );

    let res_partial = run_controller_with_checkpoint("invalid_address:99999", vec![], &checkpoint);
    assert!(res_partial.is_err());
    assert!(fs::metadata(&checkpoint).is_ok());
}

#[test]
fn test_run_controller_socket_bind_error() {
    let tmp = TempTestDir::new("bind_error");
    let checkpoint = tmp.path_str("checkpoint.json");
    let bound_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = bound_listener.local_addr().unwrap().to_string();

    let res = run_controller_with_checkpoint(&addr, vec![], &checkpoint);
    assert!(res.is_err());
    match res {
        Err(ControllerError::BindError { addr: err_addr, .. }) => {
            assert_eq!(err_addr, addr);
        }
        _ => panic!("Expected ControllerError::BindError"),
    }
}

#[test]
fn test_hmac_sha256_rfc4231_vectors() {
    // RFC 4231 Test Case 1
    let key1 = [0x0bu8; 20];
    let data1 = b"Hi There";
    let expected1 = "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7";
    assert_eq!(hex::encode(hmac_sha256(&key1, data1)), expected1);

    // RFC 4231 Test Case 2
    let key2 = b"Jefe";
    let data2 = b"what do ya want for nothing?";
    let expected2 = "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";
    assert_eq!(hex::encode(hmac_sha256(key2, data2)), expected2);
}

#[test]
fn test_handshake_rejection_invalid_token_and_config_mismatch() {
    let _tmp = TempTestDir::new("handshake_reject");
    let checkpoint = _tmp.path_str("checkpoint_test_handshake_reject.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let base_cfg = HandshakeConfig {
        target_min_log10: 37,
        target_max_log10: 43,
        sieve_limit: 200,
        max_exponent: 4,
        prefix_stop: 100_000_000_000,
        proof_mode: "axiomatic".to_string(),
        manifest_hash: "manifest_abc".to_string(),
        verified_logic_hash: "logic_xyz".to_string(),
    };
    let token = "super-secret-cluster-token";

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![],
    };

    let addr_clone = addr.clone();
    let ctrl_cfg = base_cfg.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &addr_clone,
            vec![unit],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // 1. Invalid token
    {
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err =
            perform_worker_handshake(&mut reader, &mutex, "wrong-token", &base_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("Authentication failed"));
    }

    // 2. Mismatched sieve_limit
    {
        let mut bad_cfg = base_cfg.clone();
        bad_cfg.sieve_limit = 999;
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("sieve_limit"));
    }

    // 3. Mismatched proof_mode
    {
        let mut bad_cfg = base_cfg.clone();
        bad_cfg.proof_mode = "pure".to_string();
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("proof_mode"));
    }

    // 4. Mismatched verified_logic_hash
    {
        let mut bad_cfg = base_cfg.clone();
        bad_cfg.verified_logic_hash = "tampered_hash".to_string();
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &mutex, token, &bad_cfg).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(err.to_string().contains("verified_logic_hash"));
    }

    // 5. Unauthenticated RequestWork (skipping Hello)
    {
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let mutex = Arc::new(Mutex::new(client));
        let challenge: Message = recv_message(&mut reader).unwrap();
        assert!(matches!(challenge, Message::HelloChallenge { .. }));
        send_message(&mutex, &Message::RequestWork).unwrap();
        let ack: Message = recv_message(&mut reader).unwrap();
        match ack {
            Message::HelloAck {
                accepted: false,
                error: Some(msg),
            } => assert!(msg.contains("Handshake required")),
            other => panic!("Expected rejected HelloAck, got {:?}", other),
        }
    }

    // 6. Valid worker connects and finishes cleanly
    let (mut reader, mutex) = connect_and_handshake(&addr, token, &base_cfg);
    send_message(&mutex, &Message::RequestWork).unwrap();
    let assignment = match recv_message(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 42,
            ap: 4,
            rp: 2,
            bp: 1,
            math_interruptions: 0,
            range: assignment.range,
        }),
    )
    .unwrap();

    let out = controller_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 42);
    assert_eq!(out.telemetry.math_interruptions, 0);
    cleanup_staging_dir(&out.staging_dir);
}

#[test]
fn test_trace_assembly_and_witness_transactional_commits_across_retries() {
    let tmp = TempTestDir::new("trace_witness");
    let checkpoint = tmp.path_str("checkpoint_test_trace_witness.json");
    let merged_trace = tmp.path_str("test_merged_distributed_trace.jsonl");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "trace-witness-token";
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![],
    };

    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &addr_clone,
            vec![u0.clone(), u1.clone()],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 takes first unit, streams staged trace + witnesses, then fails with DFSInterrupted
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
            &m1,
            &Message::TraceChunk {
                work_unit_id: a1.work_unit_id,
                attempt_id: a1.attempt_id,
                seq: 0,
                lines: vec![format!(
                    r#"{{"work_unit_id":{},"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","verification_status":"lean: stale_attempt"}}"#,
                    a1.work_unit_id
                )],
            },
        )
        .unwrap();
    send_message(
        &m1,
        &Message::WitnessBatch {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            lattice_witnesses: vec![serde_json::json!({"dimension": 3, "t": "stale"})],
            compositeness_witnesses: vec![CompositenessWitness {
                candidate: 999,
                witness_type: "factor".to_string(),
                witness: 3,
            }],
        },
    )
    .unwrap();
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSInterrupted {
            total_branches: 77,
            ap: 7,
            rp: 3,
            bp: 1,
            math_interruptions: 2,
            error_metadata: "Transient worker failure".to_string(),
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    thread::sleep(Duration::from_millis(50));

    // Worker 2 retries the unit cleanly and also completes the remaining unit
    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
    for step_base in [0u64, 10u64] {
        send_message(&m2, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
                &m2,
                &Message::TraceChunk {
                    work_unit_id: a.work_unit_id,
                    attempt_id: a.attempt_id,
                    seq: 0,
                    lines: vec![format!(
                        r#"{{"work_unit_id":{},"step_index":{},"factors":[3,5],"n_l":"225","s_l":"403","reason":"target_bound","verification_status":"lean: clean_attempt"}}"#,
                        a.work_unit_id, step_base
                    )],
                },
            )
            .unwrap();
        send_message(
            &m2,
            &Message::WitnessBatch {
                work_unit_id: a.work_unit_id,
                attempt_id: a.attempt_id,
                lattice_witnesses: vec![serde_json::json!({
                    "dimension": 3,
                    "t": format!("clean_unit_{}", a.work_unit_id)
                })],
                compositeness_witnesses: vec![CompositenessWitness {
                    candidate: 15 + a.work_unit_id as u64,
                    witness_type: "factor".to_string(),
                    witness: 3,
                }],
            },
        )
        .unwrap();
        send_message(
            &m2,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 25,
                ap: 2,
                rp: 1,
                bp: 1,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();
    }

    let out = controller_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 50);
    assert_eq!(out.telemetry.abundance_pruned, 4);
    assert_eq!(out.telemetry.raycast_pruned, 2);
    assert_eq!(out.telemetry.boundary_pruned, 2);
    assert_eq!(out.telemetry.math_interruptions, 0);
    assert_eq!(out.interruption_diagnostics.len(), 1);

    // Verify witnesses: only the 2 clean units, zero stale or duplicate witnesses
    assert_eq!(out.lattice_witnesses.len(), 2);
    assert_eq!(out.lattice_witnesses[0]["t"], "clean_unit_0");
    assert_eq!(out.lattice_witnesses[1]["t"], "clean_unit_1");
    assert_eq!(out.compositeness_witnesses.len(), 2);
    assert_eq!(out.compositeness_witnesses[0].candidate, 15);
    assert_eq!(out.compositeness_witnesses[1].candidate, 16);

    // Merge traces and verify canonical order and absence of stale lines
    merge_committed_traces(&out.committed_trace_paths, &merged_trace).unwrap();
    let merged_content = fs::read_to_string(&merged_trace).unwrap();
    let lines: Vec<&str> = merged_content.lines().collect();
    assert_eq!(lines.len(), 2);
    assert!(!merged_content.contains("stale_attempt"));
    assert!(lines[0].contains(r#""work_unit_id":0"#));
    assert!(lines[1].contains(r#""work_unit_id":1"#));

    cleanup_staging_dir(&out.staging_dir);
}

#[test]
fn test_checkpoint_restart_preserves_committed_telemetry_and_artifacts() {
    let tmp = TempTestDir::new("restart_accounting");
    let checkpoint = tmp.path_str("checkpoint_test_restart_accounting.json");
    let merged_trace = tmp.path_str("test_restart_merged_trace.jsonl");

    let staging_dir = staging_dir_for_checkpoint(&checkpoint);
    fs::create_dir_all(&staging_dir).unwrap();

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![],
    };

    // Pre-populate a checkpoint where u0 was already committed prior to controller restart
    let u0_trace_path = committed_trace_path(&staging_dir, 0);
    fs::write(
            &u0_trace_path,
            r#"{"work_unit_id":0,"step_index":0,"factors":[3],"n_l":"9","s_l":"13","reason":"target_bound","verification_status":"lean: pre_restart"}"#.to_string()
                + "\n",
        )
        .unwrap();
    let u0_witness_path = committed_witnesses_path(&staging_dir, 0);
    let u0_witnesses = StagedAttemptWitnesses {
        lattice_witnesses: vec![serde_json::json!({"dimension": 3, "t": "pre_restart"})],
        compositeness_witnesses: vec![CompositenessWitness {
            candidate: 21,
            witness_type: "factor".to_string(),
            witness: 3,
        }],
    };
    fs::write(&u0_witness_path, serde_json::to_vec(&u0_witnesses).unwrap()).unwrap();

    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![u1.clone()],
        completed: vec![u0.clone()],
        retries: vec![],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0.clone(),
            telemetry: CommittedUnitTelemetry {
                total_branches: 120,
                abundance_pruned: 12,
                raycast_pruned: 6,
                boundary_pruned: 3,
            },
            trace_path: Some(u0_trace_path.to_string_lossy().to_string()),
            witnesses_path: Some(u0_witness_path.to_string_lossy().to_string()),
            sidecar_path: None,
        }],
        next_attempt_id: 5,
        handshake_config: None,
    };
    fs::write(&checkpoint, serde_json::to_string(&schema).unwrap()).unwrap();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "restart-token";
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &addr_clone,
            vec![u0, u1],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker finishes remaining u1 after restart
    let (mut r, m) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m, &Message::RequestWork).unwrap();
    let a = match recv_message(&mut r).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    assert_eq!(a.work_unit_id, 1);
    assert!(a.attempt_id >= 5);
    send_message(
            &m,
            &Message::TraceChunk {
                work_unit_id: a.work_unit_id,
                attempt_id: a.attempt_id,
                seq: 0,
                lines: vec![
                    r#"{"work_unit_id":1,"step_index":0,"factors":[5],"n_l":"25","s_l":"31","reason":"target_bound","verification_status":"lean: post_restart"}"#.to_string(),
                ],
            },
        )
        .unwrap();
    send_message(
        &m,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 80,
            ap: 8,
            rp: 4,
            bp: 2,
            math_interruptions: 0,
            range: a.range,
        }),
    )
    .unwrap();

    let out = controller_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 200);
    assert_eq!(out.telemetry.abundance_pruned, 20);
    assert_eq!(out.telemetry.raycast_pruned, 10);
    assert_eq!(out.telemetry.boundary_pruned, 5);
    assert_eq!(out.telemetry.math_interruptions, 0);
    assert_eq!(out.lattice_witnesses.len(), 1);
    assert_eq!(out.compositeness_witnesses.len(), 1);

    merge_committed_traces(&out.committed_trace_paths, &merged_trace).unwrap();
    let merged = fs::read_to_string(&merged_trace).unwrap();
    assert!(merged.contains("pre_restart"));
    assert!(merged.contains("post_restart"));

    cleanup_staging_dir(&out.staging_dir);
}

#[test]
fn test_end_to_end_controller_two_workers_real_dfs_and_trace_assembly() {
    crate::lean_ffi::initialize_lean_runtime();
    let sieve_limit = 50usize;
    let max_exponent = 4u32;
    let target_min = crate::types::Uint::from_u32(10).pow(18);
    let target_bound = crate::types::Uint::from_u32(10).pow(22);
    let threshold = crate::types::Uint::from_u128(2_500);
    let illegal_z_valuations =
        crate::raycast::generate_illegal_z_valuations(sieve_limit as u64, max_exponent);

    let build_partition_data = |partition: crate::obstruction::Mod3Partition| {
        let sieve_result = crate::sieve::phase1_global_annihilation_sieve(
            sieve_limit,
            max_exponent,
            target_bound,
            partition,
        );
        let valid_components = sieve_result.components;
        let sigma_cache = sieve_result.sigma_cache;
        let mut suffix_abundance = vec![0u128; valid_components.len() + 1];
        for (k, slot) in suffix_abundance.iter_mut().enumerate() {
            *slot = crate::lean_ffi::get_static_suffix_bound(k as u32);
        }
        let total_weight_scaled: usize = valid_components
            .iter()
            .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
            .sum();
        let max_idx_3 = valid_components.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = valid_components.iter().rposition(|c| c.p == 5).unwrap_or(0);
        let units = generate_work_units(&valid_components, &target_bound, 1, partition);
        (
            valid_components,
            sigma_cache,
            suffix_abundance,
            total_weight_scaled,
            max_idx_3,
            max_idx_5,
            units,
        )
    };

    let (div3_vc, div3_sigma, div3_suffix, div3_weight, div3_max3, div3_max5, mut units) =
        build_partition_data(crate::obstruction::Mod3Partition::DivisibleBy3);
    let (cop3_vc, cop3_sigma, cop3_suffix, cop3_weight, cop3_max3, cop3_max5, cop3_units) =
        build_partition_data(crate::obstruction::Mod3Partition::CoprimeTo3);
    units.extend(cop3_units);
    assert!(units.len() >= 2);

    let cfg = HandshakeConfig {
        target_min_log10: 18,
        target_max_log10: 22,
        sieve_limit,
        max_exponent,
        prefix_stop: 2_500,
        proof_mode: "verified".to_string(),
        manifest_hash: "e2e_manifest".to_string(),
        verified_logic_hash: "e2e_logic".to_string(),
    };
    let token = "e2e-two-worker-secret";

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    drop(listener);
    let addr = format!("127.0.0.1:{}", port);

    let tmp = TempTestDir::new("e2e_two_workers");
    let checkpoint = tmp.path_str("test_e2e_two_workers_checkpoint.json");
    let merged_trace = tmp.path_str("test_e2e_two_workers_trace.jsonl");

    let ctrl_addr = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let mut worker_handles = Vec::new();
    for _ in 0..2 {
        let w_addr = addr.clone();
        let w_div3_vc = div3_vc.clone();
        let w_div3_sigma = div3_sigma.clone();
        let w_div3_suffix = div3_suffix.clone();
        let w_cop3_vc = cop3_vc.clone();
        let w_cop3_sigma = cop3_sigma.clone();
        let w_cop3_suffix = cop3_suffix.clone();
        let w_thresh = threshold;
        let w_tmin = target_min;
        let w_tbound = target_bound;
        let w_illegal = illegal_z_valuations.clone();
        let w_cfg = cfg.clone();
        worker_handles.push(thread::spawn(move || {
            let div3_ctx = PartitionWorkerContext {
                components: &w_div3_vc,
                suffix_abundance: &w_div3_suffix,
                total_weight_scaled: div3_weight,
                sigma_cache: &w_div3_sigma,
                max_idx_3: div3_max3,
                max_idx_5: div3_max5,
            };
            let cop3_ctx = PartitionWorkerContext {
                components: &w_cop3_vc,
                suffix_abundance: &w_cop3_suffix,
                total_weight_scaled: cop3_weight,
                sigma_cache: &w_cop3_sigma,
                max_idx_3: cop3_max3,
                max_idx_5: cop3_max5,
            };
            let shutdown = AtomicBool::new(false);
            run_worker(
                &w_addr, &div3_ctx, &cop3_ctx, &w_thresh, &w_tmin, &w_tbound, &w_illegal, &w_cfg,
                token, &shutdown,
            )
        }));
    }

    for h in worker_handles {
        let worker_out = h.join().unwrap().expect("worker should complete cleanly");
        assert_eq!(worker_out.telemetry.math_interruptions, 0);
    }

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);
    assert_eq!(ctrl_out.completed_ranges.len(), units.len());
    if !cfg!(feature = "allow-unverified-stub-fallback") {
        assert!(ctrl_out.telemetry.total_branches > 0);
    }

    // Verify dual-partition completeness and path continuity via verification_lib
    verify_both_partitions_complete(&ctrl_out.completed_ranges)
        .expect("both divisible_by_3 and coprime_to_3 partitions must be complete");
    let ranges_json = serde_json::to_string(&ctrl_out.completed_ranges).unwrap();
    verification_lib::compute_path_continuity(&ranges_json).expect("path continuity must hold");

    // Merge committed traces into canonical trace.jsonl and verify JSONL validity
    merge_committed_traces(&ctrl_out.committed_trace_paths, &merged_trace).unwrap();
    let merged = fs::read_to_string(&merged_trace).unwrap();
    let lines: Vec<&str> = merged.lines().filter(|l| !l.trim().is_empty()).collect();
    if !cfg!(feature = "allow-unverified-stub-fallback") {
        assert!(!lines.is_empty(), "merged trace.jsonl must be non-empty");
    }
    for line in &lines {
        let v: serde_json::Value =
            serde_json::from_str(line).expect("each trace line must be valid JSON");
        let uid = v
            .get("work_unit_id")
            .and_then(|x| x.as_u64())
            .expect("work_unit_id must be present");
        assert!((uid as usize) < units.len());
    }

    cleanup_staging_dir(&ctrl_out.staging_dir);
    assert!(!ctrl_out.staging_dir.exists());
}

#[test]
fn test_verify_both_partitions_complete_rejects_single_partition() {
    let div3_only = vec![RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![],
    }];
    let err =
        verify_both_partitions_complete(&div3_only).expect_err("single partition must be rejected");
    assert!(err.contains("coprime_to_3"), "unexpected error: {}", err);

    let cop3_only = vec![RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![],
        end_bound: vec![],
    }];
    let err =
        verify_both_partitions_complete(&cop3_only).expect_err("single partition must be rejected");
    assert!(err.contains("divisible_by_3"), "unexpected error: {}", err);

    let both = vec![
        RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![],
            end_bound: vec![],
        },
        RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::CoprimeTo3,
            start_bound: vec![],
            end_bound: vec![],
        },
    ];
    assert!(verify_both_partitions_complete(&both).is_ok());
}

#[test]
fn test_expand_work_units_skips_sigma_overflow_and_restores_state() {
    let comp_overflow = PrimePower {
        p: 5,
        two_e: 2,
        val: Uint::from_u64(25),
        sigma: Uint::from_u64(31),
        sigma_factors: vec![Uint::from_u64(31)],
        needs_rho: vec![],
        abundance_fp: 0,
    };
    let comp_safe = PrimePower {
        p: 7,
        two_e: 2,
        val: Uint::from_u64(49),
        sigma: Uint::from_u64(1),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: 0,
    };
    let components = vec![comp_overflow, comp_safe];

    let initial_s_l = Uint::MAX;
    let mut curr = WorkUnitExpansionState {
        n_l: Uint::from_u64(9),
        s_l: initial_s_l,
        last_idx: 0,
        factors: vec![3],
    };
    let target_bound = Uint::from_u128(u128::MAX);
    let mut paths = Vec::new();

    expand_work_units(&mut curr, &components, &target_bound, 1, 0, &mut paths);

    // Overflowing branch (p=5, sigma=31) must be skipped; safe branch (p=7, sigma=1) succeeds.
    assert_eq!(paths, vec![vec![3, 7]]);

    // Parent WorkUnitExpansionState must be restored cleanly after expand_work_units returns.
    assert_eq!(curr.n_l, Uint::from_u64(9));
    assert_eq!(curr.s_l, initial_s_l);
    assert_eq!(curr.last_idx, 0);
    assert_eq!(curr.factors, vec![3]);
}

fn reference_expand_work_units_with_backbone(
    curr: &mut Prefix,
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    depth: usize,
    units: &mut Vec<Prefix>,
    backbone: &crate::backbone::SearchBackbone,
) {
    if curr.n_l > *target_bound {
        return;
    }
    if depth >= depth_limit {
        units.push(curr.clone());
        return;
    }

    for i in curr.last_idx..components.len() {
        let comp = &components[i];
        if !curr.factors.contains(&comp.p) {
            let row = &backbone.compatibility_matrix[i];
            let saved_state = curr.capture_state_and_intersect(row);
            if let Some(next_n_l) = saved_state.n_l.checked_mul(comp.val) {
                if next_n_l <= *target_bound {
                    if let Some(next_s_l) = saved_state.s_l.checked_mul(comp.sigma) {
                        curr.n_l = next_n_l;
                        curr.s_l = next_s_l;
                        curr.last_idx = i + 1;
                        curr.factors.push(comp.p);
                        curr.sigma_factors.extend_from_slice(&comp.sigma_factors);
                        for sf in &comp.sigma_factors {
                            if *sf <= Uint::from_u128(u64::MAX as u128) {
                                curr.sigma_factors_u64.push(sf.as_u64());
                            }
                        }

                        reference_expand_work_units_with_backbone(
                            curr,
                            components,
                            target_bound,
                            depth_limit,
                            depth + 1,
                            units,
                            backbone,
                        );
                    }
                }
            }
            curr.restore_state(&saved_state);
        }
    }
}

fn reference_generate_work_units_with_backbone(
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(components.len())
            .collect(),
    );
    let backbone = crate::backbone::SearchBackbone::new(components, &lazy_cache);

    let mut units = Vec::new();
    for (i, comp) in components.iter().enumerate() {
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 && comp.p != 3 {
            continue;
        }
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
            continue;
        }
        let mut curr = Prefix {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
            sigma_factors_u64: {
                let mut su = Vec::new();
                for sf in &comp.sigma_factors {
                    if *sf <= Uint::from_u128(u64::MAX as u128) {
                        su.push(sf.as_u64());
                    }
                }
                su
            },
            sigma_factors: comp.sigma_factors.clone(),
            active_mask: backbone.compatibility_matrix[i].clone().into(),
            sigma_mod24: (comp.sigma % Uint::from_u64(24)).as_u32(),
        };
        reference_expand_work_units_with_backbone(
            &mut curr,
            components,
            target_bound,
            depth_limit,
            0,
            &mut units,
            &backbone,
        );
    }

    let mut paths: Vec<Vec<u64>> = units.into_iter().map(|u| u.factors).collect();
    paths.sort();
    paths.dedup();

    let mut ranges = Vec::new();
    if paths.is_empty() {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: paths[0].clone(),
        });
        for i in 0..paths.len() - 1 {
            ranges.push(RangeWorkUnit {
                partition,
                start_bound: paths[i].clone(),
                end_bound: paths[i + 1].clone(),
            });
        }
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: paths.last().unwrap().clone(),
            end_bound: vec![],
        });
    }
    ranges
}

#[test]
fn test_generate_work_units_matches_backbone_reference_across_partitions_and_edge_cases() {
    let partitions = [
        crate::obstruction::Mod3Partition::DivisibleBy3,
        crate::obstruction::Mod3Partition::CoprimeTo3,
    ];

    // 1. Empty component slice
    let empty: Vec<PrimePower> = Vec::new();
    let default_bound = Uint::from_u128(10u128.pow(12));
    for &partition in &partitions {
        for depth_limit in 0..=2 {
            assert_eq!(
                generate_work_units(&empty, &default_bound, depth_limit, partition),
                reference_generate_work_units_with_backbone(
                    &empty,
                    &default_bound,
                    depth_limit,
                    partition
                ),
            );
        }
    }

    // 2. Synthetic edge cases: duplicate primes, n_l overflow, n_l > target_bound,
    //    sigma overflow, and needs_rho cofactors.
    let synthetic = vec![
        PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u64(9),
            sigma: Uint::from_u64(13),
            sigma_factors: vec![Uint::from_u64(13)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 3,
            two_e: 4,
            val: Uint::from_u64(81),
            sigma: Uint::MAX,
            sigma_factors: vec![Uint::from_u64(11)],
            needs_rho: vec![Uint::from_u128(1_000_000_007u128 * 1_000_000_009u128)],
            abundance_fp: 0,
        },
        PrimePower {
            p: 5,
            two_e: 2,
            val: Uint::from_u64(25),
            sigma: Uint::from_u64(31),
            sigma_factors: vec![Uint::from_u64(31)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 5,
            two_e: 4,
            val: Uint::MAX,
            sigma: Uint::from_u64(781),
            sigma_factors: vec![Uint::from_u64(11), Uint::from_u64(71)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(1),
            sigma_factors: vec![],
            needs_rho: vec![],
            abundance_fp: 0,
        },
        PrimePower {
            p: 11,
            two_e: 2,
            val: Uint::from_u64(121),
            sigma: Uint::from_u64(133),
            sigma_factors: vec![Uint::from_u64(7), Uint::from_u64(19)],
            needs_rho: vec![Uint::from_u128(1_000_000_033u128 * 1_000_000_087u128)],
            abundance_fp: 0,
        },
        PrimePower {
            p: 13,
            two_e: 2,
            val: Uint::from_u64(169),
            sigma: Uint::from_u64(183),
            sigma_factors: vec![Uint::from_u64(3), Uint::from_u64(61)],
            needs_rho: vec![],
            abundance_fp: 0,
        },
    ];

    for bound in [Uint::from_u64(50), Uint::from_u64(5_000), Uint::MAX] {
        for &partition in &partitions {
            for depth_limit in 0..=2 {
                assert_eq!(
                    generate_work_units(&synthetic, &bound, depth_limit, partition),
                    reference_generate_work_units_with_backbone(
                        &synthetic,
                        &bound,
                        depth_limit,
                        partition,
                    ),
                    "mismatch for partition={:?} depth_limit={} bound={}",
                    partition,
                    depth_limit,
                    bound,
                );
            }
        }
    }

    // 3. Realistic Phase 1 sieved components for both partitions
    let sieve_bound = Uint::from_u128(10u128.pow(20));
    for &partition in &partitions {
        let sieve_res =
            crate::sieve::phase1_global_annihilation_sieve(60, 4, sieve_bound, partition);
        for depth_limit in 0..=2 {
            assert_eq!(
                generate_work_units(&sieve_res.components, &sieve_bound, depth_limit, partition),
                reference_generate_work_units_with_backbone(
                    &sieve_res.components,
                    &sieve_bound,
                    depth_limit,
                    partition,
                ),
                "sieve mismatch for partition={:?} depth_limit={}",
                partition,
                depth_limit,
            );
        }
    }
}

#[test]
fn test_work_unit_generation_avoids_backbone_and_standalone_builds_once_per_partition() {
    let checkpoint_src = include_str!("checkpoint.rs");
    assert!(
        !checkpoint_src.contains("SearchBackbone::new"),
        "distributed/checkpoint.rs must not construct SearchBackbone during work-unit generation"
    );
    assert!(
        !checkpoint_src.contains("LazyFactorCache"),
        "distributed/checkpoint.rs must not allocate LazyFactorCache during work-unit generation"
    );

    let standalone_src = include_str!("../standalone.rs");
    let standalone_prod = standalone_src
        .split("#[cfg(test)]\nmod tests")
        .next()
        .expect("standalone.rs must contain #[cfg(test)] mod tests");
    assert_eq!(
        standalone_prod.matches("SearchBackbone::new").count(),
        2,
        "standalone.rs must construct SearchBackbone::new once per mod-3 partition (2 total)"
    );
}

#[test]
fn test_phase2_init_benchmark_with_needs_rho_cofactors() {
    // Build a component list with 64-bit+ composite needs_rho cofactors so SearchBackbone::new
    // executes Pollard's rho factorization and verified primality proofs.
    let rho_cofactors: Vec<Uint> = [
        (1_000_000_007u128, 1_000_000_009u128),
        (1_000_000_021u128, 1_000_000_033u128),
        (1_000_000_087u128, 1_000_000_093u128),
        (1_000_000_097u128, 1_000_000_103u128),
        (1_000_000_123u128, 1_000_000_181u128),
        (1_000_000_207u128, 1_000_000_223u128),
        (1_000_000_241u128, 1_000_000_271u128),
        (1_000_000_289u128, 1_000_000_297u128),
        (1_000_000_321u128, 1_000_000_349u128),
        (1_000_000_363u128, 1_000_000_403u128),
        (1_000_000_409u128, 1_000_000_411u128),
        (1_000_000_427u128, 1_000_000_433u128),
    ]
    .into_iter()
    .map(|(a, b)| Uint::from_u128(a * b))
    .collect();

    let mut components: Vec<PrimePower> = primal::Primes::all()
        .skip(1)
        .take(rho_cofactors.len())
        .zip(rho_cofactors)
        .map(|(p, cofactor)| {
            let p_u64 = p as u64;
            let p_u = Uint::from_u64(p_u64);
            let val = p_u * p_u;
            let sigma = val + p_u + Uint::one();
            PrimePower {
                p: p_u64,
                two_e: 2,
                val,
                sigma,
                sigma_factors: vec![],
                needs_rho: vec![cofactor],
                abundance_fp: 0,
            }
        })
        .collect();
    // Ensure both partitions have components
    assert_eq!(components[0].p, 3);
    assert!(components.len() >= 12);

    let target_bound = Uint::from_u128(10u128.pow(24));
    let partition = crate::obstruction::Mod3Partition::DivisibleBy3;

    // Before: controller/work-unit generation with SearchBackbone::new
    let before_ctrl_start = Instant::now();
    let before_units =
        reference_generate_work_units_with_backbone(&components, &target_bound, 1, partition);
    let before_ctrl_elapsed = before_ctrl_start.elapsed();

    // Standalone Phase 2 backbone build (always required once for DFS)
    let standalone_bb_start = Instant::now();
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(components.len())
            .collect(),
    );
    let _backbone = crate::backbone::SearchBackbone::new(&components, &lazy_cache);
    let standalone_bb_elapsed = standalone_bb_start.elapsed();

    // After: lightweight work-unit generation without SearchBackbone::new
    let after_ctrl_start = Instant::now();
    let after_units = generate_work_units(&components, &target_bound, 1, partition);
    let after_ctrl_elapsed = after_ctrl_start.elapsed();

    assert_eq!(after_units, before_units);
    let before_standalone_total = before_ctrl_elapsed + standalone_bb_elapsed;
    let after_standalone_total = after_ctrl_elapsed + standalone_bb_elapsed;
    println!(
        "Phase 2 init benchmark ({} needs_rho components): controller_before={:?} controller_after={:?} standalone_before={:?} standalone_after={:?}",
        components.len(),
        before_ctrl_elapsed,
        after_ctrl_elapsed,
        before_standalone_total,
        after_standalone_total,
    );
    // Keep components alive across timing scope
    components.clear();
}

#[test]
fn test_heartbeat_and_request_work_nonblocking_during_checkpoint_io() {
    let tmp = TempTestDir::new("nonblocking_io");
    let checkpoint = tmp.path_str("test_checkpoint_nonblocking_io.json");

    let num_units = 16usize;
    let units: Vec<RangeWorkUnit> = (0..num_units)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64],
            end_bound: vec![(i + 1) as u64],
        })
        .collect();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "nonblocking-io-token";

    // Channel barrier: pause the background writer on its very first checkpoint write
    // to simulate slow sync_all() disk I/O. If any state mutex were held during disk I/O,
    // concurrent RequestWork or Heartbeat RPCs below would block until the 1s read timeout.
    let (write_started_tx, write_started_rx) = crossbeam_channel::bounded::<()>(1);
    let (allow_finish_tx, allow_finish_rx) = crossbeam_channel::bounded::<()>(1);
    let sync_count = Arc::new(AtomicUsize::new(0));
    let sync_count_hook = Arc::clone(&sync_count);

    let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
        let n = sync_count_hook.fetch_add(1, Ordering::SeqCst);
        if n == 0 {
            let _ = write_started_tx.send(());
            let _ = allow_finish_rx.recv_timeout(Duration::from_secs(5));
        }
    });

    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config_impl(
            &addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown),
                checkpoint_interval_sec: 0,
                ..ControllerRunOptions::default()
            },
            Some(hook),
            None,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 requests the first unit, triggering the first background checkpoint write.
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    r1.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit for worker 1, got {:?}", other),
    };

    // Wait until the background writer is actively blocked inside write_checkpoint_schema.
    write_started_rx
        .recv_timeout(Duration::from_secs(5))
        .expect("Background checkpoint writer should have started writing");

    // While checkpoint I/O is blocked, Worker 1 sends a burst of Heartbeats and Worker 2
    // performs multiple RequestWork + Heartbeat + DFSComplete cycles.
    let burst_start = Instant::now();
    for _ in 0..10 {
        send_message(&m1, &Message::Heartbeat).unwrap();
    }

    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
    r2.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
    let mut completed_during_io = 0usize;
    for _ in 0..5 {
        send_message(&m2, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!(
                "RequestWork stalled or failed during checkpoint I/O: {:?}",
                other
            ),
        };
        send_message(&m2, &Message::Heartbeat).unwrap();
        send_message(
            &m2,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();
        completed_during_io += 1;
    }
    assert_eq!(completed_during_io, 5);
    assert!(
            burst_start.elapsed() < Duration::from_secs(1),
            "Concurrent Heartbeat and RequestWork burst should complete promptly while checkpoint I/O is in flight"
        );

    // Release the blocked checkpoint writer and complete all remaining work units.
    allow_finish_tx.send(()).unwrap();

    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range,
        }),
    )
    .unwrap();

    loop {
        send_message(&m2, &Message::RequestWork).unwrap();
        match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => {
                send_message(
                    &m2,
                    &Message::Event(crate::events::SearchEvent::DFSComplete {
                        total_branches: 10,
                        ap: 1,
                        rp: 0,
                        bp: 0,
                        math_interruptions: 0,
                        range: a.range,
                    }),
                )
                .unwrap();
            }
            Message::WorkUnit(None) => break,
            other => panic!("Unexpected reply: {:?}", other),
        }
    }

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges.len(), num_units);

    // Verify clean-exit flush wrote the complete final state to disk.
    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.completed.len(), num_units);
    assert!(schema.pending.is_empty());
    assert!(schema.active.is_empty());

    // Verify coalescing: 16 units * 2 state mutations = 32 mutations, but significantly fewer sync_all calls.
    let total_syncs = sync_count.load(Ordering::SeqCst);
    assert!(
        total_syncs > 0 && total_syncs < num_units * 2,
        "Expected coalesced checkpoint writes (< {}), got {}",
        num_units * 2,
        total_syncs
    );

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_clean_exit_flushes_final_checkpoint_on_retry_exhaustion() {
    let tmp = TempTestDir::new("flush_retry_exhaustion");
    let checkpoint = tmp.path_str("test_checkpoint_flush_retry_exhaustion.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![7],
        end_bound: vec![11],
    };
    let addr_clone = addr.clone();
    let u1_clone = u1.clone();
    let checkpoint_clone = checkpoint.clone();
    let controller_handle = thread::spawn(move || {
        run_controller_with_checkpoint(&addr_clone, vec![u1_clone], &checkpoint_clone)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader, mutex) = connect_and_handshake(&addr, "", &test_handshake_config());
    for _ in 0..=DEFAULT_MAX_RETRIES {
        send_message(&mutex, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &mutex,
            &Message::Event(crate::events::SearchEvent::DFSInterrupted {
                total_branches: 5,
                ap: 0,
                rp: 0,
                bp: 0,
                math_interruptions: 1,
                error_metadata: "Persistent error".to_string(),
                range: a.range,
            }),
        )
        .unwrap();
    }

    let (_tel, ranges, is_complete) = controller_handle.join().unwrap().unwrap();
    assert!(!is_complete);
    assert!(ranges.is_empty());

    // Immediately inspect checkpoint on disk with no extra sleep: clean exit must have flushed it.
    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.pending, vec![u1.clone()]);
    assert!(schema.active.is_empty());
    assert!(schema.completed.is_empty());
    assert_eq!(schema.retries, vec![(u1, DEFAULT_MAX_RETRIES + 1)]);
}

#[test]
fn test_concurrent_multi_worker_checkpoint_coalescing() {
    let tmp = TempTestDir::new("checkpoint_coalescing");
    let checkpoint = tmp.path_str("bench_checkpoint_throughput.json");

    let num_units = 400usize;
    let num_workers = 8usize;
    let units: Vec<RangeWorkUnit> = (0..num_units)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64, (i * 2) as u64],
            end_bound: vec![(i + 1) as u64, ((i + 1) * 2) as u64],
        })
        .collect();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "bench-token";
    let sync_count = Arc::new(AtomicU64::new(0));
    let sync_count_hook = Arc::clone(&sync_count);
    let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
        sync_count_hook.fetch_add(1, Ordering::Relaxed);
    });

    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config_impl(
            &addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown),
                ..ControllerRunOptions::default()
            },
            Some(hook),
            None,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let wall_start = Instant::now();
    let mut worker_handles = Vec::new();
    for _ in 0..num_workers {
        let w_addr = addr.clone();
        let w_cfg = cfg.clone();
        worker_handles.push(thread::spawn(move || {
            let (mut reader, mutex) = connect_and_handshake(&w_addr, token, &w_cfg);
            let mut rpc_latencies_us = Vec::new();
            loop {
                let t0 = Instant::now();
                if send_message(&mutex, &Message::RequestWork).is_err() {
                    break;
                }
                let msg: Message = match recv_message(&mut reader) {
                    Ok(m) => m,
                    Err(_) => break,
                };
                rpc_latencies_us.push(t0.elapsed().as_micros() as u64);
                match msg {
                    Message::WorkUnit(Some(assignment)) => {
                        let _ = send_message(&mutex, &Message::Heartbeat);
                        let _ = send_message(
                            &mutex,
                            &Message::Event(crate::events::SearchEvent::DFSComplete {
                                total_branches: 10,
                                ap: 1,
                                rp: 1,
                                bp: 0,
                                math_interruptions: 0,
                                range: assignment.range,
                            }),
                        );
                    }
                    Message::WorkUnit(None) => break,
                    _ => {}
                }
            }
            rpc_latencies_us
        }));
    }

    let mut all_latencies_us = Vec::new();
    for h in worker_handles {
        all_latencies_us.extend(h.join().unwrap());
    }
    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    let wall_ms = wall_start.elapsed().as_secs_f64() * 1000.0;
    let sync_calls = sync_count.load(Ordering::SeqCst);

    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges.len(), num_units);
    assert!(
        sync_calls > 0 && sync_calls <= (num_units * 2 + num_workers) as u64,
        "Unexpected sync_all call count: {}",
        sync_calls
    );

    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert_eq!(schema.completed.len(), num_units);
    assert!(schema.pending.is_empty());
    assert!(schema.active.is_empty());

    all_latencies_us.sort_unstable();
    let n = all_latencies_us.len();
    let p50 = all_latencies_us[n / 2] as f64 / 1000.0;
    let p95 = all_latencies_us[(n * 95) / 100] as f64 / 1000.0;
    let p99 = all_latencies_us[(n * 99) / 100] as f64 / 1000.0;
    let max_ms = *all_latencies_us.last().unwrap() as f64 / 1000.0;

    println!(
            "BENCH_RESULT units={} workers={} rpcs={} wall_ms={:.2} p50_ms={:.3} p95_ms={:.3} p99_ms={:.3} max_ms={:.3} sync_all_calls={}",
            num_units, num_workers, n, wall_ms, p50, p95, p99, max_ms, sync_calls
        );

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

struct MinimalWorkerFixture {
    components: Vec<PrimePower>,
    threshold: Uint,
    target_min: Uint,
    target_bound: Uint,
    illegal_valuations: Vec<(Int, Int)>,
    suffix_abundance: Vec<u128>,
    sigma_cache: SigmaCache,
}

impl MinimalWorkerFixture {
    fn partition_ctx(&self) -> PartitionWorkerContext<'_> {
        PartitionWorkerContext {
            components: &self.components,
            suffix_abundance: &self.suffix_abundance,
            total_weight_scaled: 100,
            sigma_cache: &self.sigma_cache,
            max_idx_3: 0,
            max_idx_5: 0,
        }
    }
}

fn minimal_worker_fixture() -> MinimalWorkerFixture {
    let components = vec![PrimePower {
        p: 3,
        two_e: 2,
        val: Uint::from_u64(9),
        sigma: Uint::from_u64(13),
        sigma_factors: vec![Uint::from_u64(13)],
        abundance_fp: 0,
        needs_rho: vec![],
    }];
    MinimalWorkerFixture {
        components,
        threshold: Uint::from_u64(10),
        target_min: Uint::from_u64(10),
        target_bound: Uint::from_u64(100),
        illegal_valuations: Vec::new(),
        suffix_abundance: vec![1u128 << 64, (1u128 << 64) * 3 / 2],
        sigma_cache: SigmaCache::new(),
    }
}

fn mock_controller_handshake(
    stream: &mut TcpStream,
    expected_token: &str,
    expected_cfg: &HandshakeConfig,
) -> Result<(), String> {
    let nonce = "test-nonce-1234";
    write_framed_msg(
        stream,
        &Message::HelloChallenge {
            nonce: nonce.to_string(),
        },
    )
    .map_err(|e| e.to_string())?;
    let hello: Message = recv_message(stream).map_err(|e| e.to_string())?;
    match hello {
        Message::Hello {
            nonce: got_nonce,
            auth_tag,
            config,
        } => {
            let expected_tag = compute_handshake_hmac(expected_token, nonce, &config);
            if got_nonce != nonce || !constant_time_eq(auth_tag.as_bytes(), expected_tag.as_bytes())
            {
                let _ = write_framed_msg(
                    stream,
                    &Message::HelloAck {
                        accepted: false,
                        error: Some("Invalid authentication token".to_string()),
                    },
                );
                return Err("bad token".to_string());
            }
            if let Err(mismatch) = expected_cfg.verify_parity(&config) {
                let _ = write_framed_msg(
                    stream,
                    &Message::HelloAck {
                        accepted: false,
                        error: Some(format!("HandshakeConfig mismatch: {}", mismatch)),
                    },
                );
                return Err(mismatch);
            }
            write_framed_msg(
                stream,
                &Message::HelloAck {
                    accepted: true,
                    error: None,
                },
            )
            .map_err(|e| e.to_string())?;
            Ok(())
        }
        other => Err(format!("Unexpected handshake message: {:?}", other)),
    }
}

#[test]
fn test_reconnect_policy_default_backoff_timing() {
    let policy = ReconnectPolicy::default();
    assert_eq!(policy.initial_backoff, std::time::Duration::from_secs(1));
    assert_eq!(policy.max_backoff, std::time::Duration::from_secs(30));
    assert_eq!(policy.max_consecutive_failures, 10);

    let expected_secs = [1, 2, 4, 8, 16, 30, 30, 30, 30];
    for (idx, expected) in expected_secs.iter().enumerate() {
        let failure_count = (idx + 1) as u32;
        assert_eq!(
            policy.backoff_for_failure(failure_count),
            std::time::Duration::from_secs(*expected),
            "unexpected backoff for failure {}",
            failure_count
        );
    }
}

#[test]
fn test_worker_connects_when_controller_starts_late() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "late-start-token";
    let expected_range = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };

    let server_addr = addr.clone();
    let server_cfg = cfg.clone();
    let server_range = expected_range.clone();
    let server_handle = thread::spawn(move || {
        // Simulate controller starting after the worker begins retrying.
        thread::sleep(std::time::Duration::from_millis(75));
        let listener = TcpListener::bind(&server_addr).unwrap();
        let (mut stream, _) = listener.accept().unwrap();
        mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

        let req: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req, Message::RequestWork));
        write_framed_msg(
            &mut stream,
            &Message::WorkUnit(Some(WorkAssignment {
                work_unit_id: 0,
                attempt_id: 1,
                range: server_range,
            })),
        )
        .unwrap();

        // Drain events until DFSComplete
        loop {
            let msg: Message = recv_message(&mut stream).unwrap();
            if matches!(
                msg,
                Message::Event(crate::events::SearchEvent::DFSComplete { .. })
            ) {
                break;
            }
        }

        let req2: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req2, Message::RequestWork));
        write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_millis(15),
        max_backoff: std::time::Duration::from_millis(60),
        max_consecutive_failures: 10,
    };
    let shutdown = AtomicBool::new(false);
    let result = run_worker_with_policy(
        &addr,
        &ctx,
        &ctx,
        &fixture.threshold,
        &fixture.target_min,
        &fixture.target_bound,
        &fixture.illegal_valuations,
        &cfg,
        token,
        policy,
        &shutdown,
    );
    server_handle.join().unwrap();

    let out = result.expect("worker should attach to late-starting controller and complete");
    assert_eq!(out.explored_ranges, vec![expected_range]);
    assert_eq!(out.telemetry.math_interruptions, 0);
}

#[test]
fn test_worker_exhausts_retries_against_unreachable_controller() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let cfg = test_handshake_config();
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_millis(15),
        max_backoff: std::time::Duration::from_millis(60),
        max_consecutive_failures: 3,
    };

    let start = std::time::Instant::now();
    let shutdown = AtomicBool::new(false);
    let result = run_worker_with_policy(
        &addr,
        &ctx,
        &ctx,
        &fixture.threshold,
        &fixture.target_min,
        &fixture.target_bound,
        &fixture.illegal_valuations,
        &cfg,
        "token",
        policy,
        &shutdown,
    );
    let elapsed = start.elapsed();

    let fail = result.expect_err("worker must fail when controller is unreachable");
    match &fail.error {
        WorkerError::ConnectionExhausted { attempts, .. } => {
            assert_eq!(*attempts, 3);
        }
        other => panic!("Expected ConnectionExhausted, got {:?}", other),
    }
    assert!(
        elapsed >= std::time::Duration::from_millis(40),
        "expected backoff sleeps (15ms + 30ms = 45ms), elapsed {:?}",
        elapsed
    );
    assert!(fail.explored_ranges.is_empty());
    assert!(std::error::Error::source(&fail.error).is_some());
}

#[test]
fn test_worker_fast_fails_on_bad_token_and_config_mismatch() {
    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    // Large initial backoff proves no retry sleep occurred.
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_secs(5),
        max_backoff: std::time::Duration::from_secs(30),
        max_consecutive_failures: 10,
    };

    // Case 1: Bad UALBF_CLUSTER_TOKEN
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let server_cfg = test_handshake_config();
        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let res = mock_controller_handshake(&mut stream, "expected-token", &server_cfg);
            assert!(res.is_err());
        });

        let start = std::time::Instant::now();
        let shutdown = AtomicBool::new(false);
        let result = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &test_handshake_config(),
            "wrong-token",
            policy,
            &shutdown,
        );
        let elapsed = start.elapsed();
        server_handle.join().unwrap();

        let fail = result.expect_err("bad token must fail fast");
        assert!(
            matches!(fail.error, WorkerError::HandshakeRejected { .. }),
            "expected HandshakeRejected, got {:?}",
            fail.error
        );
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "bad token must fail fast without sleeping for backoff, elapsed {:?}",
            elapsed
        );
    }

    // Case 2: Mismatched HandshakeConfig
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let server_cfg = test_handshake_config();
        let mut worker_cfg = server_cfg.clone();
        worker_cfg.target_max_log10 += 1;

        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let res = mock_controller_handshake(&mut stream, "shared-token", &server_cfg);
            assert!(res.is_err());
        });

        let start = std::time::Instant::now();
        let shutdown = AtomicBool::new(false);
        let result = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &worker_cfg,
            "shared-token",
            policy,
            &shutdown,
        );
        let elapsed = start.elapsed();
        server_handle.join().unwrap();

        let fail = result.expect_err("config mismatch must fail fast");
        assert!(
            matches!(fail.error, WorkerError::HandshakeRejected { .. }),
            "expected HandshakeRejected, got {:?}",
            fail.error
        );
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "config mismatch must fail fast without sleeping for backoff, elapsed {:?}",
            elapsed
        );
    }

    // Case 3: Protocol mismatch (InvalidData from perform_worker_handshake)
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            // Send an unexpected message instead of HelloChallenge
            write_framed_msg(&mut stream, &Message::Heartbeat).unwrap();
        });

        let start = std::time::Instant::now();
        let shutdown = AtomicBool::new(false);
        let result = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &test_handshake_config(),
            "shared-token",
            policy,
            &shutdown,
        );
        let elapsed = start.elapsed();
        server_handle.join().unwrap();

        let fail = result.expect_err("protocol mismatch must fail fast");
        assert!(
            matches!(fail.error, WorkerError::HandshakeRejected { .. }),
            "expected HandshakeRejected, got {:?}",
            fail.error
        );
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "protocol mismatch must fail fast without sleeping for backoff, elapsed {:?}",
            elapsed
        );
    }
}

#[test]
fn test_worker_mid_run_disconnect_reconnects_clears_witnesses_and_resets_budget() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();

    let cfg = test_handshake_config();
    let token = "reconnect-token";
    let range_0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let range_1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };

    let server_addr = addr.clone();
    let server_cfg = cfg.clone();
    let server_r0 = range_0.clone();
    let server_r1 = range_1.clone();
    let server_handle = thread::spawn(move || {
        // Generation 1: complete range_0, then drop connection on next RequestWork
        {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 0,
                    attempt_id: 1,
                    range: server_r0,
                })),
            )
            .unwrap();

            loop {
                let msg: Message = recv_message(&mut stream).unwrap();
                if matches!(
                    msg,
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. })
                ) {
                    break;
                }
            }

            // Inject a stale witness to verify worker clears local witness store on reconnect.
            crate::math::factorization::add_compositeness_witness(CompositenessWitness {
                candidate: 15,
                witness_type: "stale_test".to_string(),
                witness: 3,
            });

            let req2: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req2, Message::RequestWork));
            // Drop both stream and listener to simulate controller restart.
            drop(stream);
            drop(listener);
        }

        thread::sleep(std::time::Duration::from_millis(50));

        // Generation 2: re-bind on the same address, assign range_1, then drop again
        // (verifying failure budget was reset after range_0 and range_1!)
        let listener2 = TcpListener::bind(&server_addr).unwrap();
        {
            let (mut stream, _) = listener2.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            // Confirm stale witness was cleared before requesting new work.
            // Check specifically for our injected sentinel witness rather than
            // global store emptiness, because parallel unit tests in the same
            // process may concurrently record compositeness witnesses.
            assert!(
                !crate::math_utils::get_compositeness_witnesses()
                    .iter()
                    .any(|w| {
                        w.witness_type == "stale_test" && w.candidate == 15 && w.witness == 3
                    }),
                "stale compositeness witnesses must be cleared before requesting new work"
            );

            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 1,
                    attempt_id: 1,
                    range: server_r1,
                })),
            )
            .unwrap();

            loop {
                let msg: Message = recv_message(&mut stream).unwrap();
                if matches!(
                    msg,
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. })
                ) {
                    break;
                }
            }

            let req2: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req2, Message::RequestWork));
            drop(stream);
        }

        // Generation 3: accept reconnect and cleanly finish with WorkUnit(None)
        {
            let (mut stream, _) = listener2.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();
            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
        }
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    // max_consecutive_failures = 2 per outage: if the failure counter were NOT reset
    // after range_0 and range_1, the second outage would exhaust retries.
    let policy = ReconnectPolicy {
        initial_backoff: std::time::Duration::from_millis(20),
        max_backoff: std::time::Duration::from_millis(40),
        max_consecutive_failures: 4,
    };
    let shutdown = AtomicBool::new(false);
    let result = run_worker_with_policy(
        &addr,
        &ctx,
        &ctx,
        &fixture.threshold,
        &fixture.target_min,
        &fixture.target_bound,
        &fixture.illegal_valuations,
        &cfg,
        token,
        policy,
        &shutdown,
    );
    server_handle.join().unwrap();

    let out = result.expect("worker should recover from mid-run controller restarts");
    assert_eq!(out.explored_ranges, vec![range_0, range_1]);
    assert_eq!(out.telemetry.math_interruptions, 0);
}

#[test]
fn test_worker_trace_and_heartbeat_guards() {
    assert_eq!(effective_worker_heartbeat_interval_secs(0), 1);
    assert_eq!(effective_worker_heartbeat_interval_secs(1), 1);
    assert_eq!(effective_worker_heartbeat_interval_secs(5), 5);

    assert!(should_worker_enable_trace(true));
    if cfg!(feature = "signing") {
        assert!(should_worker_enable_trace(false));
    } else {
        assert!(!should_worker_enable_trace(false));
    }
}

#[test]
fn test_legacy_checkpoint_without_sidecar_path_deserializes_cleanly() {
    let tmp_dir = TempTestDir::new("legacy_ckpt");
    let ckpt_path = tmp_dir.path().join("legacy_checkpoint.json");

    // Build a real CheckpointSchema JSON and explicitly strip `sidecar_path` from
    // `committed_units[0]` to simulate a legacy checkpoint file written before this field existed.
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![],
        completed: vec![u0.clone()],
        retries: vec![],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0,
            telemetry: CommittedUnitTelemetry {
                total_branches: 42,
                abundance_pruned: 5,
                raycast_pruned: 2,
                boundary_pruned: 1,
            },
            trace_path: Some("/tmp/old_trace.jsonl".to_string()),
            witnesses_path: None,
            sidecar_path: None,
        }],
        next_attempt_id: 2,
        handshake_config: None,
    };
    let mut legacy_json = serde_json::to_value(&schema).unwrap();
    legacy_json["committed_units"][0]
        .as_object_mut()
        .unwrap()
        .remove("sidecar_path");
    assert!(legacy_json["committed_units"][0]
        .get("sidecar_path")
        .is_none());
    fs::write(&ckpt_path, serde_json::to_string(&legacy_json).unwrap()).unwrap();

    let loaded = load_checkpoint_state(&ckpt_path.to_string_lossy(), vec![]);
    assert!(loaded.loaded_from_disk);
    assert!(!loaded.was_corrupt);
    assert_eq!(loaded.committed_units.len(), 1);
    let art = loaded.committed_units.values().next().unwrap();
    assert_eq!(art.work_unit_id, 0);
    assert_eq!(art.sidecar_path, None);
    assert_eq!(art.telemetry.total_branches, 42);
}

#[test]
fn test_distributed_matching_unresolved_candidate_emits_candidate_and_hashes_sidecar() {
    use crate::biguint_verify::sigma_square_from_sorted_factors_biguint;
    use crate::sidecar_resolver::{
        run_sidecar_post_pass, SidecarResolutionBudget, UnresolvedCandidateRecord,
    };
    use num_bigint::BigUint;
    use num_traits::One;

    let tmp_dir = TempTestDir::new("dist_match");
    let ckpt_path = tmp_dir.path().join("dist_match_ckpt.json");
    let sidecar_path = tmp_dir.path().join("dist_match_sidecar.log");

    // Seed a Phase 1 overflow entry in the controller's sidecar log.
    let overflow_line = serde_json::to_string(&crate::events::SearchEvent::Overflow {
        p: "1000003".to_string(),
        pow: 120,
    })
    .unwrap();
    fs::write(&sidecar_path, format!("{}\n", overflow_line)).unwrap();

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![5],
        end_bound: vec![7],
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "sidecar-match-token";

    let ctrl_addr = addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone(), u1.clone()];
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
        )
    });

    thread::sleep(std::time::Duration::from_millis(40));

    // Construct a matching >256-bit unresolved candidate.
    let p1 = BigUint::from(100_003u64);
    let p2 = (BigUint::one() << 127usize) - BigUint::one();
    let z = &p1 * &p2 * &p2;
    let exact_s_r = sigma_square_from_sorted_factors_biguint(&[p1.clone(), p2.clone(), p2.clone()]);
    let matching_rec = UnresolvedCandidateRecord {
        n_l: "9".to_string(),
        z: z.to_string(),
        required_s_r: exact_s_r.to_string(),
        reason: "partial_factorization".to_string(),
    };

    // First worker sends a SidecarBatch then disconnects without DFSComplete:
    // its uncommitted records must be discarded and never pollute sidecar_hash.
    {
        let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
        send_message(&stream_mutex, &Message::RequestWork).unwrap();
        let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &stream_mutex,
            &Message::SidecarBatch {
                work_unit_id: assignment.work_unit_id,
                attempt_id: assignment.attempt_id,
                candidates: vec![UnresolvedCandidateRecord {
                    n_l: "777".to_string(),
                    z: "15".to_string(),
                    required_s_r: "1".to_string(),
                    reason: "abandoned_worker_must_be_discarded".to_string(),
                }],
            },
        )
        .unwrap();
        // Drop connection without sending DFSComplete.
    }

    thread::sleep(std::time::Duration::from_millis(40));

    // Healthy worker completes both units, injecting the matching candidate on unit 0.
    let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
    loop {
        send_message(&stream_mutex, &Message::RequestWork).unwrap();
        match recv_message::<_, Message>(&mut reader) {
            Ok(Message::WorkUnit(Some(assignment))) => {
                if assignment.work_unit_id == 0 {
                    stream_sidecar_candidates_in_batches(
                        &stream_mutex,
                        assignment.work_unit_id,
                        assignment.attempt_id,
                        vec![matching_rec.clone()],
                    )
                    .unwrap();
                }
                send_message(
                    &stream_mutex,
                    &Message::Event(crate::events::SearchEvent::DFSComplete {
                        total_branches: 10,
                        ap: 1,
                        rp: 1,
                        bp: 0,
                        math_interruptions: 0,
                        range: assignment.range,
                    }),
                )
                .unwrap();
            }
            Ok(Message::WorkUnit(None)) | Err(_) => break,
            other => panic!("Unexpected message: {:?}", other),
        }
    }

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);

    merge_committed_sidecars(
        &ctrl_out.committed_sidecar_paths,
        &sidecar_path.to_string_lossy(),
    )
    .unwrap();
    let merged_content = fs::read_to_string(&sidecar_path).unwrap();
    assert!(merged_content.contains("1000003"));
    assert!(merged_content.contains(&z.to_string()));
    assert!(!merged_content.contains("abandoned_worker_must_be_discarded"));

    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let (tx, rx) = crossbeam_channel::unbounded();
    let summary = run_sidecar_post_pass(
        &sidecar_path.to_string_lossy(),
        SidecarResolutionBudget::default(),
        Some(&tx),
    )
    .unwrap();
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.matches_found, 1);
    assert_eq!(summary.unresolved_count, 0);
    let emitted = rx
        .try_recv()
        .expect("Controller post-pass must emit SearchEvent::Candidate");
    assert!(matches!(
        emitted,
        crate::events::SearchEvent::Candidate { .. }
    ));

    let sidecar_bytes = fs::read(&sidecar_path).unwrap();
    let expected_hash = hex::encode(Sha256::digest(&sidecar_bytes));
    assert_eq!(
        crate::compute_sidecar_hash(&sidecar_path.to_string_lossy()),
        expected_hash
    );
}

#[test]
fn test_distributed_unresolvable_candidate_blocks_certificate_signing() {
    use crate::sidecar_resolver::{SidecarResolutionBudget, UnresolvedCandidateRecord};
    use num_bigint::BigUint;
    use num_traits::One;

    let tmp_dir = TempTestDir::new("dist_unresolvable");
    let ckpt_path = tmp_dir.path().join("dist_unresolvable_ckpt.json");
    let sidecar_path = tmp_dir.path().join("dist_unresolvable_sidecar.log");

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "sidecar-unresolvable-token";

    let ctrl_addr = addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0];
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr, ctrl_units, &ckpt_cfg, &ctrl_cfg, token, &shutdown,
        )
    });

    thread::sleep(std::time::Duration::from_millis(40));

    // 196-bit hard semiprime that cannot factor under a tiny rho budget.
    let p1 = (BigUint::one() << 89usize) - BigUint::one();
    let p2 = (BigUint::one() << 107usize) - BigUint::one();
    let hard_z = (&p1 * &p2).to_string();

    let (mut reader, stream_mutex) = connect_and_handshake(&addr, token, &cfg);
    send_message(&stream_mutex, &Message::RequestWork).unwrap();
    let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    stream_sidecar_candidates_in_batches(
        &stream_mutex,
        assignment.work_unit_id,
        assignment.attempt_id,
        vec![UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: hard_z,
            required_s_r: "123456789".to_string(),
            reason: "rho_exhausted".to_string(),
        }],
    )
    .unwrap();
    send_message(
        &stream_mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 15,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: assignment.range,
        }),
    )
    .unwrap();

    let mut ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);

    merge_committed_sidecars(
        &ctrl_out.committed_sidecar_paths,
        &sidecar_path.to_string_lossy(),
    )
    .unwrap();

    let tiny_budget = SidecarResolutionBudget {
        trial_division_limit: 100,
        pollard_rho_max_iterations: 5,
        pollard_rho_restarts: 1,
        pocklington_max_bases: 5,
    };
    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let (summary_opt, sidecar_hash) = crate::resolve_merged_sidecar_and_hash(
        &sidecar_path.to_string_lossy(),
        tiny_budget,
        None,
        &mut ctrl_out.telemetry,
    );
    let summary = summary_opt.expect("post-pass must return summary");
    assert_eq!(summary.unresolved_count, 1);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 1);
    assert!(!sidecar_hash.is_empty());
    assert!(
        crate::validate_certificate_readiness(
            ctrl_out.telemetry.math_interruptions,
            ctrl_out.telemetry.math_interruptions > 0,
        )
        .is_err(),
        "Controller must refuse to sign formal_certificate.json when unresolved candidates remain"
    );
}

#[test]
fn test_sidecar_batch_chunking_stays_below_max_frame_size_and_controller_recovers_missing_sidecar()
{
    use crate::sidecar_resolver::UnresolvedCandidateRecord;

    // 1. Verify stream_sidecar_candidates_in_batches splits >1 MiB into multiple frames
    //    each strictly below MAX_FRAME_SIZE.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let receiver = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut frames = 0usize;
        let mut total_recs = 0usize;
        while let Ok(msg) = recv_message::<_, Message>(&mut stream) {
            if let Message::SidecarBatch { candidates, .. } = msg {
                let wire = serde_json::to_vec(&candidates).unwrap();
                assert!(wire.len() < MAX_FRAME_SIZE);
                frames += 1;
                total_recs += candidates.len();
            }
        }
        (frames, total_recs)
    });

    let client = TcpStream::connect(addr).unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));
    let big_pad = "9".repeat(200_000);
    let recs: Vec<UnresolvedCandidateRecord> = (0..8)
        .map(|i| UnresolvedCandidateRecord {
            n_l: format!("{}", i),
            z: big_pad.clone(),
            required_s_r: "1".to_string(),
            reason: "oversized_test".to_string(),
        })
        .collect();
    stream_sidecar_candidates_in_batches(&stream_mutex, 0, 1, recs).unwrap();
    drop(stream_mutex);

    let (frames, total_recs) = receiver.join().unwrap();
    assert!(
        frames >= 2,
        "Expected chunked SidecarBatch frames, got {}",
        frames
    );
    assert_eq!(total_recs, 8);

    // 2. Verify controller checkpoint resume re-queues a committed unit whose sidecar file is missing.
    let tmp_dir = TempTestDir::new("ctrl_missing_sidecar");
    let ckpt_path = tmp_dir.path().join("ctrl_missing_sidecar_ckpt.json");
    let missing_path = tmp_dir.path().join("deleted_unit_0_sidecar.jsonl");

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![],
        completed: vec![u0.clone()],
        retries: vec![],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0.clone(),
            telemetry: CommittedUnitTelemetry::default(),
            trace_path: None,
            witnesses_path: None,
            sidecar_path: Some(missing_path.to_string_lossy().to_string()),
        }],
        next_attempt_id: 3,
        handshake_config: None,
    };
    fs::write(&ckpt_path, serde_json::to_string(&schema).unwrap()).unwrap();

    let ctrl_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let ctrl_addr = ctrl_listener.local_addr().unwrap().to_string();
    drop(ctrl_listener);

    let cfg = test_handshake_config();
    let token = "ctrl-recover-token";
    let ctrl_addr_clone = ctrl_addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone()];
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });

    thread::sleep(std::time::Duration::from_millis(40));

    let (mut reader, w_stream) = connect_and_handshake(&ctrl_addr, token, &cfg);
    send_message(&w_stream, &Message::RequestWork).unwrap();
    let assignment = match recv_message::<_, Message>(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected re-queued WorkUnit(Some), got {:?}", other),
    };
    assert_eq!(assignment.range, u0);
    stream_sidecar_candidates_in_batches(
        &w_stream,
        assignment.work_unit_id,
        assignment.attempt_id,
        vec![UnresolvedCandidateRecord {
            n_l: "9".to_string(),
            z: "15".to_string(),
            required_s_r: "1".to_string(),
            reason: "recomputed_after_missing_sidecar".to_string(),
        }],
    )
    .unwrap();
    send_message(
        &w_stream,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: assignment.range,
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);
    assert!(Path::new(&ctrl_out.committed_sidecar_paths[0].1).exists());
}

#[test]
fn test_controller_drain_allows_active_worker_to_finish_and_idle_worker_exits_cleanly() {
    let tmp = TempTestDir::new("ctrl_drain_complete");
    let checkpoint = tmp.path_str("test_ctrl_drain_complete.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };

    let cfg = test_handshake_config();
    let token = "drain-complete-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone(), u1.clone()];
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            ctrl_units,
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 takes one unit and stays active; Worker 2 connects and stays idle.
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);

    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit for worker 1, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec![r#"{"step":1}"#.to_string()],
        },
    )
    .unwrap();

    // Trigger first stop signal -> controller enters Draining mode.
    shutdown_flag.store(true, Ordering::SeqCst);
    let wait_start = Instant::now();
    while shutdown_flag.load(Ordering::SeqCst) {
        assert!(
            wait_start.elapsed() < Duration::from_secs(2),
            "Controller did not consume stop signal in time"
        );
        thread::sleep(Duration::from_millis(5));
    }

    // Idle Worker 2 requests work while draining -> must receive WorkUnit(None) cleanly.
    send_message(&m2, &Message::RequestWork).unwrap();
    match recv_message(&mut r2).unwrap() {
        Message::WorkUnit(None) => {}
        other => panic!("Expected WorkUnit(None) while draining, got {:?}", other),
    }

    // Active Worker 1 finishes its unit within drain timeout.
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 42,
            ap: 3,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.interrupted_by_signal);
    assert!(!ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges, vec![a1.range.clone()]);
    assert_eq!(ctrl_out.telemetry.total_branches, 42);

    // Verify atomic checkpoint flushed cleanly with 1 completed, 1 pending, 0 active.
    let content = fs::read_to_string(&checkpoint).unwrap();
    let schema: CheckpointSchema = serde_json::from_str(&content).unwrap();
    assert!(schema.active.is_empty());
    assert_eq!(schema.completed, vec![a1.range.clone()]);
    assert_eq!(schema.pending.len(), 1);
    assert_ne!(schema.pending[0], a1.range);
    assert_eq!(schema.committed_units.len(), 1);
    assert!(
        Path::new(schema.committed_units[0].trace_path.as_ref().unwrap()).exists(),
        "Committed trace file must be preserved for resume"
    );

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_controller_drain_timeout_requeues_active_unit_discards_staged_and_resumes() {
    let tmp = TempTestDir::new("ctrl_drain_timeout");
    let checkpoint = tmp.path_str("test_ctrl_drain_timeout.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };

    let cfg = test_handshake_config();
    let token = "drain-timeout-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = vec![u0.clone(), u1.clone()];
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            ctrl_units,
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_millis(150),
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    // Complete first unit cleanly with a trace chunk.
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected first WorkUnit, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec![r#"{"committed":true}"#.to_string()],
        },
    )
    .unwrap();
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    // Take second unit, write a staged trace chunk, then stall past drain timeout.
    send_message(&m1, &Message::RequestWork).unwrap();
    let a2 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected second WorkUnit, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a2.work_unit_id,
            attempt_id: a2.attempt_id,
            seq: 0,
            lines: vec![r#"{"uncommitted":true}"#.to_string()],
        },
    )
    .unwrap();

    let staged_u2 = staged_trace_path(
        &staging_dir_for_checkpoint(&checkpoint),
        a2.work_unit_id,
        a2.attempt_id,
    );
    let wait_trace = Instant::now();
    while !staged_u2.exists() {
        assert!(
            wait_trace.elapsed() < Duration::from_secs(2),
            "Staged trace file for active attempt should be created"
        );
        thread::sleep(Duration::from_millis(5));
    }

    // Trigger stop signal; worker stalls so drain timeout expires.
    shutdown_flag.store(true, Ordering::SeqCst);
    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    drop(r1);
    drop(m1);

    assert!(ctrl_out.interrupted_by_signal);
    assert!(!ctrl_out.is_complete);
    assert_eq!(ctrl_out.completed_ranges, vec![a1.range.clone()]);
    assert!(
        !staged_u2.exists(),
        "Unfinished staged trace file must be removed on drain timeout"
    );

    // Verify checkpoint has unfinished unit re-queued into pending and active empty.
    let schema: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert!(schema.active.is_empty());
    assert_eq!(schema.pending, vec![a2.range.clone()]);
    assert_eq!(schema.completed, vec![a1.range.clone()]);

    // Resume controller from checkpoint and verify only the unfinished unit is assigned.
    let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr2 = listener2.local_addr().unwrap().to_string();
    drop(listener2);
    let addr2_clone = addr2.clone();
    let cfg2 = cfg.clone();
    let checkpoint_clone2 = checkpoint.clone();
    let ctrl_handle2 = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr2_clone,
            vec![u0, u1],
            &checkpoint_clone2,
            &cfg2,
            token,
            Arc::new(std::sync::atomic::AtomicBool::new(false)),
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r2, m2) = connect_and_handshake(&addr2, token, &cfg);
    send_message(&m2, &Message::RequestWork).unwrap();
    let resumed = match recv_message(&mut r2).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected resumed WorkUnit, got {:?}", other),
    };
    assert_eq!(resumed.range, a2.range);
    send_message(
        &m2,
        &Message::TraceChunk {
            work_unit_id: resumed.work_unit_id,
            attempt_id: resumed.attempt_id,
            seq: 0,
            lines: vec![r#"{"resumed":true}"#.to_string()],
        },
    )
    .unwrap();
    send_message(
        &m2,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 20,
            ap: 2,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: resumed.range,
        }),
    )
    .unwrap();

    let ctrl_out2 = ctrl_handle2.join().unwrap().unwrap();
    assert!(ctrl_out2.is_complete);
    assert!(!ctrl_out2.interrupted_by_signal);
    assert_eq!(ctrl_out2.completed_ranges.len(), 2);
    assert_eq!(ctrl_out2.telemetry.total_branches, 30);
    assert_eq!(ctrl_out2.committed_trace_paths.len(), 2);

    cleanup_staging_dir(&ctrl_out2.staging_dir);
}

#[test]
fn test_controller_second_signal_aborts_drain_immediately() {
    let tmp = TempTestDir::new("ctrl_second_signal");
    let checkpoint = tmp.path_str("test_ctrl_second_signal.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let cfg = test_handshake_config();
    let token = "second-signal-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let u0_clone = u0.clone();
    let checkpoint_clone = checkpoint.clone();

    // Long drain timeout (30s) proves the second signal aborted drain immediately.
    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            vec![u0_clone],
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_secs(30),
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec![r#"{"partial":true}"#.to_string()],
        },
    )
    .unwrap();

    let staged = staged_trace_path(
        &staging_dir_for_checkpoint(&checkpoint),
        a1.work_unit_id,
        a1.attempt_id,
    );
    let wait_trace = Instant::now();
    while !staged.exists() {
        assert!(wait_trace.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    // First signal enters drain mode.
    shutdown_flag.store(true, Ordering::SeqCst);
    let wait_drain = Instant::now();
    while shutdown_flag.load(Ordering::SeqCst) {
        assert!(wait_drain.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    // Second signal aborts drain wait immediately.
    let abort_start = Instant::now();
    shutdown_flag.store(true, Ordering::SeqCst);
    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    let abort_elapsed = abort_start.elapsed();
    drop(r1);
    drop(m1);

    assert!(
        abort_elapsed < Duration::from_secs(2),
        "Second signal must abort drain immediately (elapsed {:?})",
        abort_elapsed
    );
    assert!(ctrl_out.interrupted_by_signal);
    assert!(!ctrl_out.is_complete);
    assert!(!staged.exists());

    let schema: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert!(schema.active.is_empty());
    assert_eq!(schema.pending, vec![u0]);
    assert!(schema.completed.is_empty());

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_controller_draining_rejects_new_connection_and_reconnecting_worker_exits_cleanly() {
    let tmp = TempTestDir::new("ctrl_drain_reject_new");
    let checkpoint = tmp.path_str("test_ctrl_drain_reject_new.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let cfg = test_handshake_config();
    let token = "drain-reject-token";
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown_flag);
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            vec![u0],
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            ctrl_shutdown,
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Active worker holds u0 so controller stays in Draining state.
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };

    shutdown_flag.store(true, Ordering::SeqCst);
    let wait_drain = Instant::now();
    while shutdown_flag.load(Ordering::SeqCst) {
        assert!(wait_drain.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    // 1. Raw unauthenticated connection gets HelloAck with drain reason.
    {
        let client = TcpStream::connect(&addr).unwrap();
        let mut reader = client.try_clone().unwrap();
        let stream_mutex = Arc::new(Mutex::new(client));
        let err = perform_worker_handshake(&mut reader, &stream_mutex, "any-token", &cfg)
            .expect_err("Draining controller must reject new handshake");
        assert_eq!(err.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(
            err.to_string().to_lowercase().contains("draining"),
            "Expected drain reason in HelloAck, got: {}",
            err
        );
    }

    // 2. Reconnecting worker exits cleanly (Ok, interrupted_by_signal=false) without ReconnectPolicy retries.
    {
        let fixture = minimal_worker_fixture();
        let ctx = fixture.partition_ctx();
        let policy = ReconnectPolicy {
            initial_backoff: Duration::from_secs(5),
            max_backoff: Duration::from_secs(30),
            max_consecutive_failures: 10,
        };
        let worker_shutdown = std::sync::atomic::AtomicBool::new(false);
        let start = Instant::now();
        let res = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            token,
            policy,
            &worker_shutdown,
        );
        let elapsed = start.elapsed();
        let out = res.expect("Worker connecting to draining controller should exit cleanly");
        assert!(!out.interrupted_by_signal);
        assert!(
            elapsed < Duration::from_secs(2),
            "Worker must not sleep in ReconnectPolicy retries on drain, elapsed {:?}",
            elapsed
        );
    }

    // Finish active unit so controller exits cleanly.
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 5,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range,
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.interrupted_by_signal);

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

#[test]
fn test_worker_signal_sends_release_work_without_retry_penalty() {
    // Part A: Controller handles Message::ReleaseWork by re-queueing immediately without retry_counts increment.
    let tmp = TempTestDir::new("ctrl_release_work");
    let checkpoint = tmp.path_str("test_ctrl_release_work.json");

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![0],
        end_bound: vec![1],
    };
    let cfg = test_handshake_config();
    let token = "release-token";
    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let u0_clone = u0.clone();
    let checkpoint_clone = checkpoint.clone();

    let ctrl_handle = thread::spawn(move || {
        run_controller_with_shutdown(
            &addr_clone,
            vec![u0_clone],
            &checkpoint_clone,
            &ctrl_cfg,
            token,
            Arc::new(std::sync::atomic::AtomicBool::new(false)),
            Duration::from_secs(5),
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker 1 takes u0, stages a trace chunk, then cleanly releases it.
    let (mut r1, m1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let a1 = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &m1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec![r#"{"aborted":true}"#.to_string()],
        },
    )
    .unwrap();
    let staged_attempt1 = staged_trace_path(
        &staging_dir_for_checkpoint(&checkpoint),
        a1.work_unit_id,
        a1.attempt_id,
    );
    let wait_trace = Instant::now();
    while !staged_attempt1.exists() {
        assert!(wait_trace.elapsed() < Duration::from_secs(2));
        thread::sleep(Duration::from_millis(5));
    }

    send_message(
        &m1,
        &Message::ReleaseWork {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
        },
    )
    .unwrap();
    drop(r1);
    drop(m1);

    // Worker 2 immediately receives the released unit without waiting for heartbeat timeout.
    let (mut r2, m2) = connect_and_handshake(&addr, token, &cfg);
    let mut a2 = None;
    let wait_requeue = Instant::now();
    while wait_requeue.elapsed() < Duration::from_secs(2) {
        send_message(&m2, &Message::RequestWork).unwrap();
        match recv_message(&mut r2).unwrap() {
            Message::WorkUnit(Some(a)) => {
                a2 = Some(a);
                break;
            }
            Message::WorkUnit(None) => {
                thread::sleep(Duration::from_millis(10));
            }
            other => panic!("Unexpected reply: {:?}", other),
        }
    }
    let a2 = a2.expect("Released unit must be immediately re-queued");
    assert_eq!(a2.range, u0);
    assert!(
        !staged_attempt1.exists(),
        "Staged trace from released attempt must be discarded"
    );

    send_message(
        &m2,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 12,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a2.range,
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(ctrl_out.is_complete);
    assert!(
        ctrl_out.interruption_diagnostics.is_empty(),
        "Clean ReleaseWork must not record unexpected disconnect diagnostics"
    );
    let schema: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert!(
        schema.retries.is_empty(),
        "Clean ReleaseWork must not increment retry_counts"
    );

    cleanup_staging_dir(&ctrl_out.staging_dir);

    // Part B: run_worker_with_policy sends Message::ReleaseWork when signaled during unit execution.
    let mock_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mock_addr = mock_listener.local_addr().unwrap().to_string();
    let worker_shutdown = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let trigger_shutdown = Arc::clone(&worker_shutdown);
    let mock_cfg = cfg.clone();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = mock_listener.accept().unwrap();
        mock_controller_handshake(&mut stream, token, &mock_cfg).unwrap();
        let req: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req, Message::RequestWork));
        // Arm shutdown right before sending the assignment so the worker aborts and releases it.
        trigger_shutdown.store(true, Ordering::SeqCst);
        write_framed_msg(
            &mut stream,
            &Message::WorkUnit(Some(WorkAssignment {
                work_unit_id: 7,
                attempt_id: 99,
                range: u0,
            })),
        )
        .unwrap();

        let msg: Message = recv_message(&mut stream).unwrap();
        match msg {
            Message::ReleaseWork {
                work_unit_id,
                attempt_id,
            } => {
                assert_eq!(work_unit_id, 7);
                assert_eq!(attempt_id, 99);
            }
            other => panic!("Expected Message::ReleaseWork, got {:?}", other),
        }
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let res = run_worker_with_policy(
        &mock_addr,
        &ctx,
        &ctx,
        &fixture.threshold,
        &fixture.target_min,
        &fixture.target_bound,
        &fixture.illegal_valuations,
        &cfg,
        token,
        ReconnectPolicy::default(),
        &worker_shutdown,
    );
    server_handle.join().unwrap();

    let out = res.expect("Signaled worker should return Ok with interrupted_by_signal=true");
    assert!(out.interrupted_by_signal);
    assert!(out.explored_ranges.is_empty());
}

#[test]
fn test_worker_signal_aborts_reconnect_backoff_sleep() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let cfg = test_handshake_config();
    let policy = ReconnectPolicy {
        initial_backoff: Duration::from_secs(10),
        max_backoff: Duration::from_secs(30),
        max_consecutive_failures: 5,
    };
    let shutdown_flag = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let trigger = Arc::clone(&shutdown_flag);
    thread::spawn(move || {
        thread::sleep(Duration::from_millis(60));
        trigger.store(true, Ordering::SeqCst);
    });

    let start = Instant::now();
    let res = run_worker_with_policy(
        &addr,
        &ctx,
        &ctx,
        &fixture.threshold,
        &fixture.target_min,
        &fixture.target_bound,
        &fixture.illegal_valuations,
        &cfg,
        "token",
        policy,
        &shutdown_flag,
    );
    let elapsed = start.elapsed();

    let out = res.expect("Signaled worker during backoff should exit cleanly as interrupted");
    assert!(out.interrupted_by_signal);
    assert!(
        elapsed < Duration::from_secs(2),
        "Signal must abort reconnect backoff sleep promptly, elapsed {:?}",
        elapsed
    );
}

#[test]
fn test_controller_repeat_run_removes_checkpoint_and_completes_cleanly() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_repeat_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let cfg = test_handshake_config();
    let token = crate::policy::get_safe_config().cluster_token.clone();

    for run_idx in 0..2 {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let addr_clone = addr.clone();
        let ckpt_clone = checkpoint_str.clone();
        let unit_clone = unit.clone();
        let ctrl_handle = thread::spawn(move || {
            run_controller_with_checkpoint(&addr_clone, vec![unit_clone], &ckpt_clone)
        });
        thread::sleep(Duration::from_millis(50));

        let (mut reader, mutex) = connect_and_handshake(&addr, &token, &cfg);
        send_message(&mutex, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Run {}: expected WorkUnit, got {:?}", run_idx, other),
        };
        send_message(
            &mutex,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10 + run_idx,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();

        let (tel, ranges, is_complete) = ctrl_handle.join().unwrap().unwrap();
        assert!(is_complete, "Run {} must complete", run_idx);
        assert_eq!(ranges.len(), 1);
        assert_eq!(tel.total_branches, 10 + run_idx);
        assert!(
            !checkpoint.exists(),
            "Run {}: completed controller run must remove checkpoint file",
            run_idx
        );
        assert!(
            !staging.exists(),
            "Run {}: completed controller run must remove staging dir",
            run_idx
        );
    }
}

#[test]
fn test_controller_preexisting_completed_checkpoint_short_circuits_immediately() {
    let checkpoint = std::env::temp_dir().join(format!(
        "ualbf_ctrl_precompleted_{}.json",
        std::process::id()
    ));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![],
    };
    let cfg = test_handshake_config();
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![],
        completed: vec![u0.clone(), u1.clone()],
        retries: vec![],
        committed_units: vec![
            CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 30,
                    abundance_pruned: 3,
                    raycast_pruned: 2,
                    boundary_pruned: 1,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
            CommittedUnitArtifact {
                work_unit_id: 1,
                range: u1.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 40,
                    abundance_pruned: 4,
                    raycast_pruned: 1,
                    boundary_pruned: 2,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
        ],
        next_attempt_id: 3,
        handshake_config: Some(cfg.clone()),
    };
    write_checkpoint_atomic(&checkpoint_str, &schema).unwrap();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let ckpt_cfg = ControllerCheckpointConfig {
        checkpoint_path: checkpoint_str.clone(),
        no_resume: false,
    };
    let shutdown = AtomicBool::new(false);
    let start = Instant::now();
    let out =
        run_controller_with_config(&addr, vec![u0, u1], &ckpt_cfg, &cfg, "tok", &shutdown).unwrap();
    assert!(
        start.elapsed() < Duration::from_secs(2),
        "completed checkpoint must short-circuit without waiting for workers"
    );
    assert!(out.is_complete);
    assert!(!out.interrupted_by_signal);
    assert_eq!(out.total_work_units, 2);
    assert_eq!(out.completed_work_units, 2);
    assert_eq!(out.completed_ranges.len(), 2);
    assert_eq!(out.telemetry.total_branches, 70);

    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_controller_no_resume_discards_corrupt_checkpoint_and_runs_fresh() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_no_resume_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    fs::create_dir_all(&staging).unwrap();
    fs::write(staging.join("staged_unit_0_attempt_1.jsonl"), "stale\n").unwrap();
    fs::write(&checkpoint, "{corrupt json").unwrap();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "no-resume-token";
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };

    let addr_clone = addr.clone();
    let ckpt_clone = checkpoint_str.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_clone,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &addr_clone,
            vec![unit],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader, mutex) = connect_and_handshake(&addr, token, &cfg);
    send_message(&mutex, &Message::RequestWork).unwrap();
    let a = match recv_message(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 15,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a.range,
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 15);
    assert!(
        !staging.join("staged_unit_0_attempt_1.jsonl").exists(),
        "stale staged trace must have been cleared by --no-resume"
    );
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_controller_rejects_corrupt_checkpoint_and_mismatched_handshake_config() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_reject_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![1],
        end_bound: vec![2],
    };
    let cfg = test_handshake_config();
    let ckpt_cfg = ControllerCheckpointConfig {
        checkpoint_path: checkpoint_str.clone(),
        no_resume: false,
    };
    let shutdown = AtomicBool::new(false);

    // Case 1: Corrupt checkpoint
    let corrupt_payload = "{invalid checkpoint json";
    fs::write(&checkpoint, corrupt_payload).unwrap();
    let err = match run_controller_with_config(
        "127.0.0.1:0",
        vec![unit.clone()],
        &ckpt_cfg,
        &cfg,
        "tok",
        &shutdown,
    ) {
        Ok(_) => panic!("corrupt checkpoint must return CheckpointValidationError"),
        Err(e) => e,
    };
    match &err {
        ControllerError::CheckpointValidationError(msg) => {
            assert!(msg.contains("corrupt") && msg.contains("--no-resume"));
        }
        other => panic!("Expected CheckpointValidationError, got {:?}", other),
    }
    assert_eq!(
        fs::read_to_string(&checkpoint).unwrap(),
        corrupt_payload,
        "corrupt checkpoint must not be overwritten"
    );

    // Case 2: Mismatched HandshakeConfig
    let mut other_cfg = cfg.clone();
    other_cfg.sieve_limit = cfg.sieve_limit + 100;
    let schema = CheckpointSchema {
        active: vec![],
        pending: vec![unit.clone()],
        completed: vec![],
        retries: vec![],
        committed_units: vec![],
        next_attempt_id: 1,
        handshake_config: Some(cfg.clone()),
    };
    write_checkpoint_atomic(&checkpoint_str, &schema).unwrap();
    let before = fs::read_to_string(&checkpoint).unwrap();

    let err2 = match run_controller_with_config(
        "127.0.0.1:0",
        vec![unit],
        &ckpt_cfg,
        &other_cfg,
        "tok",
        &shutdown,
    ) {
        Ok(_) => panic!("mismatched HandshakeConfig must return CheckpointValidationError"),
        Err(e) => e,
    };
    match &err2 {
        ControllerError::CheckpointValidationError(msg) => {
            assert!(msg.contains("Refusing to resume") && msg.contains("sieve_limit"));
        }
        other => panic!("Expected CheckpointValidationError, got {:?}", other),
    }
    assert_eq!(
        fs::read_to_string(&checkpoint).unwrap(),
        before,
        "mismatched checkpoint must not be overwritten"
    );

    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_controller_signal_shutdown_flushes_checkpoint_and_preserves_staging() {
    let checkpoint =
        std::env::temp_dir().join(format!("ualbf_ctrl_sigint_{}.json", std::process::id()));
    let checkpoint_str = checkpoint.to_string_lossy().to_string();
    let staging = staging_dir_for_checkpoint(&checkpoint_str);
    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "sig-ctrl-token";
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![],
    };

    let shutdown = Arc::new(AtomicBool::new(false));
    let ctrl_shutdown = Arc::clone(&shutdown);
    let addr_clone = addr.clone();
    let ckpt_clone = checkpoint_str.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_clone,
            no_resume: false,
        };
        run_controller_with_config(
            &addr_clone,
            vec![u0, u1],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &ctrl_shutdown,
        )
    });
    thread::sleep(Duration::from_millis(50));

    // Worker completes 1 of 2 units, then controller receives shutdown signal
    let (mut reader, mutex) = connect_and_handshake(&addr, token, &cfg);
    send_message(&mutex, &Message::RequestWork).unwrap();
    let a = match recv_message(&mut reader).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &mutex,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 22,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: a.range,
        }),
    )
    .unwrap();
    thread::sleep(Duration::from_millis(50));

    shutdown.store(true, Ordering::Release);

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.interrupted_by_signal);
    assert!(!out.is_complete);
    assert_eq!(out.completed_work_units, 1);
    assert_eq!(out.total_work_units, 2);
    assert!(
        checkpoint.exists(),
        "checkpoint file must be flushed and preserved on signal"
    );
    assert!(
        staging.exists(),
        "staging directory must be preserved on signal"
    );

    let saved: CheckpointSchema =
        serde_json::from_str(&fs::read_to_string(&checkpoint).unwrap()).unwrap();
    assert_eq!(saved.completed.len(), 1);
    assert_eq!(saved.pending.len(), 1);

    crate::checkpoint::cleanup_completed_checkpoint(&checkpoint_str, &staging);
}

#[test]
fn test_worker_signal_shutdown_during_backoff_and_mid_unit() {
    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let cfg = test_handshake_config();

    // Case 1: Signaled during reconnect backoff against unreachable controller
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        drop(listener);

        let shutdown = Arc::new(AtomicBool::new(false));
        let trigger = Arc::clone(&shutdown);
        let setter = thread::spawn(move || {
            thread::sleep(Duration::from_millis(60));
            trigger.store(true, Ordering::Release);
        });

        let policy = ReconnectPolicy {
            initial_backoff: Duration::from_secs(5),
            max_backoff: Duration::from_secs(30),
            max_consecutive_failures: 10,
        };
        let start = Instant::now();
        let res = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            "tok",
            policy,
            &shutdown,
        );
        setter.join().unwrap();

        let out = res.expect("signal during backoff should exit cleanly with interrupted flag");
        assert!(out.interrupted_by_signal);
        assert!(
            start.elapsed() < Duration::from_secs(2),
            "worker must wake promptly from backoff sleep on signal"
        );
    }

    // Case 2: Signaled while holding a work unit — must skip DFSComplete and close socket cleanly
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let token = "worker-sig-token";
        let range_0 = RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![0],
            end_bound: vec![1],
        };
        let shutdown = Arc::new(AtomicBool::new(false));
        let server_shutdown = Arc::clone(&shutdown);
        let server_cfg = cfg.clone();
        let server_handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));

            // Set shutdown flag right as the unit is dispatched so explore_prefix_with_shutdown
            // halts immediately and worker skips DFSComplete.
            server_shutdown.store(true, Ordering::Release);
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 0,
                    attempt_id: 1,
                    range: range_0,
                })),
            )
            .unwrap();

            // Verify worker disconnects cleanly without sending DFSComplete.
            loop {
                match recv_message::<_, Message>(&mut stream) {
                    Ok(Message::Event(crate::events::SearchEvent::DFSComplete { .. })) => {
                        panic!("interrupted worker must NOT send DFSComplete");
                    }
                    Ok(_) => continue,
                    Err(_) => break,
                }
            }
        });

        let policy = ReconnectPolicy {
            initial_backoff: Duration::from_millis(15),
            max_backoff: Duration::from_millis(60),
            max_consecutive_failures: 3,
        };
        let out = run_worker_with_policy(
            &addr,
            &ctx,
            &ctx,
            &fixture.threshold,
            &fixture.target_min,
            &fixture.target_bound,
            &fixture.illegal_valuations,
            &cfg,
            token,
            policy,
            &shutdown,
        )
        .expect("signaled worker should return Ok with interrupted_by_signal=true");
        server_handle.join().unwrap();

        assert!(out.interrupted_by_signal);
        assert!(
            out.explored_ranges.is_empty(),
            "interrupted work unit must not be recorded as explored"
        );
    }
}

fn send_http_request(addr: &str, request: &str) -> (u16, String) {
    let mut stream = TcpStream::connect(addr).expect("connect to status HTTP server");
    stream
        .set_read_timeout(Some(Duration::from_secs(3)))
        .unwrap();
    stream.write_all(request.as_bytes()).unwrap();
    stream.flush().unwrap();
    let mut response = String::new();
    stream.read_to_string(&mut response).unwrap();
    let status_code = response
        .lines()
        .next()
        .and_then(|line| line.split_whitespace().nth(1))
        .and_then(|code| code.parse::<u16>().ok())
        .expect("valid HTTP status line");
    let body = response
        .split_once("\r\n\r\n")
        .map(|(_, b)| b.to_string())
        .unwrap_or_default();
    (status_code, body)
}

#[test]
fn test_controller_status_snapshot_and_http_endpoints() {
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![7],
    };
    let u2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![7],
        end_bound: vec![11],
    };

    let work_queue = Arc::new(Mutex::new(vec![u2.clone()]));
    let mut active_map = HashMap::new();
    active_map.insert(
        7,
        ActiveWorkerState {
            work_unit_id: 1,
            attempt_id: 4,
            active_task: u1.clone(),
            last_heartbeat: Instant::now() - Duration::from_secs(2),
        },
    );
    let active_workers = Arc::new(Mutex::new(active_map));
    let mut completed_map = HashSet::new();
    completed_map.insert(u0.clone());
    let completed_set = Arc::new(Mutex::new(completed_map));
    let mut retry_map = HashMap::new();
    retry_map.insert(u1.clone(), 2);
    let retry_counts = Arc::new(Mutex::new(retry_map));
    let mut hb_map = HashMap::new();
    hb_map.insert(7, Instant::now() - Duration::from_secs(2));
    let worker_heartbeats = Arc::new(Mutex::new(hb_map));

    let state = Arc::new(ControllerStatusState {
        work_queue,
        active_workers,
        completed_set,
        retry_counts,
        worker_heartbeats,
        total_units: 3,
        initial_completed: 0,
        started_at: Instant::now() - Duration::from_secs(4),
    });

    let snap = state.snapshot();
    assert_eq!(snap.total_units, 3);
    assert_eq!(snap.completed, 1);
    assert_eq!(snap.pending, 1);
    assert_eq!(snap.active_workers, 1);
    assert_eq!(snap.retries, 2);
    assert!(snap.elapsed_sec >= 3.5);
    assert!(snap.units_per_sec > 0.0);
    assert!(snap.eta_sec.unwrap() > 0.0);
    assert_eq!(snap.workers.len(), 1);
    assert_eq!(snap.workers[0].worker_id, 7);
    assert_eq!(snap.workers[0].work_unit_id, 1);
    assert_eq!(snap.workers[0].attempt_id, 4);
    assert!(snap.workers[0].heartbeat_age_sec >= 1.5);

    // Bind an ephemeral HTTP listener and exercise all status routes & auth
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let state_srv = Arc::clone(&state);
    let srv_handle = thread::spawn(move || {
        for _ in 0..6 {
            let (stream, _) = listener.accept().unwrap();
            handle_status_http_connection(stream, &state_srv, "secret-token");
        }
    });

    // 1. /healthz returns 200 without auth
    let (code, body) = send_http_request(&addr, "GET /healthz HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 200);
    assert_eq!(body.trim(), "ok");

    // 2. /status without token returns 401
    let (code, _) = send_http_request(&addr, "GET /status HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 401);

    // 3. /status with wrong token returns 401
    let (code, _) = send_http_request(
        &addr,
        "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer wrong\r\n\r\n",
    );
    assert_eq!(code, 401);

    // 4. /status with valid bearer token returns 200 and valid ControllerStatusSnapshot JSON
    let (code, body) = send_http_request(
        &addr,
        "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer secret-token\r\n\r\n",
    );
    assert_eq!(code, 200);
    let parsed: ControllerStatusSnapshot =
        serde_json::from_str(&body).expect("valid ControllerStatusSnapshot JSON");
    assert_eq!(parsed.total_units, 3);
    assert_eq!(parsed.completed, 1);
    assert_eq!(parsed.pending, 1);
    assert_eq!(parsed.active_workers, 1);
    assert_eq!(parsed.retries, 2);
    assert!(!body.contains("secret-token"));

    // 5. POST /status returns 405 Method Not Allowed
    let (code, _) = send_http_request(&addr, "POST /status HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 405);

    // 6. GET /unknown returns 404 Not Found
    let (code, _) = send_http_request(&addr, "GET /unknown HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(code, 404);

    srv_handle.join().unwrap();
}

#[test]
fn test_controller_live_periodic_status_and_http_shutdown() {
    let ctrl_probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let ctrl_addr = ctrl_probe.local_addr().unwrap().to_string();
    drop(ctrl_probe);

    let status_probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let status_addr = status_probe.local_addr().unwrap().to_string();
    drop(status_probe);

    let tmp_dir = TempTestDir::new("ctrl_status");
    let ckpt_str = tmp_dir.path_str("ctrl_status_test.json");

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "live-status-token";

    let emitted_events: Arc<Mutex<Vec<crate::events::SearchEvent>>> =
        Arc::new(Mutex::new(Vec::new()));
    let emitted_hook_ref = Arc::clone(&emitted_events);
    let status_hook: Arc<dyn Fn(&crate::events::SearchEvent) + Send + Sync> = Arc::new(move |ev| {
        emitted_hook_ref.lock().unwrap().push(ev.clone());
    });

    let ctrl_addr_clone = ctrl_addr.clone();
    let status_addr_clone = status_addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_unit = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_str,
            no_resume: false,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config_impl(
            &ctrl_addr_clone,
            vec![ctrl_unit],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown),
                status_addr: Some(&status_addr_clone),
                status_interval_sec: 1,
                ..ControllerRunOptions::default()
            },
            None,
            Some(status_hook),
        )
    });
    thread::sleep(Duration::from_millis(80));

    // Check /healthz and /status while controller is running
    let (code, body) = send_http_request(
        &status_addr,
        "GET /healthz HTTP/1.1\r\nHost: localhost\r\n\r\n",
    );
    assert_eq!(code, 200);
    assert_eq!(body.trim(), "ok");

    // Connect a worker and request the single unit so active_workers == 1
    let (mut r1, m1) = connect_and_handshake(&ctrl_addr, token, &cfg);
    send_message(&m1, &Message::RequestWork).unwrap();
    let assignment = match recv_message(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };

    // Wait slightly over 1s so at least one periodic ControllerStatus event fires
    thread::sleep(Duration::from_millis(1150));

    let (code, body) = send_http_request(
            &status_addr,
            "GET /status HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer live-status-token\r\n\r\n",
        );
    assert_eq!(code, 200);
    let live_snap: ControllerStatusSnapshot = serde_json::from_str(&body).unwrap();
    assert_eq!(live_snap.total_units, 1);
    assert_eq!(live_snap.completed, 0);
    assert_eq!(live_snap.pending, 0);
    assert_eq!(live_snap.active_workers, 1);
    assert_eq!(live_snap.workers.len(), 1);
    assert_eq!(live_snap.workers[0].work_unit_id, assignment.work_unit_id);
    assert_eq!(live_snap.workers[0].attempt_id, assignment.attempt_id);

    // Complete the work unit so controller shuts down cleanly
    send_message(
        &m1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: unit.clone(),
        }),
    )
    .unwrap();

    let ctrl_out = ctrl_handle
        .join()
        .unwrap()
        .expect("controller should finish cleanly");
    assert!(ctrl_out.is_complete);

    // Verify periodic ControllerStatus event was emitted
    let events = emitted_events.lock().unwrap();
    assert!(
        !events.is_empty(),
        "Expected at least one periodic ControllerStatus event"
    );
    match &events[0] {
        crate::events::SearchEvent::ControllerStatus {
            total_units,
            active_workers,
            elapsed_sec,
            ..
        } => {
            assert_eq!(*total_units, 1);
            assert_eq!(*active_workers, 1);
            assert!(*elapsed_sec >= 0.9);
        }
        other => panic!("Expected ControllerStatus event, got {:?}", other),
    }

    // Verify HTTP status listener shut down cleanly (port can no longer be connected to)
    assert!(
        TcpStream::connect(&status_addr).is_err(),
        "Expected HTTP status listener to close cleanly on controller shutdown"
    );
}

#[test]
fn test_inspect_checkpoint_controller_standalone_and_errors() {
    let tmp_dir = TempTestDir::new("inspect_ckpt");
    let dir = tmp_dir.path();

    // 1. Controller checkpoint with active, pending, completed, retries, and committed telemetry
    let ctrl_ckpt = dir.join("controller_ckpt.json");
    let u0 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let u1 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![5],
        end_bound: vec![7],
    };
    let u2 = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![7],
        end_bound: vec![11],
    };
    let ctrl_schema = CheckpointSchema {
        active: vec![u1.clone()],
        pending: vec![u2.clone()],
        completed: vec![u0.clone()],
        retries: vec![(u1.clone(), 2)],
        committed_units: vec![CommittedUnitArtifact {
            work_unit_id: 0,
            range: u0.clone(),
            telemetry: CommittedUnitTelemetry {
                total_branches: 1234,
                abundance_pruned: 100,
                raycast_pruned: 50,
                boundary_pruned: 12,
            },
            trace_path: None,
            witnesses_path: None,
            sidecar_path: None,
        }],
        next_attempt_id: 5,
        handshake_config: Some(HandshakeConfig::default_from_policy()),
    };
    write_checkpoint_atomic(ctrl_ckpt.to_str().unwrap(), &ctrl_schema).unwrap();

    let summary = inspect_checkpoint(ctrl_ckpt.to_str().unwrap()).unwrap();
    assert_eq!(summary.total_units, 3);
    assert_eq!(summary.completed_units, 1);
    assert_eq!(summary.active_units, 1);
    assert_eq!(summary.pending_units, 1);
    assert_eq!(summary.committed_units, 1);
    assert_eq!(summary.retried_units, 1);
    assert_eq!(summary.total_retries, 2);
    assert_eq!(summary.next_attempt_id, 5);
    assert_eq!(summary.committed_telemetry.total_branches, 1234);
    assert_eq!(summary.committed_telemetry.abundance_pruned, 100);
    assert_eq!(summary.committed_telemetry.raycast_pruned, 50);
    assert_eq!(summary.committed_telemetry.boundary_pruned, 12);

    let formatted = format_checkpoint_inspection(&summary);
    assert!(formatted.contains("total=3, completed=1, active=1, pending=1, committed=1"));
    assert!(formatted.contains("total_retries=2"));
    assert!(formatted.contains("total_branches=1234"));
    assert!(formatted.contains("Active Work Unit Bounds:"));

    // 2. Standalone checkpoint (empty retries, active=[] when cleanly paused)
    let standalone_ckpt = dir.join("standalone_ckpt.json");
    let standalone_schema = CheckpointSchema {
        active: vec![],
        pending: vec![u2.clone()],
        completed: vec![u0.clone(), u1.clone()],
        retries: vec![],
        committed_units: vec![
            CommittedUnitArtifact {
                work_unit_id: 0,
                range: u0,
                telemetry: CommittedUnitTelemetry {
                    total_branches: 500,
                    abundance_pruned: 20,
                    raycast_pruned: 10,
                    boundary_pruned: 1,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
            CommittedUnitArtifact {
                work_unit_id: 1,
                range: u1,
                telemetry: CommittedUnitTelemetry {
                    total_branches: 700,
                    abundance_pruned: 30,
                    raycast_pruned: 15,
                    boundary_pruned: 2,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
        ],
        next_attempt_id: 3,
        handshake_config: None,
    };
    write_checkpoint_atomic(standalone_ckpt.to_str().unwrap(), &standalone_schema).unwrap();
    let standalone_summary = inspect_checkpoint(standalone_ckpt.to_str().unwrap()).unwrap();
    assert_eq!(standalone_summary.total_units, 3);
    assert_eq!(standalone_summary.completed_units, 2);
    assert_eq!(standalone_summary.active_units, 0);
    assert_eq!(standalone_summary.pending_units, 1);
    assert_eq!(standalone_summary.committed_telemetry.total_branches, 1200);
    assert!(run_inspect_checkpoint(standalone_ckpt.to_str().unwrap()).is_ok());

    // 3. Missing file error
    let missing = dir.join("does_not_exist.json");
    assert!(inspect_checkpoint(missing.to_str().unwrap()).is_err());

    // 4. Corrupt JSON error
    let corrupt = dir.join("corrupt.json");
    std::fs::write(&corrupt, "{ not valid json").unwrap();
    assert!(inspect_checkpoint(corrupt.to_str().unwrap()).is_err());
}

#[test]
fn test_distributed_e2e_real_worker_and_controller_raycast_sidecar_resolution() {
    use crate::sidecar_resolver::SidecarResolutionBudget;

    crate::lean_ffi::initialize_lean_runtime();

    let tmp = TempTestDir::new("dist_e2e_real_raycast_sidecar");
    let ckpt_path = tmp.path().join("dist_e2e_raycast_ckpt.json");
    let sidecar_path = tmp.path().join("dist_e2e_raycast_sidecar.log");

    // z = M_61^3 is a 183-bit odd composite that exceeds fast-path Pollard-rho in
    // phase4_exact_ray_casting (deferred to sidecar with math_interruptions == 0) and
    // is cleanly resolved via perfect-power splitting + Pocklington in resolve_merged_sidecar_and_hash.
    let m61 = (Uint::one() << 61u32) - Uint::one();
    let z_unresolved = m61 * m61 * m61;
    let target_min = z_unresolved * z_unresolved;
    let target_bound = (z_unresolved + Uint::one()) * (z_unresolved + Uint::one());
    let stop_threshold = Uint::from_u32(9);

    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        start_bound: vec![],
        end_bound: vec![],
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "dist-e2e-raycast-sidecar-token";

    let ctrl_addr = addr.clone();
    let ctrl_ckpt = ckpt_path.to_string_lossy().to_string();
    let ctrl_cfg = cfg.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ctrl_ckpt,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(
            &ctrl_addr,
            vec![unit],
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            &shutdown,
        )
    });

    thread::sleep(Duration::from_millis(40));

    let w_addr = addr.clone();
    let w_cfg = cfg.clone();
    let worker_handle = thread::spawn(move || {
        let div3_components = vec![PrimePower {
            p: 3,
            two_e: 2,
            val: Uint::from_u32(9),
            sigma: Uint::from_u32(13),
            sigma_factors: vec![Uint::from_u32(13)],
            needs_rho: vec![],
            abundance_fp: 1_444_444_444_444,
        }];
        let empty_components: Vec<PrimePower> = vec![];
        let suffix_abundance = vec![2_000_000_000_000u128; 4];
        let sigma_cache = SigmaCache::new();
        let div3_ctx = PartitionWorkerContext {
            components: &div3_components,
            suffix_abundance: &suffix_abundance,
            total_weight_scaled: 1,
            sigma_cache: &sigma_cache,
            max_idx_3: 0,
            max_idx_5: 0,
        };
        let cop3_ctx = PartitionWorkerContext {
            components: &empty_components,
            suffix_abundance: &suffix_abundance,
            total_weight_scaled: 1,
            sigma_cache: &sigma_cache,
            max_idx_3: 0,
            max_idx_5: 0,
        };
        let shutdown = AtomicBool::new(false);
        run_worker(
            &w_addr,
            &div3_ctx,
            &cop3_ctx,
            &stop_threshold,
            &target_min,
            &target_bound,
            &[],
            &w_cfg,
            token,
            &shutdown,
        )
    });

    let worker_out = worker_handle
        .join()
        .unwrap()
        .expect("real worker should complete cleanly");
    assert_eq!(worker_out.telemetry.math_interruptions, 0);

    let mut ctrl_out = ctrl_handle.join().unwrap().unwrap();
    assert!(
        ctrl_out.is_complete,
        "Controller must commit unit with deferred raycast candidate"
    );
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);
    assert_eq!(ctrl_out.committed_sidecar_paths.len(), 1);

    merge_committed_sidecars(
        &ctrl_out.committed_sidecar_paths,
        &sidecar_path.to_string_lossy(),
    )
    .unwrap();
    let merged_content = fs::read_to_string(&sidecar_path).unwrap();
    assert!(
        merged_content.contains(&z_unresolved.to_string()),
        "Merged distributed sidecar must contain streamed candidate z = M_61^3"
    );

    crate::sidecar_resolver::clear_pending_unresolved_candidates();
    let (summary_opt, sidecar_hash) = crate::certificate::resolve_merged_sidecar_and_hash(
        &sidecar_path.to_string_lossy(),
        SidecarResolutionBudget::default(),
        None,
        &mut ctrl_out.telemetry,
    );
    let summary = summary_opt.expect("Sidecar post-pass summary must be present");
    assert_eq!(summary.total_candidates, 1);
    assert_eq!(summary.resolved_non_matches, 1);
    assert_eq!(summary.unresolved_count, 0);
    assert_eq!(ctrl_out.telemetry.math_interruptions, 0);
    assert!(!sidecar_hash.is_empty());
    assert!(crate::validate_certificate_readiness(
        ctrl_out.telemetry.math_interruptions,
        ctrl_out.telemetry.math_interruptions > 0,
    )
    .is_ok());

    cleanup_staging_dir(&ctrl_out.staging_dir);
}

fn read_vm_hwm_kib() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.split_whitespace().next()?.parse::<u64>().ok();
        }
    }
    None
}

#[test]
#[ignore = "Manual multi-unit worker throughput and peak RSS benchmark"]
fn bench_multi_unit_worker_throughput_and_memory() {
    const NUM_UNITS: usize = 500;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let cfg = test_handshake_config();
    let token = "bench-worker-token";
    let server_cfg = cfg.clone();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

        let mut trace_chunks = 0usize;
        let mut trace_lines = 0usize;
        for unit_id in 0..NUM_UNITS {
            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            let range = RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            };
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: unit_id,
                    attempt_id: (unit_id + 1) as u64,
                    range,
                })),
            )
            .unwrap();

            loop {
                match recv_message::<_, Message>(&mut stream).unwrap() {
                    Message::TraceChunk { lines, .. } => {
                        trace_chunks += 1;
                        trace_lines += lines.len();
                    }
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. }) => break,
                    _ => {}
                }
            }
        }

        let req_end: Message = recv_message(&mut stream).unwrap();
        assert!(matches!(req_end, Message::RequestWork));
        write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
        (trace_chunks, trace_lines)
    });

    let fixture = minimal_worker_fixture();
    let ctx = fixture.partition_ctx();
    let shutdown = AtomicBool::new(false);
    let hwm_before = read_vm_hwm_kib().unwrap_or(0);
    let start = Instant::now();
    let out = run_worker_with_policy(
        &addr,
        &ctx,
        &ctx,
        &fixture.threshold,
        &fixture.target_min,
        &fixture.target_bound,
        &fixture.illegal_valuations,
        &cfg,
        token,
        ReconnectPolicy::default(),
        &shutdown,
    )
    .expect("benchmark worker should complete cleanly");
    let elapsed = start.elapsed();
    let hwm_after = read_vm_hwm_kib().unwrap_or(0);
    let (trace_chunks, trace_lines) = server_handle.join().unwrap();

    assert_eq!(out.explored_ranges.len(), NUM_UNITS);
    let units_per_sec = NUM_UNITS as f64 / elapsed.as_secs_f64();
    println!(
        "BENCH_RESULT units={} elapsed_ms={:.2} throughput_units_per_sec={:.1} trace_chunks={} trace_lines={} vm_hwm_before_kib={} vm_hwm_after_kib={}",
        NUM_UNITS,
        elapsed.as_secs_f64() * 1000.0,
        units_per_sec,
        trace_chunks,
        trace_lines,
        hwm_before,
        hwm_after,
    );
}

#[test]
fn test_inline_trace_buffer_chunks_reuses_capacity_and_latches_transport_error() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut received = Vec::new();
        loop {
            match recv_message::<_, Message>(&mut stream) {
                Ok(Message::TraceChunk {
                    work_unit_id,
                    attempt_id,
                    seq,
                    lines,
                }) => {
                    received.push((work_unit_id, attempt_id, seq, lines));
                }
                Ok(Message::ReleaseWork { .. }) => break,
                Ok(other) => panic!("Unexpected message: {:?}", other),
                Err(e) => panic!("Unexpected read error: {}", e),
            }
        }
        received
    });

    let client = TcpStream::connect(addr).unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));

    let mut buf = InlineTraceBuffer::new();
    // Unit 1: push enough data to trigger multiple chunks (> STREAM_CHUNK_TARGET_BYTES)
    buf.begin_unit(10, 1, Arc::clone(&stream_mutex));
    let big_line = "x".repeat(STREAM_CHUNK_TARGET_BYTES / 2 + 128);
    buf.push_line(big_line.clone());
    buf.push_line(big_line.clone());
    buf.push_line("tail_unit_1".to_string());
    buf.finish_unit(true).unwrap();

    let cap_after_unit1 = buf.capacity();
    assert!(
        cap_after_unit1 > 0,
        "InlineTraceBuffer must retain Vec capacity after finish_unit"
    );
    assert!(buf.is_stream_ok());

    // Unit 2: verify seq resets to 0 and capacity is preserved
    buf.begin_unit(11, 2, Arc::clone(&stream_mutex));
    buf.push_line("unit_2_line_a".to_string());
    buf.push_line("unit_2_line_b".to_string());
    buf.finish_unit(true).unwrap();
    assert!(
        buf.capacity() >= cap_after_unit1,
        "InlineTraceBuffer must reuse capacity across work units"
    );

    // Signal end of stream to server
    send_message(
        &stream_mutex,
        &Message::ReleaseWork {
            work_unit_id: 0,
            attempt_id: 0,
        },
    )
    .unwrap();

    let chunks = server_handle.join().unwrap();
    assert_eq!(
        chunks.len(),
        3,
        "Expected 2 chunks for unit 10 + 1 chunk for unit 11"
    );
    assert_eq!((chunks[0].0, chunks[0].1, chunks[0].2), (10, 1, 0));
    assert_eq!(chunks[0].3.len(), 1);
    assert_eq!((chunks[1].0, chunks[1].1, chunks[1].2), (10, 1, 1));
    assert_eq!(chunks[1].3.len(), 2);
    assert_eq!(chunks[1].3[1], "tail_unit_1");
    assert_eq!((chunks[2].0, chunks[2].1, chunks[2].2), (11, 2, 0));
    assert_eq!(chunks[2].3, vec!["unit_2_line_a", "unit_2_line_b"]);

    // Transport error latching: shut down write half and verify stream_ok flips to false
    // without panicking or blocking further writes, and finish_unit propagates the error.
    let _ = stream_mutex
        .lock()
        .unwrap()
        .shutdown(std::net::Shutdown::Both);
    buf.begin_unit(12, 3, Arc::clone(&stream_mutex));
    buf.push_line(big_line.clone());
    buf.push_line(big_line);
    assert!(
        !buf.is_stream_ok(),
        "InlineTraceBuffer must latch stream_ok=false on transport error"
    );
    buf.push_line("ignored_after_error".to_string());
    assert!(
        buf.finish_unit(true).is_err(),
        "InlineTraceBuffer::finish_unit must return Err when trace transport failed"
    );
}

#[test]
fn test_worker_connection_session_heartbeats_flush_ordering_and_raii_drop() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();

    let server_handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();

        let mut msgs = Vec::new();
        while let Ok(msg) = recv_message::<_, Message>(&mut stream) {
            msgs.push(msg);
        }
        msgs
    });

    let client = TcpStream::connect(addr).unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));

    {
        let session =
            WorkerConnectionSession::spawn(Arc::clone(&stream_mutex), Duration::from_millis(50));

        // Idle period before any unit starts: no heartbeats should be emitted.
        thread::sleep(Duration::from_millis(130));
        send_message(
            &stream_mutex,
            &Message::ReleaseWork {
                work_unit_id: 1,
                attempt_id: 1,
            },
        )
        .unwrap();

        // Active unit period: heartbeats should be emitted and events forwarded before flush ack.
        session.begin_unit();
        thread::sleep(Duration::from_millis(140));
        for phase in 1..=3 {
            session
                .event_sender()
                .send(crate::events::SearchEvent::Phase {
                    phase,
                    name: format!("phase_{}", phase),
                })
                .unwrap();
        }
        session.flush_unit();

        // Sentinel sent immediately after flush_unit() must arrive AFTER all 3 SearchEvents.
        send_message(
            &stream_mutex,
            &Message::ReleaseWork {
                work_unit_id: 2,
                attempt_id: 2,
            },
        )
        .unwrap();

        // Idle period after flush_unit(): no more heartbeats should be emitted.
        thread::sleep(Duration::from_millis(130));
        // RAII Drop joins the persistent thread here.
    }

    let _ = stream_mutex
        .lock()
        .unwrap()
        .shutdown(std::net::Shutdown::Both);
    drop(stream_mutex);

    let msgs = server_handle.join().unwrap();

    let sentinel1_pos = msgs
        .iter()
        .position(|m| {
            matches!(
                m,
                Message::ReleaseWork {
                    work_unit_id: 1,
                    ..
                }
            )
        })
        .expect("sentinel 1 must be received");
    let sentinel2_pos = msgs
        .iter()
        .position(|m| {
            matches!(
                m,
                Message::ReleaseWork {
                    work_unit_id: 2,
                    ..
                }
            )
        })
        .expect("sentinel 2 must be received");

    // 1. No heartbeats before begin_unit()
    assert!(
        !msgs[..sentinel1_pos]
            .iter()
            .any(|m| matches!(m, Message::Heartbeat)),
        "Must not emit Heartbeat while idle before unit starts"
    );

    // 2. At least one Heartbeat during active unit
    let active_slice = &msgs[sentinel1_pos + 1..sentinel2_pos];
    assert!(
        active_slice.iter().any(|m| matches!(m, Message::Heartbeat)),
        "Must emit Heartbeat while unit is active"
    );

    // 3. All 3 SearchEvents arrived before sentinel 2 (i.e. before flush_unit returned)
    let event_phases: Vec<u32> = active_slice
        .iter()
        .filter_map(|m| match m {
            Message::Event(crate::events::SearchEvent::Phase { phase, .. }) => Some(*phase),
            _ => None,
        })
        .collect();
    assert_eq!(
        event_phases,
        vec![1, 2, 3],
        "All in-flight SearchEvents must arrive in order before flush_unit() returns"
    );

    // 4. No heartbeats after flush_unit()
    assert!(
        !msgs[sentinel2_pos + 1..]
            .iter()
            .any(|m| matches!(m, Message::Heartbeat)),
        "Must not emit Heartbeat while idle after flush_unit()"
    );
}

#[test]
fn test_worker_multi_unit_trace_assembly_and_reconnect_recovery() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let cfg = test_handshake_config();
    let token = "multi-unit-trace-reconnect-token";
    let server_cfg = cfg.clone();

    let server_handle = thread::spawn(move || {
        // Connection 1: serve units 0 and 1, then drop connection on next RequestWork.
        let mut unit_traces: std::collections::HashMap<usize, Vec<(u64, Vec<String>)>> =
            std::collections::HashMap::new();
        {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            for (unit_id, attempt_id) in [(0usize, 1u64), (1usize, 2u64)] {
                let req: Message = recv_message(&mut stream).unwrap();
                assert!(matches!(req, Message::RequestWork));
                let range = RangeWorkUnit {
                    partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                    start_bound: vec![],
                    end_bound: vec![],
                };
                write_framed_msg(
                    &mut stream,
                    &Message::WorkUnit(Some(WorkAssignment {
                        work_unit_id: unit_id,
                        attempt_id,
                        range,
                    })),
                )
                .unwrap();

                let mut expected_seq = 0u64;
                loop {
                    match recv_message::<_, Message>(&mut stream).unwrap() {
                        Message::TraceChunk {
                            work_unit_id,
                            attempt_id: got_attempt,
                            seq,
                            lines,
                        } => {
                            assert_eq!(work_unit_id, unit_id);
                            assert_eq!(got_attempt, attempt_id);
                            assert_eq!(seq, expected_seq);
                            expected_seq += 1;
                            unit_traces.entry(unit_id).or_default().push((seq, lines));
                        }
                        Message::Event(crate::events::SearchEvent::DFSComplete { .. }) => break,
                        _ => {}
                    }
                }
            }

            // Read next RequestWork and abruptly drop connection to trigger reconnect.
            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            drop(stream);
        }

        // Connection 2: accept reconnected worker, serve unit 2, then send WorkUnit(None).
        {
            let (mut stream, _) = listener.accept().unwrap();
            mock_controller_handshake(&mut stream, token, &server_cfg).unwrap();

            let req: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req, Message::RequestWork));
            let range = RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            };
            write_framed_msg(
                &mut stream,
                &Message::WorkUnit(Some(WorkAssignment {
                    work_unit_id: 2,
                    attempt_id: 3,
                    range,
                })),
            )
            .unwrap();

            let mut expected_seq = 0u64;
            loop {
                match recv_message::<_, Message>(&mut stream).unwrap() {
                    Message::TraceChunk {
                        work_unit_id,
                        attempt_id: got_attempt,
                        seq,
                        lines,
                    } => {
                        assert_eq!(work_unit_id, 2);
                        assert_eq!(got_attempt, 3);
                        assert_eq!(seq, expected_seq);
                        expected_seq += 1;
                        unit_traces.entry(2).or_default().push((seq, lines));
                    }
                    Message::Event(crate::events::SearchEvent::DFSComplete { .. }) => break,
                    _ => {}
                }
            }

            let req_end: Message = recv_message(&mut stream).unwrap();
            assert!(matches!(req_end, Message::RequestWork));
            write_framed_msg(&mut stream, &Message::WorkUnit(None)).unwrap();
        }

        unit_traces
    });

    // Use threshold=5 so 3^2=9 >= threshold triggers a trace event on every unit.
    let mut fixture = minimal_worker_fixture();
    fixture.threshold = Uint::from_u64(5);
    fixture.target_min = Uint::from_u64(5);
    let ctx = fixture.partition_ctx();
    let policy = ReconnectPolicy {
        initial_backoff: Duration::from_millis(15),
        max_backoff: Duration::from_millis(60),
        max_consecutive_failures: 5,
    };
    let shutdown = AtomicBool::new(false);

    let out = run_worker_with_policy(
        &addr,
        &ctx,
        &ctx,
        &fixture.threshold,
        &fixture.target_min,
        &fixture.target_bound,
        &fixture.illegal_valuations,
        &cfg,
        token,
        policy,
        &shutdown,
    )
    .expect("worker must recover across reconnect and complete all 3 units");

    let unit_traces = server_handle.join().unwrap();
    assert_eq!(out.explored_ranges.len(), 3);
    assert_eq!(out.telemetry.math_interruptions, 0);
    assert!(!out.interrupted_by_signal);

    if !cfg!(feature = "allow-unverified-stub-fallback")
        && should_worker_enable_trace(crate::policy::get_safe_config().enable_trace)
    {
        for unit_id in 0..3usize {
            let chunks = unit_traces
                .get(&unit_id)
                .unwrap_or_else(|| panic!("Expected trace chunks for unit {}", unit_id));
            assert!(!chunks.is_empty());
            assert_eq!(chunks[0].0, 0, "seq must start at 0 for unit {}", unit_id);
            for (_, lines) in chunks {
                assert!(!lines.is_empty());
                for line in lines {
                    let parsed: serde_json::Value =
                        serde_json::from_str(line).expect("trace line must be valid JSON");
                    assert_eq!(
                        parsed["work_unit_id"].as_u64(),
                        Some(unit_id as u64),
                        "trace line work_unit_id must match assigned unit"
                    );
                }
            }
        }
    }
}

#[test]
fn test_raw_controller_snapshot_sorts_committed_units_off_lock() {
    let units: Vec<RangeWorkUnit> = (0..4)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64],
            end_bound: vec![(i + 1) as u64],
        })
        .collect();

    let mut committed_map = HashMap::new();
    for (idx, range) in units.iter().enumerate().rev() {
        committed_map.insert(
            range.clone(),
            CommittedUnitArtifact {
                work_unit_id: idx,
                range: range.clone(),
                telemetry: CommittedUnitTelemetry {
                    total_branches: 10 + idx,
                    abundance_pruned: 1,
                    raycast_pruned: 0,
                    boundary_pruned: 0,
                },
                trace_path: None,
                witnesses_path: None,
                sidecar_path: None,
            },
        );
    }

    let queue = vec![units[0].clone()];
    let active_workers = HashMap::new();
    let completed_set: HashSet<RangeWorkUnit> = units.iter().cloned().collect();
    let retry_counts = HashMap::new();
    let cfg = test_handshake_config();

    let raw = capture_raw_checkpoint_snapshot(
        &queue,
        &active_workers,
        &completed_set,
        &retry_counts,
        &committed_map,
        7,
    );
    assert_eq!(raw.committed_units.len(), 4);
    assert_eq!(raw.next_attempt_id, 7);

    let schema = raw.into_checkpoint_schema(Some(cfg.clone()));
    let ids: Vec<usize> = schema
        .committed_units
        .iter()
        .map(|u| u.work_unit_id)
        .collect();
    assert_eq!(ids, vec![0, 1, 2, 3]);
    assert_eq!(schema.next_attempt_id, 7);
    assert_eq!(schema.handshake_config, Some(cfg));
}

#[test]
fn test_controller_checkpoint_interval_throttling_shutdown_flush_and_resume() {
    let tmp = TempTestDir::new("controller_interval_throttle");
    let checkpoint = tmp.path_str("controller_throttled_checkpoint.json");

    let num_units = 8usize;
    let units: Vec<RangeWorkUnit> = (0..num_units)
        .map(|i| RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![i as u64],
            end_bound: vec![(i + 1) as u64],
        })
        .collect();

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let cfg = test_handshake_config();
    let token = "throttle-test-token";
    let shutdown_flag = Arc::new(AtomicBool::new(false));
    let flush_times: Arc<Mutex<Vec<Instant>>> = Arc::new(Mutex::new(Vec::new()));
    let flush_times_hook = Arc::clone(&flush_times);
    let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || {
        flush_times_hook.lock().unwrap().push(Instant::now());
    });

    let addr_clone = addr.clone();
    let ctrl_cfg = cfg.clone();
    let ctrl_units = units.clone();
    let checkpoint_clone = checkpoint.clone();
    let shutdown_ctrl = Arc::clone(&shutdown_flag);
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone,
            no_resume: false,
        };
        run_controller_with_config_impl(
            &addr_clone,
            ctrl_units,
            &ckpt_cfg,
            &ctrl_cfg,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(shutdown_ctrl.as_ref()),
                drain_timeout: Duration::from_secs(2),
                checkpoint_interval_sec: 1,
                ..ControllerRunOptions::default()
            },
            Some(hook),
            None,
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader, writer) = connect_and_handshake(&addr, token, &cfg);
    reader
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();

    // Helper closure to request and complete one unit.
    let mut complete_one = || {
        send_message(&writer, &Message::RequestWork).unwrap();
        let a = match recv_message(&mut reader).unwrap() {
            Message::WorkUnit(Some(a)) => a,
            other => panic!("Expected WorkUnit, got {:?}", other),
        };
        send_message(
            &writer,
            &Message::Event(crate::events::SearchEvent::DFSComplete {
                total_branches: 10,
                ap: 1,
                rp: 0,
                bp: 0,
                math_interruptions: 0,
                range: a.range,
            }),
        )
        .unwrap();
    };

    // Burst 1: complete 2 units quickly. Because checkpoint_interval_sec == 1, no flush should have run yet.
    complete_one();
    complete_one();
    thread::sleep(Duration::from_millis(150));
    assert_eq!(
        flush_times.lock().unwrap().len(),
        0,
        "Checkpoint writer must throttle flushes before the 1s interval elapses"
    );

    // Wait for the first 1s interval to elapse and observe exactly 1 coalesced flush.
    let deadline1 = Instant::now() + Duration::from_secs(3);
    while flush_times.lock().unwrap().is_empty() && Instant::now() < deadline1 {
        thread::sleep(Duration::from_millis(25));
    }
    assert_eq!(
        flush_times.lock().unwrap().len(),
        1,
        "Expected first throttled checkpoint flush after 1s interval"
    );

    // Burst 2: complete 2 more units immediately after flush 1. No second flush should fire yet.
    complete_one();
    complete_one();
    thread::sleep(Duration::from_millis(150));
    assert_eq!(
        flush_times.lock().unwrap().len(),
        1,
        "Second flush must be throttled until at least 1s after first flush"
    );

    // Wait for the second 1s interval to elapse and verify spacing between intermediate flushes.
    let deadline2 = Instant::now() + Duration::from_secs(3);
    while flush_times.lock().unwrap().len() < 2 && Instant::now() < deadline2 {
        thread::sleep(Duration::from_millis(25));
    }
    {
        let times = flush_times.lock().unwrap();
        assert_eq!(times.len(), 2, "Expected second throttled checkpoint flush");
        let spacing = times[1].duration_since(times[0]);
        assert!(
            spacing >= Duration::from_millis(950),
            "Intermediate flushes must be spaced by at least ~1s, got {:?}",
            spacing
        );
    }

    // Burst 3: complete 1 more unit (5 completed total, 3 remaining) and immediately trigger shutdown_flag.
    // Shutdown must bypass the remaining 1s interval and flush the final dirty state before returning.
    complete_one();
    thread::sleep(Duration::from_millis(50));
    let shutdown_triggered_at = Instant::now();
    shutdown_flag.store(true, Ordering::Release);

    let first_out = ctrl_handle.join().unwrap().unwrap();
    let shutdown_elapsed = shutdown_triggered_at.elapsed();
    assert!(
        shutdown_elapsed < Duration::from_millis(900),
        "Shutdown flush should bypass remaining flush interval, took {:?}",
        shutdown_elapsed
    );
    assert!(first_out.interrupted_by_signal);
    assert!(!first_out.is_complete);
    assert_eq!(first_out.completed_work_units, 5);

    // Confirm final flush occurred during shutdown and checkpoint on disk reflects all 5 completed units.
    assert!(
        flush_times.lock().unwrap().len() >= 3,
        "Expected immediate final flush on shutdown"
    );
    let saved_json = fs::read_to_string(&checkpoint).unwrap();
    let saved_schema: CheckpointSchema = serde_json::from_str(&saved_json).unwrap();
    assert_eq!(saved_schema.completed.len(), 5);
    assert_eq!(saved_schema.pending.len(), 3);
    assert!(saved_schema.active.is_empty());
    assert_eq!(saved_schema.committed_units.len(), 5);
    assert_eq!(saved_schema.handshake_config, Some(cfg.clone()));

    // Resume a second controller from the saved checkpoint and finish the remaining 3 units.
    let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr2 = listener2.local_addr().unwrap().to_string();
    drop(listener2);

    let addr2_clone = addr2.clone();
    let ctrl_cfg2 = cfg.clone();
    let ctrl_units2 = units.clone();
    let checkpoint_clone2 = checkpoint.clone();
    let ctrl_handle2 = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: checkpoint_clone2,
            no_resume: false,
        };
        let shutdown2 = AtomicBool::new(false);
        run_controller_with_options(
            &addr2_clone,
            ctrl_units2,
            &ckpt_cfg,
            &ctrl_cfg2,
            token,
            ControllerRunOptions {
                shutdown_flag: Some(&shutdown2),
                checkpoint_interval_sec: 1,
                ..ControllerRunOptions::default()
            },
        )
    });
    thread::sleep(Duration::from_millis(50));

    let (mut reader2, writer2) = connect_and_handshake(&addr2, token, &cfg);
    reader2
        .set_read_timeout(Some(Duration::from_secs(2)))
        .unwrap();
    let mut resumed_completed = 0usize;
    loop {
        send_message(&writer2, &Message::RequestWork).unwrap();
        match recv_message(&mut reader2).unwrap() {
            Message::WorkUnit(Some(a)) => {
                send_message(
                    &writer2,
                    &Message::Event(crate::events::SearchEvent::DFSComplete {
                        total_branches: 10,
                        ap: 1,
                        rp: 0,
                        bp: 0,
                        math_interruptions: 0,
                        range: a.range,
                    }),
                )
                .unwrap();
                resumed_completed += 1;
            }
            Message::WorkUnit(None) => break,
            other => panic!("Unexpected reply on resume: {:?}", other),
        }
    }
    assert_eq!(resumed_completed, 3);

    let resumed_out = ctrl_handle2.join().unwrap().unwrap();
    assert!(resumed_out.is_complete);
    assert!(!resumed_out.interrupted_by_signal);
    assert_eq!(resumed_out.completed_work_units, num_units);
    assert_eq!(resumed_out.completed_ranges.len(), num_units);
    assert_eq!(resumed_out.telemetry.total_branches, num_units * 10);
    assert_eq!(resumed_out.telemetry.abundance_pruned, num_units);

    let final_json = fs::read_to_string(&checkpoint).unwrap();
    let final_schema: CheckpointSchema = serde_json::from_str(&final_json).unwrap();
    assert_eq!(final_schema.completed.len(), num_units);
    assert!(final_schema.pending.is_empty());
    assert!(final_schema.active.is_empty());
    assert_eq!(final_schema.committed_units.len(), num_units);
    assert_eq!(final_schema.handshake_config, Some(cfg));

    cleanup_staging_dir(&resumed_out.staging_dir);
}

#[test]
fn test_inline_trace_buffer_final_flush_failure_returns_err() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let server_handle = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        drop(stream);
    });

    let client = TcpStream::connect(addr).unwrap();
    server_handle.join().unwrap();
    let stream_mutex = Arc::new(Mutex::new(client));
    let _ = stream_mutex
        .lock()
        .unwrap()
        .shutdown(std::net::Shutdown::Both);

    let mut buf = InlineTraceBuffer::new();
    buf.begin_unit(7, 1, Arc::clone(&stream_mutex));
    // Push a small line that stays buffered until finish_unit(true)
    buf.push_line("{\"event\":\"node\",\"id\":1}".to_string());
    assert!(
        buf.is_stream_ok(),
        "Buffered line should not have triggered a chunk send yet"
    );

    let flush_res = buf.finish_unit(true);
    assert!(
        flush_res.is_err(),
        "Final flush on broken TCP stream must return Err so worker aborts DFSComplete"
    );
    assert!(!buf.is_stream_ok());
}

#[test]
fn test_controller_trace_chunk_sequence_gap_taints_attempt_and_requeues() {
    let tmp = TempTestDir::new("trace_seq_gap");
    let ckpt = tmp.path.join("ckpt.json").to_string_lossy().to_string();
    let staging_dir = staging_dir_for_checkpoint(&ckpt);
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "seq-gap-token";

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let addr_c = addr.clone();
    let ckpt_c = ckpt.clone();
    let cfg_c = cfg.clone();
    let unit_c = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_c,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(&addr_c, vec![unit_c], &ckpt_cfg, &cfg_c, token, &shutdown)
    });
    thread::sleep(Duration::from_millis(50));

    // Attempt 1: send seq 0, then skip seq 1 and send seq 2, then send DFSComplete.
    // Controller must taint the attempt, discard staged trace, reject DFSComplete, and re-queue.
    let (mut r1, w1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&w1, &Message::RequestWork).unwrap();
    let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":0}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 2,
            lines: vec!["{\"step\":2}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 10,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    // Attempt 2: request work again; controller must have re-queued the unit!
    send_message(&w1, &Message::RequestWork).unwrap();
    let a2 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!(
            "Expected re-queued WorkUnit after sequence gap, got {:?}",
            other
        ),
    };
    assert_eq!(a2.range, unit);
    assert_ne!(a2.attempt_id, a1.attempt_id);
    assert!(
        !staged_trace_path(&staging_dir, a1.work_unit_id, a1.attempt_id).exists(),
        "Tainted staged trace file must be discarded"
    );

    // Complete attempt 2 cleanly with contiguous seq 0.
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a2.work_unit_id,
            attempt_id: a2.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":\"clean\"}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 42,
            ap: 2,
            rp: 1,
            bp: 0,
            math_interruptions: 0,
            range: a2.range.clone(),
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 42);
    assert_eq!(out.committed_trace_paths.len(), 1);
    let trace_content = fs::read_to_string(&out.committed_trace_paths[0].1).unwrap();
    assert_eq!(trace_content.trim(), "{\"step\":\"clean\"}");
}

#[test]
fn test_controller_trace_staging_open_failure_taints_attempt_and_requeues() {
    let tmp = TempTestDir::new("trace_open_fail");
    let ckpt = tmp.path.join("ckpt.json").to_string_lossy().to_string();
    let staging_dir = staging_dir_for_checkpoint(&ckpt);
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![7],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "open-fail-token";

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let addr_c = addr.clone();
    let ckpt_c = ckpt.clone();
    let cfg_c = cfg.clone();
    let unit_c = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_c,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(&addr_c, vec![unit_c], &ckpt_cfg, &cfg_c, token, &shutdown)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, w1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&w1, &Message::RequestWork).unwrap();
    let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };

    // Inject open failure by creating a directory at the exact staged trace path for attempt 1.
    let blocking_dir = staged_trace_path(&staging_dir, a1.work_unit_id, a1.attempt_id);
    fs::create_dir_all(&blocking_dir).unwrap();

    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":\"blocked\"}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 5,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range.clone(),
        }),
    )
    .unwrap();

    // Controller must reject DFSComplete and re-queue the unit.
    send_message(&w1, &Message::RequestWork).unwrap();
    let a2 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!(
            "Expected re-queued WorkUnit after staging open failure, got {:?}",
            other
        ),
    };
    assert_eq!(a2.range, unit);
    assert_ne!(a2.attempt_id, a1.attempt_id);

    // Clean up blocking directory and complete attempt 2 cleanly.
    let _ = fs::remove_dir_all(&blocking_dir);
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a2.work_unit_id,
            attempt_id: a2.attempt_id,
            seq: 0,
            lines: vec!["{\"step\":\"recovered\"}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 19,
            ap: 1,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a2.range.clone(),
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.telemetry.total_branches, 19);
    assert_eq!(out.committed_trace_paths.len(), 1);
    let trace_content = fs::read_to_string(&out.committed_trace_paths[0].1).unwrap();
    assert_eq!(trace_content.trim(), "{\"step\":\"recovered\"}");
}

#[test]
fn test_controller_promotion_failure_cleans_partial_artifacts_and_requeues() {
    let tmp = TempTestDir::new("promotion_fail");
    let staging_dir = tmp.path.join("staging");
    fs::create_dir_all(&staging_dir).unwrap();

    // Case 1: Trace rename failure (non-empty directory at committed_trace_path)
    let staged_traces: Mutex<StagedTraceMap> = Mutex::new(HashMap::new());
    let staged_witnesses: Mutex<HashMap<(usize, u64), StagedAttemptWitnesses>> =
        Mutex::new(HashMap::new());
    let staged_sidecars: Mutex<StagedSidecarMap> = Mutex::new(HashMap::new());

    let staged_trace = staged_trace_path(&staging_dir, 0, 1);
    fs::write(&staged_trace, "{\"node\":1}\n").unwrap();
    let blocked_trace_dst = committed_trace_path(&staging_dir, 0);
    fs::create_dir_all(&blocked_trace_dst).unwrap();
    fs::write(blocked_trace_dst.join("blocker"), "x").unwrap();

    let res = promote_unit_artifacts(
        &staging_dir,
        0,
        1,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
    );
    assert!(
        res.is_err(),
        "Trace rename failure must return Err instead of silently committing None"
    );
    fs::remove_dir_all(&blocked_trace_dst).unwrap();

    // Case 2: Witness write failure after trace was promoted must roll back promoted trace and remove temp file
    staged_witnesses.lock().unwrap().insert(
        (0, 2),
        StagedAttemptWitnesses {
            lattice_witnesses: vec![serde_json::json!({"ok": true})],
            compositeness_witnesses: vec![],
        },
    );
    let staged_trace_2 = staged_trace_path(&staging_dir, 0, 2);
    fs::write(&staged_trace_2, "{\"node\":2}\n").unwrap();
    let blocked_witness_dst = committed_witnesses_path(&staging_dir, 0);
    fs::create_dir_all(&blocked_witness_dst).unwrap();
    fs::write(blocked_witness_dst.join("blocker"), "x").unwrap();

    let res2 = promote_unit_artifacts(
        &staging_dir,
        0,
        2,
        &staged_traces,
        &staged_witnesses,
        &staged_sidecars,
    );
    assert!(
        res2.is_err(),
        "Witness promotion failure must return Err instead of silently committing None"
    );
    assert!(
        !committed_trace_path(&staging_dir, 0).exists(),
        "Already-promoted trace file must be cleaned up when witness promotion fails"
    );
    let witness_tmp = PathBuf::from(format!(
        "{}.attempt_2.tmp",
        blocked_witness_dst.to_string_lossy()
    ));
    assert!(
        !witness_tmp.exists(),
        "Attempt-scoped witness .tmp file must be cleaned up on promotion failure"
    );
    fs::remove_dir_all(&blocked_witness_dst).unwrap();
}

#[test]
fn test_concurrent_dfs_complete_attempt_scoped_tmp_commits_once_cleanly() {
    let tmp = TempTestDir::new("concurrent_commit");
    let ckpt = tmp.path.join("ckpt.json").to_string_lossy().to_string();
    let staging_dir = staging_dir_for_checkpoint(&ckpt);
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![11],
    };
    let cfg = HandshakeConfig::default_from_policy();
    let token = "concurrent-commit-token";

    // 1) Concurrent write_witnesses_atomic & write_sidecar_records_atomic across 8 threads with distinct attempt_ids
    let barrier = Arc::new(std::sync::Barrier::new(8));
    let mut handles = Vec::new();
    fs::create_dir_all(&staging_dir).unwrap();
    for attempt in 1..=8u64 {
        let b = Arc::clone(&barrier);
        let dir = staging_dir.clone();
        handles.push(thread::spawn(move || {
            let w_dst = committed_witnesses_path(&dir, 99);
            let s_dst = committed_sidecar_path(&dir, 99);
            let witnesses = StagedAttemptWitnesses {
                lattice_witnesses: vec![serde_json::json!({"attempt": attempt})],
                compositeness_witnesses: vec![],
            };
            let rec = crate::sidecar_resolver::UnresolvedCandidateRecord {
                n_l: format!("{}", attempt),
                z: "49".to_string(),
                required_s_r: "7".to_string(),
                reason: format!("attempt_{}", attempt),
            };
            b.wait();
            write_witnesses_atomic(&w_dst, attempt, &witnesses).unwrap();
            write_sidecar_records_atomic(&s_dst, attempt, &[rec]).unwrap();
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let w_bytes = fs::read(committed_witnesses_path(&staging_dir, 99)).unwrap();
    let parsed_w: StagedAttemptWitnesses = serde_json::from_slice(&w_bytes).unwrap();
    assert_eq!(parsed_w.lattice_witnesses.len(), 1);
    let s_content = fs::read_to_string(committed_sidecar_path(&staging_dir, 99)).unwrap();
    assert_eq!(s_content.lines().count(), 1);
    let leftover_tmps: Vec<_> = fs::read_dir(&staging_dir)
        .unwrap()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().ends_with(".tmp"))
        .collect();
    assert!(leftover_tmps.is_empty(), "No .tmp files should remain");

    // 2) End-to-end controller commit with trace + witnesses
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    drop(listener);

    let addr_c = addr.clone();
    let ckpt_c = ckpt.clone();
    let cfg_c = cfg.clone();
    let unit_c = unit.clone();
    let ctrl_handle = thread::spawn(move || {
        let ckpt_cfg = ControllerCheckpointConfig {
            checkpoint_path: ckpt_c,
            no_resume: true,
        };
        let shutdown = AtomicBool::new(false);
        run_controller_with_config(&addr_c, vec![unit_c], &ckpt_cfg, &cfg_c, token, &shutdown)
    });
    thread::sleep(Duration::from_millis(50));

    let (mut r1, w1) = connect_and_handshake(&addr, token, &cfg);
    send_message(&w1, &Message::RequestWork).unwrap();
    let a1 = match recv_message::<_, Message>(&mut r1).unwrap() {
        Message::WorkUnit(Some(a)) => a,
        other => panic!("Expected WorkUnit, got {:?}", other),
    };
    send_message(
        &w1,
        &Message::TraceChunk {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            seq: 0,
            lines: vec!["{\"ok\":true}".to_string()],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::WitnessBatch {
            work_unit_id: a1.work_unit_id,
            attempt_id: a1.attempt_id,
            lattice_witnesses: vec![serde_json::json!({"w": 1})],
            compositeness_witnesses: vec![],
        },
    )
    .unwrap();
    send_message(
        &w1,
        &Message::Event(crate::events::SearchEvent::DFSComplete {
            total_branches: 7,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: a1.range,
        }),
    )
    .unwrap();

    let out = ctrl_handle.join().unwrap().unwrap();
    assert!(out.is_complete);
    assert_eq!(out.lattice_witnesses.len(), 1);
}

#[test]
fn test_merge_committed_traces_fails_closed_with_not_found() {
    let tmp = TempTestDir::new("merge_missing_trace");
    let present = tmp.path.join("committed_unit_0.jsonl");
    let missing = tmp.path.join("committed_unit_1.jsonl");
    let output = tmp.path.join("merged.jsonl");
    fs::write(&present, "{\"a\":1}\n").unwrap();

    let err = merge_committed_traces(
        &[
            (0, present.to_string_lossy().to_string()),
            (1, missing.to_string_lossy().to_string()),
        ],
        output.to_str().unwrap(),
    )
    .expect_err("merge_committed_traces must fail closed when a committed trace is missing");
    assert_eq!(err.kind(), std::io::ErrorKind::NotFound);
    assert!(
        !output.exists(),
        "No merged trace output should be written on missing input"
    );
}

#[test]
fn test_aggregate_controller_output_fails_closed_on_missing_or_corrupt_witnesses() {
    let tmp = TempTestDir::new("aggregate_bad_witness");
    let unit = RangeWorkUnit {
        partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        start_bound: vec![3],
        end_bound: vec![5],
    };
    let mut completed_set = HashSet::new();
    completed_set.insert(unit.clone());

    // Case 1: missing witness file
    let missing_wp = tmp.path.join("missing_witnesses.json");
    let mut committed_missing = HashMap::new();
    committed_missing.insert(
        unit.clone(),
        CommittedUnitArtifact {
            work_unit_id: 0,
            range: unit.clone(),
            telemetry: CommittedUnitTelemetry::default(),
            trace_path: None,
            witnesses_path: Some(missing_wp.to_string_lossy().to_string()),
            sidecar_path: None,
        },
    );
    let err_missing = aggregate_controller_output(
        &committed_missing,
        &completed_set,
        true,
        false,
        0,
        vec![],
        tmp.path.clone(),
        1,
    );
    assert!(
        matches!(
            err_missing,
            Err(ControllerError::ArtifactAggregationError(_))
        ),
        "Missing witness file must fail closed with ArtifactAggregationError"
    );

    // Case 2: corrupt JSON witness file
    let corrupt_wp = tmp.path.join("corrupt_witnesses.json");
    fs::write(&corrupt_wp, "{truncated json").unwrap();
    let mut committed_corrupt = HashMap::new();
    committed_corrupt.insert(
        unit.clone(),
        CommittedUnitArtifact {
            work_unit_id: 0,
            range: unit,
            telemetry: CommittedUnitTelemetry::default(),
            trace_path: None,
            witnesses_path: Some(corrupt_wp.to_string_lossy().to_string()),
            sidecar_path: None,
        },
    );
    let err_corrupt = aggregate_controller_output(
        &committed_corrupt,
        &completed_set,
        true,
        false,
        0,
        vec![],
        tmp.path.clone(),
        1,
    );
    assert!(
        matches!(
            err_corrupt,
            Err(ControllerError::ArtifactAggregationError(_))
        ),
        "Corrupt JSON witness file must fail closed with ArtifactAggregationError"
    );
}
