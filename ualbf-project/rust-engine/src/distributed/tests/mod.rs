#[allow(unused_imports)]
use super::artifacts::*;
#[allow(unused_imports)]
use super::batching::*;
#[allow(unused_imports)]
use super::checkpoint::*;
#[allow(unused_imports)]
use super::controller::*;
#[allow(unused_imports)]
use super::protocol::*;
#[allow(unused_imports)]
use super::status_http::*;
#[allow(unused_imports)]
use super::work_units::*;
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
pub(super) struct TempTestDir {
    path: PathBuf,
}

impl TempTestDir {
    pub(super) fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path =
            std::env::temp_dir().join(format!("ualbf_distributed_{}_{}_{}", prefix, pid, id));
        fs::create_dir_all(&path).expect("failed to create temporary test directory");
        Self { path }
    }

    pub(super) fn path(&self) -> &Path {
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

pub(super) fn run_in_rayon_pool<R: Send>(num_threads: usize, f: impl FnOnce() -> R + Send) -> R {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(num_threads)
        .build()
        .expect("failed to build test rayon pool");
    pool.install(f)
}

pub(super) fn test_handshake_config() -> HandshakeConfig {
    HandshakeConfig::default_from_policy()
}

pub(super) fn connect_and_handshake(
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

pub(super) struct MinimalWorkerFixture {
    pub(super) components: Vec<PrimePower>,
    pub(super) threshold: Uint,
    pub(super) target_min: Uint,
    pub(super) target_bound: Uint,
    pub(super) illegal_valuations: Vec<(Int, Int)>,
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

pub(super) fn minimal_worker_fixture() -> MinimalWorkerFixture {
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

pub(super) fn mock_controller_handshake(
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

pub(super) fn send_http_request(addr: &str, request: &str) -> (u16, String) {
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

mod artifact_promotion;
mod checkpoint;
mod checkpoint_coalescing;
mod controller_dispatch;
mod drain_shutdown;
mod framing;
mod handshake_and_trace;
mod multi_slot_and_wait;
mod sidecar;
mod status_http;
mod work_units;
mod worker_reconnect;
mod worker_shutdown;
mod worker_streaming;
