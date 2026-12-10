use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Debug, Clone)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum SearchEvent {
    SearchScope {
        target_min_log10: u32,
        target_max_log10: u32,
        sieve_limit: usize,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        effective_sieve_limit: Option<usize>,
        max_exponent: u32,
        exhaustive: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        omitted_tail_coverage: Option<bool>,
    },
    Phase {
        phase: u32,
        name: String,
    },
    SieveProgress {
        current_count: usize,
        total_primes: usize,
        prime: usize,
        rate: f64,
        trial_only: usize,
        ecm_calls: usize,
        factor_time_ms: u64,
    },
    Progress {
        elapsed_secs: f64,
        branches: usize,
        pruned: usize,
        abundance_pruned: usize,
        branches_per_sec: f64,
    },
    Prefix {
        len: usize,
        factors_str: String,
    },
    Candidate {
        len: usize,
        factors_str: String,
        rem_str: String,
    },
    StatusUpdate {
        c: usize,
        total_weight_scaled: usize,
        comp: usize,
        pr: usize,
        active_str: String,
        prefixes: usize,
        ap: usize,
    },
    #[serde(rename = "dfs_complete", alias = "d_f_s_complete")]
    DFSComplete {
        total_branches: usize,
        ap: usize,
        rp: usize,
        bp: usize,
        math_interruptions: usize,
        range: crate::distributed::RangeWorkUnit,
    },
    DFSInterrupted {
        total_branches: usize,
        ap: usize,
        rp: usize,
        bp: usize,
        math_interruptions: usize,
        error_metadata: String,
        range: crate::distributed::RangeWorkUnit,
    },
    RaycastDeferred {
        rem_str: String,
    },
    Overflow {
        p: String,
        pow: u32,
    },
    UnresolvedCandidate {
        n_l: String,
        z: String,
        required_s_r: String,
        reason: String,
    },
    Done {
        target_min_log10: u32,
        target_max_log10: u32,
        elapsed_ms: u64,
        exhaustive: bool,
        sieve_limit: usize,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        effective_sieve_limit: Option<usize>,
        max_exponent: u32,
    },
    ControllerStatus {
        total_units: usize,
        completed: usize,
        pending: usize,
        active_workers: usize,
        retries: usize,
        elapsed_sec: f64,
        units_per_sec: f64,
        eta_sec: Option<f64>,
    },
    TelemetrySummary {
        total_branches: usize,
        abundance_pruned: usize,
        raycast_pruned: usize,
        boundary_pruned: usize,
        math_interruptions: usize,
    },
}

impl SearchEvent {
    /// Returns `true` for high-frequency progress events that may be dropped
    /// non-blockingly when a bounded reporter channel is full.
    pub fn is_droppable(&self) -> bool {
        matches!(
            self,
            SearchEvent::StatusUpdate { .. } | SearchEvent::SieveProgress { .. }
        )
    }
}

/// Sends a [`SearchEvent`] on `sender` according to its delivery priority:
/// high-frequency progress events (`StatusUpdate`, `SieveProgress`) drop
/// non-blockingly via `try_send` when a bounded channel is full, while
/// critical events block via `send` so they are never lost under backpressure.
pub fn send_event(sender: &crossbeam_channel::Sender<SearchEvent>, event: SearchEvent) {
    if event.is_droppable() {
        let _ = sender.try_send(event);
    } else {
        let _ = sender.send(event);
    }
}

pub const TELEMETRY_UNINITIALIZED: u64 = u64::MAX;

static TELEMETRY_EPOCH: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

pub fn telemetry_now_ms() -> u64 {
    TELEMETRY_EPOCH
        .get_or_init(std::time::Instant::now)
        .elapsed()
        .as_millis() as u64
}

/// Rate-limited telemetry sampling gate shared by DFS leaf and sieve progress reporting.
///
/// Evaluates `now_ms_fn` only when `count` is a multiple of `sample_stride`, and atomically
/// advances `last_telemetry` when uninitialized or at least `interval_ms` has elapsed.
pub fn should_emit_rate_limited_telemetry<F>(
    count: usize,
    sample_stride: usize,
    last_telemetry: &std::sync::atomic::AtomicU64,
    interval_ms: u64,
    now_ms_fn: F,
) -> bool
where
    F: FnOnce() -> u64,
{
    if !count.is_multiple_of(sample_stride) {
        return false;
    }
    let now_ms = now_ms_fn();
    let last = last_telemetry.load(std::sync::atomic::Ordering::Relaxed);
    let elapsed_ok = last == TELEMETRY_UNINITIALIZED || now_ms.saturating_sub(last) >= interval_ms;
    elapsed_ok
        && last_telemetry
            .compare_exchange(
                last,
                now_ms,
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
            )
            .is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_roundtrip(event: SearchEvent) {
        let json = serde_json::to_string(&event).expect("Failed to serialize SearchEvent");
        let deserialized: SearchEvent =
            serde_json::from_str(&json).expect("Failed to deserialize SearchEvent");
        let reserialized =
            serde_json::to_string(&deserialized).expect("Failed to re-serialize SearchEvent");

        assert_eq!(json, reserialized);
        assert_eq!(format!("{:?}", event), format!("{:?}", deserialized));
    }

    #[test]
    fn test_search_event_phase_roundtrip() {
        let event = SearchEvent::Phase {
            phase: 1,
            name: "Legendre-Cattaneo Sieve".to_string(),
        };
        let json = serde_json::to_string(&event).unwrap();
        assert!(json.contains(r#""event":"phase""#));
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_sieve_progress_roundtrip() {
        let event = SearchEvent::SieveProgress {
            current_count: 128,
            total_primes: 1000,
            prime: 719,
            rate: 2560.5,
            trial_only: 120,
            ecm_calls: 8,
            factor_time_ms: 42,
        };
        let json = serde_json::to_string(&event).unwrap();
        assert!(json.contains(r#""event":"sieve_progress""#));
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_progress_roundtrip() {
        let event = SearchEvent::Progress {
            elapsed_secs: 12.34,
            branches: 1000,
            pruned: 50,
            abundance_pruned: 10,
            branches_per_sec: 81.04,
        };
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_prefix_roundtrip() {
        let event = SearchEvent::Prefix {
            len: 3,
            factors_str: "3^2, 5^2, 7^2".to_string(),
        };
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_candidate_roundtrip() {
        let event = SearchEvent::Candidate {
            len: 4,
            factors_str: "3^2, 5^2, 7^2, 11^2".to_string(),
            rem_str: "123456789".to_string(),
        };
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_status_update_roundtrip() {
        let event = SearchEvent::StatusUpdate {
            c: 1,
            total_weight_scaled: 100,
            comp: 5,
            pr: 2,
            active_str: "[3, 5]".to_string(),
            prefixes: 10,
            ap: 3,
        };
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_dfs_complete_roundtrip() {
        let event = SearchEvent::DFSComplete {
            total_branches: 50000,
            ap: 1200,
            rp: 300,
            bp: 15,
            math_interruptions: 42,
            range: crate::distributed::RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![1, 2],
                end_bound: vec![3, 4],
            },
        };
        let json = serde_json::to_string(&event).unwrap();
        assert!(json.contains(r#""event":"dfs_complete""#));
        assert_roundtrip(event);

        // Verify backward-compatible alias deserialization
        let legacy_json = json.replace(r#""event":"dfs_complete""#, r#""event":"d_f_s_complete""#);
        let parsed: SearchEvent = serde_json::from_str(&legacy_json)
            .expect("Failed to deserialize legacy d_f_s_complete alias");
        assert!(matches!(parsed, SearchEvent::DFSComplete { .. }));
    }

    #[test]
    fn test_search_event_dfs_interrupted_roundtrip() {
        let event = SearchEvent::DFSInterrupted {
            total_branches: 50000,
            ap: 1200,
            rp: 300,
            bp: 15,
            math_interruptions: 2,
            error_metadata: "Math evaluation overflow detected in division loop".to_string(),
            range: crate::distributed::RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::CoprimeTo3,
                start_bound: vec![1, 2],
                end_bound: vec![3, 4],
            },
        };
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_raycast_deferred_roundtrip() {
        let event = SearchEvent::RaycastDeferred {
            rem_str: "987654321".to_string(),
        };
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_overflow_roundtrip() {
        let event = SearchEvent::Overflow {
            p: "12345678901234567890".to_string(),
            pow: 2,
        };
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_search_scope_roundtrip() {
        let event = SearchEvent::SearchScope {
            target_min_log10: 37,
            target_max_log10: 43,
            sieve_limit: 250_000,
            effective_sieve_limit: Some(250_000),
            max_exponent: 4,
            exhaustive: false,
            omitted_tail_coverage: Some(true),
        };
        let json = serde_json::to_string(&event).expect("Failed to serialize SearchScope");
        assert!(json.contains("\"event\":\"search_scope\""));
        assert!(json.contains("\"exhaustive\":false"));
        assert!(json.contains("\"sieve_limit\":250000"));
        assert!(json.contains("\"effective_sieve_limit\":250000"));
        assert!(json.contains("\"max_exponent\":4"));
        assert!(json.contains("\"omitted_tail_coverage\":true"));
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_search_scope_effective_sieve_optional_and_backward_compat() {
        let dynamic_event = SearchEvent::SearchScope {
            target_min_log10: 37,
            target_max_log10: 43,
            sieve_limit: 0,
            effective_sieve_limit: Some(316_227),
            max_exponent: 0,
            exhaustive: true,
            omitted_tail_coverage: Some(true),
        };
        let dynamic_json = serde_json::to_string(&dynamic_event).unwrap();
        assert!(dynamic_json.contains("\"sieve_limit\":0"));
        assert!(dynamic_json.contains("\"effective_sieve_limit\":316227"));
        assert!(dynamic_json.contains("\"max_exponent\":0"));
        assert!(dynamic_json.contains("\"exhaustive\":true"));
        assert_roundtrip(dynamic_event);

        let none_event = SearchEvent::SearchScope {
            target_min_log10: 0,
            target_max_log10: 3,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
            exhaustive: true,
            omitted_tail_coverage: None,
        };
        let none_json = serde_json::to_string(&none_event).unwrap();
        assert!(!none_json.contains("effective_sieve_limit"));
        assert_roundtrip(none_event);

        // Historical JSON without effective_sieve_limit must deserialize cleanly as None.
        let legacy_json = r#"{"event":"search_scope","target_min_log10":37,"target_max_log10":43,"sieve_limit":0,"max_exponent":0,"exhaustive":true}"#;
        let parsed: SearchEvent = serde_json::from_str(legacy_json)
            .expect("Legacy SearchScope JSON without effective_sieve_limit must parse");
        match parsed {
            SearchEvent::SearchScope {
                sieve_limit,
                effective_sieve_limit,
                max_exponent,
                exhaustive,
                ..
            } => {
                assert_eq!(sieve_limit, 0);
                assert_eq!(effective_sieve_limit, None);
                assert_eq!(max_exponent, 0);
                assert!(exhaustive);
            }
            other => panic!("Expected SearchScope, got {:?}", other),
        }
    }

    #[test]
    fn test_search_event_done_roundtrip() {
        let event = SearchEvent::Done {
            target_min_log10: 37,
            target_max_log10: 43,
            elapsed_ms: 12345678,
            exhaustive: false,
            sieve_limit: 250_000,
            effective_sieve_limit: Some(250_000),
            max_exponent: 4,
        };
        let json = serde_json::to_string(&event).expect("Failed to serialize Done");
        assert!(json.contains("\"event\":\"done\""));
        assert!(json.contains("\"exhaustive\":false"));
        assert!(json.contains("\"sieve_limit\":250000"));
        assert!(json.contains("\"effective_sieve_limit\":250000"));
        assert!(json.contains("\"max_exponent\":4"));
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_done_effective_sieve_optional_and_backward_compat() {
        let none_event = SearchEvent::Done {
            target_min_log10: 0,
            target_max_log10: 3,
            elapsed_ms: 42,
            exhaustive: true,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
        };
        let none_json = serde_json::to_string(&none_event).unwrap();
        assert!(!none_json.contains("effective_sieve_limit"));
        assert_roundtrip(none_event);

        // Historical Done JSON without effective_sieve_limit must deserialize cleanly as None.
        let legacy_json = r#"{"event":"done","target_min_log10":37,"target_max_log10":43,"elapsed_ms":100,"exhaustive":false,"sieve_limit":250000,"max_exponent":4}"#;
        let parsed: SearchEvent = serde_json::from_str(legacy_json)
            .expect("Legacy Done JSON without effective_sieve_limit must parse");
        match parsed {
            SearchEvent::Done {
                sieve_limit,
                effective_sieve_limit,
                max_exponent,
                exhaustive,
                ..
            } => {
                assert_eq!(sieve_limit, 250_000);
                assert_eq!(effective_sieve_limit, None);
                assert_eq!(max_exponent, 4);
                assert!(!exhaustive);
            }
            other => panic!("Expected Done, got {:?}", other),
        }
    }

    #[test]
    fn test_search_event_controller_status_roundtrip() {
        let event = SearchEvent::ControllerStatus {
            total_units: 100,
            completed: 25,
            pending: 71,
            active_workers: 4,
            retries: 2,
            elapsed_sec: 50.0,
            units_per_sec: 0.5,
            eta_sec: Some(150.0),
        };
        let json = serde_json::to_string(&event).expect("Failed to serialize ControllerStatus");
        assert!(json.contains(r#""event":"controller_status""#));
        assert!(json.contains(r#""completed":25"#));
        assert!(json.contains(r#""pending":71"#));
        assert!(json.contains(r#""active_workers":4"#));
        assert!(json.contains(r#""retries":2"#));
        assert!(json.contains(r#""elapsed_sec":50.0"#));
        assert!(json.contains(r#""eta_sec":150.0"#));
        assert_roundtrip(event);

        let no_eta = SearchEvent::ControllerStatus {
            total_units: 10,
            completed: 0,
            pending: 9,
            active_workers: 1,
            retries: 0,
            elapsed_sec: 5.0,
            units_per_sec: 0.0,
            eta_sec: None,
        };
        assert_roundtrip(no_eta);
    }

    #[test]
    fn test_search_event_telemetry_summary_roundtrip() {
        let event = SearchEvent::TelemetrySummary {
            total_branches: 123_456,
            abundance_pruned: 98_765,
            raycast_pruned: 12_345,
            boundary_pruned: 678,
            math_interruptions: 2,
        };
        let json = serde_json::to_string(&event).expect("Failed to serialize TelemetrySummary");
        assert!(json.contains(r#""event":"telemetry_summary""#));
        assert!(json.contains(r#""total_branches":123456"#));
        assert!(json.contains(r#""abundance_pruned":98765"#));
        assert!(json.contains(r#""raycast_pruned":12345"#));
        assert!(json.contains(r#""boundary_pruned":678"#));
        assert!(json.contains(r#""math_interruptions":2"#));
        assert_roundtrip(event);
    }

    #[test]
    fn test_search_event_droppable_classification_and_send_policy() {
        let status = SearchEvent::StatusUpdate {
            c: 1,
            total_weight_scaled: 10,
            comp: 1,
            pr: 0,
            active_str: "3".to_string(),
            prefixes: 1,
            ap: 0,
        };
        let sieve = SearchEvent::SieveProgress {
            current_count: 1,
            total_primes: 10,
            prime: 3,
            rate: 1.0,
            trial_only: 1,
            ecm_calls: 0,
            factor_time_ms: 1,
        };
        let candidate = SearchEvent::Candidate {
            len: 2,
            factors_str: "3,5".to_string(),
            rem_str: String::new(),
        };
        let phase = SearchEvent::Phase {
            phase: 2,
            name: "DFS".to_string(),
        };
        let scope = SearchEvent::SearchScope {
            target_min_log10: 37,
            target_max_log10: 43,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
            exhaustive: true,
            omitted_tail_coverage: None,
        };
        let dfs_complete = SearchEvent::DFSComplete {
            total_branches: 1,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 0,
            range: crate::distributed::RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            },
        };
        let dfs_interrupted = SearchEvent::DFSInterrupted {
            total_branches: 1,
            ap: 0,
            rp: 0,
            bp: 0,
            math_interruptions: 1,
            error_metadata: "err".to_string(),
            range: crate::distributed::RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![],
                end_bound: vec![],
            },
        };
        let done = SearchEvent::Done {
            target_min_log10: 37,
            target_max_log10: 43,
            elapsed_ms: 1,
            exhaustive: true,
            sieve_limit: 0,
            effective_sieve_limit: None,
            max_exponent: 0,
        };
        let overflow = SearchEvent::Overflow {
            p: "3".to_string(),
            pow: 2,
        };
        let unresolved = SearchEvent::UnresolvedCandidate {
            n_l: "9".to_string(),
            z: "5".to_string(),
            required_s_r: "19".to_string(),
            reason: "limit".to_string(),
        };
        let telemetry_summary = SearchEvent::TelemetrySummary {
            total_branches: 100,
            abundance_pruned: 50,
            raycast_pruned: 20,
            boundary_pruned: 5,
            math_interruptions: 0,
        };

        assert!(status.is_droppable());
        assert!(sieve.is_droppable());
        assert!(!candidate.is_droppable());
        assert!(!phase.is_droppable());
        assert!(!scope.is_droppable());
        assert!(!dfs_complete.is_droppable());
        assert!(!dfs_interrupted.is_droppable());
        assert!(!done.is_droppable());
        assert!(!overflow.is_droppable());
        assert!(!unresolved.is_droppable());
        assert!(!telemetry_summary.is_droppable());

        // Droppable events must not block when bounded channel is full.
        let (tx, rx) = crossbeam_channel::bounded(2);
        for _ in 0..10 {
            send_event(&tx, status.clone());
            send_event(&tx, sieve.clone());
        }
        assert_eq!(rx.len(), 2);
    }
}
