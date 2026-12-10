use crate::types::Uint;
use crossbeam_channel::Sender;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use smallvec::SmallVec;
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread::JoinHandle;

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct GraphTopologyManifest {
    pub adjacency: Vec<Vec<usize>>,
    pub scc_map: Vec<usize>,
    pub scc_components: Vec<Vec<usize>>,
    pub disjunctive_clauses: Vec<Vec<Vec<usize>>>,
    pub forced_candidates: Vec<Vec<usize>>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum PruneReason {
    TargetBound,
    CdgForcedCascade {
        forced_num: Uint,
        forced_den: Uint,
        lhs: Uint,
        rhs: Uint,
        topology_manifest: Option<GraphTopologyManifest>,
        reachable_paths: Option<Vec<Vec<usize>>>,
    },
    UnconditionalStarvation {
        max_allowed: usize,
        static_best_remaining: u128,
        lhs: Uint,
        rhs: Uint,
    },
    OverflowKill {
        s_l_mul: Uint,
        n_l_mul: Uint,
    },
    EulerCeiling {
        num: Uint,
        den: Uint,
        euler_num: Uint,
        euler_den: Uint,
    },
    DynamicStarvation {
        dynamic_best_achievable_fp: u128,
        lhs: Uint,
        rhs: Uint,
        tail_padded: bool,
    },
    MinFactors {
        dynamic_min_factors: usize,
        curr_factors: usize,
        remaining_components: usize,
    },
    Raycast,
    Touchard {
        sigma_mod24: u32,
    },
    Lll {
        m: usize,
        shortest_sq_norm: String,
        target_log: f64,
        epsilon: f64,
    },
    StaticComponentObstruction {
        rule: &'static str,
    },
    Mod3Reachability {
        s_l_mod3: u8,
    },
    Mod72Reachability {
        sigma_mod72: u8,
    },
    Mod5Reachability {
        sigma_mod5: u8,
    },
    SpecialFactorParity,
    Mod16Conservation {
        sigma_chi16: u8,
    },
    OmittedTailStarvation {
        tail_best_achievable_fp: u128,
        lhs: Uint,
        rhs: Uint,
        k_tail: usize,
    },
    OmittedTailMinFactors {
        dynamic_min_factors: usize,
        curr_factors: usize,
        remaining_components: usize,
    },
    OmittedTailRaycast {
        min_suffix_prime: u64,
    },
}

pub struct TraceEvent {
    pub work_unit_id: usize,
    pub step_index: u64,
    pub partition: Option<crate::obstruction::Mod3Partition>,
    pub factors: SmallVec<[u64; 16]>,
    pub n_l: Uint,
    pub s_l: Uint,
    pub reason: PruneReason,
    /// The Lean theorem that justifies this prune, prefixed `lean: `, or a
    /// `conditional:`/`partial:`/`unproven:` note when no theorem fully covers it.
    pub verification_status: &'static str,
}

#[derive(Serialize)]
struct SerializableTraceEvent<'a> {
    work_unit_id: usize,
    step_index: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    partition: Option<crate::obstruction::Mod3Partition>,
    factors: &'a [u64],
    n_l: String,
    s_l: String,
    reason: &'static str,
    event_kind: &'static str,
    verification_status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_allowed: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    k_tail: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    static_best_remaining: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lhs: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rhs: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    num: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    den: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    euler_num: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    euler_den: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    dynamic_best_achievable_fp: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tail_padded: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    dynamic_min_factors: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    curr_factors: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    remaining_components: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    m: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    shortest_sq_norm: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    target_log: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    epsilon: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    forced_num: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    forced_den: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    topology_manifest: Option<&'a GraphTopologyManifest>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reachable_paths: Option<&'a [Vec<usize>]>,
}

pub const DEFAULT_TRACE_CAPACITY: usize = 10_000;
pub const DIRECT_TRACE_BUFFER_CAPACITY: usize = 64 * 1024;

pub trait TraceEmitter {
    fn emit_trace_event(&self, event: TraceEvent);
}

impl TraceEmitter for Sender<TraceEvent> {
    #[inline]
    fn emit_trace_event(&self, event: TraceEvent) {
        let _ = send_trace_event(self, event);
    }
}

pub type TraceLineCallback = Box<dyn FnMut(String) -> std::io::Result<()>>;

pub enum TraceSink {
    Channel(Sender<TraceEvent>),
    Direct(RefCell<BufWriter<File>>),
    LineCallback(RefCell<TraceLineCallback>),
}

impl TraceSink {
    pub fn from_sender(sender: Sender<TraceEvent>) -> Self {
        Self::Channel(sender)
    }

    pub fn open_direct(path: &Path) -> std::io::Result<Self> {
        let file = File::create(path)?;
        Ok(Self::Direct(RefCell::new(BufWriter::with_capacity(
            DIRECT_TRACE_BUFFER_CAPACITY,
            file,
        ))))
    }

    pub fn from_line_callback<F>(callback: F) -> Self
    where
        F: FnMut(String) -> std::io::Result<()> + 'static,
    {
        Self::LineCallback(RefCell::new(Box::new(callback)))
    }

    pub fn emit(&self, event: TraceEvent) -> std::io::Result<()> {
        match self {
            Self::Channel(tx) => send_trace_event(tx, event)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::BrokenPipe, e.to_string())),
            Self::Direct(writer) => {
                let line = serialize_trace_event_to_json_line(&event)
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
                let mut w = writer.borrow_mut();
                w.write_all(line.as_bytes())?;
                w.write_all(b"\n")?;
                Ok(())
            }
            Self::LineCallback(callback) => {
                let line = serialize_trace_event_to_json_line(&event)
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
                (callback.borrow_mut())(line)
            }
        }
    }

    pub fn finish(self) -> std::io::Result<()> {
        match self {
            Self::Channel(_) => Ok(()),
            Self::Direct(writer) => {
                let mut w = writer.into_inner();
                w.flush()?;
                Ok(())
            }
            Self::LineCallback(_) => Ok(()),
        }
    }
}

impl TraceEmitter for TraceSink {
    #[inline]
    fn emit_trace_event(&self, event: TraceEvent) {
        let _ = self.emit(event);
    }
}

impl PruneReason {
    pub fn is_critical(&self) -> bool {
        matches!(self, PruneReason::OverflowKill { .. })
    }

    pub fn event_kind(&self) -> &'static str {
        match self {
            PruneReason::Raycast | PruneReason::OmittedTailRaycast { .. } => "diagnostic",
            _ => "prune",
        }
    }
}

impl TraceEvent {
    pub fn is_critical(&self) -> bool {
        (!self.verification_status.starts_with("lean: ")
            && !self.verification_status.starts_with("diagnostic: "))
            || self.reason.is_critical()
    }
}

// Crossbeam SendError returns the unsent TraceEvent payload by value.
#[allow(clippy::result_large_err)]
pub fn send_trace_event(
    tx: &Sender<TraceEvent>,
    event: TraceEvent,
) -> Result<(), crossbeam_channel::SendError<TraceEvent>> {
    if event.is_critical() {
        // Critical error events block until delivered to prevent event loss
        tx.send(event)
    } else {
        // Regular trace events pause under bounded channel backpressure
        tx.send(event)
    }
}

pub fn serialize_trace_event_to_json_line(event: &TraceEvent) -> Result<String, serde_json::Error> {
    let mut ser_event = SerializableTraceEvent {
        work_unit_id: event.work_unit_id,
        step_index: event.step_index,
        partition: event.partition,
        factors: &event.factors,
        n_l: event.n_l.to_string(),
        s_l: event.s_l.to_string(),
        reason: "",
        event_kind: event.reason.event_kind(),
        verification_status: event.verification_status,
        max_allowed: None,
        k_tail: None,
        static_best_remaining: None,
        lhs: None,
        rhs: None,
        num: None,
        den: None,
        euler_num: None,
        euler_den: None,
        dynamic_best_achievable_fp: None,
        tail_padded: None,
        dynamic_min_factors: None,
        curr_factors: None,
        remaining_components: None,
        m: None,
        shortest_sq_norm: None,
        target_log: None,
        epsilon: None,
        forced_num: None,
        forced_den: None,
        topology_manifest: None,
        reachable_paths: None,
    };

    match &event.reason {
        PruneReason::CdgForcedCascade {
            forced_num,
            forced_den,
            lhs,
            rhs,
            topology_manifest,
            reachable_paths,
        } => {
            ser_event.reason = "cdg_forced_cascade";
            ser_event.forced_num = Some(forced_num.to_string());
            ser_event.forced_den = Some(forced_den.to_string());
            ser_event.lhs = Some(lhs.to_string());
            ser_event.rhs = Some(rhs.to_string());
            ser_event.topology_manifest = topology_manifest.as_ref();
            ser_event.reachable_paths = reachable_paths.as_deref();
        }
        PruneReason::TargetBound => {
            ser_event.reason = "target_bound";
        }
        PruneReason::UnconditionalStarvation {
            max_allowed,
            static_best_remaining,
            lhs,
            rhs,
        } => {
            ser_event.reason = "unconditional_starvation";
            ser_event.max_allowed = Some(*max_allowed);
            ser_event.static_best_remaining = Some(static_best_remaining.to_string());
            ser_event.lhs = Some(lhs.to_string());
            ser_event.rhs = Some(rhs.to_string());
        }
        PruneReason::OverflowKill { s_l_mul, n_l_mul } => {
            ser_event.reason = "overflow_kill";
            ser_event.lhs = Some(s_l_mul.to_string());
            ser_event.rhs = Some(n_l_mul.to_string());
        }
        PruneReason::EulerCeiling {
            num,
            den,
            euler_num,
            euler_den,
        } => {
            ser_event.reason = "euler_ceiling";
            ser_event.num = Some(num.to_string());
            ser_event.den = Some(den.to_string());
            ser_event.euler_num = Some(euler_num.to_string());
            ser_event.euler_den = Some(euler_den.to_string());
        }
        PruneReason::DynamicStarvation {
            dynamic_best_achievable_fp,
            lhs,
            rhs,
            tail_padded,
        } => {
            ser_event.reason = "dynamic_starvation";
            ser_event.dynamic_best_achievable_fp = Some(dynamic_best_achievable_fp.to_string());
            ser_event.lhs = Some(lhs.to_string());
            ser_event.rhs = Some(rhs.to_string());
            ser_event.tail_padded = Some(*tail_padded);
        }
        PruneReason::MinFactors {
            dynamic_min_factors,
            curr_factors,
            remaining_components,
        } => {
            ser_event.reason = "min_factors";
            ser_event.dynamic_min_factors = Some(*dynamic_min_factors);
            ser_event.curr_factors = Some(*curr_factors);
            ser_event.remaining_components = Some(*remaining_components);
        }
        PruneReason::Raycast => {
            ser_event.reason = "raycast";
        }
        PruneReason::Touchard { sigma_mod24 } => {
            ser_event.reason = "touchard";
            ser_event.lhs = Some(sigma_mod24.to_string());
        }
        PruneReason::Lll {
            m,
            shortest_sq_norm,
            target_log,
            epsilon,
        } => {
            ser_event.reason = "lattice_lll";
            ser_event.m = Some(*m);
            ser_event.shortest_sq_norm = Some(shortest_sq_norm.clone());
            ser_event.target_log = Some(*target_log);
            ser_event.epsilon = Some(*epsilon);
        }
        PruneReason::StaticComponentObstruction { rule } => {
            ser_event.reason = "static_component_obstruction";
            ser_event.static_best_remaining = Some(rule.to_string());
        }
        PruneReason::Mod3Reachability { s_l_mod3 } => {
            ser_event.reason = "mod3_reachability";
            ser_event.lhs = Some(s_l_mod3.to_string());
        }
        PruneReason::Mod72Reachability { sigma_mod72 } => {
            ser_event.reason = "mod72_reachability";
            ser_event.lhs = Some(sigma_mod72.to_string());
        }
        PruneReason::Mod5Reachability { sigma_mod5 } => {
            ser_event.reason = "mod5_reachability";
            ser_event.lhs = Some(sigma_mod5.to_string());
        }
        PruneReason::SpecialFactorParity => {
            ser_event.reason = "special_factor_parity";
        }
        PruneReason::Mod16Conservation { sigma_chi16 } => {
            ser_event.reason = "mod16_conservation";
            ser_event.lhs = Some(sigma_chi16.to_string());
        }
        PruneReason::OmittedTailStarvation {
            tail_best_achievable_fp,
            lhs,
            rhs,
            k_tail,
        } => {
            ser_event.reason = "omitted_tail_starvation";
            ser_event.max_allowed = Some(*k_tail);
            ser_event.k_tail = Some(*k_tail);
            ser_event.dynamic_best_achievable_fp = Some(tail_best_achievable_fp.to_string());
            ser_event.lhs = Some(lhs.to_string());
            ser_event.rhs = Some(rhs.to_string());
            ser_event.tail_padded = Some(true);
        }
        PruneReason::OmittedTailMinFactors {
            dynamic_min_factors,
            curr_factors,
            remaining_components,
        } => {
            ser_event.reason = "omitted_tail_min_factors";
            ser_event.dynamic_min_factors = Some(*dynamic_min_factors);
            ser_event.curr_factors = Some(*curr_factors);
            ser_event.remaining_components = Some(*remaining_components);
        }
        PruneReason::OmittedTailRaycast { min_suffix_prime } => {
            ser_event.reason = "omitted_tail_raycast";
            ser_event.lhs = Some(min_suffix_prime.to_string());
        }
    }

    serde_json::to_string(&ser_event)
}

pub struct TraceWriter {
    pub sender: Sender<TraceEvent>,
    pub handle: JoinHandle<()>,
}

impl TraceWriter {
    pub fn new(file_path: &str) -> Self {
        Self::with_capacity(file_path, DEFAULT_TRACE_CAPACITY)
    }

    pub fn with_capacity(file_path: &str, capacity: usize) -> Self {
        let (sender, receiver) = crossbeam_channel::bounded::<TraceEvent>(capacity);
        let path = file_path.to_string();

        let handle = std::thread::spawn(move || {
            let file = File::create(&path).expect("Failed to create trace file");
            let mut writer = BufWriter::with_capacity(1024 * 1024 * 8, file); // 8MB buffer

            for event in receiver {
                let line = serialize_trace_event_to_json_line(&event).unwrap();
                writer.write_all(line.as_bytes()).unwrap();
                writer.write_all(b"\n").unwrap();
            }
            writer.flush().unwrap();
        });

        TraceWriter { sender, handle }
    }

    pub fn finish(self) -> std::thread::Result<()> {
        drop(self.sender);
        self.handle.join()
    }
}

#[cfg(all(test, feature = "signing"))]
thread_local! {
    static CANONICALIZE_PASS_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(all(test, feature = "signing"))]
pub(crate) fn reset_canonicalize_pass_count() {
    CANONICALIZE_PASS_COUNT.with(|c| c.set(0));
}

#[cfg(all(test, feature = "signing"))]
pub(crate) fn canonicalize_pass_count() -> usize {
    CANONICALIZE_PASS_COUNT.with(|c| c.get())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct TraceSortKey {
    partition_rank: u8,
    work_unit_id: usize,
    step_index: u64,
}

enum TraceSortField {
    Partition,
    WorkUnitId,
    StepIndex,
    Ignore,
}

impl<'de> Deserialize<'de> for TraceSortField {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct FieldVisitor;

        impl<'de> serde::de::Visitor<'de> for FieldVisitor {
            type Value = TraceSortField;

            fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
                formatter.write_str("a JSON object key")
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                Ok(match v {
                    "partition" => TraceSortField::Partition,
                    "work_unit_id" => TraceSortField::WorkUnitId,
                    "step_index" => TraceSortField::StepIndex,
                    _ => TraceSortField::Ignore,
                })
            }
        }

        deserializer.deserialize_identifier(FieldVisitor)
    }
}

struct PartitionRankValue(u8);

impl<'de> Deserialize<'de> for PartitionRankValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct PartitionVisitor;

        impl<'de> serde::de::Visitor<'de> for PartitionVisitor {
            type Value = PartitionRankValue;

            fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
                formatter.write_str("any JSON value")
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
                Ok(PartitionRankValue(match v {
                    "divisible_by_3" => 0,
                    "coprime_to_3" => 1,
                    _ => 2,
                }))
            }

            fn visit_bool<E>(self, _: bool) -> Result<Self::Value, E> {
                Ok(PartitionRankValue(2))
            }

            fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> {
                Ok(PartitionRankValue(2))
            }

            fn visit_u64<E>(self, _: u64) -> Result<Self::Value, E> {
                Ok(PartitionRankValue(2))
            }

            fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> {
                Ok(PartitionRankValue(2))
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(PartitionRankValue(2))
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {}
                Ok(PartitionRankValue(2))
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                while map
                    .next_entry::<serde::de::IgnoredAny, serde::de::IgnoredAny>()?
                    .is_some()
                {}
                Ok(PartitionRankValue(2))
            }
        }

        deserializer.deserialize_any(PartitionVisitor)
    }
}

struct OptionalU64Value(u64);

impl<'de> Deserialize<'de> for OptionalU64Value {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct U64Visitor;

        impl<'de> serde::de::Visitor<'de> for U64Visitor {
            type Value = OptionalU64Value;

            fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
                formatter.write_str("any JSON value")
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
                Ok(OptionalU64Value(v))
            }

            fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> {
                Ok(OptionalU64Value(0))
            }

            fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> {
                Ok(OptionalU64Value(0))
            }

            fn visit_bool<E>(self, _: bool) -> Result<Self::Value, E> {
                Ok(OptionalU64Value(0))
            }

            fn visit_str<E>(self, _: &str) -> Result<Self::Value, E> {
                Ok(OptionalU64Value(0))
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(OptionalU64Value(0))
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {}
                Ok(OptionalU64Value(0))
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                while map
                    .next_entry::<serde::de::IgnoredAny, serde::de::IgnoredAny>()?
                    .is_some()
                {}
                Ok(OptionalU64Value(0))
            }
        }

        deserializer.deserialize_any(U64Visitor)
    }
}

impl<'de> Deserialize<'de> for TraceSortKey {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct TraceSortKeyVisitor;

        impl<'de> serde::de::Visitor<'de> for TraceSortKeyVisitor {
            type Value = TraceSortKey;

            fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
                formatter.write_str("a JSON trace record")
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                let mut partition_rank: u8 = 2;
                let mut work_unit_id: usize = 0;
                let mut step_index: u64 = 0;

                while let Some(field) = map.next_key::<TraceSortField>()? {
                    match field {
                        TraceSortField::Partition => {
                            partition_rank = map.next_value::<PartitionRankValue>()?.0;
                        }
                        TraceSortField::WorkUnitId => {
                            work_unit_id = map.next_value::<OptionalU64Value>()?.0 as usize;
                        }
                        TraceSortField::StepIndex => {
                            step_index = map.next_value::<OptionalU64Value>()?.0;
                        }
                        TraceSortField::Ignore => {
                            let _ = map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                }

                Ok(TraceSortKey {
                    partition_rank,
                    work_unit_id,
                    step_index,
                })
            }

            fn visit_bool<E>(self, _: bool) -> Result<Self::Value, E> {
                Ok(TraceSortKey {
                    partition_rank: 2,
                    work_unit_id: 0,
                    step_index: 0,
                })
            }

            fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> {
                Ok(TraceSortKey {
                    partition_rank: 2,
                    work_unit_id: 0,
                    step_index: 0,
                })
            }

            fn visit_u64<E>(self, _: u64) -> Result<Self::Value, E> {
                Ok(TraceSortKey {
                    partition_rank: 2,
                    work_unit_id: 0,
                    step_index: 0,
                })
            }

            fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> {
                Ok(TraceSortKey {
                    partition_rank: 2,
                    work_unit_id: 0,
                    step_index: 0,
                })
            }

            fn visit_str<E>(self, _: &str) -> Result<Self::Value, E> {
                Ok(TraceSortKey {
                    partition_rank: 2,
                    work_unit_id: 0,
                    step_index: 0,
                })
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(TraceSortKey {
                    partition_rank: 2,
                    work_unit_id: 0,
                    step_index: 0,
                })
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {}
                Ok(TraceSortKey {
                    partition_rank: 2,
                    work_unit_id: 0,
                    step_index: 0,
                })
            }
        }

        deserializer.deserialize_any(TraceSortKeyVisitor)
    }
}

const DEFAULT_TRACE_MERGE_CHUNK_BUDGET_BYTES: usize = 64 * 1024 * 1024;
const DEFAULT_TRACE_MERGE_MAX_FAN_IN: usize = 64;
const TRACE_READER_BUF_CAPACITY: usize = 64 * 1024;
const TRACE_WRITER_BUF_CAPACITY: usize = 256 * 1024;

static TRACE_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, PartialEq, Eq)]
struct TraceRecord {
    key: TraceSortKey,
    line: String,
}

impl Ord for TraceRecord {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key
            .cmp(&other.key)
            .then_with(|| self.line.cmp(&other.line))
    }
}

impl PartialOrd for TraceRecord {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, PartialEq, Eq)]
struct HeapEntry {
    key: TraceSortKey,
    line: String,
    reader_idx: usize,
}

impl Ord for HeapEntry {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key
            .cmp(&other.key)
            .then_with(|| self.line.cmp(&other.line))
            .then_with(|| self.reader_idx.cmp(&other.reader_idx))
    }
}

impl PartialOrd for HeapEntry {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

enum RunSource {
    DirectInput(PathBuf),
    TempRun(PathBuf),
}

impl RunSource {
    fn path(&self) -> &Path {
        match self {
            RunSource::DirectInput(p) | RunSource::TempRun(p) => p.as_path(),
        }
    }
}

struct TempRunsGuard {
    paths: Vec<PathBuf>,
}

impl TempRunsGuard {
    fn new() -> Self {
        Self { paths: Vec::new() }
    }

    fn register(&mut self, path: PathBuf) {
        self.paths.push(path);
    }

    fn remove_now(&mut self, path: &Path) {
        let _ = std::fs::remove_file(path);
        self.paths.retain(|p| p != path);
    }
}

impl Drop for TempRunsGuard {
    fn drop(&mut self) {
        for path in &self.paths {
            let _ = std::fs::remove_file(path);
        }
    }
}

struct TempFileGuard {
    path: PathBuf,
    committed: bool,
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if !self.committed {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

struct RunReader {
    reader: BufReader<File>,
    line_buf: String,
}

impl RunReader {
    fn open(path: &Path) -> std::io::Result<Self> {
        let file = File::open(path)?;
        Ok(Self {
            reader: BufReader::with_capacity(TRACE_READER_BUF_CAPACITY, file),
            line_buf: String::new(),
        })
    }

    fn next_record(&mut self) -> std::io::Result<Option<TraceRecord>> {
        loop {
            self.line_buf.clear();
            let n = self.reader.read_line(&mut self.line_buf)?;
            if n == 0 {
                return Ok(None);
            }
            let trimmed = self.line_buf.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Ok(key) = serde_json::from_str::<TraceSortKey>(trimmed) {
                return Ok(Some(TraceRecord {
                    key,
                    line: trimmed.to_string(),
                }));
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FileOrderStatus {
    Empty,
    Monotonic,
    Unsorted,
}

fn check_file_monotonic(path: &Path) -> std::io::Result<FileOrderStatus> {
    let mut reader = RunReader::open(path)?;
    let mut prev: Option<TraceRecord> = None;
    let mut saw_any = false;
    while let Some(rec) = reader.next_record()? {
        saw_any = true;
        if let Some(prev_rec) = &prev {
            if rec < *prev_rec {
                return Ok(FileOrderStatus::Unsorted);
            }
        }
        prev = Some(rec);
    }
    if saw_any {
        Ok(FileOrderStatus::Monotonic)
    } else {
        Ok(FileOrderStatus::Empty)
    }
}

fn output_parent_dir(path: &Path) -> &Path {
    match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    }
}

fn next_temp_path(parent: &Path, filename: &str, tag: &str) -> PathBuf {
    let seq = TRACE_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    parent.join(format!(
        ".{}.{}.{}.{}",
        filename,
        tag,
        std::process::id(),
        seq
    ))
}

fn write_sorted_chunk(
    chunk: &mut Vec<TraceRecord>,
    parent: &Path,
    filename: &str,
    temp_runs: &mut TempRunsGuard,
) -> std::io::Result<RunSource> {
    chunk.sort();
    let run_path = next_temp_path(parent, filename, "run");
    temp_runs.register(run_path.clone());
    let file = File::create(&run_path)?;
    let mut writer = BufWriter::with_capacity(TRACE_WRITER_BUF_CAPACITY, file);
    for rec in chunk.iter() {
        writer.write_all(rec.line.as_bytes())?;
        writer.write_all(b"\n")?;
    }
    writer.flush()?;
    chunk.clear();
    Ok(RunSource::TempRun(run_path))
}

fn spill_sorted_runs_from_file(
    path: &Path,
    chunk_budget_bytes: usize,
    parent: &Path,
    filename: &str,
    temp_runs: &mut TempRunsGuard,
    runs_out: &mut VecDeque<RunSource>,
) -> std::io::Result<()> {
    let mut reader = RunReader::open(path)?;
    let mut chunk: Vec<TraceRecord> = Vec::new();
    let mut chunk_bytes: usize = 0;

    while let Some(rec) = reader.next_record()? {
        let rec_bytes = rec
            .line
            .len()
            .saturating_add(std::mem::size_of::<TraceRecord>());
        if !chunk.is_empty() && chunk_bytes.saturating_add(rec_bytes) > chunk_budget_bytes {
            let run = write_sorted_chunk(&mut chunk, parent, filename, temp_runs)?;
            runs_out.push_back(run);
            chunk_bytes = 0;
        }
        chunk_bytes = chunk_bytes.saturating_add(rec_bytes);
        chunk.push(rec);
    }

    if !chunk.is_empty() {
        let run = write_sorted_chunk(&mut chunk, parent, filename, temp_runs)?;
        runs_out.push_back(run);
    }
    Ok(())
}

fn merge_run_batch(
    batch: &[RunSource],
    dest_path: &Path,
    compute_hash: bool,
    sync_output: bool,
) -> std::io::Result<Option<String>> {
    let mut readers: Vec<RunReader> = Vec::with_capacity(batch.len());
    let mut heap: BinaryHeap<Reverse<HeapEntry>> = BinaryHeap::with_capacity(batch.len());

    for (idx, source) in batch.iter().enumerate() {
        let mut rr = RunReader::open(source.path())?;
        if let Some(rec) = rr.next_record()? {
            heap.push(Reverse(HeapEntry {
                key: rec.key,
                line: rec.line,
                reader_idx: idx,
            }));
        }
        readers.push(rr);
    }

    let file = File::create(dest_path)?;
    let mut writer = BufWriter::with_capacity(TRACE_WRITER_BUF_CAPACITY, file);
    let mut hasher = compute_hash.then(Sha256::new);

    while let Some(Reverse(entry)) = heap.pop() {
        let bytes = entry.line.as_bytes();
        writer.write_all(bytes)?;
        writer.write_all(b"\n")?;
        if let Some(h) = hasher.as_mut() {
            h.update(bytes);
            h.update(b"\n");
        }
        if let Some(next_rec) = readers[entry.reader_idx].next_record()? {
            heap.push(Reverse(HeapEntry {
                key: next_rec.key,
                line: next_rec.line,
                reader_idx: entry.reader_idx,
            }));
        }
    }

    writer.flush()?;
    if sync_output {
        writer.get_ref().sync_all()?;
    }

    Ok(hasher.map(|h| hex::encode(h.finalize())))
}

fn canonicalize_trace_files_with_config(
    input_paths: &[&Path],
    output_path: &Path,
    chunk_budget_bytes: usize,
    max_fan_in: usize,
) -> std::io::Result<String> {
    let effective_budget = chunk_budget_bytes.max(1);
    let effective_fan_in = max_fan_in.max(2);
    let parent = output_parent_dir(output_path);
    let filename = output_path
        .file_name()
        .and_then(|f| f.to_str())
        .unwrap_or("trace.jsonl");

    let mut temp_runs = TempRunsGuard::new();
    let mut runs: VecDeque<RunSource> = VecDeque::new();

    for &input_path in input_paths {
        match check_file_monotonic(input_path)? {
            FileOrderStatus::Empty => {}
            FileOrderStatus::Monotonic => {
                runs.push_back(RunSource::DirectInput(input_path.to_path_buf()));
            }
            FileOrderStatus::Unsorted => {
                spill_sorted_runs_from_file(
                    input_path,
                    effective_budget,
                    parent,
                    filename,
                    &mut temp_runs,
                    &mut runs,
                )?;
            }
        }
    }

    while runs.len() > effective_fan_in {
        let batch_len = runs.len().min(effective_fan_in);
        let batch: Vec<RunSource> = runs.drain(..batch_len).collect();
        let merged_run_path = next_temp_path(parent, filename, "merge");
        temp_runs.register(merged_run_path.clone());
        merge_run_batch(&batch, &merged_run_path, false, false)?;
        for source in batch {
            if let RunSource::TempRun(p) = source {
                temp_runs.remove_now(&p);
            }
        }
        runs.push_back(RunSource::TempRun(merged_run_path));
    }

    let final_batch: Vec<RunSource> = runs.into_iter().collect();
    let temp_output_path = next_temp_path(parent, filename, "tmp");
    let mut output_guard = TempFileGuard {
        path: temp_output_path.clone(),
        committed: false,
    };

    let digest = merge_run_batch(&final_batch, &temp_output_path, true, true)?
        .unwrap_or_else(|| hex::encode(Sha256::digest(b"")));

    // Drop any remaining temporary run files before atomic rename (also ensured on error via Drop).
    drop(final_batch);
    drop(temp_runs);

    std::fs::rename(&temp_output_path, output_path)?;
    output_guard.committed = true;
    Ok(digest)
}

pub fn canonicalize_trace_files_with_hash(
    input_paths: &[&Path],
    output_path: &str,
) -> std::io::Result<String> {
    #[cfg(all(test, feature = "signing"))]
    CANONICALIZE_PASS_COUNT.with(|c| c.set(c.get() + 1));

    canonicalize_trace_files_with_config(
        input_paths,
        Path::new(output_path),
        DEFAULT_TRACE_MERGE_CHUNK_BUDGET_BYTES,
        DEFAULT_TRACE_MERGE_MAX_FAN_IN,
    )
}

fn verify_canonical_and_hash_single_pass(path: &Path) -> std::io::Result<Option<String>> {
    let file = File::open(path)?;
    let mut reader = BufReader::with_capacity(TRACE_READER_BUF_CAPACITY, file);
    let mut raw_line = String::new();
    let mut prev: Option<TraceRecord> = None;
    let mut hasher = Sha256::new();

    loop {
        raw_line.clear();
        let n = reader.read_line(&mut raw_line)?;
        if n == 0 {
            break;
        }
        if !raw_line.ends_with('\n') {
            return Ok(None);
        }
        let without_lf = &raw_line[..raw_line.len() - 1];
        let trimmed = without_lf.trim();
        if trimmed.is_empty() || trimmed != without_lf {
            return Ok(None);
        }
        let Ok(key) = serde_json::from_str::<TraceSortKey>(trimmed) else {
            return Ok(None);
        };
        if let Some(prev_rec) = &prev {
            if key
                .cmp(&prev_rec.key)
                .then_with(|| trimmed.cmp(prev_rec.line.as_str()))
                .is_lt()
            {
                return Ok(None);
            }
        }
        hasher.update(raw_line.as_bytes());
        prev = Some(TraceRecord {
            key,
            line: trimmed.to_string(),
        });
    }

    Ok(Some(hex::encode(hasher.finalize())))
}

pub fn canonicalize_trace_file_with_hash(file_path: &str) -> std::io::Result<String> {
    #[cfg(all(test, feature = "signing"))]
    CANONICALIZE_PASS_COUNT.with(|c| c.set(c.get() + 1));

    let path = Path::new(file_path);
    if !path.exists() {
        return Ok(hex::encode(Sha256::digest(b"")));
    }
    if let Some(digest) = verify_canonical_and_hash_single_pass(path)? {
        return Ok(digest);
    }
    canonicalize_trace_files_with_config(
        &[path],
        path,
        DEFAULT_TRACE_MERGE_CHUNK_BUDGET_BYTES,
        DEFAULT_TRACE_MERGE_MAX_FAN_IN,
    )
}

#[cfg(test)]
pub fn canonicalize_trace_file(file_path: &str) -> std::io::Result<()> {
    canonicalize_trace_file_with_hash(file_path)?;
    Ok(())
}

#[cfg(test)]
#[path = "trace_tests.rs"]
mod tests;
