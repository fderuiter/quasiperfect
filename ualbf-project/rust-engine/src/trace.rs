use crate::types::Uint;
use crossbeam_channel::Sender;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use smallvec::SmallVec;
use std::cell::RefCell;
use std::fs::{File, OpenOptions};
use std::io::{BufWriter, Write};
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

pub fn canonicalize_trace_content_to_file(
    content: &str,
    file_path: &str,
) -> std::io::Result<String> {
    #[cfg(all(test, feature = "signing"))]
    CANONICALIZE_PASS_COUNT.with(|c| c.set(c.get() + 1));

    let path = Path::new(file_path);

    struct Record<'a> {
        partition_rank: u8,
        work_unit_id: usize,
        step_index: u64,
        line: &'a str,
    }

    let mut records: Vec<Record<'_>> = Vec::new();
    if !content.trim().is_empty() {
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Ok(key) = serde_json::from_str::<TraceSortKey>(trimmed) {
                records.push(Record {
                    partition_rank: key.partition_rank,
                    work_unit_id: key.work_unit_id,
                    step_index: key.step_index,
                    line: trimmed,
                });
            }
        }

        records.sort_by(|a, b| {
            a.partition_rank
                .cmp(&b.partition_rank)
                .then_with(|| a.work_unit_id.cmp(&b.work_unit_id))
                .then_with(|| a.step_index.cmp(&b.step_index))
                .then_with(|| a.line.cmp(b.line))
        });
    }

    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let filename = path
        .file_name()
        .and_then(|f| f.to_str())
        .unwrap_or("trace.jsonl");
    let temp_path = parent.join(format!(".{}.tmp.{}", filename, std::process::id()));

    struct TempFileGuard<'a> {
        path: &'a Path,
        committed: bool,
    }
    impl<'a> Drop for TempFileGuard<'a> {
        fn drop(&mut self) {
            if !self.committed {
                let _ = std::fs::remove_file(self.path);
            }
        }
    }

    let mut guard = TempFileGuard {
        path: &temp_path,
        committed: false,
    };

    let mut hasher = Sha256::new();
    {
        let file = File::create(&temp_path)?;
        let mut writer = BufWriter::with_capacity(256 * 1024, file);
        for r in &records {
            let bytes = r.line.as_bytes();
            writer.write_all(bytes)?;
            writer.write_all(b"\n")?;
            hasher.update(bytes);
            hasher.update(b"\n");
        }
        writer.flush()?;
        writer.get_ref().sync_all()?;
    }

    std::fs::rename(&temp_path, path)?;
    guard.committed = true;
    Ok(hex::encode(hasher.finalize()))
}

pub fn canonicalize_trace_file_with_hash(file_path: &str) -> std::io::Result<String> {
    let path = Path::new(file_path);
    if !path.exists() {
        return Ok(hex::encode(Sha256::digest(b"")));
    }
    let content = std::fs::read_to_string(path)?;
    canonicalize_trace_content_to_file(&content, file_path)
}

#[allow(dead_code)]
pub fn canonicalize_trace_file(file_path: &str) -> std::io::Result<()> {
    canonicalize_trace_file_with_hash(file_path)?;
    Ok(())
}

/// Sound leaf refutation reason matching `UALBF.Certificate.LeafReason` in Lean 4.
/// Unsound or unproven prune rules (such as `cdg_forced_cascade` or `ruleB_pruning`)
/// are intentionally excluded from this type.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CertLeafReason {
    TargetBound,
    SieveMod8 {
        p: u64,
        e: u32,
        q: u64,
    },
    SieveMod3 {
        p: u64,
        e: u32,
    },
    SieveMod5 {
        p: u64,
        e: u32,
    },
    TouchardMod24,
    PrasadSunitha {
        prime_limit: u64,
        components: Vec<u64>,
    },
    EulerCeiling,
    #[serde(rename = "coprime3_omega8")]
    Coprime3Omega8 {
        prime_limit: u64,
        components: Vec<u64>,
    },
    #[serde(rename = "div3_omega7")]
    Div3Omega7 {
        prime_limit: u64,
        components: Vec<u64>,
    },
    Mod8ExpBound {
        p: u64,
        e: u32,
    },
    SuffixCongruence,
    DirectCheck,
    AbundancyOverflow,
    AbundancyStarvation {
        k_max: u32,
    },
    AbundancyTailBound {
        k_max: u32,
    },
    PrefixSigmaCoprime {
        d: u64,
    },
    LastPrimeDiscriminant,
    SinglePrimeQuadratic,
    TwoPrimeTerminal {
        p_max: u64,
    },
}

/// Child entry for a `split_bipartition` node associating odd suffix root `z`
/// (`N_R = z^2`) with its refutation subtree.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CertBipartitionChild {
    pub z: u64,
    pub tree: CertTreeNode,
}

/// Child entry for a `split_min_prime` node associating the smallest unassigned
/// odd prime factor `p` (`p^2 | N`) with its refutation subtree.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CertMinPrimeChild {
    pub p: u64,
    pub tree: CertTreeNode,
}

/// Inductive proof-tree node matching `UALBF.Certificate.CertTree` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
#[serde(tag = "node", rename_all = "snake_case")]
pub enum CertTreeNode {
    Leaf {
        reason: CertLeafReason,
    },
    SplitPrimePower {
        p: u64,
        e: u32,
        not_div: Box<CertTreeNode>,
        exact: Box<CertTreeNode>,
        higher: Box<CertTreeNode>,
    },
    SplitMinPrime {
        p_max: u64,
        no_more: Box<CertTreeNode>,
        children: Vec<CertMinPrimeChild>,
        tail: Box<CertTreeNode>,
    },
    BranchNextPrime {
        p_max: u64,
        no_more: Box<CertTreeNode>,
        children: Vec<CertMinPrimeChild>,
        tail: Box<CertTreeNode>,
    },
    SplitBipartition {
        z_max: u64,
        children: Vec<CertBipartitionChild>,
    },
    ShardRef {
        shard_id: String,
    },
}

/// Serialized branch context matching `UALBF.Certificate.BranchCtx` in Lean 4.
/// Lists (`exact_vals`, `excluded`, `higher_divs`) preserve Lean 4 prepend order
/// so structural equality `spec.expectedCtx == ctx` succeeds directly.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct CertBranchCtx {
    pub exact_vals: Vec<(u64, u32)>,
    pub prefix_prod: String,
    pub sigma_prefix: String,
    pub excluded: Vec<u64>,
    pub higher_divs: Vec<(u64, u32)>,
    pub min_prime: u64,
    pub fixed_suffix: Option<u64>,
}

/// Shard descriptor in `bundle_manifest.json` matching `UALBF.Certificate.ShardSpec`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeShardSpec {
    pub shard_id: String,
    pub file: String,
    pub sha256: String,
    pub expected_ctx: CertBranchCtx,
}

/// Sharded bundle manifest matching `UALBF.Certificate.BundleManifest` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeBundleManifest {
    pub bound: String,
    pub root_file: String,
    pub root_sha256: String,
    pub shards: Vec<ProofTreeShardSpec>,
}

/// Individual shard file matching `UALBF.Certificate.ShardFile` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeShardFile {
    pub shard_id: String,
    pub bound: String,
    pub ctx: CertBranchCtx,
    pub tree: CertTreeNode,
}

/// Standalone proof-tree certificate file matching `UALBF.Certificate.CertFile` in Lean 4.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct ProofTreeCertificate {
    pub bound: String,
    pub tree: CertTreeNode,
}

static TEMP_FILE_SEQ: AtomicU64 = AtomicU64::new(0);

struct ProofTreeTempFileGuard {
    path: PathBuf,
    committed: bool,
}

impl Drop for ProofTreeTempFileGuard {
    fn drop(&mut self) {
        if !self.committed {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

fn resolve_proof_tree_output_target(file_path: &str) -> std::io::Result<(&Path, &Path, String)> {
    if file_path.is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "output path must not be empty",
        ));
    }
    if file_path.ends_with('/') || file_path.ends_with(std::path::MAIN_SEPARATOR) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("output path '{}' refers to a directory", file_path),
        ));
    }
    let path = Path::new(file_path);
    let filename = path
        .file_name()
        .and_then(|f| f.to_str())
        .ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("output path '{}' does not specify a file name", file_path),
            )
        })?
        .to_string();
    if path.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("output path '{}' is a directory", file_path),
        ));
    }
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    if !parent.exists() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("parent directory '{}' does not exist", parent.display()),
        ));
    }
    if !parent.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("parent path '{}' is not a directory", parent.display()),
        ));
    }
    Ok((path, parent, filename))
}

fn next_sibling_temp_path(parent: &Path, filename: &str, tag: &str) -> PathBuf {
    let seq = TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
    parent.join(format!(
        ".{}.{}.{}.{}",
        filename,
        tag,
        std::process::id(),
        seq
    ))
}

/// Validates that `file_path` is a writable target file location before expensive
/// proof-tree generation begins: checks that `file_path` is not a directory, its
/// parent directory exists, and creating/removing a sibling temporary file succeeds.
pub fn preflight_proof_tree_output_path(file_path: &str) -> std::io::Result<()> {
    let (_path, parent, filename) = resolve_proof_tree_output_target(file_path)?;
    let probe_path = next_sibling_temp_path(parent, &filename, "probe");
    let _guard = ProofTreeTempFileGuard {
        path: probe_path.clone(),
        committed: false,
    };
    let probe_file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe_path)?;
    drop(probe_file);
    Ok(())
}

/// Deterministically writes a `ProofTreeCertificate` as canonical JSON to `file_path`
/// using atomic sibling temp-file staging, `sync_all`, and `std::fs::rename`.
pub fn write_proof_tree_certificate(
    file_path: &str,
    cert: &ProofTreeCertificate,
) -> std::io::Result<()> {
    let (path, parent, filename) = resolve_proof_tree_output_target(file_path)?;
    let json = serde_json::to_string_pretty(cert)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    let temp_path = next_sibling_temp_path(parent, &filename, "tmp");
    let mut guard = ProofTreeTempFileGuard {
        path: temp_path.clone(),
        committed: false,
    };

    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temp_path)?;
        file.write_all(json.as_bytes())?;
        file.write_all(b"\n")?;
        file.sync_all()?;
    }

    std::fs::rename(&temp_path, path)?;
    guard.committed = true;
    Ok(())
}

/// Validates and initializes a sharded proof-tree bundle output directory (`out_dir` and
/// `out_dir/shards`), probing writability via temporary files before search begins.
pub fn preflight_proof_tree_bundle_dir(out_dir: &Path) -> std::io::Result<PathBuf> {
    if out_dir.as_os_str().is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "bundle output directory must not be empty",
        ));
    }
    if out_dir.exists() && !out_dir.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "bundle output path '{}' already exists and is not a directory",
                out_dir.display()
            ),
        ));
    }
    let shards_dir = out_dir.join("shards");
    if shards_dir.exists() && !shards_dir.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "bundle shards path '{}' already exists and is not a directory",
                shards_dir.display()
            ),
        ));
    }
    std::fs::create_dir_all(&shards_dir)?;

    for (dir, label) in [
        (out_dir, "bundle_manifest.json"),
        (&shards_dir, "shard.json"),
    ] {
        let probe_path = next_sibling_temp_path(dir, label, "probe");
        let _guard = ProofTreeTempFileGuard {
            path: probe_path.clone(),
            committed: false,
        };
        let probe_file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&probe_path)?;
        drop(probe_file);
    }

    Ok(out_dir.to_path_buf())
}

/// Atomically writes `value` as pretty-printed JSON with a trailing newline to `file_path`
/// and returns the lowercase hex SHA-256 digest of the exact bytes written to disk.
pub fn write_json_atomic_with_sha256<T: Serialize>(
    file_path: &Path,
    value: &T,
) -> std::io::Result<String> {
    let path_str = file_path.to_str().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("non-UTF-8 output path '{}'", file_path.display()),
        )
    })?;
    let (path, parent, filename) = resolve_proof_tree_output_target(path_str)?;
    let mut bytes = serde_json::to_string_pretty(value)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?
        .into_bytes();
    bytes.push(b'\n');

    let digest_hex = hex::encode(Sha256::digest(&bytes));

    let temp_path = next_sibling_temp_path(parent, &filename, "tmp");
    let mut guard = ProofTreeTempFileGuard {
        path: temp_path.clone(),
        committed: false,
    };

    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temp_path)?;
        file.write_all(&bytes)?;
        file.sync_all()?;
    }

    std::fs::rename(&temp_path, path)?;
    guard.committed = true;
    Ok(digest_hex)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::UintExt;

    #[test]
    fn test_trace_canonicalization_determinism() {
        let temp_dir = std::env::temp_dir();
        let trace_path = temp_dir.join("test_trace.jsonl");
        let path_str = trace_path.to_str().unwrap();

        let uncanonical_content = r#"{"work_unit_id": 2, "step_index": 0, "n_l": "100", "reason": "raycast"}
{"work_unit_id": 0, "step_index": 1, "n_l": "200", "reason": "target_bound"}
{"work_unit_id": 0, "step_index": 0, "n_l": "150", "reason": "touchard"}
{"work_unit_id": 1, "step_index": 0, "n_l": "300", "reason": "min_factors"}
"#;
        std::fs::write(path_str, uncanonical_content).unwrap();

        canonicalize_trace_file(path_str).unwrap();

        let canonical_content = std::fs::read_to_string(path_str).unwrap();
        let expected = r#"{"work_unit_id": 0, "step_index": 0, "n_l": "150", "reason": "touchard"}
{"work_unit_id": 0, "step_index": 1, "n_l": "200", "reason": "target_bound"}
{"work_unit_id": 1, "step_index": 0, "n_l": "300", "reason": "min_factors"}
{"work_unit_id": 2, "step_index": 0, "n_l": "100", "reason": "raycast"}
"#;
        assert_eq!(canonical_content, expected);

        canonicalize_trace_file(path_str).unwrap();
        let re_canonical_content = std::fs::read_to_string(path_str).unwrap();
        assert_eq!(re_canonical_content, expected);

        let _ = std::fs::remove_file(path_str);
    }

    #[test]
    fn test_trace_writer_default_and_custom_capacity() {
        let temp_dir = std::env::temp_dir();
        let path_default = temp_dir.join("test_trace_default.jsonl");
        let path_custom = temp_dir.join("test_trace_custom.jsonl");

        let tw_default = TraceWriter::new(path_default.to_str().unwrap());
        assert_eq!(tw_default.sender.capacity(), Some(10_000));
        let _ = tw_default.finish();
        let _ = std::fs::remove_file(path_default);

        let tw_custom = TraceWriter::with_capacity(path_custom.to_str().unwrap(), 500);
        assert_eq!(tw_custom.sender.capacity(), Some(500));
        let _ = tw_custom.finish();
        let _ = std::fs::remove_file(path_custom);
    }

    #[test]
    fn test_bounded_channel_backpressure_and_critical_events() {
        let temp_dir = std::env::temp_dir();
        let path = temp_dir.join("test_trace_backpressure.jsonl");
        let path_str = path.to_str().unwrap();

        // Small capacity channel to test backpressure
        let writer = TraceWriter::with_capacity(path_str, 5);
        let sender = writer.sender.clone();

        let num_events = 50;
        let sender_handle = std::thread::spawn(move || {
            for i in 0..num_events {
                let reason = if i == 25 {
                    PruneReason::OverflowKill {
                        s_l_mul: Uint::from_u64(10),
                        n_l_mul: Uint::from_u64(20),
                    }
                } else {
                    PruneReason::TargetBound
                };

                let event = TraceEvent {
                    work_unit_id: 0,
                    step_index: i as u64,
                    partition: None,
                    factors: SmallVec::new(),
                    n_l: Uint::from_u64(100),
                    s_l: Uint::from_u64(200),
                    reason,
                    verification_status: if i == 25 {
                        "unverified_critical"
                    } else {
                        "lean: UALBF.Engine.ruleA_safe"
                    },
                };

                if i == 25 {
                    assert!(event.is_critical());
                }

                send_trace_event(&sender, event).unwrap();
            }
        });

        sender_handle.join().unwrap();
        let _ = writer.finish();

        // Verify output written correctly
        let content = std::fs::read_to_string(path_str).unwrap();
        let lines: Vec<&str> = content.lines().filter(|l| !l.is_empty()).collect();
        assert_eq!(lines.len(), num_events);

        // Verify critical event (step 25) was written
        assert!(content.contains("overflow_kill"));

        let _ = std::fs::remove_file(path_str);
    }

    #[test]
    fn test_write_proof_tree_certificate_roundtrip() {
        let temp_dir = std::env::temp_dir();
        let path = temp_dir.join("test_proof_tree_cert.json");
        let path_str = path.to_str().unwrap();

        let cert = ProofTreeCertificate {
            bound: "100".to_string(),
            tree: CertTreeNode::Leaf {
                reason: CertLeafReason::TargetBound,
            },
        };
        write_proof_tree_certificate(path_str, &cert).unwrap();
        let raw = std::fs::read_to_string(path_str).unwrap();
        let decoded: ProofTreeCertificate = serde_json::from_str(&raw).unwrap();
        assert_eq!(cert, decoded);
        let _ = std::fs::remove_file(path_str);
    }

    #[test]
    fn test_preflight_proof_tree_output_path_checks_parent_dir_and_staging() {
        let unique = format!(
            "ualbf_preflight_test_{}_{}",
            std::process::id(),
            TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
        );
        let dir = std::env::temp_dir().join(&unique);
        std::fs::create_dir_all(&dir).unwrap();

        // Valid target in existing writable directory succeeds and leaves no probe files.
        let ok_target = dir.join("tree.json");
        preflight_proof_tree_output_path(ok_target.to_str().unwrap()).unwrap();
        let remaining: Vec<_> = std::fs::read_dir(&dir).unwrap().collect();
        assert!(
            remaining.is_empty(),
            "Preflight probe must not leave temp files"
        );

        // Directory target is rejected.
        assert!(preflight_proof_tree_output_path(dir.to_str().unwrap()).is_err());

        // Non-existent parent directory is rejected.
        let missing_parent = dir.join("nonexistent_subdir").join("tree.json");
        assert!(preflight_proof_tree_output_path(missing_parent.to_str().unwrap()).is_err());

        // Empty path is rejected.
        assert!(preflight_proof_tree_output_path("").is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_write_proof_tree_certificate_atomic_replace_and_preserves_existing_on_staging_failure()
    {
        let unique = format!(
            "ualbf_atomic_cert_test_{}_{}",
            std::process::id(),
            TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
        );
        let dir = std::env::temp_dir().join(&unique);
        std::fs::create_dir_all(&dir).unwrap();

        let target = dir.join("proof_tree.json");
        let target_str = target.to_str().unwrap();

        let initial_cert = ProofTreeCertificate {
            bound: "100".to_string(),
            tree: CertTreeNode::Leaf {
                reason: CertLeafReason::TargetBound,
            },
        };
        write_proof_tree_certificate(target_str, &initial_cert).unwrap();

        // Atomic replacement updates the target cleanly and leaves no sibling temp files.
        let updated_cert = ProofTreeCertificate {
            bound: "250".to_string(),
            tree: CertTreeNode::Leaf {
                reason: CertLeafReason::TouchardMod24,
            },
        };
        write_proof_tree_certificate(target_str, &updated_cert).unwrap();
        let entries: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(entries, vec!["proof_tree.json".to_string()]);
        let decoded: ProofTreeCertificate =
            serde_json::from_str(&std::fs::read_to_string(&target).unwrap()).unwrap();
        assert_eq!(decoded, updated_cert);

        // When staging fails in an unwritable directory, the existing target file is preserved.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let original_bytes = std::fs::read(&target).unwrap();
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();

            let failed_cert = ProofTreeCertificate {
                bound: "999".to_string(),
                tree: CertTreeNode::Leaf {
                    reason: CertLeafReason::DirectCheck,
                },
            };
            let write_res = write_proof_tree_certificate(target_str, &failed_cert);
            let preflight_res = preflight_proof_tree_output_path(target_str);

            // Restore permissions before asserting so cleanup always succeeds.
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();

            assert!(
                write_res.is_err(),
                "Expected staging failure in read-only directory"
            );
            assert!(
                preflight_res.is_err(),
                "Expected preflight failure in read-only directory"
            );
            assert_eq!(
                std::fs::read(&target).unwrap(),
                original_bytes,
                "Existing certificate file must be preserved when staging fails"
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_event_kind_distinguishes_diagnostic_from_prune() {
        let euler_event = TraceEvent {
            work_unit_id: 0,
            step_index: 1,
            partition: Some(crate::obstruction::Mod3Partition::DivisibleBy3),
            factors: SmallVec::new(),
            n_l: Uint::from_u64(9),
            s_l: Uint::from_u64(13),
            reason: PruneReason::EulerCeiling {
                num: Uint::from_u64(3),
                den: Uint::from_u64(2),
                euler_num: Uint::from_u64(2),
                euler_den: Uint::from_u64(1),
            },
            verification_status: "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
        };
        assert!(!euler_event.is_critical());
        let euler_json: serde_json::Value =
            serde_json::from_str(&serialize_trace_event_to_json_line(&euler_event).unwrap())
                .unwrap();
        assert_eq!(euler_json["event_kind"], "prune");

        let raycast_event = TraceEvent {
            work_unit_id: 0,
            step_index: 2,
            partition: None,
            factors: SmallVec::new(),
            n_l: Uint::from_u64(9),
            s_l: Uint::from_u64(13),
            reason: PruneReason::Raycast,
            verification_status: "diagnostic: handed off to ray casting (non-pruning)",
        };
        assert!(!raycast_event.is_critical());
        let raycast_json: serde_json::Value =
            serde_json::from_str(&serialize_trace_event_to_json_line(&raycast_event).unwrap())
                .unwrap();
        assert_eq!(raycast_json["event_kind"], "diagnostic");

        let overflow_event = TraceEvent {
            work_unit_id: 0,
            step_index: 3,
            partition: None,
            factors: SmallVec::new(),
            n_l: Uint::from_u64(9),
            s_l: Uint::from_u64(13),
            reason: PruneReason::OverflowKill {
                s_l_mul: Uint::from_u64(26),
                n_l_mul: Uint::from_u64(18),
            },
            verification_status: "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
        };
        let overflow_json: serde_json::Value =
            serde_json::from_str(&serialize_trace_event_to_json_line(&overflow_event).unwrap())
                .unwrap();
        assert_eq!(overflow_json["event_kind"], "prune");
        assert!(overflow_json["verification_status"]
            .as_str()
            .unwrap()
            .starts_with("lean: "));
    }

    #[test]
    fn test_direct_trace_sink_matches_trace_writer_byte_for_byte() {
        let unique = format!(
            "ualbf_direct_sink_{}_{}",
            std::process::id(),
            TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
        );
        let dir = std::env::temp_dir().join(&unique);
        std::fs::create_dir_all(&dir).unwrap();
        let writer_path = dir.join("writer.jsonl");
        let direct_path = dir.join("direct.jsonl");

        let make_events = || {
            vec![
                TraceEvent {
                    work_unit_id: 3,
                    step_index: 0,
                    partition: Some(crate::obstruction::Mod3Partition::DivisibleBy3),
                    factors: SmallVec::from_slice(&[3, 5]),
                    n_l: Uint::from_u64(225),
                    s_l: Uint::from_u64(403),
                    reason: PruneReason::TargetBound,
                    verification_status: "lean: UALBF.Engine.ruleA_safe",
                },
                TraceEvent {
                    work_unit_id: 3,
                    step_index: 1,
                    partition: Some(crate::obstruction::Mod3Partition::CoprimeTo3),
                    factors: SmallVec::from_slice(&[5, 7]),
                    n_l: Uint::from_u64(1225),
                    s_l: Uint::from_u64(1767),
                    reason: PruneReason::OverflowKill {
                        s_l_mul: Uint::from_u64(100),
                        n_l_mul: Uint::from_u64(50),
                    },
                    verification_status:
                        "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
                },
                TraceEvent {
                    work_unit_id: 3,
                    step_index: 2,
                    partition: None,
                    factors: SmallVec::new(),
                    n_l: Uint::from_u64(9),
                    s_l: Uint::from_u64(13),
                    reason: PruneReason::Raycast,
                    verification_status: "diagnostic: handed off to ray casting (non-pruning)",
                },
            ]
        };

        let tw = TraceWriter::new(writer_path.to_str().unwrap());
        for ev in make_events() {
            send_trace_event(&tw.sender, ev).unwrap();
        }
        tw.finish().unwrap();

        let sink = TraceSink::open_direct(&direct_path).unwrap();
        for ev in make_events() {
            sink.emit(ev).unwrap();
        }
        sink.finish().unwrap();

        assert_eq!(
            std::fs::read(&writer_path).unwrap(),
            std::fs::read(&direct_path).unwrap(),
            "Direct TraceSink output must match TraceWriter byte-for-byte"
        );

        let captured = std::rc::Rc::new(RefCell::new(Vec::<String>::new()));
        let captured_cb = std::rc::Rc::clone(&captured);
        let callback_sink = TraceSink::from_line_callback(move |line| {
            captured_cb.borrow_mut().push(line);
            Ok(())
        });
        for ev in make_events() {
            callback_sink.emit(ev).unwrap();
        }
        callback_sink.finish().unwrap();

        let callback_bytes: Vec<u8> = captured
            .borrow()
            .iter()
            .flat_map(|line| {
                let mut b = line.as_bytes().to_vec();
                b.push(b'\n');
                b
            })
            .collect();
        assert_eq!(
            std::fs::read(&writer_path).unwrap(),
            callback_bytes,
            "LineCallback TraceSink output must match TraceWriter byte-for-byte"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    fn reference_two_pass_canonicalize_and_hash(content: &str) -> (String, String) {
        if content.trim().is_empty() {
            return (String::new(), hex::encode(Sha256::digest(b"")));
        }

        struct RefRecord {
            partition_rank: u8,
            work_unit_id: usize,
            step_index: u64,
            line: String,
        }

        let mut records: Vec<RefRecord> = Vec::new();
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Ok(v) = serde_json::from_str::<serde_json::Value>(trimmed) {
                let partition_rank = match v.get("partition").and_then(|p| p.as_str()) {
                    Some("divisible_by_3") => 0,
                    Some("coprime_to_3") => 1,
                    _ => 2,
                };
                let work_unit_id =
                    v.get("work_unit_id").and_then(|w| w.as_u64()).unwrap_or(0) as usize;
                let step_index = v.get("step_index").and_then(|s| s.as_u64()).unwrap_or(0);
                records.push(RefRecord {
                    partition_rank,
                    work_unit_id,
                    step_index,
                    line: trimmed.to_string(),
                });
            }
        }

        records.sort_by(|a, b| {
            a.partition_rank
                .cmp(&b.partition_rank)
                .then_with(|| a.work_unit_id.cmp(&b.work_unit_id))
                .then_with(|| a.step_index.cmp(&b.step_index))
                .then_with(|| a.line.cmp(&b.line))
        });

        let mut out = String::new();
        for r in records {
            out.push_str(&r.line);
            out.push('\n');
        }
        let digest = hex::encode(Sha256::digest(out.as_bytes()));
        (out, digest)
    }

    #[test]
    fn test_single_pass_canonicalize_and_merge_parity_with_reference_and_python_verifier() {
        const EMPTY_SHA256: &str =
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

        let unique = format!(
            "ualbf_single_pass_parity_{}_{}",
            std::process::id(),
            TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed)
        );
        let dir = std::env::temp_dir().join(&unique);
        std::fs::create_dir_all(&dir).unwrap();

        // 1. Unsorted mixed-partition records across multiple per-unit files (valid JSON objects
        //    so Python verifier_lib/trace.py can also canonicalize and hash the exact same file).
        let unit1_content = concat!(
            "  {\"partition\":\"coprime_to_3\",\"work_unit_id\":2,\"step_index\":1,\"reason\":\"target_bound\"}  \n",
            "\n",
            "{\"partition\":\"divisible_by_3\",\"work_unit_id\":1,\"step_index\":2,\"reason\":\"touchard\"}\n",
            "{\"partition\":\"unknown_part\",\"work_unit_id\":0,\"step_index\":0,\"reason\":\"b_tie\"}\n",
            "{\"partition\":null,\"work_unit_id\":0,\"step_index\":0,\"reason\":\"a_tie\"}" // intentionally no trailing newline
        );
        let unit0_content = concat!(
            "{\"partition\":\"divisible_by_3\",\"work_unit_id\":0,\"step_index\":0,\"reason\":\"min_factors\"}\n",
            "{\"work_unit_id\":3,\"step_index\":4,\"reason\":\"no_partition\"}\n",
            "{\"partition\":\"coprime_to_3\",\"work_unit_id\":1,\"step_index\":0,\"reason\":\"raycast\"}\n",
            "{\"partition\":123,\"reason\":\"non_string_partition_missing_ids\"}\n"
        );
        let combined_valid = format!("{}\n{}", unit0_content, unit1_content);

        let u0_path = dir.join("unit_0.jsonl");
        let u1_path = dir.join("unit_1.jsonl");
        let missing_path = dir.join("missing_unit.jsonl");
        std::fs::write(&u0_path, unit0_content).unwrap();
        std::fs::write(&u1_path, unit1_content).unwrap();

        let (ref_content, ref_digest) = reference_two_pass_canonicalize_and_hash(&combined_valid);

        let single_file = dir.join("single.jsonl");
        std::fs::write(&single_file, &combined_valid).unwrap();
        let single_digest =
            canonicalize_trace_file_with_hash(single_file.to_str().unwrap()).unwrap();
        let single_content = std::fs::read_to_string(&single_file).unwrap();
        assert_eq!(single_content, ref_content);
        assert_eq!(single_digest, ref_digest);

        let merged_file = dir.join("merged.jsonl");
        let merged_digest = crate::distributed::merge_committed_traces_with_hash(
            &[
                (1, u1_path.to_str().unwrap().to_string()),
                (2, missing_path.to_str().unwrap().to_string()),
                (0, u0_path.to_str().unwrap().to_string()),
            ],
            merged_file.to_str().unwrap(),
        )
        .unwrap();
        let merged_content = std::fs::read_to_string(&merged_file).unwrap();
        assert_eq!(merged_content, ref_content);
        assert_eq!(merged_digest, ref_digest);

        // Verify parity against offline Python verifier_lib/trace.py when python3 is available.
        let ualbf_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("rust-engine parent should be ualbf-project");
        let py_check = std::process::Command::new("python3")
            .arg("-c")
            .arg(
                "import json, sys; \
                 sys.path.insert(0, sys.argv[1]); \
                 from verifier_lib.trace import _canonicalize_and_parse_trace; \
                 content, digest, _ = _canonicalize_and_parse_trace(sys.argv[2]); \
                 print(json.dumps({'content': content, 'digest': digest}))",
            )
            .arg(ualbf_root)
            .arg(&merged_file)
            .output();
        if let Ok(output) = py_check {
            assert!(
                output.status.success(),
                "Python verifier_lib/trace.py failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            let parsed: serde_json::Value =
                serde_json::from_slice(&output.stdout).expect("valid JSON from python verifier");
            assert_eq!(parsed["content"].as_str().unwrap(), merged_content);
            assert_eq!(parsed["digest"].as_str().unwrap(), merged_digest);
        }

        // 2. Malformed field types, duplicate keys, non-object JSON, and invalid JSON lines.
        let malformed_content = concat!(
            "{\"partition\":\"divisible_by_3\",\"work_unit_id\":\"bad\",\"step_index\":-3,\"extra\":{\"a\":[1,2]}}\n",
            "{\"partition\":[\"divisible_by_3\"],\"work_unit_id\":1.5,\"step_index\":null}\n",
            "{\"partition\":\"divisible_by_3\",\"partition\":\"coprime_to_3\",\"work_unit_id\":9,\"work_unit_id\":1,\"step_index\":8,\"step_index\":2}\n",
            "[1, 2, 3]\n",
            "\"scalar_string\"\n",
            "42\n",
            "true\n",
            "null\n",
            "{invalid json line\n",
            "{\"work_unit_id\":1} trailing_garbage\n"
        );
        let (ref_malformed_content, ref_malformed_digest) =
            reference_two_pass_canonicalize_and_hash(malformed_content);
        let malformed_file = dir.join("malformed.jsonl");
        std::fs::write(&malformed_file, malformed_content).unwrap();
        let malformed_digest =
            canonicalize_trace_file_with_hash(malformed_file.to_str().unwrap()).unwrap();
        let malformed_actual = std::fs::read_to_string(&malformed_file).unwrap();
        assert_eq!(malformed_actual, ref_malformed_content);
        assert_eq!(malformed_digest, ref_malformed_digest);

        // 3. Empty and whitespace-only inputs produce an empty file and SHA-256 of empty bytes.
        let empty_file = dir.join("empty.jsonl");
        std::fs::write(&empty_file, "   \n\t \n").unwrap();
        let empty_digest = canonicalize_trace_file_with_hash(empty_file.to_str().unwrap()).unwrap();
        assert_eq!(std::fs::read_to_string(&empty_file).unwrap(), "");
        assert_eq!(empty_digest, EMPTY_SHA256);

        let empty_merged = dir.join("empty_merged.jsonl");
        let empty_merged_digest = crate::distributed::merge_committed_traces_with_hash(
            &[],
            empty_merged.to_str().unwrap(),
        )
        .unwrap();
        assert_eq!(std::fs::read_to_string(&empty_merged).unwrap(), "");
        assert_eq!(empty_merged_digest, EMPTY_SHA256);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
