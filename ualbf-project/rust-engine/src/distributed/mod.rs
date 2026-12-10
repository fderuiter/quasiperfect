pub mod artifacts;
pub mod batching;
pub mod bundle_controller;
pub mod checkpoint;
pub mod controller;
pub mod protocol;
pub mod status_http;
pub mod work_units;
pub mod worker;

pub use bundle_controller::{run_bundle_controller, BundleControllerOptions};

pub use artifacts::{
    cleanup_staging_dir, committed_sidecar_path, committed_trace_path, committed_witnesses_path,
    merge_committed_sidecars, staged_trace_path, staging_dir_for_checkpoint,
    write_sidecar_records_atomic,
};
#[cfg(test)]
pub use checkpoint::merge_committed_traces;
pub(crate) use checkpoint::CheckpointNotifier;
pub use checkpoint::{
    aggregate_committed_unit_artifacts, assign_canonical_work_unit_ids, load_checkpoint_state,
    merge_committed_traces_with_hash, run_inspect_checkpoint, write_checkpoint_atomic,
    CheckpointSchema, CommittedUnitArtifact, CommittedUnitTelemetry, ControllerCheckpointConfig,
    StagedAttemptWitnesses, WitnessLoadPolicy, DEFAULT_MAX_RETRIES,
};
pub use controller::{run_controller_with_options, ControllerRunOptions};
#[cfg(any(feature = "signing", test))]
pub use protocol::verify_both_partitions_complete;
pub use protocol::{ControllerExecutionState, HandshakeConfig, RangeWorkUnit, WorkerError};
pub use work_units::{generate_recursive_work_units, generate_work_units};
pub use worker::{run_worker, PartitionWorkerContext};

#[cfg(test)]
mod tests;
