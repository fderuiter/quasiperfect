pub mod checkpoint;
pub mod controller;
pub mod protocol;
pub mod worker;

#[cfg(test)]
pub use checkpoint::merge_committed_traces;
pub(crate) use checkpoint::CheckpointNotifier;
pub use checkpoint::{
    aggregate_committed_unit_artifacts, assign_canonical_work_unit_ids, cleanup_staging_dir,
    committed_sidecar_path, committed_trace_path, committed_witnesses_path,
    generate_recursive_work_units, generate_work_units, load_checkpoint_state,
    merge_committed_sidecars, merge_committed_traces_with_hash, run_inspect_checkpoint,
    staged_trace_path, staging_dir_for_checkpoint, write_checkpoint_atomic,
    write_sidecar_records_atomic, CheckpointSchema, CommittedUnitArtifact, CommittedUnitTelemetry,
    ControllerCheckpointConfig, StagedAttemptWitnesses, WitnessLoadPolicy, DEFAULT_MAX_RETRIES,
};
pub use controller::{run_controller_with_options, ControllerRunOptions};
#[cfg(any(feature = "signing", test))]
pub use protocol::verify_both_partitions_complete;
pub use protocol::{ControllerExecutionState, HandshakeConfig, RangeWorkUnit, WorkerError};
pub use worker::{run_worker, PartitionWorkerContext};

#[cfg(test)]
mod tests;
