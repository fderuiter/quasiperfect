use crate::dfs_tree::DfsTelemetry;
use crate::distributed::{RangeWorkUnit, WorkerError};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct WorkerTaskReceipt {
    pub node_id: u32,
    pub mode: String,
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_message: Option<String>,
    pub target_min_log10: u32,
    pub target_max_log10: u32,
    pub total_branches_searched: usize,
    pub abundance_pruned: usize,
    pub raycast_pruned: usize,
    pub boundary_pruned: usize,
    pub math_interruptions: usize,
    pub phase2_execution_time_ms: u128,
    pub explored_ranges: Vec<RangeWorkUnit>,
}

#[allow(clippy::too_many_arguments)]
pub fn build_worker_task_receipt(
    node_id: u32,
    target_min_log10: u32,
    target_max_log10: u32,
    telemetry: &DfsTelemetry,
    phase2_execution_time_ms: u128,
    explored_ranges: Vec<RangeWorkUnit>,
    worker_error: Option<&WorkerError>,
    interrupted_by_signal: bool,
) -> WorkerTaskReceipt {
    let (status, error_message) = match worker_error {
        Some(err) => ("failed".to_string(), Some(err.to_string())),
        None if interrupted_by_signal => ("interrupted".to_string(), None),
        None => ("completed".to_string(), None),
    };
    WorkerTaskReceipt {
        node_id,
        mode: "worker".to_string(),
        status,
        error_message,
        target_min_log10,
        target_max_log10,
        total_branches_searched: telemetry.total_branches,
        abundance_pruned: telemetry.abundance_pruned,
        raycast_pruned: telemetry.raycast_pruned,
        boundary_pruned: telemetry.boundary_pruned,
        math_interruptions: telemetry.math_interruptions,
        phase2_execution_time_ms,
        explored_ranges,
    }
}

/// Serializes `receipt` and writes both the node-scoped (`worker_receipt_{node_id}.json`)
/// and default (`worker_receipt.json`) receipt files inside `base_dir`.
///
/// Returns the node-scoped receipt path on success, or a descriptive error message on failure.
pub fn write_worker_task_receipts(
    receipt: &WorkerTaskReceipt,
    base_dir: &Path,
) -> Result<PathBuf, String> {
    let receipt_json = serde_json::to_string_pretty(receipt)
        .map_err(|e| format!("Failed to serialize worker task receipt: {}", e))?;
    let node_scoped_path = base_dir.join(format!("worker_receipt_{}.json", receipt.node_id));
    fs::write(&node_scoped_path, &receipt_json).map_err(|e| {
        format!(
            "Failed to write node-scoped worker receipt '{}': {}",
            node_scoped_path.display(),
            e
        )
    })?;
    let default_path = base_dir.join("worker_receipt.json");
    fs::write(&default_path, &receipt_json)
        .map_err(|e| format!("Failed to write default worker receipt: {}", e))?;
    Ok(node_scoped_path)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    #[test]
    fn test_worker_task_receipt_serialization() {
        let receipt = WorkerTaskReceipt {
            node_id: 12345,
            mode: "worker".to_string(),
            status: "completed".to_string(),
            error_message: None,
            target_min_log10: 37,
            target_max_log10: 43,
            total_branches_searched: 100,
            abundance_pruned: 10,
            raycast_pruned: 5,
            boundary_pruned: 2,
            math_interruptions: 0,
            phase2_execution_time_ms: 123,
            explored_ranges: vec![RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![2],
                end_bound: vec![3],
            }],
        };
        let json_val: Value = serde_json::to_value(&receipt).unwrap();
        assert_eq!(json_val["mode"], "worker");
        assert_eq!(json_val["status"], "completed");
        assert_eq!(json_val["node_id"], 12345);
        assert_eq!(json_val["explored_ranges"][0]["start_bound"][0], 2);
        assert!(
            json_val.get("error_message").is_none(),
            "error_message must be omitted when None for backward compatibility"
        );
    }

    #[test]
    fn test_worker_task_receipt_failed_serialization() {
        let tel = DfsTelemetry {
            total_branches: 42,
            abundance_pruned: 3,
            raycast_pruned: 1,
            search_space_density: 0.0,
            math_interruptions: 0,
            boundary_pruned: 0,
        };
        let err = WorkerError::HandshakeRejected {
            reason: "Invalid auth token".to_string(),
        };
        let receipt = build_worker_task_receipt(999, 37, 43, &tel, 55, vec![], Some(&err), false);
        let json_val: Value = serde_json::to_value(&receipt).unwrap();
        assert_eq!(json_val["mode"], "worker");
        assert_eq!(json_val["status"], "failed");
        assert_eq!(json_val["total_branches_searched"], 42);
        let msg = json_val["error_message"]
            .as_str()
            .expect("error_message must be present on failed receipt");
        assert!(msg.contains("Invalid auth token"));
    }

    #[test]
    fn test_write_worker_task_receipts_success() {
        let tmp_dir =
            std::env::temp_dir().join(format!("ualbf_worker_receipt_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();

        let tel = DfsTelemetry {
            total_branches: 7,
            abundance_pruned: 2,
            raycast_pruned: 1,
            search_space_density: 0.0,
            math_interruptions: 0,
            boundary_pruned: 0,
        };
        let receipt = build_worker_task_receipt(4242, 37, 43, &tel, 10, vec![], None, false);
        let written_path = write_worker_task_receipts(&receipt, &tmp_dir).unwrap();
        assert_eq!(written_path, tmp_dir.join("worker_receipt_4242.json"));
        assert!(written_path.exists());
        assert!(tmp_dir.join("worker_receipt.json").exists());

        let parsed: WorkerTaskReceipt =
            serde_json::from_str(&fs::read_to_string(&written_path).unwrap()).unwrap();
        assert_eq!(parsed.node_id, 4242);
        assert_eq!(parsed.status, "completed");
        assert!(parsed.error_message.is_none());

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_write_worker_task_receipts_io_error() {
        let missing_dir = std::env::temp_dir().join(format!(
            "ualbf_worker_receipt_missing_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&missing_dir);

        let tel = DfsTelemetry {
            total_branches: 0,
            abundance_pruned: 0,
            raycast_pruned: 0,
            search_space_density: 0.0,
            math_interruptions: 0,
            boundary_pruned: 0,
        };
        let receipt = build_worker_task_receipt(1111, 37, 43, &tel, 1, vec![], None, false);
        let err = write_worker_task_receipts(&receipt, &missing_dir).unwrap_err();
        assert!(err.contains("Failed to write node-scoped worker receipt"));
    }

    #[test]
    fn test_worker_task_receipt_interrupted_serialization() {
        let tel = DfsTelemetry {
            total_branches: 15,
            abundance_pruned: 4,
            raycast_pruned: 2,
            search_space_density: 0.0,
            math_interruptions: 0,
            boundary_pruned: 1,
        };
        let receipt = build_worker_task_receipt(777, 37, 43, &tel, 33, vec![], None, true);
        let json_val: Value = serde_json::to_value(&receipt).unwrap();
        assert_eq!(json_val["mode"], "worker");
        assert_eq!(json_val["status"], "interrupted");
        assert_eq!(json_val["total_branches_searched"], 15);
        assert!(
            json_val.get("error_message").is_none(),
            "error_message must be omitted on clean signal interruption"
        );
    }
}
