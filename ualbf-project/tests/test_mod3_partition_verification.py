"""Unit tests for dual Mod-3 partition verification and trace soundness invariants."""

import hashlib
import json
import os

import pytest


class TestMod3PartitionVerification:
    """Verify dual Mod-3 partition path continuity and trace soundness invariants."""

    def test_dual_partition_telemetry_paths_pass_and_single_partition_fails(
        self, tmp_path
    ):
        from verify_cert import verify_telemetry_paths

        recovery_file = str(tmp_path / "recovery_work_units.json")

        both_cert = {
            "telemetry": {
                "math_interruptions": 0,
                "path_ranges": [
                    {
                        "partition": "divisible_by_3",
                        "start_bound": [],
                        "end_bound": [3],
                    },
                    {
                        "partition": "divisible_by_3",
                        "start_bound": [3],
                        "end_bound": [],
                    },
                    {
                        "partition": "coprime_to_3",
                        "start_bound": [],
                        "end_bound": [],
                    },
                ],
            }
        }
        verify_telemetry_paths([both_cert])

        only_div3 = {
            "telemetry": {
                "math_interruptions": 0,
                "path_ranges": [
                    {
                        "partition": "divisible_by_3",
                        "start_bound": [],
                        "end_bound": [],
                    }
                ],
            }
        }
        with pytest.raises(SystemExit) as excinfo:
            verify_telemetry_paths([only_div3], recovery_output_path=recovery_file)
        assert excinfo.value.code == 1

        only_coprime3 = {
            "telemetry": {
                "math_interruptions": 0,
                "path_ranges": [
                    {
                        "partition": "coprime_to_3",
                        "start_bound": [],
                        "end_bound": [],
                    }
                ],
            }
        }
        with pytest.raises(SystemExit) as excinfo2:
            verify_telemetry_paths([only_coprime3], recovery_output_path=recovery_file)
        assert excinfo2.value.code == 1

    def test_trace_rejects_coprime3_mod3_static_obstruction_and_unknown_lean_tag(
        self, tmp_path
    ):
        from verify_cert import canonicalize_trace, verify_trace_file

        manifest_path = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "proof_manifest.json",
        )

        # 1. Valid trace with proven Mod3Bridge theorem passes
        valid_rec = {
            "partition": "coprime_to_3",
            "work_unit_id": 0,
            "step_index": 0,
            "reason": "mod3_reachability",
            "event_kind": "prune",
            "verification_status": (
                "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness"
            ),
            "n_l": "25",
            "s_l": "31",
            "factors": [5],
        }
        valid_trace = tmp_path / "valid_mod3.jsonl"
        valid_trace.write_text(json.dumps(valid_rec) + "\n", encoding="utf-8")
        valid_hash = hashlib.sha256(
            canonicalize_trace(str(valid_trace)).encode("utf-8")
        ).hexdigest()
        verify_trace_file(
            {"telemetry": {"trace_hash": valid_hash}},
            str(valid_trace),
            manifest_path=manifest_path,
        )

        # 2. CoprimeTo3 trace containing mod3 static rejection must fail
        unsound_rec = {
            "partition": "coprime_to_3",
            "work_unit_id": 0,
            "step_index": 0,
            "reason": "static_component_obstruction",
            "static_best_remaining": "mod3",
            "event_kind": "prune",
            "verification_status": (
                "lean: UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi"
            ),
            "n_l": "49",
            "s_l": "57",
            "factors": [7],
        }
        unsound_trace = tmp_path / "unsound_coprime3_mod3.jsonl"
        unsound_trace.write_text(json.dumps(unsound_rec) + "\n", encoding="utf-8")
        unsound_hash = hashlib.sha256(
            canonicalize_trace(str(unsound_trace)).encode("utf-8")
        ).hexdigest()
        with pytest.raises(SystemExit) as exc_unsound:
            verify_trace_file(
                {"telemetry": {"trace_hash": unsound_hash}},
                str(unsound_trace),
                manifest_path=manifest_path,
            )
        assert exc_unsound.value.code == 1

        # 3. Unknown Lean theorem tag must fail when manifest_path is provided
        bogus_rec = {
            "partition": "divisible_by_3",
            "work_unit_id": 0,
            "step_index": 0,
            "reason": "static_component_obstruction",
            "event_kind": "prune",
            "verification_status": "lean: UALBF.Engine.NonExistentTheorem",
            "n_l": "49",
            "s_l": "57",
            "factors": [7],
        }
        bogus_trace = tmp_path / "bogus_lean_tag.jsonl"
        bogus_trace.write_text(json.dumps(bogus_rec) + "\n", encoding="utf-8")
        bogus_hash = hashlib.sha256(
            canonicalize_trace(str(bogus_trace)).encode("utf-8")
        ).hexdigest()
        with pytest.raises(SystemExit) as exc_bogus:
            verify_trace_file(
                {"telemetry": {"trace_hash": bogus_hash}},
                str(bogus_trace),
                manifest_path=manifest_path,
            )
        assert exc_bogus.value.code == 1
