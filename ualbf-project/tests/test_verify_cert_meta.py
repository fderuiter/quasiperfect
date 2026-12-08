"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from unittest import mock
import pytest  # type: ignore

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (  # type: ignore  # noqa: E402
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (  # type: ignore  # noqa: E402
    Encoding,
    PublicFormat,
)

import cert_util  # noqa: E402
from cert_util import CertificateValidationError  # noqa: E402
from verify_cert import check_continuity, verify_certificate  # noqa: E402, F401
from verify_cert_helpers import (  # noqa: E402, F401
    build_cert,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
    write_files,
    write_mock_manifest_files,
)


class TestContinuityChecker:
    def test_continuity_success(self):

        certs = [
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 35, "target_max_log10": 40}},
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
        ]
        # Should not raise
        check_continuity(certs)
        # Should be sorted
        assert certs[0]["telemetry"]["target_min_log10"] == 30
        assert certs[1]["telemetry"]["target_min_log10"] == 35
        assert certs[-1]["telemetry"]["target_min_log10"] == 40

    def test_continuity_gap_fails(self):

        certs = [
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 36, "target_max_log10": 40}},  # GAP
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
        ]
        with pytest.raises(SystemExit) as exc_info:
            check_continuity(certs)
        assert exc_info.value.code != 0

    def test_continuity_overlap_fails(self):

        certs = [
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 34, "target_max_log10": 40}},  # OVERLAP
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
        ]
        with pytest.raises(SystemExit) as exc_info:
            check_continuity(certs)
        assert exc_info.value.code != 0

    def test_continuity_out_of_order_sorts_first(self):

        certs = [
            {"telemetry": {"target_min_log10": 40, "target_max_log10": 45}},
            {"telemetry": {"target_min_log10": 30, "target_max_log10": 35}},
            {"telemetry": {"target_min_log10": 35, "target_max_log10": 40}},
        ]
        # Should not raise
        check_continuity(certs)
        assert certs[0]["telemetry"]["target_min_log10"] == 30
        assert certs[-1]["telemetry"]["target_max_log10"] == 45


class TestAggregationE2E:
    def test_aggregation_integration(self):

        tmpdir = tempfile.mkdtemp()
        cert_dir = os.path.join(tmpdir, "certs")
        os.mkdir(cert_dir)
        manifest = make_manifest()
        write_mock_manifest_files(tmpdir, manifest)

        bounds_content = b'{"dummy": "bounds"}'
        with open(os.path.join(tmpdir, "bounds_manifest.json"), "wb") as f:
            f.write(bounds_content)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()

        with open(os.path.join(tmpdir, "proof_manifest.json"), "w") as f:
            json.dump(manifest, f)

        private_key = Ed25519PrivateKey.generate()
        pub_bytes = private_key.public_key().public_bytes(
            Encoding.Raw, PublicFormat.Raw
        )
        shared_pub_hex = pub_bytes.hex()

        trace_dir = os.path.join(tmpdir, "traces")
        os.mkdir(trace_dir)

        def write_signed_cert(idx, t_min, t_max, path_ranges):
            trace_line = (
                json.dumps(
                    {
                        "work_unit_id": idx,
                        "step_index": 0,
                        "reason": "target_bound",
                        "event_kind": "prune",
                        "verification_status": "lean: UALBF.Engine.ruleA_safe",
                        "n_l": "100",
                        "s_l": "100",
                        "factors": [3],
                    }
                )
                + "\n"
            )
            trace_path = os.path.join(trace_dir, f"trace_{idx}.jsonl")
            with open(trace_path, "w", encoding="utf-8") as tf:
                tf.write(trace_line)
            trace_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()

            cert = build_cert(
                manifest["bounds_manifest_hash"],
                target_min_log10=t_min,
                target_max_log10=t_max,
                path_ranges=path_ranges,
            )
            cert["telemetry"]["trace_hash"] = trace_hash

            manifest_content = json.dumps(manifest)
            manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
            cert["manifest_hash"] = manifest_hash

            tel = cert["telemetry"]
            map_obj = {
                "manifest_hash": manifest_hash,
                "verified_logic_hash": cert["verified_logic_hash"],
                "total_branches_searched": tel["total_branches_searched"],
                "target_min_log10": tel["target_min_log10"],
                "target_max_log10": tel["target_max_log10"],
                "trace_hash": tel.get("trace_hash", ""),
                "factorization_depth": tel.get("factorization_depth", 0),
            }
            if "path_ranges" in tel:
                map_obj["path_ranges"] = tel["path_ranges"]
            elif "inner_paths" in tel:
                map_obj["path_ranges"] = tel["inner_paths"]
            payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
            sig = private_key.sign(payload.encode("utf-8"))
            cert["signature"] = sig.hex()
            cert["public_key"] = shared_pub_hex

            with open(os.path.join(cert_dir, f"cert_{idx}.json"), "w") as f:
                json.dump(cert, f)

        # Write contiguous sequence OUT OF ORDER
        write_signed_cert(1, 35, 40, [{"start_bound": [2], "end_bound": [2, 3]}])
        write_signed_cert(2, 30, 35, [{"start_bound": [], "end_bound": [2]}])
        write_signed_cert(3, 40, 45, [{"start_bound": [2, 3], "end_bound": []}])

        script_path = os.path.abspath(
            os.path.join(os.path.dirname(__file__), "..", "verify_cert.py")
        )
        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = shared_pub_hex

        res = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                os.path.join(tmpdir, "proof_manifest.json"),
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res.returncode == 0

        with open(os.path.join(tmpdir, "meta_certificate.json"), "r") as f:
            meta = json.load(f)

        assert meta["telemetry"]["target_min_log10"] == 30
        assert meta["telemetry"]["target_max_log10"] == 45

        # Verify the meta-certificate directly with verify_cert.py
        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        res_meta = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                os.path.join(tmpdir, "proof_manifest.json"),
                "--trace",
                trace_dir,
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_meta.returncode == 0
        assert "=== Verifying Meta-Certificate" in res_meta.stdout
        assert "Meta-certificate signature (composite) verified." in res_meta.stdout
        assert "meta-certificate leaf trace digest(s) verified." in res_meta.stdout
        leftover_tmp = [f for f in os.listdir(tmpdir) if f.startswith("tmp_cert_")]
        assert len(leftover_tmp) == 0


class TestMetaCertificateIsolation:
    def _create_meta_cert_setup(self, tmpdir):
        cert_dir = os.path.join(tmpdir, "certs")
        os.mkdir(cert_dir)
        manifest = make_manifest()
        write_mock_manifest_files(tmpdir, manifest)

        bounds_content = b'{"dummy": "bounds"}'
        with open(os.path.join(tmpdir, "bounds_manifest.json"), "wb") as f:
            f.write(bounds_content)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()

        with open(os.path.join(tmpdir, "proof_manifest.json"), "w") as f:
            json.dump(manifest, f)

        private_key = Ed25519PrivateKey.generate()
        pub_bytes = private_key.public_key().public_bytes(
            Encoding.Raw, PublicFormat.Raw
        )
        shared_pub_hex = pub_bytes.hex()

        trace_dir = os.path.join(tmpdir, "traces")
        os.mkdir(trace_dir)

        def write_signed_cert(idx, t_min, t_max, path_ranges):
            trace_line = (
                json.dumps(
                    {
                        "work_unit_id": idx,
                        "step_index": 0,
                        "reason": "target_bound",
                        "event_kind": "prune",
                        "verification_status": "lean: UALBF.Engine.ruleA_safe",
                        "n_l": "100",
                        "s_l": "100",
                        "factors": [3],
                    }
                )
                + "\n"
            )
            trace_path = os.path.join(trace_dir, f"trace_{idx}.jsonl")
            with open(trace_path, "w", encoding="utf-8") as tf:
                tf.write(trace_line)
            trace_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()

            cert = build_cert(
                manifest["bounds_manifest_hash"],
                target_min_log10=t_min,
                target_max_log10=t_max,
                path_ranges=path_ranges,
            )
            cert["telemetry"]["trace_hash"] = trace_hash

            manifest_content = json.dumps(manifest)
            manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()
            cert["manifest_hash"] = manifest_hash

            tel = cert["telemetry"]
            map_obj = {
                "manifest_hash": manifest_hash,
                "verified_logic_hash": cert["verified_logic_hash"],
                "total_branches_searched": tel["total_branches_searched"],
                "target_min_log10": tel["target_min_log10"],
                "target_max_log10": tel["target_max_log10"],
                "trace_hash": tel.get("trace_hash", ""),
                "factorization_depth": tel.get("factorization_depth", 0),
            }
            if "path_ranges" in tel:
                map_obj["path_ranges"] = tel["path_ranges"]
            elif "inner_paths" in tel:
                map_obj["path_ranges"] = tel["inner_paths"]
            payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
            sig = private_key.sign(payload.encode("utf-8"))
            cert["signature"] = sig.hex()
            cert["public_key"] = shared_pub_hex

            with open(os.path.join(cert_dir, f"cert_{idx}.json"), "w") as f:
                json.dump(cert, f)

        write_signed_cert(1, 30, 35, [{"start_bound": [], "end_bound": [2]}])
        write_signed_cert(2, 35, 40, [{"start_bound": [2], "end_bound": []}])

        script_path = os.path.abspath(
            os.path.join(os.path.dirname(__file__), "..", "verify_cert.py")
        )
        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = shared_pub_hex

        # Aggregate certs into meta_certificate.json
        res_agg = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                os.path.join(tmpdir, "proof_manifest.json"),
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_agg.returncode == 0
        return script_path, env

    def test_concurrent_meta_cert_verifications(self, tmp_path):
        tmpdir = str(tmp_path)
        script_path, env = self._create_meta_cert_setup(tmpdir)
        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        manifest_path = os.path.join(tmpdir, "proof_manifest.json")

        def run_verifier():
            return subprocess.run(
                [
                    sys.executable,
                    script_path,
                    "--cert",
                    meta_file,
                    "--manifest",
                    manifest_path,
                    "--trace",
                    os.path.join(tmpdir, "traces"),
                    "--allow-logic-mismatch",
                ],
                cwd=tmpdir,
                capture_output=True,
                text=True,
                env=env,
            )

        with concurrent.futures.ThreadPoolExecutor(max_workers=5) as executor:
            futures = [executor.submit(run_verifier) for _ in range(5)]
            results = [f.result() for f in futures]

        for res in results:
            assert res.returncode == 0
            assert "=== Verifying Meta-Certificate" in res.stdout

        leftover_tmp = [f for f in os.listdir(tmpdir) if f.startswith("tmp_cert_")]
        assert len(leftover_tmp) == 0

    def test_meta_cert_cleanup_on_verification_failure(self, tmp_path):
        tmpdir = str(tmp_path)
        script_path, env = self._create_meta_cert_setup(tmpdir)
        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        manifest_path = os.path.join(tmpdir, "proof_manifest.json")

        # Corrupt node cert signature inside meta_certificate.json
        with open(meta_file, "r") as f:
            meta = json.load(f)
        meta["node_certificates"][0]["signature"] = "0" * 64
        with open(meta_file, "w") as f:
            json.dump(meta, f)

        res = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                manifest_path,
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res.returncode != 0
        leftover_tmp = [f for f in os.listdir(tmpdir) if f.startswith("tmp_cert_")]
        assert len(leftover_tmp) == 0


class TestMetaCertificateRecursionLimit:
    def test_meta_cert_recursion_depth_within_limit(self, tmp_path):
        manifest = make_manifest()
        leaf_cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, leaf_cert)
        pub_key = leaf_cert["public_key"]
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_key

        manifest_content = cert_util.BoundedJSONLoader().read_file_text(manifest_path)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()

        try:
            current_node = leaf_cert
            for level in range(5):
                current_node = {
                    "meta_manifest_hash": manifest_hash,
                    "aggregated_signatures": [leaf_cert["signature"]],
                    "total_nodes": 1,
                    "node_certificates": [current_node],
                    "telemetry": leaf_cert["telemetry"],
                }

            from verify_cert import verify_meta_certificate

            with mock.patch(
                "verify_cert.verify_certificate", return_value=leaf_cert
            ), mock.patch("verify_cert.verify_telemetry_paths"), mock.patch(
                "verify_cert.check_continuity"
            ):
                res = verify_meta_certificate(
                    current_node, manifest_path, current_depth=0
                )
                assert res is not None
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)

    def test_meta_cert_recursion_depth_exceeding_limit_fails(self, tmp_path):
        manifest = make_manifest()
        leaf_cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, leaf_cert)

        manifest_content = cert_util.BoundedJSONLoader().read_file_text(manifest_path)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()

        current_node = leaf_cert
        for level in range(7):
            current_node = {
                "meta_manifest_hash": manifest_hash,
                "aggregated_signatures": [leaf_cert["signature"]],
                "total_nodes": 1,
                "node_certificates": [current_node],
                "telemetry": leaf_cert["telemetry"],
            }

        from verify_cert import verify_meta_certificate

        with pytest.raises(CertificateValidationError) as exc_info:
            verify_meta_certificate(current_node, manifest_path, current_depth=0)
        assert "exceeds maximum limit of 5 levels" in str(exc_info.value)

    def test_verify_meta_certificate_delegates_envelope_failures(self, tmp_path):
        manifest = make_manifest()
        leaf_cert = build_cert("placeholder")
        cert_path, manifest_path = write_files(manifest, leaf_cert)
        pub_key = leaf_cert["public_key"]
        os.environ["UALBF_TRUSTED_PUBLIC_KEY"] = pub_key

        # Tampered manifest hash at top-level
        current_node = {
            "meta_manifest_hash": "wrong_hash",
            "aggregated_signatures": [leaf_cert["signature"]],
            "total_nodes": 1,
            "node_certificates": [leaf_cert],
            "telemetry": leaf_cert["telemetry"],
        }

        from verify_cert import verify_meta_certificate

        try:
            with mock.patch(
                "verify_cert.verify_certificate", return_value=leaf_cert
            ), mock.patch("verify_cert.verify_telemetry_paths"), mock.patch(
                "verify_cert.check_continuity"
            ):
                with pytest.raises(
                    CertificateValidationError, match="meta_manifest_hash mismatch"
                ):
                    verify_meta_certificate(
                        current_node, manifest_path, current_depth=0
                    )
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)
