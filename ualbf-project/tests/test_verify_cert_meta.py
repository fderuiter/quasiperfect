"""Domain-focused tests split from test_verify_cert.py."""

import concurrent.futures
import hashlib
import json
import os
import subprocess
import sys
from unittest import mock

import pytest

pytest.importorskip("cryptography")

from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
)
from cryptography.hazmat.primitives.serialization import (
    Encoding,
    PublicFormat,
)
from verify_cert_helpers import (  # noqa: F401
    build_cert,
    ensure_sidecar_validator_bin,
    make_manifest,
    mock_hash_tcb,
    sign_payload,
    write_files,
    write_mock_manifest_files,
)

import cert_util
from cert_util import CertificateValidationError
from verify_cert import check_continuity, verify_certificate  # noqa: F401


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
    def _build_distributed_fixture(self, tmpdir, leaf_specs):
        """Build signed leaf certs, traces, and optional sidecars for distributed E2E tests."""
        cert_dir = os.path.join(tmpdir, "certs")
        trace_dir = os.path.join(tmpdir, "traces")
        sidecar_dir = os.path.join(tmpdir, "sidecars")
        os.makedirs(cert_dir, exist_ok=True)
        os.makedirs(trace_dir, exist_ok=True)
        os.makedirs(sidecar_dir, exist_ok=True)

        manifest = make_manifest()
        write_mock_manifest_files(tmpdir, manifest)

        bounds_content = b'{"dummy": "bounds"}'
        with open(os.path.join(tmpdir, "bounds_manifest.json"), "wb") as bf:
            bf.write(bounds_content)
        manifest["bounds_manifest_hash"] = hashlib.sha256(bounds_content).hexdigest()

        manifest_content = json.dumps(manifest)
        manifest_path = os.path.join(tmpdir, "proof_manifest.json")
        with open(manifest_path, "w", encoding="utf-8") as f:
            f.write(manifest_content)
        manifest_hash = hashlib.sha256(manifest_content.encode("utf-8")).hexdigest()

        private_key = Ed25519PrivateKey.generate()
        pub_bytes = private_key.public_key().public_bytes(
            Encoding.Raw, PublicFormat.Raw
        )
        shared_pub_hex = pub_bytes.hex()

        proven_theorem = manifest["theorems"][0]["name"]

        for spec in leaf_specs:
            idx = spec["idx"]
            t_min = spec["t_min"]
            t_max = spec["t_max"]
            path_ranges = spec["path_ranges"]
            sieve_limit = spec.get("sieve_limit", 0)
            max_exponent = spec.get("max_exponent", 0)
            sampling_rate = spec.get("sampling_rate", None)
            sidecar_bytes = spec.get("sidecar_bytes", None)
            write_trace = spec.get("write_trace", True)
            write_sidecar = spec.get("write_sidecar", True)

            trace_line = (
                json.dumps(
                    {
                        "work_unit_id": idx,
                        "step_index": 0,
                        "reason": "target_bound",
                        "event_kind": "prune",
                        "verification_status": f"lean: {proven_theorem}",
                        "n_l": "100",
                        "s_l": "100",
                        "factors": [3],
                    }
                )
                + "\n"
            )
            if write_trace:
                trace_path = os.path.join(trace_dir, f"trace_{idx}.jsonl")
                with open(trace_path, "w", encoding="utf-8") as tf:
                    tf.write(trace_line)
            trace_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()

            cert = build_cert(
                manifest["bounds_manifest_hash"],
                target_min_log10=t_min,
                target_max_log10=t_max,
                path_ranges=path_ranges,
                sieve_limit=sieve_limit,
                max_exponent=max_exponent,
            )
            cert["manifest_hash"] = manifest_hash
            tel = cert["telemetry"]
            tel["trace_hash"] = trace_hash

            if sampling_rate is not None:
                tel["verification_profile"] = {
                    "sampling_rate": sampling_rate,
                    "deterministic_seed": 42 + idx,
                }

            sidecar_hash = None
            sidecar_resolution_hash = None
            if sidecar_bytes is not None:
                sidecar_hash = hashlib.sha256(sidecar_bytes).hexdigest()
                tel["sidecar_hash"] = sidecar_hash
                entries = []
                for raw_line in sidecar_bytes.decode("utf-8").splitlines():
                    stripped = raw_line.strip()
                    if not stripped:
                        continue
                    rec = json.loads(stripped)
                    if rec.get("event") == "overflow":
                        p_val = int(rec["p"])
                        pow_val = int(rec["pow"])
                        entries.append(
                            {
                                "kind": "overflow",
                                "p": str(p_val),
                                "pow": pow_val,
                                "p_pow": str(p_val**pow_val),
                                "sigma_p_pow": str(
                                    (p_val ** (pow_val + 1) - 1) // (p_val - 1)
                                ),
                                "threshold_bound": str(10**t_max),
                            }
                        )
                bundle_bytes = json.dumps(
                    {"raw_sidecar_sha256": sidecar_hash, "entries": entries}
                ).encode("utf-8")
                sidecar_resolution_hash = hashlib.sha256(bundle_bytes).hexdigest()
                tel["sidecar_resolution_hash"] = sidecar_resolution_hash
                if write_sidecar:
                    sidecar_path = os.path.join(sidecar_dir, f"sidecar_{idx}.log")
                    with open(sidecar_path, "wb") as sf:
                        sf.write(sidecar_bytes)
                    with open(f"{sidecar_path}.resolution.json", "wb") as rf:
                        rf.write(bundle_bytes)

            map_obj = {
                "manifest_hash": manifest_hash,
                "verified_logic_hash": cert["verified_logic_hash"],
                "total_branches_searched": tel["total_branches_searched"],
                "target_min_log10": tel["target_min_log10"],
                "target_max_log10": tel["target_max_log10"],
                "trace_hash": tel["trace_hash"],
                "factorization_depth": tel.get("factorization_depth", 0),
                "math_interruptions": tel["math_interruptions"],
                "path_ranges": tel["path_ranges"],
            }
            if sidecar_hash is not None:
                map_obj["sidecar_hash"] = sidecar_hash
            if sidecar_resolution_hash is not None:
                map_obj["sidecar_resolution_hash"] = sidecar_resolution_hash
            if sampling_rate is not None:
                map_obj["sampling_rate"] = sampling_rate
                map_obj["deterministic_seed"] = 42 + idx

            payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
            sig = private_key.sign(payload.encode("utf-8"))
            cert["signature"] = sig.hex()
            cert["public_key"] = shared_pub_hex

            with open(
                os.path.join(cert_dir, f"cert_{idx}.json"), "w", encoding="utf-8"
            ) as f:
                json.dump(cert, f)

        script_path = os.path.abspath(
            os.path.join(os.path.dirname(__file__), "..", "verify_cert.py")
        )
        env = os.environ.copy()
        env["UALBF_TRUSTED_PUBLIC_KEY"] = shared_pub_hex
        env["UALBF_VALIDATOR_BIN"] = ensure_sidecar_validator_bin(tmpdir)
        return script_path, cert_dir, manifest_path, trace_dir, sidecar_dir, env

    def test_aggregation_integration(self, tmp_path):
        tmpdir = str(tmp_path)
        sidecar_1 = (
            json.dumps({"event": "overflow", "p": "1000003", "pow": 30}) + "\n"
        ).encode("utf-8")
        sidecar_2 = (
            json.dumps({"event": "overflow", "p": "1000033", "pow": 30}) + "\n"
        ).encode("utf-8")
        sidecar_3 = (
            json.dumps({"event": "overflow", "p": "1000037", "pow": 30}) + "\n"
        ).encode("utf-8")
        # Contiguous sequence OUT OF ORDER, with distinct sampling rates & sidecars
        specs = [
            {
                "idx": 1,
                "t_min": 35,
                "t_max": 40,
                "path_ranges": [{"start_bound": [2], "end_bound": [2, 3]}],
                "sampling_rate": 0.90,
                "sidecar_bytes": sidecar_1,
            },
            {
                "idx": 2,
                "t_min": 30,
                "t_max": 35,
                "path_ranges": [{"start_bound": [], "end_bound": [2]}],
                "sampling_rate": 0.95,
                "sidecar_bytes": sidecar_2,
            },
            {
                "idx": 3,
                "t_min": 40,
                "t_max": 45,
                "path_ranges": [{"start_bound": [2, 3], "end_bound": []}],
                "sampling_rate": 0.80,
                "sidecar_bytes": sidecar_3,
            },
        ]
        script_path, cert_dir, manifest_path, trace_dir, sidecar_dir, env = (
            self._build_distributed_fixture(tmpdir, specs)
        )

        res = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--sidecar",
                sidecar_dir,
                "--require-sidecar",
                "--min-rigor",
                "0.75",
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res.returncode == 0, f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"

        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        with open(meta_file, encoding="utf-8") as f:
            meta = json.load(f)

        assert meta["telemetry"]["target_min_log10"] == 30
        assert meta["telemetry"]["target_max_log10"] == 45
        # Leaf-specific hashes must be stripped from top-level envelope telemetry
        assert "trace_hash" not in meta["telemetry"]
        assert "sidecar_hash" not in meta["telemetry"]
        assert "sidecar_log_digest" not in meta["telemetry"]
        # Top-level verification_profile records minimum leaf sampling_rate
        assert meta["telemetry"]["verification_profile"]["sampling_rate"] == 0.80

        # Verify the meta-certificate directly with verify_cert.py (directory --sidecar)
        res_meta = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--sidecar",
                sidecar_dir,
                "--require-sidecar",
                "--min-rigor",
                "0.80",
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_meta.returncode == 0, (
            f"stdout:\n{res_meta.stdout}\nstderr:\n{res_meta.stderr}"
        )
        assert "=== Verifying Meta-Certificate" in res_meta.stdout
        assert "Meta-certificate signature (composite) verified." in res_meta.stdout
        assert "meta-certificate leaf trace digest(s) verified." in res_meta.stdout
        assert "certificate sidecar digest(s) verified." in res_meta.stdout
        leftover_tmp = [f for f in os.listdir(tmpdir) if f.startswith("tmp_cert_")]
        assert len(leftover_tmp) == 0

    def test_aggregation_fails_on_missing_trace_and_writes_no_meta_cert(self, tmp_path):
        tmpdir = str(tmp_path)
        specs = [
            {
                "idx": 1,
                "t_min": 30,
                "t_max": 35,
                "path_ranges": [{"start_bound": [], "end_bound": [2]}],
                "write_trace": True,
            },
            {
                "idx": 2,
                "t_min": 35,
                "t_max": 40,
                "path_ranges": [{"start_bound": [2], "end_bound": []}],
                "write_trace": False,
            },
        ]
        script_path, cert_dir, manifest_path, trace_dir, _, env = (
            self._build_distributed_fixture(tmpdir, specs)
        )

        res = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res.returncode != 0
        assert not os.path.exists(os.path.join(tmpdir, "meta_certificate.json"))

    def test_aggregation_and_meta_fail_on_low_rigor_and_missing_profile(self, tmp_path):
        tmpdir = str(tmp_path)
        specs = [
            {
                "idx": 1,
                "t_min": 30,
                "t_max": 35,
                "path_ranges": [{"start_bound": [], "end_bound": [2]}],
                "sampling_rate": 0.95,
            },
            {
                "idx": 2,
                "t_min": 35,
                "t_max": 40,
                "path_ranges": [{"start_bound": [2], "end_bound": []}],
                "sampling_rate": 0.40,
            },
        ]
        script_path, cert_dir, manifest_path, trace_dir, _, env = (
            self._build_distributed_fixture(tmpdir, specs)
        )

        # Aggregation fails when --min-rigor exceeds leaf 1's 0.40
        res_agg_fail = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--min-rigor",
                "0.50",
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_agg_fail.returncode != 0
        assert not os.path.exists(os.path.join(tmpdir, "meta_certificate.json"))

        # Aggregate with --min-rigor 0.30 succeeds
        res_agg_ok = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--min-rigor",
                "0.30",
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_agg_ok.returncode == 0
        meta_file = os.path.join(tmpdir, "meta_certificate.json")
        assert os.path.exists(meta_file)

        # Verifying meta-certificate with --min-rigor 0.50 fails on leaf 1
        res_meta_fail = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--min-rigor",
                "0.50",
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_meta_fail.returncode != 0
        assert "below the required minimum threshold" in (
            res_meta_fail.stderr + res_meta_fail.stdout
        )

        # Also test missing verification_profile on a leaf fails --min-rigor
        tmpdir2 = str(tmp_path / "missing_prof")
        os.mkdir(tmpdir2)
        specs_no_prof = [
            {
                "idx": 1,
                "t_min": 30,
                "t_max": 35,
                "path_ranges": [{"start_bound": [], "end_bound": [2]}],
                "sampling_rate": 0.95,
            },
            {
                "idx": 2,
                "t_min": 35,
                "t_max": 40,
                "path_ranges": [{"start_bound": [2], "end_bound": []}],
                "sampling_rate": None,
            },
        ]
        script_path2, cert_dir2, manifest_path2, trace_dir2, _, env2 = (
            self._build_distributed_fixture(tmpdir2, specs_no_prof)
        )
        res_no_prof = subprocess.run(
            [
                sys.executable,
                script_path2,
                "--cert",
                cert_dir2,
                "--manifest",
                manifest_path2,
                "--trace",
                trace_dir2,
                "--min-rigor",
                "0.10",
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir2,
            capture_output=True,
            text=True,
            env=env2,
        )
        assert res_no_prof.returncode != 0
        assert not os.path.exists(os.path.join(tmpdir2, "meta_certificate.json"))

    def test_aggregation_and_meta_fail_on_bad_or_missing_sidecar(self, tmp_path):
        tmpdir = str(tmp_path)
        sidecar_1 = (
            json.dumps({"event": "overflow", "p": "1000003", "pow": 30}) + "\n"
        ).encode("utf-8")
        sidecar_2 = (
            json.dumps({"event": "overflow", "p": "1000033", "pow": 30}) + "\n"
        ).encode("utf-8")
        specs = [
            {
                "idx": 1,
                "t_min": 30,
                "t_max": 35,
                "path_ranges": [{"start_bound": [], "end_bound": [2]}],
                "sidecar_bytes": sidecar_1,
            },
            {
                "idx": 2,
                "t_min": 35,
                "t_max": 40,
                "path_ranges": [{"start_bound": [2], "end_bound": []}],
                "sidecar_bytes": sidecar_2,
            },
        ]
        script_path, cert_dir, manifest_path, trace_dir, sidecar_dir, env = (
            self._build_distributed_fixture(tmpdir, specs)
        )

        # Corrupt leaf 2's sidecar file on disk
        sidecar_2_path = os.path.join(sidecar_dir, "sidecar_2.log")
        with open(sidecar_2_path, "wb") as sf:
            sf.write(
                (json.dumps({"event": "overflow", "p": "11", "pow": 2}) + "\n").encode(
                    "utf-8"
                )
            )

        res_bad_agg = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--sidecar",
                sidecar_dir,
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_bad_agg.returncode != 0
        assert not os.path.exists(os.path.join(tmpdir, "meta_certificate.json"))

        # Restore sidecar 2, aggregate using multiple explicit --sidecar file arguments
        with open(sidecar_2_path, "wb") as sf:
            sf.write(sidecar_2)
        sidecar_1_path = os.path.join(sidecar_dir, "sidecar_1.log")
        res_ok_agg = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--sidecar",
                sidecar_1_path,
                sidecar_2_path,
                "--require-sidecar",
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_ok_agg.returncode == 0
        meta_file = os.path.join(tmpdir, "meta_certificate.json")

        # Now verify meta_certificate with only sidecar_1 -> must fail on leaf 2
        res_meta_missing_sc = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--sidecar",
                sidecar_1_path,
                "--allow-logic-mismatch",
            ],
            cwd=tmpdir,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_meta_missing_sc.returncode != 0

    def test_aggregation_and_meta_reject_truncated_and_heterogeneous_bounds(
        self, tmp_path
    ):
        # 1. Heterogeneous bounds (even with --allow-truncated-bounds) must fail aggregation
        dir_het = str(tmp_path / "heterogeneous")
        os.mkdir(dir_het)
        specs_het = [
            {
                "idx": 1,
                "t_min": 30,
                "t_max": 35,
                "path_ranges": [{"start_bound": [], "end_bound": [2]}],
                "sieve_limit": 1000,
                "max_exponent": 4,
            },
            {
                "idx": 2,
                "t_min": 35,
                "t_max": 40,
                "path_ranges": [{"start_bound": [2], "end_bound": []}],
                "sieve_limit": 2000,
                "max_exponent": 4,
            },
        ]
        script_path, cert_dir, manifest_path, trace_dir, _, env = (
            self._build_distributed_fixture(dir_het, specs_het)
        )
        res_het = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--allow-truncated-bounds",
                "--allow-logic-mismatch",
            ],
            cwd=dir_het,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_het.returncode != 0
        assert "heterogeneous 'sieve_limit'" in res_het.stderr
        assert not os.path.exists(os.path.join(dir_het, "meta_certificate.json"))

        # 2. Homogeneous truncated bounds rejected by default, allowed with --allow-truncated-bounds
        dir_trunc = str(tmp_path / "truncated")
        os.mkdir(dir_trunc)
        specs_trunc = [
            {
                "idx": 1,
                "t_min": 30,
                "t_max": 35,
                "path_ranges": [{"start_bound": [], "end_bound": [2]}],
                "sieve_limit": 250000,
                "max_exponent": 4,
            },
            {
                "idx": 2,
                "t_min": 35,
                "t_max": 40,
                "path_ranges": [{"start_bound": [2], "end_bound": []}],
                "sieve_limit": 250000,
                "max_exponent": 4,
            },
        ]
        script_path, cert_dir, manifest_path, trace_dir, _, env = (
            self._build_distributed_fixture(dir_trunc, specs_trunc)
        )
        res_trunc_fail = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--allow-logic-mismatch",
            ],
            cwd=dir_trunc,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_trunc_fail.returncode != 0
        assert "--allow-truncated-bounds" in res_trunc_fail.stderr
        assert not os.path.exists(os.path.join(dir_trunc, "meta_certificate.json"))

        res_trunc_ok = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                cert_dir,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--allow-truncated-bounds",
                "--allow-logic-mismatch",
            ],
            cwd=dir_trunc,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_trunc_ok.returncode == 0
        meta_file = os.path.join(dir_trunc, "meta_certificate.json")

        # Meta-certificate with truncated bounds also rejected by default
        res_meta_trunc_fail = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--allow-logic-mismatch",
            ],
            cwd=dir_trunc,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_meta_trunc_fail.returncode != 0
        assert "--allow-truncated-bounds" in res_meta_trunc_fail.stderr

        # And passes with --allow-truncated-bounds
        res_meta_trunc_ok = subprocess.run(
            [
                sys.executable,
                script_path,
                "--cert",
                meta_file,
                "--manifest",
                manifest_path,
                "--trace",
                trace_dir,
                "--allow-truncated-bounds",
                "--allow-logic-mismatch",
            ],
            cwd=dir_trunc,
            capture_output=True,
            text=True,
            env=env,
        )
        assert res_meta_trunc_ok.returncode == 0


class TestMetaCertificateIsolation:
    def _create_meta_cert_setup(self, tmpdir):
        cert_dir = os.path.join(tmpdir, "certs")
        os.mkdir(cert_dir)
        manifest = make_manifest()
        write_mock_manifest_files(tmpdir, manifest)

        bounds_content = b'{"dummy": "bounds"}'
        with open(os.path.join(tmpdir, "bounds_manifest.json"), "wb") as bf:
            bf.write(bounds_content)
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
                        "verification_status": f"lean: {manifest['theorems'][0]['name']}",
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
                "math_interruptions": tel["math_interruptions"],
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
                "--trace",
                trace_dir,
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
        with open(meta_file) as f:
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
            for _level in range(5):
                current_node = {
                    "meta_manifest_hash": manifest_hash,
                    "aggregated_signatures": [leaf_cert["signature"]],
                    "total_nodes": 1,
                    "node_certificates": [current_node],
                    "telemetry": leaf_cert["telemetry"],
                }

            from verify_cert import verify_meta_certificate

            with (
                mock.patch("verify_cert.verify_certificate", return_value=leaf_cert),
                mock.patch("verify_cert.verify_telemetry_paths"),
                mock.patch("verify_cert.check_continuity"),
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
        for _level in range(7):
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
            with (
                mock.patch("verify_cert.verify_certificate", return_value=leaf_cert),
                mock.patch("verify_cert.verify_telemetry_paths"),
                mock.patch("verify_cert.check_continuity"),
                pytest.raises(
                    CertificateValidationError, match="meta_manifest_hash mismatch"
                ),
            ):
                verify_meta_certificate(current_node, manifest_path, current_depth=0)
        finally:
            os.environ.pop("UALBF_TRUSTED_PUBLIC_KEY", None)
