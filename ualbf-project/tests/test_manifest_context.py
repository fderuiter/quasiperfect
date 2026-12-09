"""
Regression and negative tests for run-scoped VerifiedManifestContext,
in-memory leaf validation, and O(1) shared proof setup across N leaves.
"""

import builtins
import dataclasses
import hashlib
import json
import os
import tempfile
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

import cert_util
import hash_util
import verify_cert

PROJECT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REAL_MANIFEST_PATH = os.path.join(PROJECT_DIR, "proof_manifest.json")


def _sign_leaf(
    priv: Ed25519PrivateKey,
    pub_hex: str,
    manifest_hash: str,
    logic_hash: str,
    index: int,
    total_leaves: int,
    ext_hash: str | None = None,
    tamper_sig: bool = False,
    trace_hash: str = "",
) -> dict:
    start_b = [] if index == 0 else [index]
    end_b = [] if index == total_leaves - 1 else [index + 1]
    tel = {
        "target_min_log10": 35 + index,
        "target_max_log10": 36 + index,
        "sieve_limit": 0,
        "max_exponent": 0,
        "prefix_stop": 100000000000,
        "total_branches_searched": 100 + index,
        "abundance_pruned": 10,
        "search_space_density": 0.0042,
        "phase2_execution_time_ms": 100,
        "total_execution_time_ms": 120,
        "raycast_pruned": 5,
        "math_interruptions": 0,
        "trace_hash": trace_hash,
        "path_ranges": [{"start_bound": start_b, "end_bound": end_b}],
    }
    map_obj: dict = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": logic_hash,
        "total_branches_searched": tel["total_branches_searched"],
        "target_min_log10": tel["target_min_log10"],
        "target_max_log10": tel["target_max_log10"],
        "trace_hash": trace_hash,
        "factorization_depth": 0,
        "math_interruptions": tel["math_interruptions"],
        "path_ranges": tel["path_ranges"],
    }
    if ext_hash is not None:
        map_obj["verified_extension_hash"] = ext_hash

    payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
    sig_bytes = bytearray(priv.sign(payload.encode("utf-8")))
    if tamper_sig:
        sig_bytes[0] ^= 0xFF

    cert: dict = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": logic_hash,
        "public_key": pub_hex,
        "signature": sig_bytes.hex(),
        "engine_version": "1.0.0",
        "commit_hash": "0" * 40,
        "telemetry": tel,
    }
    if ext_hash is not None:
        cert["verified_extension_hash"] = ext_hash
    return cert


def _build_meta(manifest_hash: str, leaves: list[dict]) -> dict:
    return {
        "meta_manifest_hash": manifest_hash,
        "aggregated_signatures": [c["signature"] for c in leaves],
        "telemetry": {
            "target_min_log10": leaves[0]["telemetry"]["target_min_log10"],
            "target_max_log10": leaves[-1]["telemetry"]["target_max_log10"],
            "total_branches_searched": sum(
                c["telemetry"]["total_branches_searched"] for c in leaves
            ),
            "abundance_pruned": sum(c["telemetry"]["abundance_pruned"] for c in leaves),
            "raycast_pruned": sum(c["telemetry"]["raycast_pruned"] for c in leaves),
            "phase2_execution_time_ms": sum(
                c["telemetry"]["phase2_execution_time_ms"] for c in leaves
            ),
            "total_execution_time_ms": sum(
                c["telemetry"]["total_execution_time_ms"] for c in leaves
            ),
            "math_interruptions": 0,
        },
        "total_nodes": len(leaves),
        "node_certificates": leaves,
    }


def _instrument_io():
    counts = {
        "manifest_reads": 0,
        "manifest_parses": 0,
        "lean_reads": 0,
        "hash_tcb": 0,
        "temp_dirs": 0,
        "temp_writes": 0,
    }
    orig_open = builtins.open
    orig_loads = cert_util.BoundedJSONLoader.loads
    orig_hash_tcb = cert_util.hash_tcb
    orig_tmp = tempfile.TemporaryDirectory

    def counting_open(file, *args, **kwargs):
        p = os.fspath(file) if isinstance(file, (str, bytes, os.PathLike)) else ""
        if isinstance(p, bytes):
            p = p.decode("utf-8", errors="replace")
        mode = args[0] if args else kwargs.get("mode", "r")
        if p.endswith("proof_manifest.json"):
            counts["manifest_reads"] += 1
        elif p.endswith(".lean"):
            counts["lean_reads"] += 1
        if "w" in mode and "tmp_cert" in p:
            counts["temp_writes"] += 1
        return orig_open(file, *args, **kwargs)

    def counting_loads(self, s, **kwargs):
        res = orig_loads(self, s, **kwargs)
        if isinstance(res, dict) and "proof_files" in res and "theorems" in res:
            counts["manifest_parses"] += 1
        return res

    def counting_hash_tcb(*args, **kwargs):
        counts["hash_tcb"] += 1
        return orig_hash_tcb(*args, **kwargs)

    def counting_tmp(*args, **kwargs):
        counts["temp_dirs"] += 1
        return orig_tmp(*args, **kwargs)

    return counts, counting_open, counting_loads, counting_hash_tcb, counting_tmp


def _make_isolated_manifest_workspace(tmp_path):
    """Creates an isolated workspace with bounds_manifest.json, a .lean file, and proof_manifest.json."""
    lean_dir = tmp_path / "lean4-proofs" / "UALBF" / "Pure"
    lean_dir.mkdir(parents=True)
    lean_file = lean_dir / "Sample.lean"
    lean_content = b"theorem sample_thm : True := trivial\n"
    lean_file.write_bytes(lean_content)
    lean_hash = hashlib.sha256(lean_content).hexdigest()

    bounds_path = tmp_path / "bounds_manifest.json"
    bounds_content = json.dumps(
        {
            "search_bounds": {
                "target_min_log10": {"value": 35},
                "target_max_log10": {"value": 37},
            }
        }
    ).encode("utf-8")
    bounds_path.write_bytes(bounds_content)
    bounds_hash = hashlib.sha256(bounds_content).hexdigest()

    manifest = {
        "bounds_manifest_hash": bounds_hash,
        "proof_files": [
            {"file": "UALBF/Pure/Sample.lean", "checksum": lean_hash},
        ],
        "theorems": [
            {
                "name": "UALBF.Pure.Sample.sample_thm",
                "file": "UALBF/Pure/Sample.lean",
                "status": "proven",
                "checksum": lean_hash,
            },
            {
                "name": "UALBF.Pure.Sample.sample_thm_2",
                "file": "UALBF/Pure/Sample.lean",
                "status": "proven",
                "checksum": lean_hash,
            },
        ],
    }
    manifest_path = tmp_path / "proof_manifest.json"
    manifest_bytes = json.dumps(manifest).encode("utf-8")
    manifest_path.write_bytes(manifest_bytes)
    manifest_hash = hashlib.sha256(manifest_bytes).hexdigest()
    return str(manifest_path), manifest_hash, lean_file


class TestReadAndHashCounts:
    def test_single_verify_certificate_reads_manifest_and_lean_once(
        self, tmp_path, monkeypatch
    ):
        with open(REAL_MANIFEST_PATH, encoding="utf-8") as f:
            real_manifest = json.load(f)
        expected_lean_files = len(real_manifest["proof_files"])
        mhash = hash_util.hash_file_bounded(REAL_MANIFEST_PATH)
        tcb_hash = cert_util.hash_tcb(PROJECT_DIR)

        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)
        # Point Rust fallback env var at nonexistent path to prove Rust skips disk read
        monkeypatch.setenv(
            "UALBF_PROOF_MANIFEST", "/nonexistent/rust_must_not_read_manifest.json"
        )

        leaf = _sign_leaf(priv, pub_hex, mhash, tcb_hash, 0, 1)
        cert_path = tmp_path / "leaf_0.json"
        cert_path.write_text(json.dumps(leaf), encoding="utf-8")

        counts, c_open, c_loads, c_tcb, c_tmp = _instrument_io()
        with (
            mock.patch("builtins.open", side_effect=c_open),
            mock.patch.object(cert_util.BoundedJSONLoader, "loads", c_loads),
            mock.patch("cert_util.hash_tcb", side_effect=c_tcb),
            mock.patch("tempfile.TemporaryDirectory", side_effect=c_tmp),
        ):
            res = verify_cert.verify_certificate(str(cert_path), REAL_MANIFEST_PATH)

        assert res["manifest_hash"] == mhash
        assert counts["manifest_reads"] == 1
        assert counts["manifest_parses"] == 1
        assert counts["lean_reads"] == expected_lean_files
        assert counts["hash_tcb"] == 1
        assert counts["temp_dirs"] == 0
        assert counts["temp_writes"] == 0

    def test_20_leaf_meta_certificate_o1_shared_reads_and_zero_temp_files(
        self, monkeypatch
    ):
        with open(REAL_MANIFEST_PATH, encoding="utf-8") as f:
            real_manifest = json.load(f)
        expected_lean_files = len(real_manifest["proof_files"])
        mhash = hash_util.hash_file_bounded(REAL_MANIFEST_PATH)
        tcb_hash = cert_util.hash_tcb(PROJECT_DIR)

        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)
        monkeypatch.setenv(
            "UALBF_PROOF_MANIFEST", "/nonexistent/rust_must_not_read_manifest.json"
        )

        leaves = [_sign_leaf(priv, pub_hex, mhash, tcb_hash, i, 20) for i in range(20)]
        meta = _build_meta(mhash, leaves)

        counts, c_open, c_loads, c_tcb, c_tmp = _instrument_io()
        with (
            mock.patch("builtins.open", side_effect=c_open),
            mock.patch.object(cert_util.BoundedJSONLoader, "loads", c_loads),
            mock.patch("cert_util.hash_tcb", side_effect=c_tcb),
            mock.patch("tempfile.TemporaryDirectory", side_effect=c_tmp),
        ):
            verified = verify_cert.verify_meta_certificate(meta, REAL_MANIFEST_PATH)

        assert len(verified) == 20
        assert counts["manifest_reads"] == 1
        assert counts["manifest_parses"] == 1
        assert counts["lean_reads"] == expected_lean_files
        assert counts["hash_tcb"] == 1
        assert counts["temp_dirs"] == 0
        assert counts["temp_writes"] == 0

    def test_20_file_cli_batch_run_o1_shared_reads(self, tmp_path, monkeypatch):
        with open(REAL_MANIFEST_PATH, encoding="utf-8") as f:
            real_manifest = json.load(f)
        expected_lean_files = len(real_manifest["proof_files"])
        mhash = hash_util.hash_file_bounded(REAL_MANIFEST_PATH)
        tcb_hash = cert_util.hash_tcb(PROJECT_DIR)

        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)
        monkeypatch.setenv(
            "UALBF_PROOF_MANIFEST", "/nonexistent/rust_must_not_read_manifest.json"
        )

        certs_dir = tmp_path / "batch_certs"
        certs_dir.mkdir()
        traces_dir = tmp_path / "batch_traces"
        traces_dir.mkdir()
        proven_theorem = next(
            t["name"] for t in real_manifest["theorems"] if t.get("status") == "proven"
        )
        for i in range(20):
            trace_line = (
                json.dumps(
                    {
                        "work_unit_id": i,
                        "step_index": 0,
                        "reason": "target_bound",
                        "event_kind": "prune",
                        "verification_status": f"lean: {proven_theorem}",
                    }
                )
                + "\n"
            )
            (traces_dir / f"trace_{i:02d}.jsonl").write_text(
                trace_line, encoding="utf-8"
            )
            t_hash = hashlib.sha256(trace_line.encode("utf-8")).hexdigest()
            leaf = _sign_leaf(priv, pub_hex, mhash, tcb_hash, i, 20, trace_hash=t_hash)
            (certs_dir / f"leaf_{i:02d}.json").write_text(
                json.dumps(leaf), encoding="utf-8"
            )

        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(
            "sys.argv",
            [
                "verify_cert.py",
                "--cert",
                str(certs_dir),
                "--manifest",
                REAL_MANIFEST_PATH,
                "--trace",
                str(traces_dir),
            ],
        )

        counts, c_open, c_loads, c_tcb, c_tmp = _instrument_io()
        with (
            mock.patch("builtins.open", side_effect=c_open),
            mock.patch.object(cert_util.BoundedJSONLoader, "loads", c_loads),
            mock.patch("cert_util.hash_tcb", side_effect=c_tcb),
            mock.patch("tempfile.TemporaryDirectory", side_effect=c_tmp),
            pytest.raises(SystemExit) as exc_info,
        ):
            verify_cert.main()

        assert exc_info.value.code == 0
        assert (tmp_path / "meta_certificate.json").exists()
        assert counts["manifest_reads"] == 1
        assert counts["manifest_parses"] == 1
        assert counts["lean_reads"] == expected_lean_files
        assert counts["hash_tcb"] == 1
        assert counts["temp_dirs"] == 0
        assert counts["temp_writes"] == 0


class TestManifestContextAndHelpers:
    def test_context_immutability_and_lazy_extension_hash(self, monkeypatch):
        ctx = verify_cert.build_verified_manifest_context(REAL_MANIFEST_PATH)
        assert isinstance(ctx, cert_util.VerifiedManifestContext)

        with pytest.raises(dataclasses.FrozenInstanceError):
            ctx.manifest_hash = "tampered"  # type: ignore[misc]

        with pytest.raises(TypeError):
            ctx.file_hashes["new.lean"] = "00"  # type: ignore[index]

        # Extension hash is not computed until first leaf with verified_extension_hash
        assert ctx.computed_ext_hash is None
        with mock.patch(
            "cert_util.hash_extension_tcb", return_value="ext_digest_123"
        ) as mock_ext:
            ext1, err1 = ctx.get_or_compute_extension_hash()
            ext2, err2 = ctx.get_or_compute_extension_hash()
            assert ext1 == "ext_digest_123"
            assert ext2 == "ext_digest_123"
            assert err1 is None and err2 is None
            assert mock_ext.call_count == 1

    def test_validate_cert_json_size_limit_and_expected_manifest_hash(
        self, monkeypatch
    ):
        mhash = hash_util.hash_file_bounded(REAL_MANIFEST_PATH)
        tcb_hash = cert_util.hash_tcb(PROJECT_DIR)
        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)
        monkeypatch.setenv(
            "UALBF_PROOF_MANIFEST", "/nonexistent/rust_must_not_read_manifest.json"
        )

        leaf = _sign_leaf(priv, pub_hex, mhash, tcb_hash, 0, 1)
        leaf_json = json.dumps(leaf)

        # Valid in-memory validation with precomputed manifest hash
        validated = cert_util.validate_cert_json(
            leaf_json, trusted_public_key=pub_hex, expected_manifest_hash=mhash
        )
        assert validated["manifest_hash"] == mhash

        # Mismatched expected_manifest_hash must fail
        with pytest.raises(cert_util.CertificateValidationError):
            cert_util.validate_cert_json(
                leaf_json,
                trusted_public_key=pub_hex,
                expected_manifest_hash="0" * 64,
            )

        # Oversized payload must fail before calling native library
        monkeypatch.setattr(cert_util, "get_max_cert_size_bytes", lambda: 16)
        with pytest.raises(
            cert_util.CertificateValidationError, match="exceeds maximum allowed limit"
        ):
            cert_util.validate_cert_json(leaf_json, trusted_public_key=pub_hex)

    def test_precomputed_helper_parameters_skip_disk_reads(self):
        manifest_data = {"bounds_manifest_hash": "abc123"}
        cert = {"manifest_hash": "deadbeef"}
        # Nonexistent paths prove disk reads are skipped when precomputed args are passed
        cert_util.verify_manifest_chain(
            cert,
            "/nonexistent/proof_manifest.json",
            "/nonexistent/bounds_manifest.json",
            precomputed_manifest_hash="deadbeef",
            manifest_data=manifest_data,
            verify_bounds=False,
        )

        cache = {"UALBF/Pure/Sample.lean": "cafebabe"}
        thm = {
            "name": "UALBF.Pure.Sample.foo",
            "file": "UALBF/Pure/Sample.lean",
            "status": "proven",
            "checksum": "cafebabe",
        }
        assert (
            cert_util.compute_theorem_checksum(thm, file_hash_cache=cache) == "cafebabe"
        )
        assert cert_util.verify_theorem_checksum(thm, file_hash_cache=cache) is True

        leaf = {
            "signature": "sig0",
            "telemetry": {
                "target_min_log10": 35,
                "target_max_log10": 36,
                "total_branches_searched": 10,
                "abundance_pruned": 1,
                "raycast_pruned": 0,
                "phase2_execution_time_ms": 5,
                "total_execution_time_ms": 6,
                "math_interruptions": 0,
            },
        }
        meta = _build_meta("deadbeef", [leaf])
        res = cert_util.verify_meta_certificate_envelope(
            meta,
            "/nonexistent/proof_manifest.json",
            [leaf],
            precomputed_manifest_hash="deadbeef",
        )
        assert res["meta_manifest_hash"] == "deadbeef"


class TestSecurityAndRunIsolation:
    def test_tampered_lean_file_rejected(self, tmp_path, monkeypatch, capsys):
        manifest_path, mhash, lean_file = _make_isolated_manifest_workspace(tmp_path)
        tcb_hash = cert_util.hash_tcb(PROJECT_DIR)
        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)

        leaf = _sign_leaf(priv, pub_hex, mhash, tcb_hash, 0, 1)
        cert_path = tmp_path / "cert.json"
        cert_path.write_text(json.dumps(leaf), encoding="utf-8")

        # First run succeeds
        verify_cert.verify_certificate(str(cert_path), manifest_path)

        # Modify the .lean file between runs -> must be rejected (no cross-run caching!)
        lean_file.write_bytes(
            b"theorem sample_thm : True := by exact trivial -- tampered\n"
        )
        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_certificate(str(cert_path), manifest_path)
        assert exc_info.value.code == 1
        assert "Checksum mismatch" in capsys.readouterr().out

    def test_unmanifested_lean_file_rejected(self, tmp_path, monkeypatch, capsys):
        manifest_path, mhash, lean_file = _make_isolated_manifest_workspace(tmp_path)
        (lean_file.parent / "Rogue.lean").write_bytes(
            b"theorem rogue : True := trivial\n"
        )

        with pytest.raises(SystemExit) as exc_info:
            verify_cert.build_verified_manifest_context(manifest_path)
        assert exc_info.value.code == 1
        assert "Unmanifested proof source file" in capsys.readouterr().out

    def test_tampered_manifest_status_unverified_rejected(self, tmp_path, capsys):
        manifest_path, _, _ = _make_isolated_manifest_workspace(tmp_path)
        with open(manifest_path, encoding="utf-8") as f:
            data = json.load(f)
        data["status"] = "unverified"
        with open(manifest_path, "w", encoding="utf-8") as f:
            json.dump(data, f)

        with pytest.raises(SystemExit) as exc_info:
            verify_cert.build_verified_manifest_context(manifest_path)
        assert exc_info.value.code == 1
        assert "unverified" in capsys.readouterr().out

    def test_forged_leaf_signature_in_meta_certificate_rejected(
        self, tmp_path, monkeypatch
    ):
        manifest_path, mhash, _ = _make_isolated_manifest_workspace(tmp_path)
        tcb_hash = cert_util.hash_tcb(PROJECT_DIR)
        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)

        leaves = [
            _sign_leaf(priv, pub_hex, mhash, tcb_hash, 0, 2),
            _sign_leaf(priv, pub_hex, mhash, tcb_hash, 1, 2, tamper_sig=True),
        ]
        meta = _build_meta(mhash, leaves)

        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_meta_certificate(meta, manifest_path)
        assert exc_info.value.code == 1

    def test_mismatched_verified_logic_hash_rejected(
        self, tmp_path, monkeypatch, capsys
    ):
        manifest_path, mhash, _ = _make_isolated_manifest_workspace(tmp_path)
        priv = Ed25519PrivateKey.generate()
        pub_hex = priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
        monkeypatch.setenv("UALBF_TRUSTED_PUBLIC_KEY", pub_hex)

        leaf = _sign_leaf(priv, pub_hex, mhash, "0" * 64, 0, 1)
        cert_path = tmp_path / "cert.json"
        cert_path.write_text(json.dumps(leaf), encoding="utf-8")

        with pytest.raises(SystemExit) as exc_info:
            verify_cert.verify_certificate(str(cert_path), manifest_path)
        assert exc_info.value.code == 1
        assert "Manifest/Logic hash mismatch" in capsys.readouterr().err
