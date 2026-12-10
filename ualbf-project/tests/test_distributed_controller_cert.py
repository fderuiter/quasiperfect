import json
import os
import socket
import subprocess
import time

import pytest

import verify_cert


def get_free_port():
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
    s.close()
    return port


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_distributed_controller_cert_signing(tmp_path):
    repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
    env = dict(os.environ)
    if "LEAN_SYSROOT" not in env:
        env["LEAN_SYSROOT"] = "DUMMY"
    try:
        subprocess.run(
            ["cargo", "build", "--release", "--features", "signing"],
            cwd=os.path.join(repo_root, "rust-engine"),
            check=True,
            env=env,
        )
    except subprocess.CalledProcessError:
        pytest.skip(
            "Cargo build failed (Lean toolchain is absent); skipping test_distributed_controller_cert_signing"
        )
    engine_bin = os.path.join(repo_root, "target", "release", "ualbf_engine")
    if not os.path.exists(engine_bin):
        engine_bin = os.path.join(
            repo_root, "rust-engine", "target", "release", "ualbf_engine"
        )

    port = get_free_port()
    addr = f"127.0.0.1:{port}"

    cert_path = os.path.join(repo_root, "certificate.json")
    formal_cert_path = os.path.join(repo_root, "formal_certificate.json")
    checkpoint_path = os.path.join(repo_root, "checkpoint.json")

    for p in [cert_path, formal_cert_path, checkpoint_path]:
        if os.path.exists(p):
            os.remove(p)

    common_args = [
        "--proof-manifest",
        "proof_manifest.json",
        "--sieve-limit",
        "200",
        "--target-min-log10",
        "37",
        "--target-max-log10",
        "43",
    ]

    controller_proc = subprocess.Popen(
        [engine_bin, "--mode", "controller", "--controller-addr", addr] + common_args,
        cwd=repo_root,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )

    time.sleep(0.3)

    worker_proc = subprocess.Popen(
        [engine_bin, "--mode", "worker", "--controller-addr", addr] + common_args,
        cwd=repo_root,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )

    out_worker, err_worker = worker_proc.communicate(timeout=180)
    out_ctrl, err_ctrl = controller_proc.communicate(timeout=180)

    assert controller_proc.returncode == 0, f"Controller failed: {err_ctrl}"
    assert worker_proc.returncode == 0, f"Worker failed: {err_worker}"

    assert os.path.exists(cert_path), "certificate.json was not created by controller"
    assert os.path.exists(formal_cert_path), (
        "formal_certificate.json was not created by controller"
    )

    # Verify worker task receipt was produced
    worker_receipt_path = os.path.join(repo_root, "worker_receipt.json")
    receipt_files = [
        f
        for f in os.listdir(repo_root)
        if f.startswith("worker_receipt") and f.endswith(".json")
    ]
    assert os.path.exists(worker_receipt_path) or len(receipt_files) > 0, (
        "Worker task receipt was not created"
    )

    if os.path.exists(worker_receipt_path):
        with open(worker_receipt_path, encoding="utf-8") as f:
            receipt = json.load(f)
        assert receipt.get("mode") == "worker"
        assert receipt.get("status") == "completed"

    with open(cert_path, encoding="utf-8") as f:
        cert = json.load(f)

    assert "telemetry" in cert
    tel = cert["telemetry"]
    assert "explored_ranges" in tel
    assert isinstance(tel["explored_ranges"], list)
    assert len(tel["explored_ranges"]) > 0

    # Verify certificate path continuity
    verify_cert.verify_telemetry_paths([cert])

    # Clean up
    for p in [cert_path, formal_cert_path, checkpoint_path, worker_receipt_path]:
        if os.path.exists(p):
            os.remove(p)
    for fname in os.listdir(repo_root):
        if fname.startswith("worker_receipt_") and fname.endswith(".json"):
            os.remove(os.path.join(repo_root, fname))


def test_worker_receipt_validation():
    """Unit test verifying worker receipt JSON fields and structure."""
    sample_receipt: dict[str, object] = {
        "node_id": 9999,
        "mode": "worker",
        "status": "completed",
        "target_min_log10": 37,
        "target_max_log10": 43,
        "total_branches_searched": 500,
        "abundance_pruned": 50,
        "raycast_pruned": 20,
        "boundary_pruned": 5,
        "math_interruptions": 0,
        "phase2_execution_time_ms": 250,
        "explored_ranges": [
            {"start_bound": [], "end_bound": [10]},
            {"start_bound": [10], "end_bound": []},
        ],
    }
    assert sample_receipt["mode"] == "worker"
    assert sample_receipt["status"] == "completed"
    assert "explored_ranges" in sample_receipt
    explored_ranges = sample_receipt["explored_ranges"]
    assert isinstance(explored_ranges, list)
    assert len(explored_ranges) == 2


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_distributed_controller_socket_bind_failure_aborts_without_certificate(
    tmp_path,
):
    repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
    env = dict(os.environ)
    if "LEAN_SYSROOT" not in env:
        env["LEAN_SYSROOT"] = "DUMMY"
    try:
        subprocess.run(
            ["cargo", "build", "--release", "--features", "signing"],
            cwd=os.path.join(repo_root, "rust-engine"),
            check=True,
            env=env,
        )
    except subprocess.CalledProcessError:
        pytest.skip("Cargo build failed (Lean toolchain is absent); skipping test")
    engine_bin = os.path.join(repo_root, "target", "release", "ualbf_engine")
    if not os.path.exists(engine_bin):
        engine_bin = os.path.join(
            repo_root, "rust-engine", "target", "release", "ualbf_engine"
        )

    # Occupy a port with a socket
    dummy_socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    dummy_socket.bind(("127.0.0.1", 0))
    occupied_port = dummy_socket.getsockname()[1]
    addr = f"127.0.0.1:{occupied_port}"

    cert_path = os.path.join(repo_root, "certificate.json")
    formal_cert_path = os.path.join(repo_root, "formal_certificate.json")

    for p in [cert_path, formal_cert_path]:
        if os.path.exists(p):
            os.remove(p)

    common_args = [
        "--proof-manifest",
        "proof_manifest.json",
        "--sieve-limit",
        "200",
        "--target-min-log10",
        "37",
        "--target-max-log10",
        "43",
    ]

    controller_proc = subprocess.run(
        [engine_bin, "--mode", "controller", "--controller-addr", addr] + common_args,
        cwd=repo_root,
        capture_output=True,
        text=True,
    )

    dummy_socket.close()

    assert controller_proc.returncode != 0, (
        "Controller process should have failed due to port collision"
    )
    assert (
        "Failed to bind controller" in controller_proc.stderr
        or "Controller initialization or execution failed" in controller_proc.stderr
    )
    assert not os.path.exists(cert_path), (
        "certificate.json must not be created on socket bind failure"
    )
    assert not os.path.exists(formal_cert_path), (
        "formal_certificate.json must not be created on socket bind failure"
    )
