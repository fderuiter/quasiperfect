import os
import sys
import subprocess
import shutil
import json
from pathlib import Path

PROJECT_DIR = Path(__file__).parent.parent
SCRIPT_PATH = PROJECT_DIR / "scripts" / "fetch_proofwidgets_assets.sh"


def _get_online_env():
    env = os.environ.copy()
    env["OFFLINE"] = "0"
    env["LAKE_OFFLINE"] = "0"
    env["FORCE_OFFLINE"] = "0"
    env.pop("NIX_BUILD_TOP", None)
    return env


def test_script_exists_and_executable():
    assert SCRIPT_PATH.exists()
    assert os.access(SCRIPT_PATH, os.X_OK)


def test_offline_mock_bundle_generation(tmp_path):
    # Set up lake-manifest.json
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    env = os.environ.copy()
    env["OFFLINE"] = "1"

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    assert "Offline mode active" in res.stdout or "mock bundle generated" in res.stdout

    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    assert js_dir.exists()
    assert (js_dir / "index.js").exists()
    assert (js_dir / "lake.trace").exists()
    assert len((js_dir / "index.js").read_text()) > 0
    assert (
        "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8"
        in (js_dir / "lake.trace").read_text()
    )


def test_reuse_existing_verified_local_assets(tmp_path):
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    js_dir.mkdir(parents=True)
    existing_content = "// pre-existing verified asset bundle\nexport default {};\n"
    (js_dir / "index.js").write_text(existing_content)

    env = os.environ.copy()
    env["OFFLINE"] = "1"

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    assert "Valid local assets found" in res.stdout
    assert (js_dir / "index.js").read_text() == existing_content
    assert (js_dir / "lake.trace").exists()
    assert (
        "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8"
        in (js_dir / "lake.trace").read_text()
    )


def test_online_download_fallback_when_unverified_or_404(tmp_path):
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    env = _get_online_env()

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    assert (
        "offline fallback" in res.stdout.lower() or "mock bundle" in res.stdout.lower()
    )
    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    assert (js_dir / "index.js").exists()
    assert (js_dir / "lake.trace").exists()


def test_unlisted_tag_missing_sha256_fails(tmp_path):
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.100",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    env = _get_online_env()
    env.pop("PROOFWIDGETS_SHA256", None)

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 1
    assert "Missing expected SHA256 checksum" in res.stderr
    assert "v0.0.100" in res.stderr


def test_sha256_checksum_mismatch_fails(tmp_path):
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    # Setup mock curl
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    tar_content_dir = tmp_path / "tar_src"
    tar_content_dir.mkdir()
    (tar_content_dir / "index.js").write_text("// test bundle\nexport default {};\n")

    tar_path = tmp_path / "dummy.tar.gz"
    subprocess.run(
        ["tar", "-czf", str(tar_path), "-C", str(tar_content_dir), "index.js"],
        check=True,
    )

    curl_mock = bin_dir / "curl"
    curl_mock.write_text(f"""#!/usr/bin/env bash
for arg in "$@"; do
    if [[ "$arg" == *.tar.gz ]]; then
        cp "{tar_path}" "$arg"
        exit 0
    fi
done
exit 0
""")
    curl_mock.chmod(0o755)

    env = _get_online_env()
    env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
    env["PROOFWIDGETS_SHA256"] = (
        "0000000000000000000000000000000000000000000000000000000000000000"
    )

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 1
    assert "checksum mismatch" in res.stderr.lower()
    assert (
        "0000000000000000000000000000000000000000000000000000000000000000" in res.stderr
    )
    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    assert not (js_dir / "index.js").exists()


def test_sha256_checksum_match_succeeds(tmp_path):
    import hashlib

    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    tar_content_dir = tmp_path / "tar_src"
    tar_content_dir.mkdir()
    (tar_content_dir / "index.js").write_text("// test bundle\nexport default {};\n")

    tar_path = tmp_path / "dummy.tar.gz"
    subprocess.run(
        ["tar", "-czf", str(tar_path), "-C", str(tar_content_dir), "index.js"],
        check=True,
    )
    actual_hash = hashlib.sha256(tar_path.read_bytes()).hexdigest()

    curl_mock = bin_dir / "curl"
    curl_mock.write_text(f"""#!/usr/bin/env bash
for arg in "$@"; do
    if [[ "$arg" == *.tar.gz ]]; then
        cp "{tar_path}" "$arg"
        exit 0
    fi
done
exit 0
""")
    curl_mock.chmod(0o755)

    env = _get_online_env()
    env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
    env["PROOFWIDGETS_SHA256"] = actual_hash

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    assert (js_dir / "index.js").exists()
    assert (js_dir / "lake.trace").exists()


def test_manifest_path_with_quotes_and_injection(tmp_path):
    special_dir = tmp_path / "path_with_'quote'_and_$(injection)"
    special_dir.mkdir(parents=True)
    manifest_file = special_dir / "lake-manifest.json"

    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.92",
                "rev": "custom_rev_12345",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    js_dir = (
        special_dir / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    )
    js_dir.mkdir(parents=True)
    (js_dir / "index.js").write_text("// pre-existing asset\n")

    env = os.environ.copy()
    env["OFFLINE"] = "1"

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    assert js_dir.exists()
    assert (js_dir / "lake.trace").exists()
    assert "custom_rev_12345" in (js_dir / "lake.trace").read_text()


def test_compute_sha256_python_fallback_with_special_chars(tmp_path):
    special_file = tmp_path / "test_'quote'_file.bin"
    content = b"hello world test content"
    special_file.write_bytes(content)

    import hashlib

    expected_hash = hashlib.sha256(content).hexdigest()

    dummy_bin_dir = tmp_path / "bin"
    dummy_bin_dir.mkdir()
    python3_real = sys.executable
    (dummy_bin_dir / "python3").write_text(f'#!/bin/sh\nexec "{python3_real}" "$@"\n')
    (dummy_bin_dir / "python3").chmod(0o755)

    for cmd in ["bash", "python", "awk", "mkdir", "cat", "echo"]:
        cmd_path = shutil.which(cmd)
        if cmd_path:
            os.symlink(cmd_path, dummy_bin_dir / cmd)

    env = os.environ.copy()
    env["PATH"] = str(dummy_bin_dir)
    env["TARGET_FILE"] = str(special_file)

    script_text = SCRIPT_PATH.read_text()
    func_lines = []
    in_func = False
    for line in script_text.splitlines():
        if "compute_sha256() {" in line:
            in_func = True
            continue
        if in_func:
            if line.strip() == "}":
                break
            func_lines.append(line)

    func_body = "\n".join(func_lines)
    bash_script = (
        "compute_sha256() {\n" + func_body + '\n}\ncompute_sha256 "$TARGET_FILE"'
    )

    res = subprocess.run(
        ["bash", "-c", bash_script],
        env=env,
        capture_output=True,
        text=True,
    )

    assert (
        res.returncode == 0
    ), f"res failed with stderr: {res.stderr!r}, stdout: {res.stdout!r}"
    assert res.stdout.strip() == expected_hash


def test_nix_build_top_forces_offline_when_net_not_allowed(tmp_path):
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    env = os.environ.copy()
    env["NIX_BUILD_TOP"] = "/build"
    env.pop("PROOFWIDGETS_ALLOW_NET", None)
    env["OFFLINE"] = "0"
    env["LAKE_OFFLINE"] = "0"
    env["FORCE_OFFLINE"] = "0"

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    assert "Offline mode active" in res.stdout
    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    assert (js_dir / "index.js").exists()


def test_nix_build_top_allows_net_when_proofwidgets_allow_net_is_1(tmp_path):
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    env = os.environ.copy()
    env["NIX_BUILD_TOP"] = "/build"
    env["PROOFWIDGETS_ALLOW_NET"] = "1"
    env["OFFLINE"] = "0"
    env["LAKE_OFFLINE"] = "0"
    env["FORCE_OFFLINE"] = "0"

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    assert "Offline mode active" not in res.stdout
    assert (
        "offline fallback" in res.stdout.lower() or "mock bundle" in res.stdout.lower()
    )
    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    assert (js_dir / "index.js").exists()


def test_direct_offline_override_takes_precedence_over_allow_net(tmp_path):
    manifest_file = tmp_path / "lake-manifest.json"
    manifest_data = {
        "packages": [
            {
                "name": "proofwidgets",
                "inputRev": "v0.0.99",
                "rev": "a84b3e2475d5c5ab979567b1ad8aea21b764bcf8",
            }
        ]
    }
    manifest_file.write_text(json.dumps(manifest_data))

    env = os.environ.copy()
    env["NIX_BUILD_TOP"] = "/build"
    env["PROOFWIDGETS_ALLOW_NET"] = "1"
    env["OFFLINE"] = "1"

    res = subprocess.run(
        ["bash", str(SCRIPT_PATH), str(manifest_file)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )

    assert res.returncode == 0
    assert "Offline mode active" in res.stdout
    js_dir = tmp_path / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "js"
    assert (js_dir / "index.js").exists()
