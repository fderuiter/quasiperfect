import os
import subprocess

import pytest


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_guarded_rebuild_success(isolated_workspace, tmp_path):
    """
    Test that when lake build succeeds:
    1. The targeted intermediate C-IR directories/files (like UALBF/ and Validator.c) are deleted.
    2. The build proceeds beyond lake check (even if it eventually fails on
       missing files, the custom 'FATAL: Lean proof verification failed!'
       panic is NOT triggered).
    """
    project_dir = isolated_workspace.project_dir
    lean_project_dir = project_dir / "lean4-proofs"
    ir_dir = lean_project_dir / ".lake/build/ir"

    ualbf_dir = ir_dir / "UALBF"
    ualbf_dir.mkdir(parents=True, exist_ok=True)
    dummy_file = ualbf_dir / "dummy.c"
    dummy_file.write_text("void some_func() {}", encoding="utf-8")

    validator_file = ir_dir / "Validator.c"
    validator_file.write_text("void some_func() {}", encoding="utf-8")

    # 1. Create a fake LEAN_SYSROOT include directory
    fake_sysroot = tmp_path / "mock_lean_sysroot"
    (fake_sysroot / "include").mkdir(parents=True, exist_ok=True)

    # 2. Create a mock lake executable that succeeds
    mock_bin_dir = tmp_path / "mock_bin"
    mock_bin_dir.mkdir(parents=True, exist_ok=True)
    mock_lake = mock_bin_dir / "lake"
    mock_lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    mock_lake.chmod(0o755)

    # Build environment with isolated CARGO_TARGET_DIR
    env = isolated_workspace.env(
        {
            "LEAN_SYSROOT": str(fake_sysroot),
            "PATH": f"{mock_bin_dir}:{os.environ.get('PATH', '')}",
        }
    )

    # Run cargo check in rust-engine inside isolated_workspace
    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(project_dir / "rust-engine"),
        env=env,
        capture_output=True,
        text=True,
    )

    # The dummy file and targeted directories/files should have been purged by build script
    assert not dummy_file.exists(), "The intermediate C-IR dummy file was not purged!"
    assert not ualbf_dir.exists(), "The intermediate UALBF directory was not purged!"
    assert not validator_file.exists(), (
        "The intermediate Validator.c file was not purged!"
    )

    # The custom panic should NOT be in the output
    assert "FATAL: Lean proof verification failed!" not in res.stderr


@pytest.mark.skipif(
    os.environ.get("GITHUB_ACTIONS") == "true",
    reason="Skip cargo subprocess test under GHA fast-feedback python checks",
)
def test_guarded_rebuild_failure(isolated_workspace, tmp_path):
    """
    Test that when lake build fails:
    1. The build system immediately halts.
    2. The custom beautifully-formatted diagnostics are printed to stderr.
    """
    project_dir = isolated_workspace.project_dir

    # 1. Create a fake LEAN_SYSROOT include directory
    fake_sysroot = tmp_path / "mock_lean_sysroot"
    (fake_sysroot / "include").mkdir(parents=True, exist_ok=True)

    # 2. Create a mock lake executable that fails
    mock_bin_dir = tmp_path / "mock_bin"
    mock_bin_dir.mkdir(parents=True, exist_ok=True)
    mock_lake = mock_bin_dir / "lake"
    mock_lake.write_text(
        "#!/bin/sh\necho 'Mock lake: simulated build error' >&2\nexit 1\n",
        encoding="utf-8",
    )
    mock_lake.chmod(0o755)

    # Build environment with isolated CARGO_TARGET_DIR
    env = isolated_workspace.env(
        {
            "LEAN_SYSROOT": str(fake_sysroot),
            "PATH": f"{mock_bin_dir}:{os.environ.get('PATH', '')}",
        }
    )

    # Run cargo check in rust-engine inside isolated_workspace
    res = subprocess.run(
        ["cargo", "check"],
        cwd=str(project_dir / "rust-engine"),
        env=env,
        capture_output=True,
        text=True,
    )

    # The build must fail
    assert res.returncode != 0, "Cargo check succeeded when it should have failed!"

    # Verify detailed diagnostics and exact rerun command are in stderr
    assert "FATAL: Lean proof verification failed!" in res.stderr
    assert "Proof Logs / Build Directory:" in res.stderr
    assert "To troubleshoot and rerun the verification manually, execute:" in res.stderr
    assert "cd lean4-proofs && lake build UALBF" in res.stderr
