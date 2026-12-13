"""Lean 4 proof manifest scanner and interruptible `lake build` runner."""

import contextlib
import json
import os
import queue
import select
import subprocess
import threading
import time
from typing import Any

from dashboard.config import _PROJECT_ROOT
from dashboard.lifecycle import ProcessGroupRunner


class LeanProofStatus:
    """Scans Lean 4 source files for theorem status (sorry/axiom/verified)."""

    def __init__(
        self,
        lean_project_dir: str,
        runner: ProcessGroupRunner | None = None,
        stop_event: threading.Event | None = None,
    ) -> None:
        self.lean_dir = os.path.join(lean_project_dir, "UALBF")
        self.runner = runner or ProcessGroupRunner(stop_event=stop_event)
        self.stop_event = stop_event
        self.theorems: dict[
            str, str
        ] = {}  # name → ("verified"|"sorry"|"axiom"|"missing")
        self.hashes: dict[str, str] = {}
        self.verified_logic_hash: str = ""
        self.sorry_count = 0
        self.axiom_count = 0
        self.scan_ok: bool | None = None
        self.scan_error: str | None = None
        self.build_ok: bool | None = None  # None=not run, True=success, False=failed
        self.build_errors: list[str] = []
        self.build_warnings: list[str] = []

    def scan(self) -> None:
        """Read theorem status from the root manifest."""
        self.sorry_count = 0
        self.axiom_count = 0
        self.theorems = {}
        self.hashes = {}
        self.verified_logic_hash = ""
        self.scan_ok = False
        self.scan_error = None

        env_manifest = os.environ.get("UALBF_PROOF_MANIFEST", "").strip()
        manifest_path = env_manifest or os.path.join(
            _PROJECT_ROOT, "proof_manifest.json"
        )
        try:
            with open(manifest_path, encoding="utf-8") as f:
                manifest = json.load(f)

            if not isinstance(manifest, dict):
                raise ValueError("Proof manifest root must be a JSON object")

            self.verified_logic_hash = manifest.get("verified_logic_hash", "")
            if not self.verified_logic_hash:
                tcb_manifest_path = os.path.join(
                    os.path.dirname(manifest_path) or _PROJECT_ROOT,
                    "tcb_manifest.json",
                )
                if os.path.exists(tcb_manifest_path):
                    with contextlib.suppress(Exception):
                        with open(tcb_manifest_path, encoding="utf-8") as tf:
                            tcb_data = json.load(tf)
                        if isinstance(tcb_data, dict):
                            self.verified_logic_hash = str(
                                tcb_data.get("verified_logic_hash", "")
                            )

            theorems = manifest.get("theorems", [])
            if not isinstance(theorems, list):
                raise ValueError("Proof manifest 'theorems' field must be a list")

            for thm in theorems:
                full_name = thm.get("name", "")
                base_name = full_name.split(".")[-1]

                status = thm.get("status", "missing")
                if status == "unverified":
                    status = "sorry"

                self.theorems[base_name] = status
                self.hashes[base_name] = thm.get("checksum", "")

                if status == "sorry":
                    self.sorry_count += 1
                elif status in ["axiom", "axiomatic"]:
                    self.axiom_count += 1

            self.scan_ok = True
            self.scan_error = None
        except Exception as exc:
            self.scan_ok = False
            self.scan_error = f"Failed to load proof manifest '{manifest_path}': {exc}"

    def _run_interruptible_command(
        self,
        cmd: list[str],
        cwd: str,
        q: queue.Queue,
        active_runner: ProcessGroupRunner,
        active_stop: threading.Event | None,
    ) -> int | None:
        """Run *cmd* in its own process group, streaming output to *q* via select.

        Returns the process return code, or None if interrupted via *active_stop*
        or if *active_runner.start* declined to launch.
        """
        proc: subprocess.Popen[Any] | None = None
        try:
            proc = active_runner.start(
                cmd,
                cwd=cwd,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                bufsize=1,
            )
            if proc is None:
                return None

            assert proc.stdout is not None
            while True:
                if active_stop is not None and active_stop.is_set():
                    active_runner.terminate_active()
                    return None

                rlist, _, _ = select.select([proc.stdout], [], [], 0.1)
                if active_stop is not None and active_stop.is_set():
                    active_runner.terminate_active()
                    return None

                if rlist:
                    raw_line = proc.stdout.readline()
                    if not raw_line:
                        break
                    line = raw_line.strip()
                    if line:
                        q.put({"type": "lean_log", "text": line})
                elif proc.poll() is not None:
                    break

            while proc.poll() is None:
                if active_stop is not None and active_stop.is_set():
                    active_runner.terminate_active()
                    return None
                time.sleep(0.05)

            if active_stop is not None and active_stop.is_set():
                return None

            return proc.returncode
        finally:
            if proc is not None:
                if proc.stdout is not None:
                    with contextlib.suppress(Exception):
                        proc.stdout.close()
                active_runner.clear(proc)

    def run_lake_build(
        self,
        lean_project_dir: str,
        q: queue.Queue[dict[str, Any]],
        runner: ProcessGroupRunner | None = None,
        stop_event: threading.Event | None = None,
    ) -> None:
        """Fetch Mathlib cache if needed, then run `lake build` in its own process group."""
        active_runner = runner or self.runner
        active_stop = stop_event if stop_event is not None else self.stop_event

        if active_stop is not None and active_stop.is_set():
            self.build_ok = False
            return

        q.put({"type": "lean_build", "sub": "START"})
        try:
            lake_build_dir = os.path.join(lean_project_dir, ".lake", "build")
            is_gha = os.environ.get("GITHUB_ACTIONS") == "true"
            if not is_gha and not os.path.exists(lake_build_dir):
                q.put(
                    {
                        "type": "lean_log",
                        "text": "Fetching precompiled Mathlib cache via lake exe cache get...",
                    }
                )
                cache_rc = self._run_interruptible_command(
                    ["lake", "exe", "cache", "get"],
                    lean_project_dir,
                    q,
                    active_runner,
                    active_stop,
                )
                if cache_rc is None:
                    self.build_ok = False
                    return
                if cache_rc != 0:
                    warn_msg = (
                        f"Warning: lake exe cache get exited with code {cache_rc}; "
                        "continuing with lake build"
                    )
                    self.build_warnings.append(warn_msg)
                    q.put({"type": "lean_log", "text": warn_msg})

            build_rc = self._run_interruptible_command(
                ["lake", "build", "UALBF", "UALBF:static"],
                lean_project_dir,
                q,
                active_runner,
                active_stop,
            )
            if build_rc is None:
                self.build_ok = False
                return

            if build_rc == 0:
                self.build_ok = True
                q.put({"type": "lean_build", "sub": "OK"})
            else:
                self.build_ok = False
                self.build_errors.append(f"lake build exited with code {build_rc}")
                q.put(
                    {
                        "type": "lean_build",
                        "sub": "FAIL",
                        "reason": str(build_rc),
                    }
                )
        except FileNotFoundError:
            self.build_ok = False
            self.build_errors.append("'lake' command not found — is elan installed?")
            q.put({"type": "lean_build", "sub": "FAIL", "reason": "lake not found"})
        except Exception as e:
            self.build_ok = False
            self.build_errors.append(str(e))
            q.put({"type": "lean_build", "sub": "FAIL", "reason": str(e)})
