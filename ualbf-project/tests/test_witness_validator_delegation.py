"""End-to-end tests for Lean 4 primality, compositeness, and sidecar resolution witness verification."""

import hashlib
import json
import subprocess
from pathlib import Path

import pytest

import cert_util
import verify_cert
from verifier_lib.trace import _PROJECT_ROOT, _build_validator_env


def _require_validator() -> str:
    vbin = verify_cert.find_lean_validator()
    if not vbin:
        pytest.skip("Compiled Lean 4 validator binary not built")
        raise AssertionError("unreachable")
    return vbin


def _pocklington_cert_101() -> dict:
    # 101 - 1 = 100 = 2^2 * 5^2; F = 100, R = 1, a = 2
    return {
        "kind": "pocklington",
        "n": "101",
        "a": "2",
        "f": "100",
        "r": "1",
        "factors": [
            {"p": "2", "e": 2},
            {"p": "5", "e": 2},
        ],
        "sub_certs": [
            {"kind": "small_prime", "n": "2"},
            {"kind": "small_prime", "n": "5"},
        ],
    }


def _pocklington_cert_2pow64_plus_13() -> dict:
    # 2^64 + 13 = 18446744073709551629
    # n - 1 = 2^2 * 7 * 658812288346769701
    # 658812288346769701 - 1 = 2^2 * 3^2 * 5^2 * 11 * 13 * 31 * 41 * 61 * 151 * 331 * 1321
    q_big = 658812288346769701
    q_factors = [
        (2, 2),
        (3, 2),
        (5, 2),
        (11, 1),
        (13, 1),
        (31, 1),
        (41, 1),
        (61, 1),
        (151, 1),
        (331, 1),
        (1321, 1),
    ]
    return {
        "kind": "pocklington",
        "n": "18446744073709551629",
        "a": "2",
        "f": "18446744073709551628",
        "r": "1",
        "factors": [
            {"p": "2", "e": 2},
            {"p": "7", "e": 1},
            {"p": str(q_big), "e": 1},
        ],
        "sub_certs": [
            {"kind": "small_prime", "n": "2"},
            {"kind": "small_prime", "n": "7"},
            {
                "kind": "pocklington",
                "n": str(q_big),
                "a": "14",
                "f": str(q_big - 1),
                "r": "1",
                "factors": [{"p": str(p), "e": e} for p, e in q_factors],
                "sub_certs": [
                    {"kind": "small_prime", "n": str(p)} for p, _ in q_factors
                ],
            },
        ],
    }


def _bls_cert_1009() -> dict:
    # 1009 - 1 = 1008 = 16 * 63; F = 16 (F^2 = 256 <= 1009, F^3 = 4096 > 1008)
    # R = 63 = 2*16*1 + 31 => bls_s = 1, bls_r = 31 > F = 16, a = 11
    return {
        "kind": "bls",
        "n": "1009",
        "a": "11",
        "f": "16",
        "r": "63",
        "bls_s": "1",
        "bls_r": "31",
        "factors": [{"p": "2", "e": 4}],
        "sub_certs": [{"kind": "small_prime", "n": "2"}],
    }


def test_primality_witness_schema_and_lean4_delegation() -> None:
    vbin = _require_validator()
    valid_certs = [
        _pocklington_cert_101(),
        _bls_cert_1009(),
        _pocklington_cert_2pow64_plus_13(),
    ]
    for cert in valid_certs:
        cert_util.validate_primality_cert_schema(cert)

    # Valid certificates must pass Lean 4 validator
    verify_cert.verify_primality_witnesses(
        {"primality_witnesses": valid_certs}, validator_bin=vbin
    )

    # Tampered witness base 'a' must be rejected by Lean 4 validator
    tampered = _pocklington_cert_101()
    tampered["a"] = "1"
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_primality_witnesses(
            {"primality_witnesses": [tampered]}, validator_bin=vbin
        )
    assert exc.value.code == 1

    # Missing validator binary must fail closed
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_primality_witnesses(
            {"primality_witnesses": valid_certs},
            validator_bin="/nonexistent/validator",
        )
    assert exc.value.code == 1


def test_high_bit_compositeness_witnesses_via_lean4_validator() -> None:
    vbin = _require_validator()
    # (2^64 + 13) * 10007 = 184596567945611483149103
    high_composite = str(((1 << 64) + 13) * 10007)
    cert = {
        "compositeness_witnesses": [
            {
                "candidate": high_composite,
                "witness_type": "divisor",
                "witness": "10007",
            },
            {
                "candidate": high_composite,
                "witness_type": "miller_rabin",
                "witness": "2",
            },
            # Legacy integer encoding < 2^64 remains accepted
            {
                "candidate": 91,
                "witness_type": "miller_rabin",
                "witness": 2,
            },
        ]
    }
    verify_cert.verify_compositeness_witnesses(
        cert, "proof_manifest.json", validator_bin=vbin
    )

    # Tampered divisor on high-bit candidate must be rejected
    bad_cert = {
        "compositeness_witnesses": [
            {
                "candidate": high_composite,
                "witness_type": "divisor",
                "witness": "10009",
            }
        ]
    }
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_compositeness_witnesses(
            bad_cert, "proof_manifest.json", validator_bin=vbin
        )
    assert exc.value.code == 1

    # High-bit witness without Lean 4 validator must fail closed
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_compositeness_witnesses(
            cert, "proof_manifest.json", validator_bin="/nonexistent/validator"
        )
    assert exc.value.code == 1


def test_sidecar_resolution_bundle_valid_and_tampered(tmp_path: Path) -> None:
    vbin = _require_validator()
    raw_sidecar = tmp_path / "sidecar.log"
    p_above_64 = (1 << 64) + 13
    z = p_above_64 * 10007
    raw_content = (
        json.dumps(
            {
                "event": "unresolved_candidate",
                "n_l": "9",
                "z": str(z),
                "required_s_r": "999",
                "reason": "test_high_bit",
            }
        )
        + "\n"
        + json.dumps({"event": "overflow", "p": "1000003", "pow": 30})
        + "\n"
    )
    raw_sidecar.write_text(raw_content, encoding="utf-8")
    raw_sha = hashlib.sha256(raw_content.encode("utf-8")).hexdigest()

    # sigma(z^2) = (1 + 10007 + 10007^2) * (1 + p_above_64 + p_above_64^2)
    computed_s_r = (1 + 10007 + 10007**2) * (1 + p_above_64 + p_above_64**2)
    p_pow = 1000003**30
    sigma_p_pow = (1000003**31 - 1) // (1000003 - 1)
    bundle = {
        "raw_sidecar_sha256": raw_sha,
        "entries": [
            {
                "kind": "unresolved_candidate",
                "n_l": "9",
                "z": str(z),
                "required_s_r": "999",
                "factors": [
                    {"p": "10007", "e": 1},
                    {"p": str(p_above_64), "e": 1},
                ],
                "prime_certs": [
                    {"kind": "small_prime", "n": "10007"},
                    _pocklington_cert_2pow64_plus_13(),
                ],
                "computed_s_r": str(computed_s_r),
            },
            {
                "kind": "overflow",
                "p": "1000003",
                "pow": 30,
                "p_pow": str(p_pow),
                "sigma_p_pow": str(sigma_p_pow),
                "threshold_bound": str(10**43),
            },
        ],
    }
    bundle_path = tmp_path / "sidecar.log.resolution.json"
    bundle_text = json.dumps(bundle, indent=2)
    bundle_path.write_text(bundle_text, encoding="utf-8")
    bundle_sha = hashlib.sha256(bundle_text.encode("utf-8")).hexdigest()

    # Valid bundle passes both direct verification and verify_sidecar_file
    verify_cert.verify_sidecar_resolution_bundle(
        str(bundle_path),
        raw_sidecar_path=str(raw_sidecar),
        expected_sha256=bundle_sha,
        validator_bin=vbin,
        target_max_log10=43,
    )
    verify_cert.verify_sidecar_file(
        {
            "telemetry": {
                "target_max_log10": 43,
                "sidecar_hash": raw_sha,
                "sidecar_resolution_hash": bundle_sha,
            }
        },
        str(raw_sidecar),
        require_sidecar=True,
    )

    # Missing target_max_log10 / target_bound fails closed in verify_sidecar_resolution_bundle
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_sidecar_resolution_bundle(
            str(bundle_path),
            raw_sidecar_path=str(raw_sidecar),
            expected_sha256=bundle_sha,
            validator_bin=vbin,
        )
    assert exc.value.code == 1

    # Missing --target-max-log10 / --target-bound fails closed directly in Lean 4 Validator CLI
    v_env = _build_validator_env(_PROJECT_ROOT)
    proc_no_bound = subprocess.run(
        [vbin, "--sidecar-resolution", str(bundle_path)],
        env=v_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_no_bound.returncode == 1
    assert "--target-max-log10" in proc_no_bound.stderr

    # Non-empty sidecar log lacking sidecar_resolution_hash fails closed (even when require_sidecar=False)
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_sidecar_file(
            {"telemetry": {"target_max_log10": 43, "sidecar_hash": raw_sha}},
            str(raw_sidecar),
            require_sidecar=False,
        )
    assert exc.value.code == 1

    # Empty sidecar log lacking sidecar_resolution_hash fails closed when require_sidecar=True
    empty_sidecar = tmp_path / "empty_sidecar.log"
    empty_sidecar.write_text("", encoding="utf-8")
    empty_sha = hashlib.sha256(b"").hexdigest()
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_sidecar_file(
            {"telemetry": {"target_max_log10": 43, "sidecar_hash": empty_sha}},
            str(empty_sidecar),
            require_sidecar=True,
        )
    assert exc.value.code == 1

    # Tampered SHA-256 fails closed
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_sidecar_resolution_bundle(
            str(bundle_path),
            raw_sidecar_path=str(raw_sidecar),
            expected_sha256="0" * 64,
            validator_bin=vbin,
            target_max_log10=43,
        )
    assert exc.value.code == 1

    # Tampered bundle missing an entry from raw sidecar fails closed in Lean 4
    incomplete_bundle = {
        "raw_sidecar_sha256": raw_sha,
        "entries": [bundle["entries"][0]],
    }
    incomplete_path = tmp_path / "incomplete.resolution.json"
    incomplete_path.write_text(json.dumps(incomplete_bundle), encoding="utf-8")
    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_sidecar_resolution_bundle(
            str(incomplete_path),
            raw_sidecar_path=str(raw_sidecar),
            validator_bin=vbin,
            target_max_log10=43,
        )
    assert exc.value.code == 1


def test_sidecar_resolution_rejects_forged_overflow_bound(tmp_path: Path) -> None:
    vbin = _require_validator()
    raw_sidecar = tmp_path / "forged_overflow.log"
    raw_content = json.dumps({"event": "overflow", "p": "3", "pow": 2}) + "\n"
    raw_sidecar.write_text(raw_content, encoding="utf-8")
    raw_sha = hashlib.sha256(raw_content.encode("utf-8")).hexdigest()

    # Forged witness with threshold_bound = 0 and p_pow = 9 < 10^37
    forged_entry: dict[str, object] = {
        "kind": "overflow",
        "p": "3",
        "pow": 2,
        "p_pow": "9",
        "sigma_p_pow": "13",
        "threshold_bound": "0",
    }
    forged_bundle = {
        "raw_sidecar_sha256": raw_sha,
        "entries": [forged_entry],
    }
    forged_path = tmp_path / "forged_overflow.log.resolution.json"
    forged_text = json.dumps(forged_bundle)
    forged_path.write_text(forged_text, encoding="utf-8")
    forged_sha = hashlib.sha256(forged_text.encode("utf-8")).hexdigest()

    # Lean 4 Validator rejects directly
    v_env = _build_validator_env(_PROJECT_ROOT)
    proc = subprocess.run(
        [
            vbin,
            "--sidecar-resolution",
            str(forged_path),
            "--raw-sidecar",
            str(raw_sidecar),
            "--target-max-log10",
            "37",
        ],
        env=v_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 1
    assert "failed mathematical verification" in proc.stderr

    # Even if JSON threshold_bound is set to 10^37, p_pow = 9 < 10^37 must still fail in Lean 4
    forged_entry["threshold_bound"] = str(10**37)
    forged_text_2 = json.dumps(forged_bundle)
    forged_path.write_text(forged_text_2, encoding="utf-8")
    forged_sha_2 = hashlib.sha256(forged_text_2.encode("utf-8")).hexdigest()

    proc2 = subprocess.run(
        [
            vbin,
            "--sidecar-resolution",
            str(forged_path),
            "--raw-sidecar",
            str(raw_sidecar),
            "--target-max-log10",
            "37",
        ],
        env=v_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc2.returncode == 1
    assert "failed mathematical verification" in proc2.stderr

    with pytest.raises(SystemExit) as exc:
        verify_cert.verify_sidecar_file(
            {
                "telemetry": {
                    "target_max_log10": 37,
                    "sidecar_hash": raw_sha,
                    "sidecar_resolution_hash": forged_sha_2,
                }
            },
            str(raw_sidecar),
        )
    assert exc.value.code == 1
    assert forged_sha != forged_sha_2


def test_sidecar_resolution_large_synthetic_linear_time(tmp_path: Path) -> None:
    """Verify a large synthetic sidecar (1,500 records) in linear O(R + E) time."""
    vbin = _require_validator()
    count = 1500
    raw_lines: list[str] = []
    entries: list[dict[str, object]] = []
    target_bound = 100
    # Use small valid overflow witnesses with p^pow > target_bound = 100
    for idx in range(count):
        p = 101 + idx
        pow_val = 2
        p_pow = p * p
        sigma_p_pow = 1 + p + p_pow
        raw_lines.append(json.dumps({"event": "overflow", "p": str(p), "pow": pow_val}))
        entries.append(
            {
                "kind": "overflow",
                "p": str(p),
                "pow": pow_val,
                "p_pow": str(p_pow),
                "sigma_p_pow": str(sigma_p_pow),
                "threshold_bound": str(target_bound),
            }
        )

    raw_content = "\n".join(raw_lines) + "\n"
    raw_sidecar = tmp_path / "large_sidecar.log"
    raw_sidecar.write_text(raw_content, encoding="utf-8")
    raw_sha = hashlib.sha256(raw_content.encode("utf-8")).hexdigest()

    bundle_path = tmp_path / "large_sidecar.log.resolution.json"
    bundle_text = json.dumps({"raw_sidecar_sha256": raw_sha, "entries": entries})
    bundle_path.write_text(bundle_text, encoding="utf-8")
    bundle_sha = hashlib.sha256(bundle_text.encode("utf-8")).hexdigest()

    v_env = _build_validator_env(_PROJECT_ROOT)
    proc = subprocess.run(
        [
            vbin,
            "--sidecar-resolution",
            str(bundle_path),
            "--raw-sidecar",
            str(raw_sidecar),
            "--expected-sha256",
            bundle_sha,
            "--target-bound",
            str(target_bound),
        ],
        env=v_env,
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )
    assert proc.returncode == 0, proc.stderr + proc.stdout
    assert f"{count} raw record(s) covered" in proc.stdout
