"""Ed25519 signing fallback and signed test certificate generation."""

import hashlib
import json
import os
import subprocess

import hash_util
from cert_lib import resolve_cert_util_attr
from cert_lib.json_loader import BoundedJSONLoader

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _ed25519_generate_and_sign(
    payload_bytes: bytes, secret_key: bytes | None = None
) -> tuple[str, str]:
    """Pure Python RFC 8032 Ed25519 key generation and signing fallback."""
    if secret_key is None:
        secret_key = os.urandom(32)
    elif len(secret_key) != 32:
        raise ValueError("Secret key must be 32 bytes")

    q = 2**252 + 27742317777372353535851937790883648493
    r = 2**255 - 19
    d = -121665 * pow(121666, r - 2, r) % r
    sqrt_neg1 = pow(2, (r - 1) // 4, r)

    def inv(x: int) -> int:
        return pow(x, r - 2, r)

    def xrecover(y: int) -> int:
        xx = (y * y - 1) * inv(d * y * y + 1)
        x = pow(xx, (r + 3) // 8, r)
        if (x * x - xx) % r != 0:
            x = (x * sqrt_neg1) % r
        if x % 2 != 0:
            x = r - x
        return x

    By = 4 * inv(5) % r
    Bx = xrecover(By)
    B = (Bx, By)

    def edwards(P: tuple[int, int], Q: tuple[int, int]) -> tuple[int, int]:
        x1, y1 = P
        x2, y2 = Q
        x3 = (x1 * y2 + x2 * y1) * inv(1 + d * x1 * x2 * y1 * y2) % r
        y3 = (y1 * y2 + x1 * x2) * inv(1 - d * x1 * x2 * y1 * y2) % r
        return (x3, y3)

    def scalarmult(P: tuple[int, int], e: int) -> tuple[int, int]:
        if e == 0:
            return (0, 1)
        Q = scalarmult(P, e // 2)
        Q = edwards(Q, Q)
        if e & 1:
            Q = edwards(Q, P)
        return Q

    def encodepoint(P: tuple[int, int]) -> bytes:
        x, y = P
        bits = (y & ((1 << 255) - 1)) | ((x & 1) << 255)
        return bits.to_bytes(32, "little")

    def H(m: bytes) -> bytes:
        return hashlib.sha512(m).digest()

    h = H(secret_key[:32])
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254

    A = scalarmult(B, a)
    A_bytes = encodepoint(A)

    r_int = int.from_bytes(H(h[32:] + payload_bytes), "little") % q
    R = scalarmult(B, r_int)
    R_bytes = encodepoint(R)

    k = int.from_bytes(H(R_bytes + A_bytes + payload_bytes), "little") % q
    S = (r_int + k * a) % q
    sig_bytes = R_bytes + S.to_bytes(32, "little")

    return A_bytes.hex(), sig_bytes.hex()


def create_signed_test_cert(
    manifest_path: str,
    bounds_path: str | None = None,
    extra_telemetry: dict | None = None,
    commit_hash: str | None = None,
) -> tuple[dict, str]:
    """
    Creates an Ed25519-signed test certificate for testing and CI paper sync verification.
    Returns (cert_dict, public_key_hex).
    """
    mbytes = BoundedJSONLoader().read_file_bytes(manifest_path)
    manifest_hash = hash_util.hash_bytes(mbytes)

    project_root = _PROJECT_ROOT
    hash_tcb_fn = resolve_cert_util_attr("hash_tcb", None)
    if hash_tcb_fn is None:
        raise RuntimeError("hash_tcb is not available")
    verified_logic_hash = hash_tcb_fn(project_root)

    if commit_hash is None:
        try:
            commit_hash = subprocess.check_output(
                ["git", "rev-parse", "HEAD"],
                cwd=project_root,
                text=True,
                stderr=subprocess.DEVNULL,
            ).strip()
        except Exception:
            commit_hash = "unknown"

    if bounds_path is None:
        default_bounds = os.path.join(project_root, "bounds_manifest.json")
        if os.path.exists(default_bounds):
            bounds_path = default_bounds

    target_min = 37
    target_max = 43
    if bounds_path and os.path.exists(bounds_path):
        try:
            bdata = BoundedJSONLoader().load_file(bounds_path)
            sb = bdata.get("search_bounds", {})
            if "target_min_log10" in sb and isinstance(sb["target_min_log10"], dict):
                target_min = sb["target_min_log10"].get("value", target_min)
            if "target_max_log10" in sb and isinstance(sb["target_max_log10"], dict):
                target_max = sb["target_max_log10"].get("value", target_max)
        except Exception:
            pass

    tel = {
        "phase1_execution_time_ms": 100,
        "phase2_execution_time_ms": 5000,
        "total_branches_searched": 1000,
        "abundance_pruned": 200,
        "raycast_pruned": 0,
        "target_min_log10": target_min,
        "target_max_log10": target_max,
    }
    if extra_telemetry:
        tel.update(extra_telemetry)

    map_obj = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "total_branches_searched": tel["total_branches_searched"],
        "target_min_log10": tel["target_min_log10"],
        "target_max_log10": tel["target_max_log10"],
        "trace_hash": tel.get("trace_hash", ""),
        "factorization_depth": tel.get("factorization_depth", 0),
        "is_synthetic": True,
    }
    if "path_ranges" in tel:
        map_obj["path_ranges"] = tel["path_ranges"]
    if "math_interruptions" in tel:
        map_obj["math_interruptions"] = tel["math_interruptions"]
    if "bounds_exceeded" in tel:
        map_obj["bounds_exceeded"] = tel["bounds_exceeded"]

    payload = json.dumps(map_obj, separators=(",", ":"), sort_keys=True)
    has_crypto = resolve_cert_util_attr("_HAS_CRYPTOGRAPHY", False)
    priv_cls = resolve_cert_util_attr("Ed25519PrivateKey", None)
    encoding_cls = resolve_cert_util_attr("Encoding", None)
    pub_fmt_cls = resolve_cert_util_attr("PublicFormat", None)

    if has_crypto and priv_cls is not None:
        priv = priv_cls.generate()
        pub_hex = (
            priv.public_key().public_bytes(encoding_cls.Raw, pub_fmt_cls.Raw).hex()
        )
        sig_hex = priv.sign(payload.encode("utf-8")).hex()
    else:
        pub_hex, sig_hex = _ed25519_generate_and_sign(payload.encode("utf-8"))

    list_tcb_files_fn = resolve_cert_util_attr("list_tcb_files", None)
    tcb_files: list[dict[str, str]] | None = None
    if list_tcb_files_fn is not None:
        try:
            tcb_files = [
                {"file": rel_file, "checksum": digest}
                for rel_file, digest in list_tcb_files_fn(project_root)
            ]
        except Exception:
            tcb_files = None

    cert_data = {
        "manifest_hash": manifest_hash,
        "verified_logic_hash": verified_logic_hash,
        "public_key": pub_hex,
        "signature": sig_hex,
        "engine_version": "1.0.0",
        "commit_hash": commit_hash,
        "is_synthetic": True,
        "telemetry": tel,
    }
    if tcb_files is not None:
        cert_data["tcb_files"] = tcb_files

    return cert_data, pub_hex
