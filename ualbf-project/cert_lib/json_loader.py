"""Bounded JSON loading and file size guards."""

import json
import os
from typing import Any

import env_util
import hash_util
from cert_lib import resolve_cert_util_attr

CertificateError = hash_util.CertificateError
CertificateValidationError = hash_util.CertificateValidationError

DEFAULT_MAX_CERT_SIZE_MB = 10.0


class BoundedJSONLoader:
    """
    Encapsulates JSON deserialization and certificate file reading with
    streaming size limits and AST depth verification to prevent resource exhaustion.
    """

    DEFAULT_MAX_SIZE_BYTES = 10 * 1024 * 1024  # 10 MB
    DEFAULT_MAX_DEPTH = 10

    def __init__(
        self,
        max_size_bytes: int = DEFAULT_MAX_SIZE_BYTES,
        max_depth: int = DEFAULT_MAX_DEPTH,
    ):
        self.max_size_bytes = max_size_bytes
        self.max_depth = max_depth

    def _lexical_prescan_depth(self, payload: str | bytes | bytearray) -> None:
        """
        Performs an O(N) iterative single-pass lexical pre-scan over raw JSON text or bytes
        to calculate container nesting depth prior to invoking json.loads.
        Raises CertificateValidationError immediately if peak nesting depth exceeds self.max_depth.
        """
        current_depth = 0
        in_string = False
        is_escaped = False
        max_depth = self.max_depth

        if isinstance(payload, (bytes, bytearray)):
            for b in payload:
                if in_string:
                    if is_escaped:
                        is_escaped = False
                    elif b == 92:  # \
                        is_escaped = True
                    elif b == 34:  # "
                        in_string = False
                else:
                    if b == 34:  # "
                        in_string = True
                    elif b == 123 or b == 91:  # { or [
                        current_depth += 1
                        if current_depth > max_depth:
                            raise CertificateValidationError(
                                f"JSON container nesting depth ({current_depth}) exceeds maximum allowed limit of {max_depth} levels."
                            )
                    elif (b == 125 or b == 93) and current_depth > 0:  # } or ]
                        current_depth -= 1
        elif isinstance(payload, str):
            for ch in payload:
                if in_string:
                    if is_escaped:
                        is_escaped = False
                    elif ch == "\\":
                        is_escaped = True
                    elif ch == '"':
                        in_string = False
                else:
                    if ch == '"':
                        in_string = True
                    elif ch == "{" or ch == "[":
                        current_depth += 1
                        if current_depth > max_depth:
                            raise CertificateValidationError(
                                f"JSON container nesting depth ({current_depth}) exceeds maximum allowed limit of {max_depth} levels."
                            )
                    elif (ch == "}" or ch == "]") and current_depth > 0:
                        current_depth -= 1
        else:
            raise CertificateValidationError(
                f"Invalid JSON input type: {type(payload)}"
            )

    def _verify_depth(self, obj: Any, current_depth: int = 0) -> None:
        if current_depth > self.max_depth:
            raise CertificateValidationError(
                f"JSON object nesting depth ({current_depth}) exceeds maximum allowed limit of {self.max_depth} levels."
            )
        if isinstance(obj, dict):
            for v in obj.values():
                self._verify_depth(v, current_depth + 1)
        elif isinstance(obj, list):
            for item in obj:
                self._verify_depth(item, current_depth + 1)

    def read_file_bytes(self, filepath_or_file: Any, chunk_size: int = 65536) -> bytes:
        if isinstance(filepath_or_file, (str, bytes, os.PathLike)):
            if not os.path.exists(filepath_or_file):
                path_str = (
                    filepath_or_file.decode("utf-8", errors="replace")
                    if isinstance(filepath_or_file, bytes)
                    else os.fspath(filepath_or_file)
                )
                raise CertificateValidationError(f"File not found: {path_str}")
            with open(filepath_or_file, "rb") as f:
                return self._read_stream_bytes(f, chunk_size=chunk_size)
        elif hasattr(filepath_or_file, "read"):
            return self._read_stream_bytes(filepath_or_file, chunk_size=chunk_size)
        else:
            raise CertificateValidationError(
                f"Invalid file source: {type(filepath_or_file)}"
            )

    def _read_stream_bytes(self, fp: Any, chunk_size: int = 65536) -> bytes:
        chunks = []
        total_size = 0
        while True:
            chunk = fp.read(chunk_size)
            if not chunk:
                break
            if isinstance(chunk, str):
                chunk = chunk.encode("utf-8")
            total_size += len(chunk)
            if total_size > self.max_size_bytes:
                raise CertificateValidationError(
                    f"File payload size ({total_size} bytes) exceeds maximum allowed limit of {self.max_size_bytes} bytes."
                )
            chunks.append(chunk)
        return b"".join(chunks)

    def read_file_text(
        self, filepath_or_file: Any, encoding: str = "utf-8", chunk_size: int = 65536
    ) -> str:
        data_bytes = self.read_file_bytes(filepath_or_file, chunk_size=chunk_size)
        try:
            return data_bytes.decode(encoding)
        except UnicodeDecodeError as e:
            raise CertificateValidationError(
                f"Invalid encoding ({encoding}) in file: {e}"
            ) from e

    def loads(self, s: str | bytes | bytearray, **kwargs: Any) -> Any:
        encoding = kwargs.pop("encoding", "utf-8")
        if isinstance(s, (bytes, bytearray)):
            byte_len = len(s)
            text = s.decode(encoding)
        elif isinstance(s, str):
            byte_len = len(s.encode("utf-8"))
            text = s
        else:
            raise CertificateValidationError(f"Invalid JSON input type: {type(s)}")

        if byte_len > self.max_size_bytes:
            raise CertificateValidationError(
                f"JSON payload size ({byte_len} bytes) exceeds maximum allowed limit of {self.max_size_bytes} bytes."
            )

        self._lexical_prescan_depth(s)

        try:
            data = json.loads(text, **kwargs)
        except json.JSONDecodeError as e:
            raise CertificateValidationError(f"Invalid JSON payload: {e}") from e
        except CertificateValidationError:
            raise
        except Exception as e:
            raise CertificateValidationError(
                f"Failed to parse JSON payload: {e}"
            ) from e

        self._verify_depth(data, current_depth=0)
        return data

    def load(self, fp: Any, encoding: str = "utf-8", **kwargs: Any) -> Any:
        text = self.read_file_text(fp, encoding=encoding)
        return self.loads(text, **kwargs)

    def load_file(self, filepath: Any, encoding: str = "utf-8", **kwargs: Any) -> Any:
        return self.load(filepath, encoding=encoding, **kwargs)


def get_max_cert_size_bytes() -> int:
    """Returns the maximum allowed certificate file size in bytes based on UALBF_MAX_CERT_SIZE_MB."""
    try:
        val = env_util.get_env_var("UALBF_MAX_CERT_SIZE_MB", DEFAULT_MAX_CERT_SIZE_MB)
        if isinstance(val, (int, float)) and val > 0:
            return int(val * 1024 * 1024)
    except (ValueError, TypeError):
        pass
    return int(DEFAULT_MAX_CERT_SIZE_MB * 1024 * 1024)


def validate_file_size(file_path: str, max_bytes: int | None = None) -> None:
    """Validates that the given file size does not exceed max_bytes prior to reading."""
    if max_bytes is None:
        max_fn = resolve_cert_util_attr(
            "get_max_cert_size_bytes", get_max_cert_size_bytes
        )
        max_bytes = max_fn()

    if os.path.exists(file_path):
        file_size = os.path.getsize(file_path)
        if file_size > max_bytes:
            actual_mb = file_size / (1024 * 1024)
            max_mb = max_bytes / (1024 * 1024)
            raise CertificateValidationError(
                f"File size of '{file_path}' ({actual_mb:.2f} MB / {file_size} bytes) "
                f"exceeds maximum allowed limit of {max_mb:.2f} MB ({max_bytes} bytes)."
            )
