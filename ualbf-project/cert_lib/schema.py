"""Sidecar schema validation, theorem constants, manifest chain, and checksum helpers."""

import dataclasses
import json
import os
from collections.abc import Mapping
from types import MappingProxyType
from typing import Any

import env_util
import hash_util
import time_utils
from cert_lib import resolve_cert_util_attr
from cert_lib.json_loader import BoundedJSONLoader, CertificateValidationError

_PROJECT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def validate_sidecar_schema(sidecar_path: str) -> None:
    """
    Streams and validates line-by-line schema and numerical integrity for an overflow sidecar log.

    Each non-empty line must parse as a JSON object matching SearchEvent::Overflow schema:
    {"event": "overflow", "p": "<decimal string>", "pow": <non-negative integer>}

    Raises:
        CertificateValidationError: If any line is malformed, missing required fields,
                                    contains unexpected fields, or has incorrect types.
    """
    if not os.path.exists(sidecar_path):
        raise CertificateValidationError(f"Sidecar log file not found: {sidecar_path}")

    try:
        with open(sidecar_path, encoding="utf-8") as f:
            for line_num, line in enumerate(f, start=1):
                line_str = line.strip()
                if not line_str:
                    continue
                try:
                    record = json.loads(line_str)
                except json.JSONDecodeError as e:
                    raise CertificateValidationError(
                        f"Line {line_num}: invalid JSON syntax in record '{line_str}': {e}"
                    ) from e
                if not isinstance(record, dict):
                    raise CertificateValidationError(
                        f"Line {line_num}: record is not a JSON object: '{line_str}'"
                    )

                event_type = record.get("event")
                actual_keys = set(record.keys())

                if event_type == "overflow":
                    expected_keys = {"event", "p", "pow"}
                    if actual_keys != expected_keys:
                        missing = expected_keys - actual_keys
                        extra = actual_keys - expected_keys
                        err_msg = (
                            f"Line {line_num}: schema mismatch in record '{line_str}'."
                        )
                        if missing:
                            err_msg += f" Missing required key(s): {sorted(missing)}."
                        if extra:
                            err_msg += f" Unexpected extra key(s): {sorted(extra)}."
                        raise CertificateValidationError(err_msg)

                    if not isinstance(record["p"], str) or not record["p"].isdigit():
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'p' field value in record '{line_str}' (expected decimal string)"
                        )

                    if (
                        not isinstance(record["pow"], int)
                        or isinstance(record["pow"], bool)
                        or record["pow"] < 0
                    ):
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'pow' field value in record '{line_str}' (expected non-negative integer)"
                        )
                elif event_type == "unresolved_candidate":
                    expected_keys = {"event", "n_l", "z", "required_s_r", "reason"}
                    if actual_keys != expected_keys:
                        missing = expected_keys - actual_keys
                        extra = actual_keys - expected_keys
                        err_msg = (
                            f"Line {line_num}: schema mismatch in record '{line_str}'."
                        )
                        if missing:
                            err_msg += f" Missing required key(s): {sorted(missing)}."
                        if extra:
                            err_msg += f" Unexpected extra key(s): {sorted(extra)}."
                        raise CertificateValidationError(err_msg)

                    for num_field in ("n_l", "z", "required_s_r"):
                        val = record[num_field]
                        if not isinstance(val, str) or not val.isdigit():
                            raise CertificateValidationError(
                                f"Line {line_num}: invalid '{num_field}' field value in record '{line_str}' (expected decimal string)"
                            )
                    if not isinstance(record["reason"], str) or not record["reason"]:
                        raise CertificateValidationError(
                            f"Line {line_num}: invalid 'reason' field value in record '{line_str}' (expected non-empty string)"
                        )
                else:
                    if "event" not in record:
                        raise CertificateValidationError(
                            f"Line {line_num}: schema mismatch in record '{line_str}'. Missing required key(s): ['event']."
                        )
                    raise CertificateValidationError(
                        f"Line {line_num}: invalid 'event' value in record '{line_str}' (expected 'overflow' or 'unresolved_candidate', got '{event_type}')"
                    )
    except UnicodeDecodeError as e:
        raise CertificateValidationError(
            f"Sidecar log contains invalid UTF-8 encoding: {e}"
        ) from e


def _validate_nonneg_int_or_decimal(val: Any, field_name: str, path: str) -> None:
    if isinstance(val, bool):
        raise CertificateValidationError(
            f"{path}.{field_name}: boolean is not a valid non-negative integer"
        )
    if isinstance(val, int):
        if val < 0:
            raise CertificateValidationError(
                f"{path}.{field_name}: expected non-negative integer, got {val}"
            )
        return
    if isinstance(val, str) and val.isdigit():
        return
    raise CertificateValidationError(
        f"{path}.{field_name}: expected non-negative integer or decimal string, got {type(val).__name__}"
    )


def _validate_factor_power_list(factors: Any, path: str) -> None:
    if not isinstance(factors, list) or not factors:
        raise CertificateValidationError(
            f"{path}: expected non-empty list of prime factor powers"
        )
    for idx, fac in enumerate(factors):
        fpath = f"{path}[{idx}]"
        if isinstance(fac, list) and len(fac) == 2:
            _validate_nonneg_int_or_decimal(fac[0], "0", fpath)
            _validate_nonneg_int_or_decimal(fac[1], "1", fpath)
            continue
        if not isinstance(fac, dict):
            raise CertificateValidationError(
                f"{fpath}: factor entry must be a JSON object or 2-element array"
            )
        for req in ("p", "e"):
            if req not in fac:
                raise CertificateValidationError(
                    f"{fpath}: missing required field '{req}'"
                )
            _validate_nonneg_int_or_decimal(fac[req], req, fpath)


def validate_primality_cert_schema(cert_obj: Any, path: str = "$") -> None:
    """Validate the JSON schema of a Lean 4 PrimalityCert witness object."""
    if not isinstance(cert_obj, dict):
        raise CertificateValidationError(
            f"{path}: primality certificate must be a JSON object"
        )
    kind = cert_obj.get("kind")
    if kind == "small_prime":
        if "n" not in cert_obj:
            raise CertificateValidationError(f"{path}: small_prime missing 'n' field")
        _validate_nonneg_int_or_decimal(cert_obj["n"], "n", path)
        return
    if kind in ("pocklington", "bls"):
        req_nums: tuple[str, ...] = ("n", "a", "f", "r")
        if kind == "bls":
            req_nums = ("n", "a", "f", "r", "bls_s", "bls_r")
        for req in req_nums:
            if req not in cert_obj:
                raise CertificateValidationError(
                    f"{path}: {kind} certificate missing '{req}' field"
                )
            _validate_nonneg_int_or_decimal(cert_obj[req], req, path)
        if "factors" not in cert_obj:
            raise CertificateValidationError(
                f"{path}: {kind} certificate missing 'factors' field"
            )
        _validate_factor_power_list(cert_obj["factors"], f"{path}.factors")
        sub_certs = cert_obj.get("sub_certs")
        if not isinstance(sub_certs, list):
            raise CertificateValidationError(
                f"{path}.sub_certs: expected JSON array of sub-certificates"
            )
        for idx, sub in enumerate(sub_certs):
            validate_primality_cert_schema(sub, f"{path}.sub_certs[{idx}]")
        return
    raise CertificateValidationError(
        f"{path}.kind: expected 'small_prime', 'pocklington', or 'bls', got {kind!r}"
    )


def validate_sidecar_resolution_bundle_schema(
    bundle_path: str,
    *,
    min_target_bound: int | None = None,
) -> dict[str, Any]:
    """Load and validate the JSON schema of a sidecar resolution witness bundle."""
    if not os.path.exists(bundle_path):
        raise CertificateValidationError(
            f"Sidecar resolution bundle not found: {bundle_path}"
        )
    data = BoundedJSONLoader(max_depth=128).load_file(bundle_path)
    if not isinstance(data, dict):
        raise CertificateValidationError(
            "Sidecar resolution bundle root must be a JSON object"
        )
    raw_sha = data.get("raw_sidecar_sha256")
    if (
        not isinstance(raw_sha, str)
        or len(raw_sha) != 64
        or any(c not in "0123456789abcdefABCDEF" for c in raw_sha)
    ):
        raise CertificateValidationError(
            "Sidecar resolution bundle 'raw_sidecar_sha256' must be a 64-character hex string"
        )
    entries = data.get("entries")
    if not isinstance(entries, list):
        raise CertificateValidationError(
            "Sidecar resolution bundle 'entries' must be a JSON array"
        )
    for idx, entry in enumerate(entries):
        epath = f"$.entries[{idx}]"
        if not isinstance(entry, dict):
            raise CertificateValidationError(f"{epath}: entry must be a JSON object")
        kind = entry.get("kind")
        if kind == "unresolved_candidate":
            for req in ("n_l", "z", "required_s_r", "computed_s_r"):
                if req not in entry:
                    raise CertificateValidationError(
                        f"{epath}: unresolved_candidate missing '{req}'"
                    )
                _validate_nonneg_int_or_decimal(entry[req], req, epath)
            if "factors" not in entry:
                raise CertificateValidationError(
                    f"{epath}: unresolved_candidate missing 'factors'"
                )
            _validate_factor_power_list(entry["factors"], f"{epath}.factors")
            prime_certs = entry.get("prime_certs")
            if not isinstance(prime_certs, list):
                raise CertificateValidationError(
                    f"{epath}.prime_certs: expected JSON array of primality certificates"
                )
            for pidx, pcert in enumerate(prime_certs):
                validate_primality_cert_schema(pcert, f"{epath}.prime_certs[{pidx}]")
        elif kind == "overflow":
            for req in ("p", "pow", "p_pow", "sigma_p_pow", "threshold_bound"):
                if req not in entry:
                    raise CertificateValidationError(
                        f"{epath}: overflow missing '{req}'"
                    )
                _validate_nonneg_int_or_decimal(entry[req], req, epath)
            if min_target_bound is not None:
                threshold_val = int(entry["threshold_bound"])
                if threshold_val < min_target_bound:
                    raise CertificateValidationError(
                        f"{epath}.threshold_bound: {threshold_val} is below required target_bound ({min_target_bound})"
                    )
        else:
            raise CertificateValidationError(
                f"{epath}.kind: expected 'unresolved_candidate' or 'overflow', got {kind!r}"
            )
    return data


@dataclasses.dataclass(frozen=True)
class VerifiedManifestContext:
    """
    Immutable, run-scoped snapshot of verified certificate-independent manifest,
    bounds, TCB, Lean proof file, and theorem checks.

    Never cache or share across separate verification invocations.
    """

    manifest_path: str
    manifest_hash: str
    manifest: dict[str, Any]
    bounds_manifest_hash: str
    bounds_path: str = ""
    repo_root: str | None = None
    computed_logic_hash: str | None = None
    computed_ext_hash: str | None = None
    file_hashes: Mapping[str, str] = dataclasses.field(
        default_factory=lambda: MappingProxyType({})
    )
    allow_missing_sources: bool = False
    has_physical_files: bool = True
    total_theorems: int = 0
    unconditional_proven_count: int = 0
    conjectural_count: int = 0
    proof_files_count: int = 0
    _ext_hash_checked: bool = dataclasses.field(
        default=False, repr=False, compare=False
    )
    _ext_hash_error: Exception | None = dataclasses.field(
        default=None, repr=False, compare=False
    )

    def __post_init__(self) -> None:
        if not isinstance(self.file_hashes, MappingProxyType):
            object.__setattr__(
                self, "file_hashes", MappingProxyType(dict(self.file_hashes))
            )

    def get_or_compute_extension_hash(self) -> tuple[str | None, Exception | None]:
        """Lazily computes and caches the GPU extension TCB hash once per run."""
        if not self._ext_hash_checked:
            if self.repo_root is not None:
                try:
                    ext_fn = resolve_cert_util_attr("hash_extension_tcb", None)
                    if ext_fn is None:
                        raise RuntimeError("hash_extension_tcb is not available")
                    ext_hash = ext_fn(self.repo_root)
                    object.__setattr__(self, "computed_ext_hash", ext_hash)
                except Exception as ext_e:
                    object.__setattr__(self, "_ext_hash_error", ext_e)
            object.__setattr__(self, "_ext_hash_checked", True)
        return self.computed_ext_hash, self._ext_hash_error


CORE_THEOREMS = [
    "UALBF.Engine.ruleA_safe",
    "UALBF.Engine.ruleB_exclusion_safe",
    "UALBF.Engine.prasad_sunitha_component_bound",
    "UALBF.Engine.prasad_sunitha_component_bound_qpn",
    "UALBF.Engine.coprime_3_component_bound_qpn",
    "UALBF.Engine.baseline_component_bound_qpn",
    "UALBF.Engine.prasad_sunitha_component_bound_div_5_coprime_3",
    "UALBF.Engine.prasad_sunitha_component_bound_hagis1982",
    "UALBF.Engine.CyclotomicGraph.zsigmondy_forced_exclusion",
    "UALBF.Engine.CyclotomicGraph.cyclotomic_factor_excludes_and_mod8",
    "UALBF.Engine.CyclotomicGraph.cyclotomic_mod8_obstruction",
    "UALBF.Engine.CyclotomicGraph.prefix_exclusion_sound",
    "UALBF.Engine.CyclotomicGraph.prefix_collision_refutes_qpn",
    "UALBF.Engine.CyclotomicGraph.relational_sieve_soundness_generic",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness",
    "UALBF.Engine.Bipartition.prefix_sigma_coprime",
    "UALBF.Engine.Bipartition.ambs_suffix_target",
    "UALBF.Engine.Bipartition.no_solution_no_qpn",
    "UALBF.QPN.AbundancyBound.qpn_abundancy_target",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_unconditional",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_33_t61",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_div_33",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_105_t61",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_105",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3_div_19_t61",
    "UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3_div_19",
    "UALBF.QPN.AbundancyBound.prefix_euler_prod_le_totient_ratio",
    "UALBF.QPN.AbundancyBound.abundancy_starvation",
    "UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional",
    "UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional",
    "UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional",
    "UALBF.Pure.RationalBounds.mod6_pair_inv_cube_le_telescope",
    "UALBF.Pure.RationalBounds.tail_correction_bound_mod6",
    "UALBF.Pure.RationalBounds.tail_correction_bound_generic",
    "UALBF.Pure.RationalBounds.tail_correction_bound",
    "UALBF.QPN.Obstruction.legendre_cattaneo_obstruction",
    "UALBF.QPN.BasicProperties.qpn_is_odd_square",
    "UALBF.QPN.BasicProperties.qpn_coprime_sigma",
    "UALBF.QPN.BasicProperties.qpn_exact_val_sigma_not_dvd",
    "UALBF.QPN.Valuation.val_3_ge_4",
    "UALBF.QPN.Valuation.val_3_ge_6_of_div_33",
    "UALBF.QPN.Valuation.val_7_ge_4_of_div_19",
    "UALBF.QPN.Valuation.val_11_ge_6_of_div_5",
    "UALBF.QPN.Valuation.val_ge_6_of_mod8_5",
    "UALBF.QPN.Valuation.val_5_ge_6",
    "UALBF.QPN.Valuation.val_5_ge_4",
    "UALBF.QPN.Valuation.val_7_ge_4",
    "UALBF.QPN.Valuation.val_11_ge_16",
    "UALBF.QPN.Valuation.val_11_ge_4",
    "UALBF.QPN.Valuation.val_13_ge_6",
    "UALBF.QPN.Valuation.val_13_ge_4",
    "UALBF.QPN.Valuation.val_19_ge_16",
    "UALBF.Pure.MultiplicativeOrder.prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one",
    "UALBF.Pure.MultiplicativeOrder.prime_dvd_sigma_prime_pow_iff_orderOf_dvd",
    "UALBF.Pure.MultiplicativeOrder.prime_dvd_sigma_prime_pow_of_mod_pow_eq_one",
    "UALBF.QPN.Valuation.qpn_not_orderOf_dvd_val_succ",
    "UALBF.QPN.Valuation.qpn_not_prime_dvd_val_succ_of_dvd_sub_one",
    "UALBF.QPN.Valuation.qpn_not_orderOf_dvd_val_succ_of_dvd_N",
    "UALBF.QPN.Valuation.qpn_not_prime_dvd_val_succ_of_dvd_sub_one_of_dvd_N",
    "UALBF.QPN.Valuation.val_ge_4_of_mod7_2_or_4",
    "UALBF.QPN.Valuation.val_ge_4_of_mod13_3_or_9",
    "UALBF.QPN.Valuation.val_ge_8_of_mod40_11",
    "UALBF.QPN.Valuation.val_ge_8_of_mod56_29",
    "UALBF.QPN.Valuation.val_3_mod_12",
    "UALBF.QPN.Valuation.val_5_mod_120",
    "UALBF.QPN.ValuationOrderCert.checkPrimalityCert_sound",
    "UALBF.QPN.ValuationOrderCert.checkPrimeFloor_sound",
    "UALBF.QPN.ValuationOrderCert.checkFloorTable_sound",
    "UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid",
    "UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_sound",
    "UALBF.QPN.ValuationOrderCert.hasFloor_improvedPrimeFloorTable_sound",
    "UALBF.QPN.ValuationOrderCert.val_11_ge_16",
    "UALBF.QPN.ValuationOrderCert.val_19_ge_16",
    "UALBF.QPN.ValuationOrderCert.val_23_ge_4",
    "UALBF.QPN.ValuationOrderCert.val_29_ge_22",
    "UALBF.QPN.ValuationOrderCert.val_37_ge_30",
    "UALBF.Pure.Arithmetic.chi16_mul_hom",
    "UALBF.Pure.Arithmetic.prod_mod_16_of_mod_8",
    "UALBF.QPN.Obstruction.qpn_mod_16_eq_3",
    "UALBF.QPN.PrasadSunitha.qpn_mod16_conservation",
    "UALBF.QPN.PrasadSunitha.qpn_odd_special_factors",
    "UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound",
    "UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9",
    "UALBF.QPN.PrasadSunitha.qpn_coprime_3_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_div_5_coprime_3_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound",
    "UALBF.QPN.PrasadSunitha.qpn_omega7_minFac_eq_3",
    "UALBF.QPN.PrasadSunitha.qpn_omega7_p1_le_3",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional_sq",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_15_sq",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_div_3",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_div_5_coprime_3",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_15",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_3",
    "UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_3",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_9",
    "UALBF.QPN.TouchardQPN.qpn_sigma_mod_24",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_prime_factor_mod_8",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_not_18_smooth",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_largest_prime_factor_ge_19",
    "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_19",
    "UALBF.QPN.Div3Omega8.checkSkeletonNode_sound",
    "UALBF.QPN.Div3Omega8.checkDiv3Omega8_sound",
    "UALBF.QPN.Div3Omega8.checkDiv3Omega8_conditional_sound",
    "UALBF.Pure.EulerProduct.odd_euler_prod_sq_lt",
    "UALBF.QPN.SmallestPrimeBound.qpn_minPrime_ge_3",
    "UALBF.QPN.SmallestPrimeBound.qpn_minPrime_general_bound",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_7_minPrime_eq_3",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_le_14_minPrime_le_5",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_7_secondPrime_le_13",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_7_bounds",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_7_thirdPrime_le_67",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_8_minPrime_eq_3",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_8_secondPrime_le_13",
    "UALBF.QPN.SmallestPrimeBound.qpn_omega_eq_8_bounds",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_dvd_35",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_minPrime_eq_5",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_secondPrime_eq_7",
    "UALBF.QPN.SmallestPrimeBound.qpn_coprime_3_omega_eq_9_thirdPrime_le_13",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_of_valuation",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_19",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_43_of_val3_ge_12",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_29",
    "UALBF.Pure.Zsigmondy.sigma_prime_pow_omega_ge_tau_sub_one",
    "UALBF.Pure.Zsigmondy.sigma_prime_pow_eq_prime_pow_imp_prime",
    "UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_omega_ge_tau_val_sub_one",
    "UALBF.QPN.MultiplicityBounds.qpn_omega_le_two_mul_add_one_bigOmega",
    "UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_7",
    "UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_9_coprime_3",
    "UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_8_coprime_3",
    "UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_15_coprime_15",
    "UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_16_div_3",
    "UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_5_coprime_3",
    "UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_20_div_5_coprime_3",
    "UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_30_coprime_15",
    "UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_16",
    "UALBF.QPN.MultiplicityBounds.qpn_tau_ge_3645_div_3",
    "UALBF.QPN.MultiplicityBounds.qpn_tau_ge_45927_div_5_coprime_3",
    "UALBF.QPN.MultiplicityBounds.qpn_tau_ge_15309_div_5_coprime_3",
    "UALBF.QPN.MultiplicityBounds.qpn_tau_ge_14348907_coprime_15",
    "UALBF.QPN.MultiplicityBounds.qpn_tau_ge_3645",
    "UALBF.Engine.TouchardBridge.touchard_bridge",
    "UALBF.Engine.TouchardBridge.reachability_soundness",
    "UALBF.FFI.fromU512_toU512",
    "UALBF.FFI.toU512_fromU512",
    "UALBF.FFI.fromU512_eq_fromU512Fast",
    "UALBF.FFI.modInverse_spec",
    "UALBF.FFI.ualbf_mod_inverse_opt_eq",
    "UALBF.FFI.ualbf_mod_inverse_ok_limbs_eq",
    "UALBF.FFI.ualbf_mod_inverse_limb_eq",
    "UALBF.FFI.ualbf_check_crt_1155_limbs_eq",
    "UALBF.FFI.U512.w0_mk",
    "UALBF.FFI.U512.w1_mk",
    "UALBF.FFI.U512.w2_mk",
    "UALBF.FFI.U512.w3_mk",
    "UALBF.FFI.U512.w4_mk",
    "UALBF.FFI.U512.w5_mk",
    "UALBF.FFI.U512.w6_mk",
    "UALBF.FFI.U512.w7_mk",
    "UALBF.Engine.Mod1155Bridge.mod_eq_of_mod_eq_of_dvd",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod3",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod5",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod7",
    "UALBF.Engine.Mod1155Bridge.mod1155_to_mod11",
    "UALBF.Engine.Mod1155Bridge.mod1155_soundness",
    "UALBF.Engine.Mod1155Bridge.ualbf_check_crt_1155_sound",
    "UALBF.Fixed64.scaleBoundCeil_conservative",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_3",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_5",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_9",
    "UALBF.Engine.Mod3Bridge.ualbf_check_mod_3_soundness_ffi",
    "UALBF.Engine.Mod3Bridge.qpn_coprime_3_sigma_mod_3",
    "UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness",
    "UALBF.Engine.Mod5Bridge.ualbf_check_mod_5_soundness_ffi",
    "UALBF.Engine.SieveSoundness.ModularSieve",
    "UALBF.QPN.AbundancyBound.lean_abundancy_starvation_theorem",
    "UALBF.QPN.AbundancyBound.verify_starvation_pruning",
    "UALBF.QPN.AbundancyBound.is_starved_bound",
    "UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
    "UALBF.QPN.AbundancyBound.correction_factor_bound_div_5_coprime_3",
    "UALBF.QPN.AbundancyBound.correction_factor_bound_div_3",
    "UALBF.Engine.Bipartition.coprime_multiplicative_nonlinear",
    "UALBF.Engine.Bipartition.coprime_multiplicative",
    "UALBF.Engine.Bipartition.disjoint_by_construction",
    "UALBF.QPN.PrasadSunitha.verify_prasad_sunitha",
    "UALBF.QPN.TouchardQPN.screen_mod_8",
    "UALBF.QPN.Obstruction.is_valid_mod_8",
    "UALBF.Engine.SieveSoundness.passes_raycast_sieve_spec",
    "UALBF.Engine.SieveSoundness.verified_passes_raycast_sieve",
    "UALBF.Engine.CyclotomicGraph.zsigmondy_odd_prime_preconditions",
    "UALBF.Pure.Arithmetic.lemma_composite_has_prime_factor_le_sqrt",
    "UALBF.Pure.Arithmetic.lemma_smallest_factor_is_prime",
    "UALBF.Pure.Arithmetic.lemma_modpow_mod_divisibility",
    "UALBF.Pure.Arithmetic.lemma_modpow_add_mul",
    "UALBF.Pure.Arithmetic.lemma_order_exists",
    "UALBF.Pure.Arithmetic.lemma_order_prime_factor",
    "UALBF.Pure.Arithmetic.lemma_divisibility_bounds",
    "UALBF.Pure.Arithmetic.lemma_fermat_little_theorem",
    "UALBF.Pure.Arithmetic.lemma_order_le_p_minus_1",
    "UALBF.Pure.Arithmetic.lemma_square_comparison_contradiction",
    "UALBF.Pure.Arithmetic.lemma_f_squared_gt_n_minus_1",
    "UALBF.Pure.Arithmetic.lemma_pocklington_certificate",
    "UALBF.Pure.Arithmetic.lemma_bls_certificate",
    "UALBF.Pure.Arithmetic.lemma_divisor_composite",
    "UALBF.Pure.Arithmetic.lemma_miller_rabin_composite",
    "UALBF.Pure.Arithmetic.lemma_divisibility_transitive",
    "UALBF.Certificate.Soundness.checkCert_sound",
    "UALBF.Certificate.Soundness.checkShardedCert_sound",
    "UALBF.Certificate.StreamChecker.runStream_sound",
    "UALBF.Certificate.Soundness.checkShardedStreamCert_sound",
    "UALBF.Certificate.WitnessSoundness.checkPrimalityCert_sound",
    "UALBF.Certificate.WitnessSoundness.checkCompositenessWitness_sound",
    "UALBF.Certificate.WitnessSoundness.checkSidecarResolution_sound",
    "UALBF.Certificate.WitnessSoundness.checkSidecarResolutionBundle_sound",
    "UALBF.QPN.TouchardQPN.qpn_sigma_mod_16",
    "UALBF.QPN.TouchardQPN.qpn_sigma_mod_48",
    "UALBF.QPN.Obstruction.qpn_mod_81_eq_1",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_1296_of_81_dvd",
    "UALBF.QPN.Obstruction.qpn_mod_15625_eq_1",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_250000_of_15625_dvd",
    "UALBF.QPN.Obstruction.qpn_mod_7_neq",
    "UALBF.QPN.Obstruction.qpn_mod_11_neq",
    "UALBF.QPN.Obstruction.qpn_mod_13_neq",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_1296_of_3_dvd",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_250000_of_5_dvd",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_81_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_25_survival",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_7",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_11",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_13",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_7",
    "UALBF.Engine.SieveSoundness.rust_sieve_soundness_mod_13",
    "UALBF.Engine.Mod1155Bridge.qpn_sigma_mod_1155_exclusions",
    "UALBF.Pure.QuadraticObstruction.card_quadImage",
    "UALBF.Pure.QuadraticObstruction.card_quadImageNonzero",
    "UALBF.Pure.QuadraticObstruction.card_quadResidues",
    "UALBF.Pure.QuadraticObstruction.card_quadResiduesNonzero",
    "UALBF.Pure.QuadraticObstruction.card_lifted_prime_pow_survival_gen",
    "UALBF.Pure.QuadraticObstruction.card_lifted_prime_pow_survival",
    "UALBF.Pure.QuadraticObstruction.card_crt_disjoint_union_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_prime_qr",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_17_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_17_survival_card",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_19_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_19_survival_card",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_23_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_23_survival_card",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_29_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_29_survival_card",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_31_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_31_survival_card",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_37_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_37_survival_card",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_41_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_41_survival_card",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_43_survival",
    "UALBF.QPN.Obstruction.qpn_sigma_mod_43_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_prime_pow_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_15625_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_15625_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_14641_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_14641_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_4826809_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_4826809_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_194481_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_194481_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_289_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_289_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_130321_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_130321_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_529_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_529_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_594823321_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_594823321_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_961_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_961_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_2565726409_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_2565726409_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_1681_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_1681_survival_card",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_3418801_survival",
    "UALBF.QPN.ValuationObstruction.qpn_sigma_mod_3418801_survival_card",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_17",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_19",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_23",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_29",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_31",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_37",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_41",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_43",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_15625",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_14641",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_4826809",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_194481",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_289",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_130321",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_529",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_594823321",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_961",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_2565726409",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_1681",
    "UALBF.Engine.Obstruction.qpn_sigma_mod_3418801",
    "UALBF.Pure.DiophantinePower.isUnit_iff_eq_one_or_neg_one",
    "UALBF.Pure.DiophantinePower.two_mul_sq_add_one_eq_cube_iff",
    "UALBF.Pure.DiophantinePower.two_mul_sq_add_one_eq_pow_five_iff",
    "UALBF.Pure.DiophantinePower.sigma_prime_sq_not_square",
    "UALBF.Pure.DiophantinePower.sigma_prime_pow_four_isSquare_iff",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_prime",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_square",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_cube",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_not_fifth_power",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_prime_power_mod_48",
    "UALBF.QPN.SigmaDiophantine.qpn_sigma_prime_power_exp_dvd",
    "UALBF.Pure.Arithmetic.not_nine_dvd_sq_add_self_add_one",
    "UALBF.Pure.Arithmetic.nat_sqrt_le_of_sq_add_self_add_one_eq",
    "UALBF.Pure.Arithmetic.nat_sqrt_sqrt_le_of_pow_four_sum_eq",
    "UALBF.Pure.RationalBounds.geom_sum_range_le_inv",
    "UALBF.Pure.RationalBounds.sum_pow_le_inv_of_injOn",
    "UALBF.Pure.RationalBounds.sum_pow_mul_pow_le_of_injOn",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_43",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_sigma_ge_43",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_not_42_smooth",
    "UALBF.QPN.SmoothnessBound.qpn_sigma_largest_prime_factor_ge_43",
    "UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_43",
    "UALBF.QPN.SmoothnessStraddle.verifySmoothnessBound_sound",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_53",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_53",
    "UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_59",
    "UALBF.QPN.LargestPrimeFactor.exists_prime_dvd_ge_59",
    "UALBF.Pure.ABCConjecture.natRootFloor_spec",
    "UALBF.Pure.ABCConjecture.le_natRootFloor_of_pow_le",
    "UALBF.Pure.ABCConjecture.natRootFloor_le_of_lt_pow",
    "UALBF.Pure.ABCConjecture.radical_pow_le_of_factorization_ge",
    "UALBF.Pure.ABCConjecture.prime_sub_one_mul_sigma_prime_pow_add_one",
    "UALBF.Pure.ABCConjecture.coprime_prime_sub_one_mul_sigma_prime_pow",
    "UALBF.Pure.ABCConjecture.radical_le_four_pow_of_primeFactors_le",
    "UALBF.Pure.ABCConjecture.radical_le_four_pow_sup_primeFactors",
    "UALBF.QPN.ABCBridge.qpn_four_full_radical_sq_le_sqrt",
    "UALBF.QPN.ABCBridge.qpn_four_full_squarefull_sigma_is_alpha_beta_powerful",
]

CONJECTURAL_THEOREMS = [
    "UALBF.Pure.ABCConjecture.abc_two_mul_sq_succ_powerful_bound",
    "UALBF.Pure.ABCConjecture.abc_prime_pow_sigma_radical_lower_bound",
    "UALBF.Pure.ABCConjecture.abc_prime_pow_sigma_squarefull_finiteness",
    "UALBF.QPN.ABCBridge.qpn_abc_radical_sigma_lower_bound",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_bound",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_effective_ceiling",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_effective_ceiling_example",
    "UALBF.QPN.ABCBridge.qpn_abc_powerful_finiteness",
    "UALBF.QPN.ABCBridge.qpn_abc_four_full_squarefull_sigma_finiteness",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_div_3",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_div_5",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_mod8_3",
    "UALBF.QPN.ABCBridge.qpn_abc_local_sigma_radical_lower_bound_mod8_5",
    "UALBF.QPN.ABCBridge.qpn_abc_local_squarefull_finiteness",
    "UALBF.QPN.ABCBridge.qpn_abc_sigma_largest_prime_factor_log_lower_bound",
    "UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_omega_ge_8_outside_fermat_high_exp",
]

# No Lean axioms are whitelisted: any `axiom` reached by a core theorem fails the audit.
ALLOWED_AXIOMS: set[str] = set()


def format_duration(seconds: float, style: str = "short") -> str:
    """Unified duration formatting helper."""
    if seconds < 0:
        return "—"

    d, h, m, s = time_utils.decompose_duration(seconds)
    total_hours = d * 24 + h

    if style == "short":
        if total_hours > 0:
            return f"{total_hours + m / 60.0:.1f}h"
        elif m > 0:
            return f"{m + s / 60.0:.1f}m"
        else:
            return f"{s}s"
    elif style == "full":
        return f"{total_hours} hours, {m} minutes, {s} seconds"
    return str(seconds)


def verify_manifest_chain(
    manifest: dict,
    manifest_path: str,
    bounds_path: str,
    precomputed_manifest_hash: str | None = None,
    manifest_data: dict | None = None,
    verify_bounds: bool = True,
) -> None:
    """
    Validates proof manifest hashes and bounds manifest hashes in a single call.

    Raises CertificateValidationError if any part of the chain of trust fails validation.
    """
    if (
        precomputed_manifest_hash is None or manifest_data is None
    ) and not os.path.exists(manifest_path):
        raise CertificateValidationError(
            f"Proof manifest '{manifest_path}' not found, cannot verify chain of trust."
        )

    computed_manifest_hash = (
        precomputed_manifest_hash
        if precomputed_manifest_hash is not None
        else hash_util.hash_file_bounded(manifest_path)
    )
    expected_manifest_hash = manifest.get("manifest_hash")
    if expected_manifest_hash and computed_manifest_hash != expected_manifest_hash:
        raise CertificateValidationError(
            f"Manifest hash mismatch!\nExpected: {expected_manifest_hash}\nGot:      {computed_manifest_hash}"
        )

    resolved_manifest_data = (
        manifest_data
        if manifest_data is not None
        else BoundedJSONLoader().load_file(manifest_path)
    )
    expected_bounds_hash = resolved_manifest_data.get("bounds_manifest_hash")
    if not expected_bounds_hash:
        raise CertificateValidationError(
            "Proof manifest does not contain bounds_manifest_hash"
        )

    if verify_bounds:
        if not os.path.exists(bounds_path):
            raise CertificateValidationError(
                f"Bounds manifest '{bounds_path}' not found but hash is specified in proof manifest."
            )

        computed_bounds_hash = hash_util.hash_file_bounded(bounds_path)
        if computed_bounds_hash != expected_bounds_hash:
            raise CertificateValidationError(
                f"Bounds manifest hash mismatch!\nExpected: {expected_bounds_hash}\nGot:      {computed_bounds_hash}"
            )


def compute_theorem_checksum(
    thm: dict,
    manifest_path: str | None = None,
    allow_missing_sources: bool = False,
    file_hash_cache: Mapping[str, str] | None = None,
) -> str | None:
    """
    Compute the checksum for a single theorem entry.
    Uses the physical file content hash bounded by size limits when the file exists.
    If file_hash_cache contains thm["file"], returns the cached digest without reading disk.
    If the physical proof file is missing, returns None unless metadata fallback
    is explicitly enabled via allow_missing_sources or UALBF_ALLOW_MISSING_SOURCES=1.
    """
    if file_hash_cache is not None and thm["file"] in file_hash_cache:
        return file_hash_cache[thm["file"]]

    file_path = os.path.join(_PROJECT_ROOT, "lean4-proofs", thm["file"])

    if not os.path.exists(file_path) and manifest_path:
        manifest_dir = os.path.dirname(os.path.abspath(manifest_path))
        file_path = os.path.join(manifest_dir, "lean4-proofs", thm["file"])
        if not os.path.exists(file_path):
            file_path = os.path.join(manifest_dir, thm["file"])

    if not os.path.exists(file_path):
        file_path = os.path.join("lean4-proofs", thm["file"])

    if os.path.exists(file_path):
        return hash_util.hash_file_bounded(file_path)

    explicit_fallback = allow_missing_sources or env_util.get_env_var(
        "UALBF_ALLOW_MISSING_SOURCES", False
    )
    if explicit_fallback:
        return hash_util.hash_theorem_metadata(thm["name"], thm["file"], thm["status"])
    return None


def verify_theorem_checksum(
    thm: dict,
    manifest_path: str | None = None,
    allow_missing_sources: bool = False,
    file_hash_cache: Mapping[str, str] | None = None,
) -> bool:
    """
    Compute and verify the checksum for a single theorem entry.
    The checksum is computed using the physical file content hash bounded by size limits.
    If the physical proof file is missing, returns False unless metadata fallback
    is explicitly enabled via allow_missing_sources parameter or UALBF_ALLOW_MISSING_SOURCES=1.
    """
    compute_fn = resolve_cert_util_attr(
        "compute_theorem_checksum", compute_theorem_checksum
    )
    computed = compute_fn(
        thm,
        manifest_path=manifest_path,
        allow_missing_sources=allow_missing_sources,
        file_hash_cache=file_hash_cache,
    )
    if computed is None:
        return False
    return computed == thm.get("checksum", "")
