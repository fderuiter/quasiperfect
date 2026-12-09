"""Lean type generation, Verus specification generation, FFI Lean spec generation, and Lean FFI parsers."""

import os
import re
from typing import Any

import manifest_util

from spec_export_lib.layout import normalize_mtime_if_lean_spec


def generate_lean_types(schema: dict[str, Any], repo_root: str) -> None:
    """Generate lean4-proofs/UALBF/Engine/SearchState.lean from schema_manifest.json."""
    lean_path = os.path.join(
        repo_root, "lean4-proofs", "UALBF", "Engine", "SearchState.lean"
    )
    with open(lean_path, "w", encoding="utf-8") as f:
        f.write("-- AUTO-GENERATED from schema_manifest.json. DO NOT EDIT.\n")
        f.write("import Mathlib.Data.Nat.Basic\n")
        f.write("import UALBF.FFI\n\n")
        f.write("set_option linter.all false\n\n")
        f.write("namespace UALBF.Engine\n\n")

        for struct_name, struct_def in schema.items():
            if "fields" not in struct_def:
                continue
            fields = struct_def["fields"]
            f.write(f"structure {struct_name} where\n")
            for field in fields:
                f.write(f"  {field['name']} : {field['lean_type']}\n")
            f.write("deriving Inhabited, Repr\n\n")

            has_transport = any("ffi_transport_type" in field for field in fields)
            if has_transport:
                transport_name = f"{struct_name}Transport"
                f.write(f"structure {transport_name} where\n")
                for field in fields:
                    if "ffi_transport_type" in field:
                        ffi_t = field["ffi_transport_type"]
                        if ffi_t == "U512":
                            f.write(f"  {field['name']} : UALBF.FFI.U512\n")
                        elif ffi_t == "Array U512":
                            f.write(f"  {field['name']} : Array UALBF.FFI.U512\n")
                    else:
                        f.write(f"  {field['name']} : {field['lean_type']}\n")
                f.write("deriving Inhabited\n\n")

                f.write(
                    f"def {transport_name}.toNative (t : {transport_name}) : {struct_name} := {{\n"
                )
                for field in fields:
                    if "ffi_transport_type" in field:
                        ffi_t = field["ffi_transport_type"]
                        if ffi_t == "U512":
                            f.write(
                                f"  {field['name']} := UALBF.FFI.fromU512 t.{field['name']},\n"
                            )
                        elif ffi_t == "Array U512":
                            f.write(
                                f"  {field['name']} := t.{field['name']}.map UALBF.FFI.fromU512,\n"
                            )
                    else:
                        f.write(f"  {field['name']} := t.{field['name']},\n")
                f.write("}\n\n")

        f.write("end UALBF.Engine\n")

    normalize_mtime_if_lean_spec(lean_path)


def generate_verus_specs(
    bounds: dict[str, Any], repo_root: str, bounds_hash: str
) -> str:
    """Render and write rust-engine/src/lean_export.rs from bounds_manifest.json; returns output path."""
    export_path = os.path.join(repo_root, "rust-engine", "src", "lean_export.rs")
    cfg = manifest_util.unpack_bounds_manifest(bounds)
    with open(export_path, "w", encoding="utf-8") as f:
        f.write(f"""// AUTO-GENERATED from bounds_manifest.json. DO NOT EDIT.

pub const EXPORTED_BOUNDS_MANIFEST_HASH: &str = "{bounds_hash}";

use vstd::prelude::*;

verus! {{
    pub open spec fn lean_prime_split_threshold() -> nat {{ 61 }}
    pub open spec fn lean_prasad_sunitha_bound() -> nat {{ {cfg.prasad_proof} }}
    pub open spec fn lean_prasad_sunitha_combined() -> nat {{ {cfg.prasad_bound} }}
    pub open spec fn lean_div_5_coprime_3_bound() -> nat {{ {cfg.div_5_coprime_3_proof} }}
    pub open spec fn lean_div_5_coprime_3_combined() -> nat {{ {cfg.div_5_coprime_3_bound} }}
    pub open spec fn lean_hagis1982_combined() -> nat {{ {cfg.baseline_min} }}
    pub open spec fn lean_qpn_totient_bound_num() -> nat {{ {cfg.euler_num} }}
    pub open spec fn lean_qpn_totient_bound_den() -> nat {{ {cfg.euler_den} }}
    pub open spec fn lean_target_min_log10() -> nat {{ {cfg.target_min_log10} }}
    pub open spec fn lean_target_max_log10() -> nat {{ {cfg.target_max_log10} }}
    pub open spec fn lean_sieve_limit() -> nat {{ {cfg.sieve_limit} }}
    pub open spec fn lean_trial_division_limit() -> nat {{ {cfg.trial_division_limit} }}
    pub open spec fn lean_max_exponent() -> nat {{ {cfg.max_exponent} }}
    pub open spec fn lean_prefix_stop_threshold() -> nat {{ {cfg.prefix_stop_threshold} }}
    pub open spec fn lean_pollard_rho_iteration_limit() -> nat {{ {cfg.pollard_rho_iteration_limit} }}
    pub open spec fn lean_pollard_rho_batch_size() -> nat {{ {cfg.pollard_rho_batch_size} }}
    pub open spec fn lean_overflow_threshold_num() -> nat {{ {cfg.overflow_num} }}
    pub open spec fn lean_overflow_threshold_den() -> nat {{ {cfg.overflow_den} }}
    pub open spec fn lean_raycast_gpu_threshold() -> nat {{ {cfg.raycast_gpu_threshold} }}
    pub open spec fn lean_raycast_chunk_size() -> nat {{ {cfg.raycast_chunk_size} }}
    pub open spec fn lean_conjectural_active() -> bool {{ {str(cfg.conjectural_active).lower()} }}
    pub open spec fn lean_conjectural_max_log10_ceiling() -> nat {{ {cfg.conjectural_max_log10} }}
    pub open spec fn lean_crt_modulus_product() -> nat {{ {cfg.crt_modulus_product} }}

    pub open spec fn lean_hagis1982_min_prime_factors() -> nat {{ {cfg.hagis1982_proof} }}
    pub open spec fn lean_hagis1982_offset() -> nat {{ {cfg.hagis1982_gap} }}
    pub open spec fn lean_prasad_sunitha_offset() -> nat {{ {cfg.prasad_gap} }}
    pub open spec fn lean_div_5_coprime_3_offset() -> nat {{ {cfg.div_5_coprime_3_gap} }}
    pub open spec fn lean_miller_rabin_20_base_sufficiency() -> bool {{ {str(cfg.mr_20_base_axiomatic).lower()} }}

    pub proof fn prove_prime_split_threshold_equivalence()
        ensures (crate::manifest_constants::PRIME_SPLIT_THRESHOLD as nat) == lean_prime_split_threshold()
    {{}}

    pub proof fn prove_prasad_sunitha_bound_equivalence()
        ensures (crate::manifest_constants::PRASAD_SUNITHA_PROOF_BOUND as nat) == lean_prasad_sunitha_bound()
    {{}}

    pub proof fn prove_prasad_sunitha_combined_equivalence()
        ensures (crate::manifest_constants::PRASAD_SUNITHA_BOUND_NO_3_5 as nat) == lean_prasad_sunitha_combined()
    {{}}

    pub proof fn prove_div_5_coprime_3_bound_equivalence()
        ensures (crate::manifest_constants::DIV_5_COPRIME_3_PROOF_BOUND as nat) == lean_div_5_coprime_3_bound()
    {{}}

    pub proof fn prove_div_5_coprime_3_combined_equivalence()
        ensures (crate::manifest_constants::DIV_5_COPRIME_3_BOUND as nat) == lean_div_5_coprime_3_combined()
    {{}}

    pub proof fn prove_baseline_min_prime_factors_proof_bound_equivalence()
        ensures (crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND as nat) == lean_hagis1982_min_prime_factors()
    {{}}

    pub proof fn prove_baseline_min_prime_factors_equivalence()
        ensures (crate::manifest_constants::BASELINE_MIN_PRIME_FACTORS as nat) == lean_hagis1982_combined()
    {{}}

    pub proof fn prove_euler_ceiling_num_equivalence()
        ensures (crate::manifest_constants::EULER_CEILING_NUM as nat) == lean_qpn_totient_bound_num()
    {{}}

    pub proof fn prove_euler_ceiling_den_equivalence()
        ensures (crate::manifest_constants::EULER_CEILING_DEN as nat) == lean_qpn_totient_bound_den()
    {{}}

    pub proof fn prove_target_min_log10_equivalence()
        ensures (crate::manifest_constants::TARGET_MIN_LOG10 as nat) == lean_target_min_log10()
    {{}}

    pub proof fn prove_target_max_log10_equivalence()
        ensures (crate::manifest_constants::TARGET_MAX_LOG10 as nat) == lean_target_max_log10()
    {{}}

    pub proof fn prove_sieve_limit_equivalence()
        ensures (crate::manifest_constants::SIEVE_LIMIT as nat) == lean_sieve_limit()
    {{}}

    pub proof fn prove_trial_division_limit_equivalence()
        ensures (crate::manifest_constants::TRIAL_DIVISION_LIMIT as nat) == lean_trial_division_limit()
    {{}}

    pub proof fn prove_max_exponent_equivalence()
        ensures (crate::manifest_constants::MAX_EXPONENT as nat) == lean_max_exponent()
    {{}}

    pub proof fn prove_prefix_stop_threshold_equivalence()
        ensures (crate::manifest_constants::PREFIX_STOP_THRESHOLD as nat) == lean_prefix_stop_threshold()
    {{}}

    pub proof fn prove_pollard_rho_iteration_limit_equivalence()
        ensures (crate::manifest_constants::POLLARD_RHO_ITERATION_LIMIT as nat) == lean_pollard_rho_iteration_limit()
    {{}}

    pub proof fn prove_pollard_rho_batch_size_equivalence()
        ensures (crate::manifest_constants::POLLARD_RHO_BATCH_SIZE as nat) == lean_pollard_rho_batch_size()
    {{}}

    pub proof fn prove_overflow_threshold_num_equivalence()
        ensures (crate::manifest_constants::OVERFLOW_THRESHOLD_NUM as nat) == lean_overflow_threshold_num()
    {{}}

    pub proof fn prove_overflow_threshold_den_equivalence()
        ensures (crate::manifest_constants::OVERFLOW_THRESHOLD_DEN as nat) == lean_overflow_threshold_den()
    {{}}

    pub proof fn prove_raycast_gpu_threshold_equivalence()
        ensures (crate::manifest_constants::RAYCAST_GPU_THRESHOLD as nat) == lean_raycast_gpu_threshold()
    {{}}

    pub proof fn prove_raycast_chunk_size_equivalence()
        ensures (crate::manifest_constants::RAYCAST_CHUNK_SIZE as nat) == lean_raycast_chunk_size()
    {{}}

    pub proof fn prove_conjectural_active_equivalence()
        ensures crate::manifest_constants::CONJECTURAL_ACTIVE == lean_conjectural_active()
    {{}}

    pub proof fn prove_conjectural_max_log10_ceiling_equivalence()
        ensures (crate::manifest_constants::CONJECTURAL_MAX_LOG10_CEILING as nat) == lean_conjectural_max_log10_ceiling()
    {{}}

    pub proof fn prove_crt_modulus_product_equivalence()
        ensures (crate::manifest_constants::CRT_MODULUS_PRODUCT as nat) == lean_crt_modulus_product()
    {{}}

    pub proof fn prove_combined_bounds() {{
        assert(lean_hagis1982_combined() == lean_hagis1982_min_prime_factors() + lean_hagis1982_offset());
        assert(lean_prasad_sunitha_combined() == lean_prasad_sunitha_bound() + lean_prasad_sunitha_offset());
        assert(lean_div_5_coprime_3_combined() == lean_div_5_coprime_3_bound() + lean_div_5_coprime_3_offset());
    }}
}}
""")
    return export_path


def generate_ffi_lean_spec(
    schema: dict[str, Any], repo_root: str, schema_hash: str
) -> None:
    """Generate lean4-proofs/UALBF/FFI_generated.lean from schema_manifest.json."""
    u512_def = schema.get("U512", {"bit_width": 512, "limb_width": 64})
    bit_width = int(u512_def.get("bit_width", 512))
    limb_width = int(u512_def.get("limb_width", 64))
    limb_count = bit_width // limb_width

    lean_generated_path = os.path.join(
        repo_root, "lean4-proofs", "UALBF", "FFI_generated.lean"
    )

    mk_args = " ".join(f"w{i}" for i in range(limb_count))
    mk_expr = "w0.toNat"
    for i in range(1, limb_count):
        mk_expr += f" +\n  w{i}.toNat * (2 ^ {i * limb_width})"

    getters = [
        f'@[extern "rust_u512_get_w0"]\ndef U512.w0 (u : @& U512) : UInt64 :=\n  (u % 2^{limb_width}).toUInt64'
    ]
    for i in range(1, limb_count):
        getters.append(
            f'@[extern "rust_u512_get_w{i}"]\ndef U512.w{i} (u : @& U512) : UInt64 :=\n  ((u / 2^{i * limb_width}) % 2^{limb_width}).toUInt64'
        )

    from_u512_expr = "u.w0.toNat"
    for i in range(1, limb_count):
        from_u512_expr += f" +\n  u.w{i}.toNat * (2 ^ {i * limb_width})"

    to_u512_expr = f"  U512.mk\n    (n % 2^{limb_width}).toUInt64"
    for i in range(1, limb_count):
        to_u512_expr += f"\n    ((n / 2^{i * limb_width}) % 2^{limb_width}).toUInt64"

    default_mk_args = " ".join("0" for _ in range(limb_count))

    prep_parts: list[str] = []
    for j in range(1, limb_count):
        bits = j * limb_width
        val = 2**bits
        prep_parts.append(f"  have h2_{bits} : 2^{bits} = {val} := rfl;")

    prep_names = ", ".join(f"h2_{j * limb_width}" for j in range(1, limb_count))
    omega_prep = f"""syntax "u512_omega_prep" : tactic
macro_rules
  | `(tactic| u512_omega_prep) => `(tactic|
{chr(10).join(prep_parts)}
  rw [{prep_names}] at *
  )"""

    theorems: list[str] = []
    for idx in range(limb_count):
        thm_args = " ".join(f"w{j}" for j in range(limb_count))
        h_decl = "\n  ".join(
            f"have _h{j} : w{j}.toNat < 2^64 := w{j}.toNat_lt"
            for j in range(limb_count)
        )
        theorems.append(
            f"""@[simp] theorem U512.w{idx}_mk ({thm_args} : UInt64) : U512.w{idx} (U512.mk {thm_args}) = w{idx} := by
  apply UInt64.ext
  simp [U512.w{idx}, U512.mk]
  {h_decl}
  u512_omega_prep
  omega"""
        )

    limbs = [f"u.w{i}.toNat" for i in range(limb_count)]
    current_width = limb_width
    while len(limbs) > 1:
        next_limbs: list[str] = []
        for i in range(0, len(limbs), 2):
            next_limbs.append(f"({limbs[i]} + ({limbs[i + 1]} <<< {current_width}))")
        limbs = next_limbs
        current_width *= 2
    from_u512_fast_expr = limbs[0]

    with open(lean_generated_path, "w", encoding="utf-8") as f:
        f.write(f"""import Mathlib.Data.UInt
import Mathlib.Tactic.Ring
-- AUTO-GENERATED from schema_manifest.json. DO NOT EDIT.
set_option linter.all false
set_option exponentiation.threshold 512

namespace UALBF.FFI

abbrev U512 : Type := Nat

@[extern "rust_u512_mk"]
def U512.mk ({mk_args} : UInt64) : U512 :=
  {mk_expr}

instance : Inhabited U512 where
  default := U512.mk {default_mk_args}

{chr(10).join(getters)}

{omega_prep}

{chr(10).join(theorems)}

def fromU512Fast (u : U512) : Nat :=
  {from_u512_fast_expr}

def fromU512 (u : U512) : Nat :=
  {from_u512_expr}

set_option exponentiation.threshold 512 in
@[csimp] theorem fromU512_eq_fromU512Fast : @fromU512 = @fromU512Fast := by
  funext u
  unfold fromU512 fromU512Fast
  simp only [Nat.shiftLeft_eq]
  ring

def toU512 (n : Nat) : U512 :=
{to_u512_expr}

def SCHEMA_MANIFEST_HASH : String := "{schema_hash}"

end UALBF.FFI
""")

    normalize_mtime_if_lean_spec(lean_generated_path)


def parse_lean_exports(content: str) -> list[tuple[str, str, str]]:
    """Parse @[export <c_name>] declarations from Lean source content."""
    exports: list[tuple[str, str, str]] = []
    attr_pattern = re.compile(r"@\[[^\]]*\bexport\s+([a-zA-Z0-9_]+)[^\]]*\]", re.DOTALL)
    for match in attr_pattern.finditer(content):
        c_name = match.group(1)
        rest = content[match.end() :]
        decl_pattern = re.compile(
            r"^(?:\s|/-[\s\S]*?-/|--[^\n]*\n|@\[[^\]]*\])*?"
            r"(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
            r"(?:def|opaque|abbrev|theorem|lemma)\s+\w+\s*"
            r"(.*?)\s*:\s*([a-zA-Z0-9_\.\s\(\)@&]+?)(?:\s*:=|\s+where|\n\s*\n|\n(?=\s*[a-zA-Z0-9_\.@]|\Z))",
            re.DOTALL,
        )
        m_decl = decl_pattern.match(rest)
        if m_decl:
            args_str = m_decl.group(1).strip()
            ret_type = m_decl.group(2).strip()
            exports.append((c_name, args_str, ret_type))
    return exports


def parse_lean_externs(content: str) -> list[tuple[str, str, str]]:
    """Parse @[extern "<ext_name>"] declarations from Lean source content."""
    externs: list[tuple[str, str, str]] = []
    attr_pattern = re.compile(r'@\[[^\]]*\bextern\s+"([^"]+)"[^\]]*\]', re.DOTALL)
    for match in attr_pattern.finditer(content):
        ext_name = match.group(1)
        rest = content[match.end() :]
        decl_pattern = re.compile(
            r"^(?:\s|/-[\s\S]*?-/|--[^\n]*\n|@\[[^\]]*\])*?"
            r"(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
            r"(?:opaque|def|abbrev)\s+(\S+)\s+(.*?)(?:\n|:=)",
            re.DOTALL,
        )
        m_decl = decl_pattern.match(rest)
        if m_decl:
            lean_name = m_decl.group(1).strip()
            details = m_decl.group(2).strip()
            externs.append((ext_name, lean_name, details))
    return externs
