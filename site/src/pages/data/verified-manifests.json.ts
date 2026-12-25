import type { APIRoute } from 'astro';
import { loadBoundsManifest, loadProofManifest, loadTcbManifest } from '../../lib/manifests';

export const GET: APIRoute = () => {
  const bounds = loadBoundsManifest();
  const proofs = loadProofManifest();
  const tcb = loadTcbManifest();

  const payload = {
    schema_version: '1.0',
    source_manifests: {
      manifest: 'manifest.json',
    },
    hashes: {
      verified_logic_hash: tcb.verified_logic_hash,
      verified_extension_hash: tcb.verified_extension_hash,
      bounds_manifest_hash: proofs.bounds_manifest_hash,
    },
    bounds: {
      omega_bounds: bounds.omega_bounds,
      coprime_partition_omega_bounds: bounds.coprime_partition_omega_bounds,
      analytical_lower_bounds: bounds.analytical_lower_bounds,
      prime_factor_bounds: bounds.prime_factor_bounds,
      multiplicity_bounds: bounds.multiplicity_bounds,
      divisor_count_bounds: bounds.divisor_count_bounds,
      omega_upper_bounds: bounds.omega_upper_bounds,
      structural_bounds: bounds.structural_bounds,
      euler_ceiling: bounds.euler_ceiling,
      overflow_threshold: bounds.overflow_threshold,
      search_bounds: bounds.search_bounds,
      crt_obstruction: bounds.crt_obstruction,
      touchard_mod_24: bounds.touchard_mod_24,
      miller_rabin_20_base_sufficiency: bounds.miller_rabin_20_base_sufficiency,
      conjectural_bounds: bounds.conjectural_bounds,
      prime_factor_list: bounds.prime_factor_list,
      static_suffix_bounds: bounds.static_suffix_bounds,
      static_suffix_bounds_offset: bounds.static_suffix_bounds_offset,
      lattice_target_penalty_base: bounds.lattice_target_penalty_base,
      lattice_precision_tolerance: bounds.lattice_precision_tolerance,
      verified_bounds: bounds.verified_bounds,
    },
    theorems: proofs.theorems.map((t) => ({
      name: t.name,
      module: t.module,
      target: t.target,
      file: t.file,
      status: t.status,
      checksum: t.checksum,
      pure_kernel: t.pure_kernel,
      axioms: t.axioms,
      uses_sorry: t.uses_sorry,
      uses_of_reduce_bool: t.uses_of_reduce_bool,
      custom_axioms: t.custom_axioms,
      ...(t.hypothesis_dependency ? { hypothesis_dependency: t.hypothesis_dependency } : {}),
    })),
    tcb_files: tcb.tcb_files.map((entry) => ({
      file: entry.file,
      checksum: entry.checksum,
    })),
    proof_files_count: proofs.proof_files.length,
  };

  return new Response(JSON.stringify(payload, null, 2), {
    status: 200,
    headers: {
      'Content-Type': 'application/json; charset=utf-8',
    },
  });
};
