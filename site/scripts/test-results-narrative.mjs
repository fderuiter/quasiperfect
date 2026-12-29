#!/usr/bin/env node
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  isTopLevelNonShardQuasiperfectModule,
  loadResultsNarrativeData,
  validateResultsNarrativeData,
} from './checks/results-narrative.mjs';
import { renderResultsNarrativeLatex } from './export-results-latex.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SITE_DIR = path.resolve(__dirname, '..');

const {
  groups: liveGroups,
  groupRegistry,
  helperAllowlist,
  interpolateBounds,
  resolveBoundValue,
} = await loadResultsNarrativeData(SITE_DIR);

const baseBounds = {
  omega_bounds: {
    hagis1982: { proof_bound: 7 },
    not_div_15: { proof_bound: 8 },
    div_5_coprime_3: { proof_bound: 10 },
    prasad_sunitha: { proof_bound: 16 },
  },
  coprime_partition_omega_bounds: {
    coprime_21: { value: 12 },
    coprime_105: { value: 27 },
    coprime_1155: { value: 42 },
    coprime_15015: { value: 62 },
  },
  euler_ceiling: {
    num: 20067,
    den: 10000,
    div_3: { num: 20092, den: 10000 },
  },
  touchard_mod_24: { modulus: 24, residues: [3, 19] },
  crt_obstruction: { moduli: [3, 5, 7, 11], modulus_product: 1155 },
  analytical_lower_bounds: {
    unconditional: { log10_floor: 35 },
    div_3: { log10_floor: 35 },
    coprime_3: { log10_floor: 40 },
    coprime_15: { log10_floor: 50 },
    coprime_21: { log10_floor: 32 },
    coprime_105: { log10_floor: 92 },
    coprime_1155: { log10_floor: 161 },
    coprime_15015: { log10_floor: 261 },
  },
  omega_upper_bounds: {
    k7_decimal_digits: 4933,
    k8_decimal_digits: 19729,
  },
  prime_factor_bounds: {
    largest_prime_factor_n: { value: 101 },
    second_largest_prime_factor_n: { value: 67 },
    largest_two_prime_factors_product: { value: 6499 },
    third_largest_prime_factor_n: { value: 31 },
    largest_three_prime_factors_product: { value: 188471 },
    fourth_largest_prime_factor_n: { value: 23 },
    largest_four_prime_factors_product: { value: 4334833 },
    omega_eq_7_second_prime_upper: { value: 13 },
    omega_eq_7_third_prime_upper: { value: 67 },
    largest_prime_factor_sigma: { value: 281 },
  },
  multiplicity_bounds: {
    big_omega_n: {
      value: 20,
      branches: {
        div_15: { value: 20 },
        div_3_not_div_5: { value: 22 },
        div_5_coprime_3: { value: 22 },
        coprime_15: { value: 32 },
      },
    },
    big_omega_two_n_plus_one: {
      value: 7,
      branches: {
        not_div_15: { value: 8 },
        coprime_3: { value: 9 },
        coprime_15: { value: 16 },
      },
    },
  },
  divisor_count_bounds: {
    tau_n: {
      value: 19845,
      branches: {
        div_15: { value: 19845 },
        div_3_not_div_5: { value: 30375 },
        div_5_coprime_3: { value: 137781 },
        coprime_15: { value: 342566866811 },
        coprime_21: { value: 1240029 },
        coprime_105: { value: 7625597484987 },
        coprime_1155: { value_exact: '109418989131512359209' },
        coprime_15015: { value_exact: '381520424476945831628649898809' },
      },
    },
  },
  verified_bounds: {
    highest_verified_log10: 35,
    highest_sharded_cert_log10: 10,
    highest_analytical_log10: 35,
  },
  conjectural_bounds: { conjecture_name: 'ABC Conjecture' },
};

function makeGroup(theorems, overrides = {}) {
  return [
    {
      id: 'fixture-group',
      title: 'Fixture Group',
      subtitle: 'Fixture subtitle',
      summary: 'Fixture summary',
      kind: 'unconditional',
      entries: [
        {
          id: 'fixture-entry',
          title: 'Fixture Entry ({{bound:omega_hagis1982}})',
          whatItSays: 'States bound {{bound:omega_hagis1982}}.',
          proofIntuition: 'Intuition.',
          whyItMatters: 'Significance.',
          theorems,
          kind: 'unconditional',
          ...overrides,
        },
      ],
    },
  ];
}

function runCheck(groups, theorems, { proofFiles = [], allowlist = {} } = {}) {
  const errors = [];
  validateResultsNarrativeData({
    groups,
    proofManifest: { theorems, proof_files: proofFiles },
    boundsManifest: baseBounds,
    interpolateBounds,
    resolveBoundValue,
    helperAllowlist: allowlist,
    fail: (msg) => errors.push(msg),
  });
  return errors;
}

const cleanTheorem = {
  name: 'UALBF.QPN.Fixture.clean_thm',
  module: 'Quasiperfect.Fixture',
  target: 'Quasiperfect',
  file: 'Quasiperfect/Fixture.lean',
  status: 'proven',
  checksum: 'a'.repeat(64),
  pure_kernel: true,
  axioms: ['propext', 'Classical.choice', 'Quot.sound'],
  uses_sorry: false,
  uses_of_reduce_bool: false,
  custom_axioms: [],
};

// 1. Clean unconditional fixture passes
assert.deepEqual(runCheck(makeGroup([cleanTheorem.name]), [cleanTheorem]), []);

// 2. Broken theorem ID fails with clear error
{
  const errs = runCheck(makeGroup(['UALBF.QPN.Fixture.does_not_exist']), [cleanTheorem], {
    allowlist: { 'Quasiperfect/Fixture.lean': 'Fixture module not cited in broken-ID test.' },
  });
  assert.equal(errs.length, 1);
  assert.match(errs[0], /missing theorem "UALBF\.QPN\.Fixture\.does_not_exist"/);
}

// 3. uses_of_reduce_bool: true fails with clear error
{
  const reduceBoolThm = { ...cleanTheorem, uses_of_reduce_bool: true };
  const errs = runCheck(makeGroup([reduceBoolThm.name]), [reduceBoolThm]);
  assert.ok(
    errs.some((e) => /uses_of_reduce_bool=true/.test(e)),
    `Expected uses_of_reduce_bool error, got: ${errs}`,
  );
}

// 4. uses_sorry: true fails with clear error
{
  const sorryThm = { ...cleanTheorem, uses_sorry: true, pure_kernel: false };
  const errs = runCheck(makeGroup([sorryThm.name]), [sorryThm]);
  assert.ok(
    errs.some((e) => /uses_sorry=true/.test(e)),
    `Expected uses_sorry error, got: ${errs}`,
  );
  assert.ok(
    errs.some((e) => /pure_kernel=false/.test(e)),
    `Expected pure_kernel error, got: ${errs}`,
  );
}

// 5. Non-empty custom_axioms fails with clear error
{
  const customAxThm = { ...cleanTheorem, custom_axioms: ['MyCustomAxiom'] };
  const errs = runCheck(makeGroup([customAxThm.name]), [customAxThm]);
  assert.ok(
    errs.some((e) => /custom_axioms/.test(e)),
    `Expected custom_axioms error, got: ${errs}`,
  );
}

// 6. Conjectural theorem inside unconditional group fails with clear error
{
  const conjThm = { ...cleanTheorem, status: 'conjectural', hypothesis_dependency: 'ABCConjectureStatement' };
  const errs = runCheck(makeGroup([conjThm.name]), [conjThm]);
  assert.ok(
    errs.some((e) => /non-proven theorem/.test(e)),
    `Expected non-proven error, got: ${errs}`,
  );
}

// 7. Unknown bound selector fails with clear error
{
  const errs = runCheck(makeGroup([cleanTheorem.name], { whatItSays: 'Uses {{bound:nonexistent_bound}}.' }), [
    cleanTheorem,
  ]);
  assert.ok(
    errs.some((e) => /nonexistent_bound/.test(e)),
    `Expected unknown bound error, got: ${errs}`,
  );
}

// 8. Touchard residues resolve to valid TeX math mode in 'tex' format and plain English in 'plain' format
assert.equal(resolveBoundValue('touchard_residues', baseBounds, 'plain'), '3 or 19');
assert.equal(resolveBoundValue('touchard_residues', baseBounds, 'tex'), '3 \\text{ or } 19');
assert.equal(resolveBoundValue('highest_sharded_cert_log10', baseBounds, 'plain'), '10');

// 9. Certificate-vs-analytical bound conflation in sharded soundness entry fails
{
  const certThm = { ...cleanTheorem, name: 'UALBF.Certificate.Soundness.checkShardedCert_sound' };
  const errs = runCheck(
    makeGroup([certThm.name], {
      id: 'proof-tree-and-sharded-soundness',
      whatItSays: 'Bound is 10^{{bound:highest_verified_log10}}.',
      boundRefs: [{ key: 'highest_verified_log10', label: 'Wrong bound' }],
    }),
    [certThm],
  );
  assert.ok(
    errs.some((e) => /highest_sharded_cert_log10/.test(e) && /whatItSays/.test(e)),
    `Expected whatItSays certificate bound separation error, got: ${errs}`,
  );
  assert.ok(
    errs.some((e) => /highest_sharded_cert_log10/.test(e) && /boundRefs/.test(e)),
    `Expected boundRefs certificate bound separation error, got: ${errs}`,
  );
}

// 10. Raw English token in mathTex outside \text{...} fails
{
  const errs = runCheck(
    makeGroup([cleanTheorem.name], {
      mathTex: String.raw`\sigma(N) \equiv 3 or 19 \pmod{24}`,
    }),
    [cleanTheorem],
  );
  assert.ok(
    errs.some((e) => /raw English token "or"/.test(e)),
    `Expected raw English mathTex token error, got: ${errs}`,
  );
}

// 11. Uncovered top-level non-shard Quasiperfect/*.lean module fails coverage gate
{
  const uncoveredThm = {
    ...cleanTheorem,
    name: 'UALBF.QPN.Uncovered.secret_thm',
    module: 'Quasiperfect.Uncovered',
    file: 'Quasiperfect/Uncovered.lean',
  };
  const errs = runCheck(makeGroup([cleanTheorem.name]), [cleanTheorem, uncoveredThm]);
  assert.ok(
    errs.some((e) => /Uncovered top-level Lean module "Quasiperfect\/Uncovered\.lean"/.test(e)),
    `Expected uncovered module error, got: ${errs}`,
  );
}

// 12. Allowlisted helper module and shard/Kernel modules pass module-coverage gate
{
  const helperThm = {
    ...cleanTheorem,
    name: 'UALBF.QPN.Helper.internal_lemma',
    module: 'Quasiperfect.Helper',
    file: 'Quasiperfect/Helper.lean',
  };
  const shardThm = {
    ...cleanTheorem,
    name: 'UALBF.QPN.Shard.shard_ok',
    module: 'QuasiperfectCerts.Coprime3Omega10CertShard0',
    file: 'QuasiperfectCerts/Coprime3Omega10CertShard0.lean',
  };
  const kernelThm = {
    ...cleanTheorem,
    name: 'UALBF.QPN.Kernel.leaf_ok',
    module: 'Quasiperfect.Kernel.Leaf',
    file: 'Quasiperfect/Kernel/Leaf.lean',
  };
  assert.equal(isTopLevelNonShardQuasiperfectModule('Quasiperfect/Spoofs.lean'), true);
  assert.equal(isTopLevelNonShardQuasiperfectModule('QuasiperfectCerts/Coprime3Omega10CertShard0.lean'), false);
  assert.equal(isTopLevelNonShardQuasiperfectModule('QuasiperfectCerts/HagisCohenCert1.lean'), false);
  assert.equal(isTopLevelNonShardQuasiperfectModule('Quasiperfect/Kernel/Leaf.lean'), false);
  const errs = runCheck(makeGroup([cleanTheorem.name]), [cleanTheorem, helperThm, shardThm, kernelThm], {
    proofFiles: [{ file: 'Quasiperfect/Constants.lean', checksum: 'b'.repeat(64) }],
    allowlist: {
      'Quasiperfect/Helper.lean': 'Internal helper module for fixture.',
      'Quasiperfect/Constants.lean': 'Manifest constants only.',
    },
  });
  assert.deepEqual(errs, []);
}

// 13. New MetaM-verified bound selectors resolve cleanly in plain and tex formats
assert.equal(resolveBoundValue('omega_coprime_21', baseBounds, 'plain'), '12');
assert.equal(resolveBoundValue('omega_coprime_105', baseBounds, 'plain'), '27');
assert.equal(resolveBoundValue('omega_coprime_1155', baseBounds, 'plain'), '42');
assert.equal(resolveBoundValue('omega_coprime_15015', baseBounds, 'plain'), '62');
assert.equal(resolveBoundValue('lb_coprime_21_log10', baseBounds, 'plain'), '32');
assert.equal(resolveBoundValue('lb_coprime_105_log10', baseBounds, 'plain'), '92');
assert.equal(resolveBoundValue('lb_coprime_1155_log10', baseBounds, 'plain'), '161');
assert.equal(resolveBoundValue('lb_coprime_15015_log10', baseBounds, 'plain'), '261');
assert.equal(resolveBoundValue('omega_upper_k7_digits', baseBounds, 'plain'), '4,933');
assert.equal(resolveBoundValue('omega_upper_k7_digits', baseBounds, 'tex'), '4933');
assert.equal(resolveBoundValue('omega_upper_k8_digits', baseBounds, 'plain'), '19,729');
assert.equal(resolveBoundValue('omega_upper_k8_digits', baseBounds, 'tex'), '19729');
assert.equal(resolveBoundValue('fourth_lpf_n', baseBounds, 'plain'), '23');
assert.equal(resolveBoundValue('lpf_quad_product', baseBounds, 'plain'), '4,334,833');
assert.equal(resolveBoundValue('omega_eq_7_second_prime_upper', baseBounds, 'plain'), '13');
assert.equal(resolveBoundValue('omega_eq_7_third_prime_upper', baseBounds, 'plain'), '67');
assert.equal(resolveBoundValue('tau_n_coprime_15', baseBounds, 'plain'), '342,566,866,811');
assert.equal(resolveBoundValue('tau_n_coprime_1155', baseBounds, 'plain'), '109,418,989,131,512,359,209');
assert.equal(resolveBoundValue('tau_n_coprime_15015', baseBounds, 'plain'), '381,520,424,476,945,831,628,649,898,809');

// 14. Exact 3-way parity between site/src/data/results/groups/*.ts, groupRegistry.ts, and index.ts
{
  const resultsDir = path.join(SITE_DIR, 'src', 'data', 'results');
  const groupsDir = path.join(resultsDir, 'groups');
  const diskGroupFiles = fs
    .readdirSync(groupsDir)
    .filter((f) => f.endsWith('.ts'))
    .map((f) => `groups/${f}`)
    .sort();
  const registryFiles = groupRegistry.map((r) => r.file).sort();
  assert.deepEqual(
    registryFiles,
    diskGroupFiles,
    'Every file in site/src/data/results/groups/*.ts must be registered in groupRegistry.ts',
  );

  const indexSrc = fs.readFileSync(path.join(resultsDir, 'index.ts'), 'utf-8');
  for (const reg of groupRegistry) {
    assert.ok(
      indexSrc.includes(reg.exportName),
      `groupRegistry.ts export "${reg.exportName}" must be imported and exported in site/src/data/results/index.ts`,
    );
  }
  assert.equal(liveGroups.length, groupRegistry.length);

  for (const [modPath, rationale] of Object.entries(helperAllowlist)) {
    assert.ok(
      isTopLevelNonShardQuasiperfectModule(modPath),
      `Allowlist entry "${modPath}" must be a top-level non-shard Quasiperfect/*.lean module`,
    );
    assert.ok(
      typeof rationale === 'string' && rationale.trim().length > 10,
      `Allowlist entry "${modPath}" must include a non-empty rationale`,
    );
  }
}

// 15. LaTeX exporter wraps .lean paths in prose with breakable \texttt{...\allowbreak{}...} to avoid Overfull \hbox
{
  const pathGroup = makeGroup([cleanTheorem.name], {
    whatItSays: 'Verified in Quasiperfect/Kernel/QuadFormNeg2BottleneckCerts.lean and Ljunggren’s bound.',
  });
  pathGroup[0].summary = 'Summary referencing Quasiperfect/Kernel/QuadFormNeg2BottleneckCerts.lean.';
  const tex = renderResultsNarrativeLatex({
    groups: pathGroup,
    proofManifest: { theorems: [cleanTheorem] },
    boundsManifest: baseBounds,
    interpolateBounds,
  });
  assert.ok(
    tex.includes(
      '\\texttt{Quasiperfect/\\allowbreak{}Kernel/\\allowbreak{}Quad\\allowbreak{}Form\\allowbreak{}Neg2\\allowbreak{}Bottleneck\\allowbreak{}Certs.\\allowbreak{}lean}',
    ),
    'Expected long .lean path in prose to be formatted with breakable \\texttt{...\\allowbreak{}...}',
  );
  assert.ok(!tex.includes('’'), 'Expected curly apostrophe to be normalized to ASCII in LaTeX output');
}

console.log('Results narrative negative-fixture & module-coverage tests passed (15/15 cases verified).');
