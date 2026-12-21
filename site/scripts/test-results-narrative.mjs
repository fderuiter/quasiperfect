#!/usr/bin/env node
import assert from 'node:assert/strict';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { loadResultsNarrativeData, validateResultsNarrativeData } from './checks/results-narrative.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SITE_DIR = path.resolve(__dirname, '..');

const { interpolateBounds, resolveBoundValue } = await loadResultsNarrativeData(SITE_DIR);

const baseBounds = {
  omega_bounds: {
    hagis1982: { proof_bound: 7 },
    not_div_15: { proof_bound: 8 },
    div_5_coprime_3: { proof_bound: 9 },
    prasad_sunitha: { proof_bound: 16 },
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
  },
  prime_factor_bounds: {
    largest_prime_factor_n: { value: 97 },
    second_largest_prime_factor_n: { value: 53 },
    largest_two_prime_factors_product: { value: 5141 },
    third_largest_prime_factor_n: { value: 29 },
    largest_three_prime_factors_product: { value: 149089 },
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
      value: 8505,
      branches: {
        div_15: { value: 8505 },
        div_3_not_div_5: { value: 30375 },
        div_5_coprime_3: { value: 45927 },
        coprime_15: { value: 43046721 },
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

function runCheck(groups, theorems) {
  const errors = [];
  validateResultsNarrativeData({
    groups,
    proofManifest: { theorems },
    boundsManifest: baseBounds,
    interpolateBounds,
    resolveBoundValue,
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
  const errs = runCheck(makeGroup(['UALBF.QPN.Fixture.does_not_exist']), [cleanTheorem]);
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

console.log('Results narrative negative-fixture tests passed (10/10 cases verified).');
