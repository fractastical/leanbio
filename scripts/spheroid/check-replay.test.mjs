// Copyright (c) 2026 Joel Dietz. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Joel Dietz
//
// Unit tests for scripts/spheroid/check-replay.mjs using synthetic passive-RC and bistable replays
// (including negative/mutation cases that violate RC1, RC2, RC3, and BM3).
//   node --test scripts/spheroid/check-replay.test.mjs
import test from 'node:test';
import assert from 'node:assert/strict';
import { checkReplay } from './check-replay.mjs';
import { check } from './bioelectric-check.mjs';

function makeSyntheticFixedReplay({ mutate = null } = {}) {
  const Cm = 1e-11, gleak = 2e-11, Eleak = -70, Vstart = -38;
  const tau = Cm / gleak; // 0.5 s
  const times = [0, 0.25, 0.5, 0.8];
  const mean0 = (Vstart + 3 * Eleak) / 4;
  const onMv = times.map(t => {
    const meanT = Eleak + (mean0 - Eleak) * Math.exp(-t / tau);
    const v0 = t === 0 ? Vstart : Math.min(Vstart, meanT + 3 * Math.exp(-8 * t));
    const vOther = (4 * meanT - v0) / 3;
    return [v0, vOther, vOther, vOther];
  });
  const offMv = times.map(t => {
    const v0 = Eleak + (Vstart - Eleak) * Math.exp(-t / tau);
    return [v0, Eleak, Eleak, Eleak];
  });

  if (mutate === 'rc1_overshoot') {
    onMv[1][0] = -37.2;
  } else if (mutate === 'rc2_mean_drift') {
    onMv[2] = onMv[2].map(v => v + 0.5);
  } else if (mutate === 'rc3_uncoupled_leak') {
    offMv[2][1] = -68.5;
  }

  return {
    source: { sample: 'synthetic-4cell-test' },
    model: { restMv: Eleak, startMv: Vstart, capacitanceF: Cm, leakS: gleak, coupledS: 7.5e-10, stepSeconds: 0.0005 },
    cells: [{}, {}, {}, {}],
    edges: [[0, 1], [1, 2], [2, 3]],
    timeSeconds: times,
    onMv,
    offMv,
  };
}

test('exact synthetic passive-RC fixed replay passes RC1, RC2, and RC3 (uncoupled)', async () => {
  const receipt = await checkReplay(makeSyntheticFixedReplay(), { toleranceMv: 1e-6 });
  assert.equal(receipt.schema, 'delphi.spheroid-lean-receipt/0.1.0');
  assert.equal(receipt.replay.model.tau_s, 0.5);
  assert.equal(receipt.summary.traces_checked, 2);
  assert.equal(receipt.summary.rc1_all_hold, true);
  assert.equal(receipt.summary.rc2_all_hold, true);
  assert.equal(receipt.summary.rc3_uncoupled_holds, true);
  assert.ok(receipt.summary.max_rc2_mean_decay_residual_mV < 1e-12);
  assert.equal(receipt.summary.max_rc3_uncoupled_departure_mV, 0);

  const coupled = receipt.traces.find(t => t.id === 'full_3d');
  assert.equal(coupled.constraints.RC3.computed_verdict, 'cannot-evaluate');
  assert.match(coupled.constraints.RC3.note, /COUPLED NETWORK/);
  assert.equal(coupled.constraints.BM3.skipped, true);
});

test('mutated replays trigger RC1, RC2, and RC3 violations', async () => {
  const r1 = await checkReplay(makeSyntheticFixedReplay({ mutate: 'rc1_overshoot' }), { toleranceMv: 0.002 });
  assert.equal(r1.summary.rc1_all_hold, false);
  const t1 = r1.traces.find(t => t.id === 'full_3d');
  assert.equal(t1.constraints.RC1.computed_verdict, 'violated');
  assert.ok(t1.constraints.RC1.numbers.max_envelope_exit_mV > 0.79);

  const r2 = await checkReplay(makeSyntheticFixedReplay({ mutate: 'rc2_mean_drift' }), { toleranceMv: 0.002 });
  assert.equal(r2.summary.rc2_all_hold, false);
  const t2 = r2.traces.find(t => t.id === 'full_3d');
  assert.equal(t2.constraints.RC2.computed_verdict, 'violated');
  assert.ok(Math.abs(t2.constraints.RC2.numbers.abs_residual_mV - 0.5) < 1e-9);

  const r3 = await checkReplay(makeSyntheticFixedReplay({ mutate: 'rc3_uncoupled_leak' }), { toleranceMv: 0.002 });
  assert.equal(r3.summary.rc3_uncoupled_holds, false);
  const t3 = r3.traces.find(t => t.id === 'uncoupled');
  assert.equal(t3.constraints.RC3.computed_verdict, 'violated');
  assert.ok(Math.abs(t3.constraints.RC3.numbers.abs_departure_mV - 1.5) < 1e-9);
});

test('quantized growth-replay.json format decodes and checks cleanly', async () => {
  const Cm = 1e-11, gleak = 2e-11, Eleak = -70, Vstart = -38, prec = 0.001;
  const tau = Cm / gleak;
  const times = [0, 0.5];
  const mean0 = (Vstart + Eleak) / 2;
  const mean1 = Eleak + (mean0 - Eleak) * Math.exp(-0.5 / tau);
  const vals = [Vstart, Eleak, mean1, mean1];
  const u16 = Uint16Array.from(vals, v => Math.round((v - Eleak) / prec));
  const b64 = Buffer.from(u16.buffer).toString('base64');

  const growth = {
    kind: 'growth-replay',
    timeSeconds: times,
    model: { restMv: Eleak, startMv: Vstart, capacitanceF: Cm, leakS: gleak, coupledS: 7.5e-10, voltagePrecisionMv: prec },
    stages: [{ source: { time: 0, timeUnits: 'min' }, cells: [{}, {}], edges: [[0, 1]], onMvQ: b64 }],
  };
  const receipt = await checkReplay(growth, { toleranceMv: 0.002 });
  assert.equal(receipt.replay.kind, 'growth-replay');
  assert.equal(receipt.summary.traces_checked, 1);
  assert.equal(receipt.summary.rc1_all_hold, true);
  assert.equal(receipt.summary.rc2_all_hold, true);
  assert.equal(receipt.summary.rc3_uncoupled_holds, null);
});

test('bistable extension decodes voltageQ and evaluates BM3 across same-side, mixed, and violated runs', async () => {
  const base = makeSyntheticFixedReplay();
  const encode = (rows) => {
    const buf = Buffer.alloc(rows.length * rows[0].length * 2);
    let p = 0;
    for (const row of rows) for (const v of row) { buf.writeUInt16LE(Math.round((v - (-65)) / 0.001), p); p += 2; }
    return buf.toString('base64');
  };
  base.bistable = {
    schema: 'physicell-bistable-extension.v1',
    lowMv: -65, thresholdMv: -42, highMv: -20, precisionMv: 0.001,
    runs: [
      {
        kind: 'same-side', seedMv: -45, seeded: [0], couplingFactor: 1,
        cases: {
          full: { voltageQ: encode([[-45, -65, -65, -65], [-50, -63, -64, -65], [-58, -64, -64.5, -65], [-63, -64.8, -64.9, -65]]), newCrossings: 0, newAboveAtEnd: 0, allAboveAtEnd: 0 },
        },
      },
      {
        kind: 'mixed', seedMv: -38, seeded: [0], couplingFactor: 1,
        cases: {
          full: { voltageQ: encode([[-38, -65, -65, -65], [-43, -62, -64, -65], [-55, -63, -64, -65], [-62, -64, -64.8, -65]]), newCrossings: 0, newAboveAtEnd: 0, allAboveAtEnd: 0 },
        },
      },
    ],
  };
  const receipt = await checkReplay(base, { toleranceMv: 0.002 });
  assert.equal(receipt.replay.kind, 'bistable-extended-replay');
  assert.equal(receipt.lean.bm3_available, true);
  assert.equal(receipt.bistable.runs_checked, 2);
  assert.equal(receipt.bistable.same_side_bm3_all_hold, true);
  assert.equal(receipt.bistable.mixed_runs_outside_one_basin, true);
  assert.equal(receipt.bistable.runs[0].cases.full.BM3.computed_verdict, 'holds');
  assert.equal(receipt.bistable.runs[1].cases.full.BM3.computed_verdict, 'cannot-evaluate');
  assert.match(receipt.bistable.runs[1].cases.full.BM3.note, /MIXED STATE/);
  assert.ok(receipt.lean.proof_urls.passive_rc_network.includes('PassiveRCNetwork.lean'));

  // Negative mutation: same-side run crosses -42 mV threshold -> BM3 must report violated
  base.bistable.runs[0].cases.full.voltageQ = encode([[-45, -65, -65, -65], [-40, -63, -64, -65], [-30, -64, -64.5, -65], [-25, -64.8, -64.9, -65]]);
  const bad = await checkReplay(base, { toleranceMv: 0.002 });
  assert.equal(bad.bistable.same_side_bm3_all_hold, false);
  assert.equal(bad.bistable.runs[0].cases.full.BM3.computed_verdict, 'violated');

  // Issue #33 regression: threshold equal to depolarized equilibrium violates BistableVmem (V_hyper < V_thresh < V_depol)
  const badThresh = structuredClone(base);
  badThresh.bistable.thresholdMv = -20;
  const invalid = await checkReplay(badThresh, { toleranceMv: 0.002 });
  const invalidRow = invalid.bistable.runs[0].cases.full.BM3;
  assert.equal(invalidRow.computed_verdict, 'cannot-evaluate');
  assert.equal(invalidRow.verdict, 'not-in-lawset');
  assert.equal(invalidRow.scope_in_range, false);
  assert.match(invalidRow.scope_reason, /V_hyper < V_thresh < V_depol/);
  assert.equal(invalid.bistable.same_side_bm3_all_hold, null);
  assert.equal(invalid.bistable.mixed_runs_outside_one_basin, null);

  const missingLow = structuredClone(base);
  missingLow.bistable.lowMv = undefined;
  await assert.rejects(checkReplay(missingLow, { toleranceMv: 0.002 }), /lowMv/);
});

test('BM3 requires finite strictly ordered equilibria (V_hyper < V_thresh < V_depol)', () => {
  const bm = (patch = {}) => check({
    V_hyper_mV: -65, V_thresh_mV: -42, V_depol_mV: -20,
    tissue_vmem_min_mV: -60, tissue_vmem_max_mV: -45, vmem_after_cut_mV: -50,
    ...patch,
  }).find(r => r.id === 'BM3');

  for (const t of [-66, -65, -20, -19]) {
    const r = bm({ V_thresh_mV: t });
    assert.equal(r.computed_verdict, 'cannot-evaluate');
    assert.equal(r.verdict, 'not-in-lawset');
    assert.equal(r.scope_check.in_scope, false);
    assert.match(r.scope_check.reason, /V_hyper < V_thresh < V_depol/);
  }
  for (const k of ['V_hyper', 'V_thresh', 'V_depol']) {
    for (const v of [undefined, null, NaN, Infinity, '-42']) {
      const r = bm({ [k + '_mV']: v, vmem_after_cut_mV: -40 });
      assert.equal(r.computed_verdict, 'cannot-evaluate');
      assert.equal(r.scope_check.in_scope, false);
      assert.ok(r.missing_inputs.includes(k));
    }
  }
  const above = { tissue_vmem_min_mV: -40, tissue_vmem_max_mV: -30 };
  assert.equal(bm({ ...above, vmem_after_cut_mV: -39 }).computed_verdict, 'holds');
  assert.equal(bm({ ...above, vmem_after_cut_mV: -42 }).computed_verdict, 'violated');
  assert.equal(bm({ vmem_after_cut_mV: -42 }).computed_verdict, 'violated');
  assert.equal(bm({ tissue_vmem_max_mV: -42 }).computed_verdict, 'cannot-evaluate');
});

test('passive threshold scans without V_hyper/V_depol return cannot-evaluate and out-of-scope', async () => {
  const r = await checkReplay(makeSyntheticFixedReplay(), { vThreshList: [-35] });
  const row = r.traces[0].constraints.BM3[0];
  assert.equal(row.computed_verdict, 'cannot-evaluate');
  assert.equal(row.scope_in_range, false);
  assert.deepEqual(row.missing_inputs, ['V_hyper', 'V_depol']);
});
