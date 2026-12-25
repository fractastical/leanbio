#!/usr/bin/env node
// Copyright (c) 2026 Joel Dietz. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Joel Dietz
//
// Hooks DELPHI / LeanBio bioelectric constraints onto PhysiCell 3D spheroid replay JSONs
// (fixed-replay.json, growth-replay.json, and bistable-extended replays exported from
// OPEN-BISTABLE.html), emitting a structured JSON receipt (`schema: delphi.spheroid-lean-receipt/0.1.0`).
//
// Constraints evaluated:
//   - RC1 (Delphi.PassiveRC.PassiveRCNetwork.envelope_exit_rules_out): voltage envelope invariance
//   - RC2 (Delphi.PassiveRC.PassiveRCNetwork.mean_decay_mismatch_rules_out): topology-invariant mean decay
//   - RC3 (Delphi.PassiveRC.PassiveRCNetwork.uncoupled_spread_rules_out): uncoupled rest invariance
//   - BM3 (Delphi.BioelectricMemory.GapJunctionNetwork.cut_basin_exit_rules_out): one-basin cut invariance,
//         evaluated on passive traces only for explicitly supplied --v-thresh values (never defaulted)
//         and on optional bistable.runs[] at bistable.thresholdMv.
//
// Usage:
//   node scripts/spheroid/check-replay.mjs <replay.json> [--tolerance-mv 0.002] [--v-thresh -42] [--v-thresh -35]
//       [--checker <checker.mjs>] [--bm-checker <checker.mjs>] [--out <receipt.json>]

import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, '../..');
const DELPHI_BROWSER_CHECK = path.join(root, 'lean/eliminate/browser-check.mjs');
const LOCAL_CHECKER = path.join(here, 'bioelectric-check.mjs');
const DEFAULT_CHECKER = fs.existsSync(DELPHI_BROWSER_CHECK) ? DELPHI_BROWSER_CHECK : LOCAL_CHECKER;

const PROOF_URLS = {
  passiveRC: 'https://github.com/fractastical/leanbio/blob/d077319453202d7003138ca075aa805a2ed199d8/lean/Delphi/PassiveRCNetwork.lean',
  bioelectricMemory: 'https://github.com/fractastical/leanbio/blob/37b99b5bb385779d5e7ed71bc14bfad1b351adac/lean/Delphi/BioelectricMemory.lean',
};

function statsOfFrame(frame) {
  let min = Infinity, max = -Infinity, sum = 0;
  for (let i = 0; i < frame.length; i++) {
    const v = frame[i];
    if (v < min) min = v;
    if (v > max) max = v;
    sum += v;
  }
  return { n: frame.length, min, max, mean: sum / frame.length };
}

function decodeQuantizedFrames(base64, nFrames, nCells, restMv, precisionMv) {
  const buf = Buffer.from(base64, 'base64');
  if (buf.byteLength !== nFrames * nCells * 2) {
    throw new Error(`quantized voltage buffer length mismatch: got ${buf.byteLength} bytes, expected ${nFrames * nCells * 2}`);
  }
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  const frames = new Array(nFrames);
  for (let t = 0; t < nFrames; t++) {
    const row = new Array(nCells);
    const base = t * nCells;
    for (let i = 0; i < nCells; i++) row[i] = restMv + view.getUint16(2 * (base + i), true) * precisionMv;
    frames[t] = row;
  }
  return frames;
}

/** Extract normalized traces from fixed-replay.json, bistable-extended replay, or growth-replay.json. */
export function extractTraces(replay) {
  if (!replay || typeof replay !== 'object') throw new Error('replay must be a JSON object');
  if (!replay.model || !Array.isArray(replay.timeSeconds)) {
    throw new Error('replay is missing required `model` or `timeSeconds` fields (not a passive-RC voltage replay)');
  }
  const times = replay.timeSeconds;
  const traces = [];

  // Format A: fixed-replay.json / bistable-extended replay (top-level offMv, onMv, optional topology.{layerLimited, edgeMatched})
  if (Array.isArray(replay.onMv) || Array.isArray(replay.offMv)) {
    if (Array.isArray(replay.onMv)) {
      traces.push({
        id: 'full_3d',
        viewer_case: 'full',
        label: 'Full 3D contact graph',
        coupled: true,
        symmetric: true,
        nCells: replay.onMv[0]?.length ?? replay.cells?.length ?? null,
        nEdges: replay.edges?.length ?? null,
        times,
        frames: replay.onMv,
      });
    }
    if (replay.topology?.layerLimited?.voltageMv) {
      traces.push({
        id: 'within_layers',
        viewer_case: 'layer',
        label: 'Within-layer edges only',
        coupled: true,
        symmetric: true,
        nCells: replay.topology.layerLimited.voltageMv[0]?.length ?? replay.cells?.length ?? null,
        nEdges: replay.topology.layerLimited.edges?.length ?? null,
        times,
        frames: replay.topology.layerLimited.voltageMv,
      });
    }
    if (replay.topology?.edgeMatched?.voltageMv) {
      traces.push({
        id: 'edge_matched',
        viewer_case: 'matched',
        label: 'Edge-matched cross-depth control',
        coupled: true,
        symmetric: true,
        nCells: replay.topology.edgeMatched.voltageMv[0]?.length ?? replay.cells?.length ?? null,
        nEdges: replay.topology.edgeMatched.edges?.length ?? null,
        times,
        frames: replay.topology.edgeMatched.voltageMv,
      });
    }
    if (Array.isArray(replay.offMv)) {
      traces.push({
        id: 'uncoupled',
        viewer_case: 'off',
        label: 'Uncoupled control (G_ij = 0)',
        coupled: false,
        symmetric: true,
        nCells: replay.offMv[0]?.length ?? replay.cells?.length ?? null,
        nEdges: 0,
        times,
        frames: replay.offMv,
      });
    }
    return { kind: replay.bistable ? 'bistable-extended-replay' : 'fixed-replay', traces };
  }

  // Format B: growth-replay.json (stages[] with base64 Uint16 onMvQ)
  if (Array.isArray(replay.stages)) {
    const restMv = replay.model.restMv;
    const precMv = replay.model.voltagePrecisionMv ?? 0.001;
    replay.stages.forEach((st, idx) => {
      const nCells = st.cells?.length;
      if (!nCells || !st.onMvQ) return;
      const frames = decodeQuantizedFrames(st.onMvQ, times.length, nCells, restMv, precMv);
      traces.push({
        id: `stage_${idx}_t${st.source?.time ?? idx}`,
        label: `Growth stage ${idx} (t=${st.source?.time ?? idx} ${st.source?.timeUnits ?? ''}, ${nCells} cells)`.trim(),
        coupled: true,
        symmetric: true,
        nCells,
        nEdges: st.edges?.length ?? null,
        stageTime: st.source?.time ?? null,
        stageTimeUnits: st.source?.timeUnits ?? null,
        times,
        frames,
      });
    });
    return { kind: replay.kind || 'growth-replay', traces };
  }

  throw new Error('Unrecognized replay structure: expected `onMv`/`offMv` (fixed-replay) or `stages[].onMvQ` (growth-replay)');
}

function slimRow(row) {
  if (!row) return null;
  return {
    id: row.id,
    law_id: row.law?.law_id ?? null,
    law_status: row.law?.status ?? null,
    theorem: row.theorem ?? null,
    module: row.module ?? null,
    band: row.band ?? null,
    verdict: row.verdict,
    computed_verdict: row.computed_verdict ?? row.verdict,
    scope_in_range: row.scope_check?.in_scope ?? null,
    scope_reason: row.scope_check?.reason ?? null,
    numbers: row.numbers,
    note: row.note,
    missing_inputs: row.missing_inputs || [],
  };
}

function evaluateTrace(trace, model, checker, bmChecker, { toleranceMv, vThreshList }) {
  const { times, frames } = trace;
  if (!frames.length || frames.length !== times.length) {
    throw new Error(`Trace ${trace.id}: frame count (${frames.length}) != timeSeconds length (${times.length})`);
  }
  const t0 = times[0];
  const f0Stats = statsOfFrame(frames[0]);
  const Eleak = model.restMv;
  const Cm = model.capacitanceF;
  const gleak = model.leakS;

  const findRow = (chk, spec, id) => chk.check(spec).find(r => r.id === id);

  // RC1: sweep all frames to track global min/max across the entire replay
  let globalMinLater = Infinity, globalMaxLater = -Infinity;
  let rc1ViolatedFrames = 0;
  let rc1WorstExit = -1, rc1WorstRow = null, rc1WorstFrame = 0;
  for (let k = 0; k < frames.length; k++) {
    const st = statsOfFrame(frames[k]);
    if (st.min < globalMinLater) globalMinLater = st.min;
    if (st.max > globalMaxLater) globalMaxLater = st.max;
    const row = findRow(checker, {
      E_leak_mV: Eleak,
      rc_vmem_min_init_mV: f0Stats.min,
      rc_vmem_max_init_mV: f0Stats.max,
      rc_vmem_min_later_mV: st.min,
      rc_vmem_max_later_mV: st.max,
      rc_tolerance_mV: toleranceMv,
    }, 'RC1');
    const cv = row.computed_verdict ?? row.verdict;
    if (cv === 'violated') rc1ViolatedFrames++;
    const exit = row.numbers?.max_envelope_exit_mV ?? 0;
    if (exit > rc1WorstExit) {
      rc1WorstExit = exit;
      rc1WorstRow = row;
      rc1WorstFrame = k;
    }
  }

  // RC2: sweep every frame t_k against exact exponential spatial mean decay
  let rc2ViolatedFrames = 0;
  let rc2WorstResid = -1, rc2WorstRow = null, rc2WorstFrame = 0;
  for (let k = 0; k < frames.length; k++) {
    const st = statsOfFrame(frames[k]);
    const dt = times[k] - t0;
    const row = findRow(checker, {
      C_m_F: Cm,
      g_leak_S: gleak,
      E_leak_mV: Eleak,
      rc_mean_init_mV: f0Stats.mean,
      rc_dt_s: dt,
      rc_mean_later_mV: st.mean,
      rc_tolerance_mV: toleranceMv,
    }, 'RC2');
    const cv = row.computed_verdict ?? row.verdict;
    if (cv === 'violated') rc2ViolatedFrames++;
    const resid = row.numbers?.abs_residual_mV ?? 0;
    if (resid > rc2WorstResid) {
      rc2WorstResid = resid;
      rc2WorstRow = row;
      rc2WorstFrame = k;
    }
  }

  // RC3: track cells that started at rest (|V_i(t0) - E_leak| <= toleranceMv) and check max later departure
  const restIndices = [];
  for (let i = 0; i < frames[0].length; i++) {
    if (Math.abs(frames[0][i] - Eleak) <= toleranceMv) restIndices.push(i);
  }
  let rc3WorstDep = -1, rc3WorstCell = null, rc3WorstFrame = 0, rc3WorstVal = Eleak;
  for (let k = 0; k < frames.length; k++) {
    const fk = frames[k];
    for (let idx = 0; idx < restIndices.length; idx++) {
      const i = restIndices[idx];
      const dep = Math.abs(fk[i] - Eleak);
      if (dep > rc3WorstDep) {
        rc3WorstDep = dep;
        rc3WorstCell = i;
        rc3WorstFrame = k;
        rc3WorstVal = fk[i];
      }
    }
  }
  const rc3Spec = restIndices.length > 0
    ? {
      E_leak_mV: Eleak,
      rc_coupled: trace.coupled,
      rc_rest_cell_init_mV: frames[0][rc3WorstCell],
      rc_rest_cell_later_mV: rc3WorstVal,
      rc_tolerance_mV: toleranceMv,
    }
    : { E_leak_mV: Eleak, rc_coupled: trace.coupled, rc_tolerance_mV: toleranceMv };
  const rc3Row = findRow(checker, rc3Spec, 'RC3');

  // BM3: evaluate at each explicitly supplied V_thresh (never defaulted) if BM3 is available in bmChecker
  const hasBM3 = !!(bmChecker && bmChecker.META && bmChecker.META.BM3);
  const bm3Results = [];
  if (vThreshList.length > 0) {
    let laterMin = Infinity, laterMax = -Infinity;
    let laterMinFrame = 0, laterMaxFrame = 0;
    const startK = frames.length > 1 ? 1 : 0;
    for (let k = startK; k < frames.length; k++) {
      const st = statsOfFrame(frames[k]);
      if (st.min < laterMin) { laterMin = st.min; laterMinFrame = k; }
      if (st.max > laterMax) { laterMax = st.max; laterMaxFrame = k; }
    }
    for (const vt of vThreshList) {
      if (!hasBM3) {
        bm3Results.push({
          V_thresh_mV: vt,
          available: false,
          note: 'BM3 (Delphi.BioelectricMemory.GapJunctionNetwork.cut_basin_exit_rules_out) is not present in the loaded checker; pass --bm-checker <path>',
        });
        continue;
      }
      const above = f0Stats.min > vt;
      const vAfter = above ? laterMin : laterMax;
      const vAfterFrame = above ? laterMinFrame : laterMaxFrame;
      const bmRow = findRow(bmChecker, {
        V_thresh_mV: vt,
        tissue_vmem_min_mV: f0Stats.min,
        tissue_vmem_max_mV: f0Stats.max,
        vmem_after_cut_mV: vAfter,
      }, 'BM3');
      bm3Results.push({
        V_thresh_mV: vt,
        available: true,
        extremum_frame: vAfterFrame,
        extremum_time_s: times[vAfterFrame],
        ...slimRow(bmRow),
      });
    }
  }

  return {
    id: trace.id,
    viewer_case: trace.viewer_case ?? null,
    label: trace.label,
    coupled: trace.coupled,
    n_cells: trace.nCells,
    n_edges: trace.nEdges,
    n_frames: frames.length,
    time_window_s: [times[0], times[times.length - 1]],
    initial_summary_mV: {
      min: f0Stats.min,
      max: f0Stats.max,
      mean: Number(f0Stats.mean.toFixed(6)),
      rest_cell_count: restIndices.length,
    },
    later_envelope_mV: {
      min: globalMinLater,
      max: globalMaxLater,
    },
    constraints: {
      RC1: {
        ...slimRow(rc1WorstRow),
        frames_checked: frames.length,
        frames_violated: rc1ViolatedFrames,
        worst_frame: rc1WorstFrame,
        worst_time_s: times[rc1WorstFrame],
      },
      RC2: {
        ...slimRow(rc2WorstRow),
        frames_checked: frames.length,
        frames_violated: rc2ViolatedFrames,
        worst_frame: rc2WorstFrame,
        worst_time_s: times[rc2WorstFrame],
      },
      RC3: {
        ...slimRow(rc3Row),
        rest_cells_tracked: restIndices.length,
        worst_cell_index: rc3WorstCell,
        worst_frame: rc3WorstFrame,
        worst_time_s: times[rc3WorstFrame],
      },
      BM3: vThreshList.length > 0 ? bm3Results : {
        skipped: true,
        reason: 'no --v-thresh supplied; V_thresh is a tissue-specific measurement and is never defaulted',
      },
    },
  };
}

function displayCheckerPath(p) {
  const abs = path.resolve(p);
  const rel = path.relative(root, abs);
  return rel && !rel.startsWith('..') && !path.isAbsolute(rel) ? rel : abs;
}

/** Check an already-parsed replay object and return the structured receipt. */
export async function checkReplay(replay, opts = {}) {
  const toleranceMv = opts.toleranceMv ?? (replay.model?.voltagePrecisionMv ? replay.model.voltagePrecisionMv * 2 : 0.002);
  const vThreshList = (opts.vThreshList || []).map(Number).filter(Number.isFinite);
  const checkerPath = opts.checkerPath || DEFAULT_CHECKER;
  const bmCheckerPath = opts.bmCheckerPath || checkerPath;

  const checker = await import(pathToFileURL(path.resolve(checkerPath)).href);
  const bmChecker = path.resolve(bmCheckerPath) === path.resolve(checkerPath)
    ? checker
    : await import(pathToFileURL(path.resolve(bmCheckerPath)).href);

  if (!checker.META?.RC1 || !checker.META?.RC2 || !checker.META?.RC3) {
    throw new Error(`Checker at ${checkerPath} does not expose RC1-RC3`);
  }

  const { kind, traces } = extractTraces(replay);
  const traceResults = traces.map(t => evaluateTrace(t, replay.model, checker, bmChecker, { toleranceMv, vThreshList }));

  // Evaluate optional bistable extension (schema: physicell-bistable-extension.v1) with BM3 at bistable.thresholdMv.
  let bistableSection = null;
  if (replay.bistable && Array.isArray(replay.bistable.runs)) {
    const b = replay.bistable;
    if (!Number.isFinite(b.lowMv) || !Number.isFinite(b.precisionMv) || b.precisionMv <= 0) {
      throw new Error('bistable.voltageQ decoding requires finite lowMv and positive finite precisionMv');
    }
    const times = replay.timeSeconds;
    const nCells = replay.cells?.length;
    const hasBM3 = !!(bmChecker && bmChecker.META && bmChecker.META.BM3);
    const runResults = b.runs.map((run, runIndex) => {
      const caseResults = {};
      for (const [graphKey, reporter] of Object.entries(run.cases || {})) {
        const frames = decodeQuantizedFrames(reporter.voltageQ, times.length, nCells, b.lowMv, b.precisionMv);
        const f0 = statsOfFrame(frames[0]);
        let laterMin = Infinity, laterMax = -Infinity, laterMinFrame = 0, laterMaxFrame = 0;
        const startK = frames.length > 1 ? 1 : 0;
        for (let k = startK; k < frames.length; k++) {
          const st = statsOfFrame(frames[k]);
          if (st.min < laterMin) { laterMin = st.min; laterMinFrame = k; }
          if (st.max > laterMax) { laterMax = st.max; laterMaxFrame = k; }
        }
        const above = f0.min > b.thresholdMv;
        const vAfter = above ? laterMin : laterMax;
        const vAfterFrame = above ? laterMinFrame : laterMaxFrame;
        let bm3 = null;
        if (hasBM3) {
          const row = bmChecker.check({
            V_hyper_mV: b.lowMv,
            V_thresh_mV: b.thresholdMv,
            V_depol_mV: b.highMv,
            tissue_vmem_min_mV: f0.min,
            tissue_vmem_max_mV: f0.max,
            vmem_after_cut_mV: vAfter,
          }).find(r => r.id === 'BM3');
          bm3 = {
            available: true,
            extremum_frame: vAfterFrame,
            extremum_time_s: times[vAfterFrame],
            ...slimRow(row),
          };
        } else {
          bm3 = {
            available: false,
            note: 'BM3 is not present in the loaded checker; pass --bm-checker <path>',
          };
        }
        caseResults[graphKey] = {
          initial_min_mV: f0.min,
          initial_max_mV: f0.max,
          later_min_mV: laterMin,
          later_max_mV: laterMax,
          new_crossings: reporter.newCrossings ?? null,
          new_above_at_end: reporter.newAboveAtEnd ?? null,
          all_above_at_end: reporter.allAboveAtEnd ?? null,
          BM3: bm3,
        };
      }
      return {
        run_index: runIndex,
        kind: run.kind,
        seed_mV: run.seedMv,
        seeded_count: run.seeded?.length ?? null,
        coupling_factor: run.couplingFactor,
        cases: caseResults,
      };
    });

    const sameSideRuns = runResults.filter(r => r.kind === 'same-side');
    const mixedRuns = runResults.filter(r => r.kind !== 'same-side');
    const summarizeBistable = (runs, predicate) => {
      if (!hasBM3 || runs.length === 0 || runs.some(r => Object.keys(r.cases).length === 0)) return null;
      const cases = runs.flatMap(r => Object.values(r.cases));
      if (cases.some(c => c.BM3.scope_in_range !== true)) return null;
      return cases.every(predicate);
    };
    const sameSideBm3AllHold = summarizeBistable(sameSideRuns, c => c.BM3.computed_verdict === 'holds');
    const mixedAllOutsideOneBasin = summarizeBistable(
      mixedRuns,
      c => c.BM3.computed_verdict === 'cannot-evaluate' && c.initial_min_mV <= b.thresholdMv && b.thresholdMv <= c.initial_max_mV,
    );

    bistableSection = {
      schema: b.schema || null,
      proof_url: b.proofUrl || PROOF_URLS.bioelectricMemory,
      equilibria_mV: { V_hyper: b.lowMv, V_thresh: b.thresholdMv, V_depol: b.highMv },
      runs_checked: runResults.length,
      same_side_bm3_all_hold: sameSideBm3AllHold,
      mixed_runs_outside_one_basin: mixedAllOutsideOneBasin,
      runs: runResults,
    };
  }

  const rc1AllHold = traceResults.every(t => t.constraints.RC1.computed_verdict === 'holds');
  const rc2AllHold = traceResults.every(t => t.constraints.RC2.computed_verdict === 'holds');
  const uncoupledTraces = traceResults.filter(t => !t.coupled);
  const rc3UncoupledHolds = uncoupledTraces.length > 0
    ? uncoupledTraces.every(t => t.constraints.RC3.computed_verdict === 'holds')
    : null;

  const maxRc1Exit = Math.max(...traceResults.map(t => t.constraints.RC1.numbers?.max_envelope_exit_mV ?? 0));
  const maxRc2Resid = Math.max(...traceResults.map(t => t.constraints.RC2.numbers?.abs_residual_mV ?? 0));
  const maxRc3UncoupledDep = uncoupledTraces.length > 0
    ? Math.max(...uncoupledTraces.map(t => t.constraints.RC3.numbers?.abs_departure_mV ?? 0))
    : null;

  const bm3Summary = vThreshList.map(vt => {
    const verdicts = traceResults.map(t => {
      const row = t.constraints.BM3.find(x => x.V_thresh_mV === vt);
      return { trace: t.id, available: row.available, computed_verdict: row.computed_verdict ?? null, note: row.note };
    });
    return { V_thresh_mV: vt, verdicts };
  });

  const lawsEvaluated = ['passive-rc-network'];
  if ((vThreshList.length > 0 || bistableSection) && bmChecker.META?.BM3) lawsEvaluated.push('bioelectric-bistable-memory');

  return {
    schema: 'delphi.spheroid-lean-receipt/0.1.0',
    generated_at: new Date().toISOString(),
    replay: {
      kind,
      file: opts.fileLabel || null,
      sha256: opts.fileSha256 || null,
      source: replay.source || null,
      model: {
        commit: replay.model.commit ?? null,
        restMv: replay.model.restMv,
        startMv: replay.model.startMv,
        capacitanceF: replay.model.capacitanceF,
        leakS: replay.model.leakS,
        coupledS: replay.model.coupledS,
        tau_s: replay.model.capacitanceF / replay.model.leakS,
        stepSeconds: replay.model.stepSeconds ?? null,
        voltagePrecisionMv: replay.model.voltagePrecisionMv ?? null,
      },
      tolerance_mV: toleranceMv,
    },
    lean: {
      lawset: checker.LAWSET_VERSION,
      checker_source: displayCheckerPath(checkerPath),
      bm_checker_source: displayCheckerPath(bmCheckerPath),
      laws: lawsEvaluated,
      proof_urls: {
        passive_rc_network: PROOF_URLS.passiveRC,
        bioelectric_bistable_memory: replay.bistable?.proofUrl || PROOF_URLS.bioelectricMemory,
      },
      bm3_available: !!(bmChecker.META && bmChecker.META.BM3),
      kernel_note: checker.KERNEL_NOTE,
    },
    summary: {
      traces_checked: traceResults.length,
      rc1_all_hold: rc1AllHold,
      rc2_all_hold: rc2AllHold,
      rc3_uncoupled_holds: rc3UncoupledHolds,
      max_rc1_envelope_exit_mV: maxRc1Exit,
      max_rc2_mean_decay_residual_mV: maxRc2Resid,
      max_rc3_uncoupled_departure_mV: maxRc3UncoupledDep,
      bm3_by_threshold: bm3Summary,
      bistable_runs_checked: bistableSection ? bistableSection.runs_checked : 0,
      bistable_same_side_bm3_all_hold: bistableSection ? bistableSection.same_side_bm3_all_hold : null,
      bistable_mixed_runs_outside_one_basin: bistableSection ? bistableSection.mixed_runs_outside_one_basin : null,
    },
    traces: traceResults,
    ...(bistableSection ? { bistable: bistableSection } : {}),
  };
}

function parseArgs(argv) {
  const opts = { file: null, toleranceMv: undefined, vThreshList: [], checkerPath: undefined, bmCheckerPath: undefined, out: null };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--tolerance-mv') opts.toleranceMv = Number(argv[++i]);
    else if (a === '--v-thresh') opts.vThreshList.push(Number(argv[++i]));
    else if (a === '--checker') opts.checkerPath = argv[++i];
    else if (a === '--bm-checker') opts.bmCheckerPath = argv[++i];
    else if (a === '--out') opts.out = argv[++i];
    else if (!a.startsWith('-') && !opts.file) opts.file = a;
    else throw new Error(`Unknown argument: ${a}`);
  }
  if (!opts.file) {
    throw new Error('Usage: node scripts/spheroid/check-replay.mjs <replay.json> [--tolerance-mv 0.002] [--v-thresh -42] [--checker <path>] [--bm-checker <path>] [--out <receipt.json>]');
  }
  return opts;
}

const isEntrypoint = Boolean(process.argv[1]) &&
  fs.realpathSync(path.resolve(process.argv[1])) === fs.realpathSync(fileURLToPath(import.meta.url));

if (isEntrypoint) {
  const opts = parseArgs(process.argv.slice(2));
  const rawBuf = fs.readFileSync(opts.file);
  const replay = JSON.parse(rawBuf.toString('utf8'));
  const receipt = await checkReplay(replay, {
    ...opts,
    fileLabel: path.basename(opts.file),
    fileSha256: crypto.createHash('sha256').update(rawBuf).digest('hex'),
  });
  const json = JSON.stringify(receipt, null, 2) + '\n';
  if (opts.out) {
    fs.mkdirSync(path.dirname(path.resolve(opts.out)), { recursive: true });
    fs.writeFileSync(opts.out, json);
    console.error(`wrote ${opts.out} (${receipt.summary.traces_checked} traces, RC1=${receipt.summary.rc1_all_hold}, RC2=${receipt.summary.rc2_all_hold}, RC3_uncoupled=${receipt.summary.rc3_uncoupled_holds})`);
  } else {
    process.stdout.write(json);
  }
}
