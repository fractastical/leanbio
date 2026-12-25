// Copyright (c) 2026 Joel Dietz. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Joel Dietz
//
// Dependency-free bioelectric constraint evaluator for PhysiCell 3D spheroid replays.
// Evaluates the exact same formulas as DELPHI's browser-check.mjs for:
//   - RC1-RC3 (lean/Delphi/PassiveRCNetwork.lean, candidate law passive-rc-network, PR #15)
//   - BM3     (lean/Delphi/BioelectricMemory.lean, candidate law bioelectric-bistable-memory, PR #14)
// Not a Lean kernel check: kernel certificates exist in the Lean modules and registry proposals.

export const LAWSET_VERSION = '1.8.1';
export const KERNEL_NOTE = 'evaluates the same formulas; not a kernel check: kernel certificates exist only for the recorded examples';
const REL_TOL = 1e-9;

export const PASSIVE_RC_SOURCES = {
  cervera2015: { doi: '10.1021/jp512900x', authors: 'Cervera, Manzanares, Mafe', year: 2015, title: 'Electrical Coupling in Ensembles of Nonexcitable Cells: Modeling the Spatial Map of Single Cell Potentials' },
  ghaffarizadeh2018: { doi: '10.1371/journal.pcbi.1005991', authors: 'Ghaffarizadeh, Heiland, Friedman, Mumenthaler, Macklin', year: 2018, title: 'PhysiCell: An open source physics-based cell simulator for 3-D multicellular systems' },
};

export const BIOELECTRIC_SOURCES = {
  cervera2015: PASSIVE_RC_SOURCES.cervera2015,
  oviedo2010: { doi: '10.1016/j.ydbio.2009.12.012', authors: 'Oviedo et al.', year: 2010, title: 'Long-range neural and gap junction protein-mediated cues control polarity during planarian regeneration' },
};

export const META = {
  RC1: {
    constraint: 'RC1',
    theorem: 'Delphi.PassiveRC.PassiveRCNetwork.envelope_exit_rules_out',
    law: { law_id: 'passive-rc-network', version: null, kind: 'biological', status: 'not-in-lawset' },
    module: 'lean/Delphi/PassiveRCNetwork.lean',
    relation: 'min(min_j V_j(t0), E_leak) <= V_i(t1) <= max(max_j V_j(t0), E_leak) for all i and t1 >= t0 (any G_ij >= 0)',
    band: 'hypothesis',
    hypotheses: ['uniform linear passive RC cells coupled by nonnegative gap junctions G_ij >= 0 (PassiveRCNetwork), unforced after t0; potentials in mV'],
  },
  RC2: {
    constraint: 'RC2',
    theorem: 'Delphi.PassiveRC.PassiveRCNetwork.mean_decay_mismatch_rules_out',
    law: { law_id: 'passive-rc-network', version: null, kind: 'biological', status: 'not-in-lawset' },
    module: 'lean/Delphi/PassiveRCNetwork.lean',
    relation: 'mean(V(t1)) - E_leak = (mean(V(t0)) - E_leak) * exp(-(g_leak / C_m) * (t1 - t0)) for all symmetric G_ij = G_ji >= 0',
    band: 'hypothesis',
    hypotheses: ['n > 0 identical PassiveRCCell membranes with symmetric passive gap junctions G_ij = G_ji >= 0, unforced after t0; C_m in F, g_leak in S, potentials in mV, dt in s'],
  },
  RC3: {
    constraint: 'RC3',
    theorem: 'Delphi.PassiveRC.PassiveRCNetwork.uncoupled_spread_rules_out',
    law: { law_id: 'passive-rc-network', version: null, kind: 'biological', status: 'not-in-lawset' },
    module: 'lean/Delphi/PassiveRCNetwork.lean',
    relation: '(∀ j, G_ij = 0) ∧ V_i(t0) = E_leak  ⇒  V_i(t1) = E_leak for all t1 >= t0',
    band: 'hypothesis',
    hypotheses: ['uncoupled (G_ij = 0) PassiveRCNetwork control with cell i initialized at E_leak, unforced after t0; potentials in mV'],
  },
  BM3: {
    constraint: 'BM3',
    theorem: 'Delphi.BioelectricMemory.GapJunctionNetwork.cut_basin_exit_rules_out',
    law: { law_id: 'bioelectric-bistable-memory', version: null, kind: 'biological', status: 'not-in-lawset' },
    module: 'lean/Delphi/BioelectricMemory.lean',
    relation: 'every cell above V_thresh ⇒ every cell above V_thresh later; every cell below ⇒ every cell below later (any fragment, any subset of junctions kept)',
    band: 'hypothesis',
    hypotheses: ['a fragment of identical bistable cells coupled by passive gap junctions (GapJunctionNetwork), every cell on one side of V_thresh at the cut, then unforced; potentials in mV'],
  },
};

function makeRow(id, computedVerdict, numbers, missing, note, sides, sources, scopeCheck) {
  const m = META[id];
  return {
    id,
    constraint: id,
    theorem: m.theorem,
    law: m.law,
    module: m.module,
    relation: m.relation,
    band: m.band,
    verdict: m.law.status === 'not-in-lawset' ? 'not-in-lawset' : computedVerdict,
    computed_verdict: computedVerdict,
    lawset: LAWSET_VERSION,
    scope_check: scopeCheck,
    needed: sides?.needed ?? null,
    available: sides?.available ?? null,
    missing_inputs: missing || [],
    missing: missing || [],
    numbers,
    note,
    kernel: KERNEL_NOTE,
    sources,
  };
}

function checkRange(val, min, max, name) {
  if (typeof val !== 'number' || !Number.isFinite(val)) return null;
  if (val < min || val > max) return `${name}=${val} outside [${min}, ${max}]`;
  return null;
}

export function check(spec = {}) {
  const num = (x) => typeof x === 'number' && Number.isFinite(x);
  const rows = [];

  const Eleak = num(spec.E_leak_mV) ? spec.E_leak_mV : (num(spec.leakReversal_mV) ? spec.leakReversal_mV : null);
  const Cm = num(spec.C_m_F) ? spec.C_m_F : (num(spec.membraneCapacitance_F) ? spec.membraneCapacitance_F : null);
  const gleak = num(spec.g_leak_S) ? spec.g_leak_S : (num(spec.leakConductance_S) ? spec.leakConductance_S : null);
  const tolGiven = num(spec.rc_tolerance_mV) ? spec.rc_tolerance_mV : null;
  const tolBad = tolGiven !== null && tolGiven < 0;

  const rcRangeIssues = [
    checkRange(Cm, 1e-13, 1e-8, 'membraneCapacitance_F'),
    checkRange(gleak, 1e-13, 1e-7, 'leakConductance_S'),
    checkRange(Eleak, -100, 0, 'leakReversal_mV'),
  ].filter(Boolean);
  const rcScope = { in_scope: rcRangeIssues.length === 0, reason: rcRangeIssues.length ? rcRangeIssues.join('; ') : null };

  // RC1: voltage envelope invariance
  {
    const lo0 = num(spec.rc_vmem_min_init_mV) ? spec.rc_vmem_min_init_mV : null;
    const hi0 = num(spec.rc_vmem_max_init_mV) ? spec.rc_vmem_max_init_mV : null;
    const lo1 = num(spec.rc_vmem_min_later_mV) ? spec.rc_vmem_min_later_mV : null;
    const hi1 = num(spec.rc_vmem_max_later_mV) ? spec.rc_vmem_max_later_mV : null;
    const miss = [];
    if (Eleak === null) miss.push('E_leak_mV');
    if (lo0 === null) miss.push('rc_vmem_min_init_mV');
    if (hi0 === null) miss.push('rc_vmem_max_init_mV');
    if (lo1 === null) miss.push('rc_vmem_min_later_mV');
    if (hi1 === null) miss.push('rc_vmem_max_later_mV');
    const srcs = [PASSIVE_RC_SOURCES.cervera2015, PASSIVE_RC_SOURCES.ghaffarizadeh2018];
    if (miss.length) {
      rows.push(makeRow('RC1', 'cannot-evaluate', {}, miss, 'E_leak_mV and initial/later min and max tissue potentials are design inputs; nothing is defaulted', null, srcs, rcScope));
    } else if (tolBad) {
      rows.push(makeRow('RC1', 'cannot-evaluate', { rc_tolerance_mV: tolGiven }, ['rc_tolerance_mV >= 0'], 'tolerance must be non-negative', null, [PASSIVE_RC_SOURCES.cervera2015], rcScope));
    } else if (lo0 > hi0 || lo1 > hi1) {
      rows.push(makeRow('RC1', 'cannot-evaluate', { rc_vmem_min_init_mV: lo0, rc_vmem_max_init_mV: hi0, rc_vmem_min_later_mV: lo1, rc_vmem_max_later_mV: hi1 }, ['min <= max'], 'minimum potential cannot exceed maximum potential', null, [PASSIVE_RC_SOURCES.cervera2015], rcScope));
    } else {
      const tol = tolGiven !== null ? tolGiven : 0;
      const envLo = Math.min(lo0, Eleak);
      const envHi = Math.max(hi0, Eleak);
      const maxExit = Math.max(0, envLo - lo1, hi1 - envHi);
      const exited = (lo1 < envLo - tol) || (hi1 > envHi + tol);
      rows.push(makeRow(
        'RC1',
        exited ? 'violated' : 'holds',
        { E_leak_mV: Eleak, envelope_lo_mV: envLo, envelope_hi_mV: envHi, rc_vmem_min_later_mV: lo1, rc_vmem_max_later_mV: hi1, max_envelope_exit_mV: maxExit, tolerance_mV: tol },
        [],
        exited
          ? 'at least one cell exited the passive RC voltage envelope [min(V(t0), E_leak), max(V(t0), E_leak)] beyond tolerance (envelope_exit_rules_out)'
          : 'all cells remain inside the passive RC voltage envelope [min(V(t0), E_leak), max(V(t0), E_leak)]',
        { needed: { envelope_lo_mV: envLo, envelope_hi_mV: envHi }, available: { rc_vmem_min_later_mV: lo1, rc_vmem_max_later_mV: hi1 } },
        srcs,
        rcScope,
      ));
    }
  }

  // RC2: topology-invariant spatial mean decay at tau = C_m / g_leak
  {
    const m0 = num(spec.rc_mean_init_mV) ? spec.rc_mean_init_mV : null;
    const m1 = num(spec.rc_mean_later_mV) ? spec.rc_mean_later_mV : null;
    const dt = num(spec.rc_dt_s) ? spec.rc_dt_s : null;
    const miss = [];
    if (Cm === null) miss.push('C_m_F');
    if (gleak === null) miss.push('g_leak_S');
    if (Eleak === null) miss.push('E_leak_mV');
    if (m0 === null) miss.push('rc_mean_init_mV');
    if (dt === null) miss.push('rc_dt_s');
    if (m1 === null) miss.push('rc_mean_later_mV');
    const srcs = [PASSIVE_RC_SOURCES.cervera2015, PASSIVE_RC_SOURCES.ghaffarizadeh2018];
    if (miss.length) {
      rows.push(makeRow('RC2', 'cannot-evaluate', {}, miss, 'C_m_F, g_leak_S, E_leak_mV, elapsed time rc_dt_s and initial/later spatial mean potentials are design inputs; nothing is defaulted', null, srcs, rcScope));
    } else if (tolBad) {
      rows.push(makeRow('RC2', 'cannot-evaluate', { rc_tolerance_mV: tolGiven }, ['rc_tolerance_mV >= 0'], 'tolerance must be non-negative', null, [PASSIVE_RC_SOURCES.cervera2015], rcScope));
    } else if (!(Cm > 0) || !(gleak > 0) || dt < 0) {
      rows.push(makeRow('RC2', 'cannot-evaluate', { C_m_F: Cm, g_leak_S: gleak, rc_dt_s: dt }, ['C_m_F > 0, g_leak_S > 0, rc_dt_s >= 0'], 'passive RC time constant requires C_m_F > 0, g_leak_S > 0, and rc_dt_s >= 0', null, [PASSIVE_RC_SOURCES.cervera2015], rcScope));
    } else {
      const tau = Cm / gleak;
      const pred = Eleak + (m0 - Eleak) * Math.exp(-(gleak / Cm) * dt);
      const residual = Math.abs(m1 - pred);
      const tol = tolGiven !== null ? tolGiven : REL_TOL * Math.max(Math.abs(pred), Math.abs(m1), 1);
      const mismatch = residual > tol;
      rows.push(makeRow(
        'RC2',
        mismatch ? 'violated' : 'holds',
        { C_m_F: Cm, g_leak_S: gleak, tau_s: tau, E_leak_mV: Eleak, rc_dt_s: dt, rc_mean_init_mV: m0, predicted_mean_later_mV: pred, rc_mean_later_mV: m1, abs_residual_mV: residual, tolerance_mV: tol },
        [],
        mismatch
          ? 'spatial mean voltage deviates from the symmetric passive RC exponential decay E_leak + (mean(V(t0)) - E_leak)*exp(-dt/tau) beyond tolerance (mean_decay_mismatch_rules_out)'
          : 'spatial mean voltage matches the topology-invariant passive RC exponential decay within tolerance',
        { needed: { predicted_mean_later_mV: pred, tolerance_mV: tol }, available: { rc_mean_later_mV: m1, abs_residual_mV: residual } },
        srcs,
        rcScope,
      ));
    }
  }

  // RC3: uncoupled rest invariance
  {
    const coupled = typeof spec.rc_coupled === 'boolean' ? spec.rc_coupled : null;
    const r0 = num(spec.rc_rest_cell_init_mV) ? spec.rc_rest_cell_init_mV : null;
    const r1 = num(spec.rc_rest_cell_later_mV) ? spec.rc_rest_cell_later_mV : null;
    const miss = [];
    if (Eleak === null) miss.push('E_leak_mV');
    if (coupled === null) miss.push('rc_coupled');
    if (r0 === null) miss.push('rc_rest_cell_init_mV');
    if (r1 === null) miss.push('rc_rest_cell_later_mV');
    const srcs = [PASSIVE_RC_SOURCES.cervera2015, PASSIVE_RC_SOURCES.ghaffarizadeh2018];
    if (miss.length) {
      rows.push(makeRow('RC3', 'cannot-evaluate', {}, miss, 'E_leak_mV, rc_coupled (boolean), and initial/later resting cell potentials are design inputs', null, srcs, rcScope));
    } else if (tolBad) {
      rows.push(makeRow('RC3', 'cannot-evaluate', { rc_tolerance_mV: tolGiven }, ['rc_tolerance_mV >= 0'], 'tolerance must be non-negative', null, [PASSIVE_RC_SOURCES.cervera2015], rcScope));
    } else if (coupled === true) {
      rows.push(makeRow('RC3', 'cannot-evaluate', { rc_coupled: true, E_leak_mV: Eleak, rc_rest_cell_init_mV: r0, rc_rest_cell_later_mV: r1 }, ['rc_coupled === false'], 'COUPLED NETWORK: rc_coupled is true, so uncoupled_spread_rules_out (G_ij = 0) does not apply; depolarization may spread from neighbors', null, srcs, rcScope));
    } else {
      const tol = tolGiven !== null ? tolGiven : 0;
      const initErr = Math.abs(r0 - Eleak);
      if (initErr > tol) {
        rows.push(makeRow('RC3', 'cannot-evaluate', { E_leak_mV: Eleak, rc_rest_cell_init_mV: r0, init_deviation_mV: initErr, tolerance_mV: tol }, ['rc_rest_cell_init_mV == E_leak_mV'], 'cell did not start at E_leak_mV (within tolerance), so uncoupled rest invariance does not apply to this cell', null, [PASSIVE_RC_SOURCES.cervera2015], rcScope));
      } else {
        const shift = Math.abs(r1 - Eleak);
        const departed = shift > tol;
        rows.push(makeRow(
          'RC3',
          departed ? 'violated' : 'holds',
          { E_leak_mV: Eleak, rc_coupled: false, rc_rest_cell_init_mV: r0, rc_rest_cell_later_mV: r1, abs_departure_mV: shift, tolerance_mV: tol },
          [],
          departed
            ? 'an uncoupled cell initialized at E_leak departed from rest beyond tolerance (uncoupled_spread_rules_out)'
            : 'uncoupled cell initialized at E_leak remains at E_leak within tolerance',
          { needed: { E_leak_mV: Eleak, tolerance_mV: tol }, available: { rc_rest_cell_later_mV: r1, abs_departure_mV: shift } },
          srcs,
          rcScope,
        ));
      }
    }
  }

  // BM3: one-basin cut invariance
  {
    const Vh = num(spec.V_hyper_mV) ? spec.V_hyper_mV : null;
    const Vt = num(spec.V_thresh_mV) ? spec.V_thresh_mV : null;
    const Vd = num(spec.V_depol_mV) ? spec.V_depol_mV : null;
    const lo = num(spec.tissue_vmem_min_mV) ? spec.tissue_vmem_min_mV : null;
    const hi = num(spec.tissue_vmem_max_mV) ? spec.tissue_vmem_max_mV : null;
    const after = num(spec.vmem_after_cut_mV) ? spec.vmem_after_cut_mV : null;
    const bmRangeIssues = [
      checkRange(Vh, -100, -40, 'V_hyper'),
      checkRange(Vd, -40, 20, 'V_depol'),
    ].filter(Boolean);
    const miss = [];
    if (Vh === null) miss.push('V_hyper');
    if (Vt === null) miss.push('V_thresh');
    if (Vd === null) miss.push('V_depol');
    if (lo === null) miss.push('tissue_vmem_min_mV');
    if (hi === null) miss.push('tissue_vmem_max_mV');
    if (after === null) miss.push('vmem_after_cut_mV');
    const order = 'V_hyper < V_thresh < V_depol';
    const hasLevels = Vh !== null && Vt !== null && Vd !== null;
    const badOrder = hasLevels && !(Vh < Vt && Vt < Vd);
    const missingLevels = [Vh === null && 'V_hyper', Vt === null && 'V_thresh', Vd === null && 'V_depol'].filter(Boolean);
    if (missingLevels.length) bmRangeIssues.push('missing or non-finite: ' + missingLevels.join(', '));
    else if (badOrder) bmRangeIssues.push(order);
    const bmScope = { in_scope: bmRangeIssues.length === 0, reason: bmRangeIssues.length ? bmRangeIssues.join('; ') : null };
    const srcs = [BIOELECTRIC_SOURCES.cervera2015, BIOELECTRIC_SOURCES.oviedo2010];
    if (miss.length) {
      rows.push(makeRow('BM3', 'cannot-evaluate', {}, miss, 'BM3 needs three finite equilibria (V_hyper, V_thresh, V_depol) and finite initial/later cell potentials', null, srcs, bmScope));
    } else if (badOrder) {
      rows.push(makeRow('BM3', 'cannot-evaluate', { V_hyper: Vh, V_thresh: Vt, V_depol: Vd }, [order], `BistableVmem requires strict ordering ${order}`, null, srcs, bmScope));
    } else if (lo > hi) {
      rows.push(makeRow('BM3', 'cannot-evaluate', { tissue_vmem_min_mV: lo, tissue_vmem_max_mV: hi }, ['tissue_vmem_min_mV <= tissue_vmem_max_mV'], null, null, [BIOELECTRIC_SOURCES.cervera2015], bmScope));
    } else if (lo <= Vt && Vt <= hi) {
      rows.push(makeRow('BM3', 'cannot-evaluate', { V_thresh: Vt, tissue_vmem_min_mV: lo, tissue_vmem_max_mV: hi }, ['a fragment with every cell on one side of V_thresh'], 'MIXED STATE: the fragment has cells on both sides of the threshold (or on it). The lemma covers only a fragment wholly in one basin, so nothing is ruled out here; the mixed-state case is not proved', null, [BIOELECTRIC_SOURCES.cervera2015], bmScope));
    } else {
      const above = lo > Vt;
      const exits = above ? after <= Vt : after >= Vt;
      rows.push(makeRow(
        'BM3',
        exits ? 'violated' : 'holds',
        { V_thresh: Vt, tissue_vmem_min_mV: lo, tissue_vmem_max_mV: hi, basin: above ? 'depolarized' : 'hyperpolarized', vmem_after_cut_mV: after },
        [],
        exits
          ? `every cell starts ${above ? 'above' : 'below'} V_thresh, and under passive gap-junction coupling no cut, excision or blockade lets a cell cross it (cut_basin_exit_rules_out)`
          : 'the claimed potential stays in the basin the whole fragment started in',
        { needed: above ? { vmem_above_mV: Vt } : { vmem_below_mV: Vt }, available: { vmem_after_cut_mV: after } },
        srcs,
        bmScope,
      ));
    }
  }

  return rows;
}
