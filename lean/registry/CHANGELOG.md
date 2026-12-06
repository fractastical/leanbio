# Law-set changelog

Newest first. Each release is an immutable file `lawsets/lawset-<version>.json` pinning every law's version,
content hash, status and kind. `lawsets/current.json` names the current one. Laws are never deleted: a retired
or contested law keeps its file, so a verdict computed against an older law set can be reproduced exactly.

## Proposal note (2026-12-06, no law set change)

Added twelve laws as `candidate`, `approval: null`, via `propose.mjs --write`, for six models built from the
cancer and cell-cooperation claim extraction (delphi_private `claim-sources/cancer-cell-cooperation/`, where
`models/README.md` describes the models and `lean/` holds the source modules). Each law's module is its
`lean/registry/proposals/<law_id>/law.lean`; the checker's output is beside it in `result.json`.

- `public-goods-invasion-conditions` `1.0.0` (biological, theorem): In a producer/non-producer public goods game, who invades whom is decided by the first and last increments of the benefit against the cost.
  Theorem `Delphi.LeanBio.Cancer.PublicGoodsInvasion.invasion_conditions`.
- `public-goods-threshold-coexistence` `1.0.0` (biological, theorem-from-hypothesis): If neither the first nor the last producer repays its cost but a producer in a mixed group does, the public goods game has a threshold and a stable mix.
  Theorem `Delphi.LeanBio.Cancer.PublicGoodsCoexistence.threshold_and_coexistence`.
- `public-goods-cost-benefit-ratio` `1.0.0` (biological, theorem-from-hypothesis): A state variable that scales the benefit or sets the cost of a public good acts only through the cost-to-benefit ratio; past the peak ratio producers are lost at once.
  Theorem `Delphi.LeanBio.Cancer.PublicGoodsRatio.ratio_controls_outcome`.
- `public-goods-sharing-range` `1.0.0` (biological, theorem-from-hypothesis): When one producer is enough to make a shared good, a larger sharing group holds a smaller share of producers at equilibrium.
  Theorem `Delphi.LeanBio.Cancer.PublicGoodsSharingRange.sharing_range_lowers_producer_share`.
- `public-goods-growth-peak` `1.0.0` (biological, theorem-from-hypothesis): If the last producer adds less to its whole group than it costs, yet a group of producers beats a group of none, the population grows fastest at a mixed producer frequency.
  Theorem `Delphi.LeanBio.Cancer.PublicGoodsGrowthPeak.growth_peaks_at_mixed_frequency`.
- `adaptive-therapy-competitive-suppression` `1.0.0` (biological, theorem-from-hypothesis): In a two-population competition map, treatment holidays never let resistant cells get ahead of continuous dosing, because sensitive cells suppress them.
  Theorem `Delphi.LeanBio.Cancer.AdaptiveSuppression.suppression_and_comparison`.
- `moran-fixation-probability` `1.0.0` (biological, theorem): In a well-mixed compartment of N cells (Moran process), the fixation probability of mutants of relative fitness r is the unique solution of its recurrence, with the closed form (1 - 1/r^i)/(1 - 1/r^N) and the neutral value i/N.
  Theorem `Delphi.LeanBio.Cancer.MoranFixation.moran_fixation`.
- `linear-process-cancels-selection` `1.0.0` (biological, theorem): In a line of N cells fed from one stem position (the linear process), a mutant fixes with probability one if it is in the stem position and is lost with probability one otherwise, whatever its fitness; a randomly placed mutant fixes with probability at most 1/N, strictly below the well-mixed value for any fitness advantage.
  Theorem `Delphi.LeanBio.Cancer.LinearProcess.linear_process_cancels_selection`.
- `bistable-vmem-neighbour-normalization` `1.0.0` (biological, theorem-from-hypothesis): Enough coupling to polarized neighbours leaves a bistable cell no depolarized state, and enough mean-field coupling leaves a tissue no mixed state.
  Theorem `Delphi.LeanBio.Cancer.BistableNormalization.neighbour_normalization_law`.
- `voltage-memory-public-goods` `1.0.0` (biological, theorem-from-hypothesis): If the cost-to-benefit ratio of a public good rises with membrane voltage, the depolarized memory state of a bistable tissue holds strictly fewer producers than the hyperpolarized one.
  Theorem `Delphi.LeanBio.Cancer.VoltagePublicGoods.memory_state_orders_producer_share`.
- `dispersal-commons-two-patch-threshold` `1.0.0` (biological, theorem): In a two-patch commons, a cell that keeps moving outlasts one that stays exactly when the depletion it causes at home exceeds its home surplus.
  Theorem `Delphi.LeanBio.Cancer.DispersalCommonsTwoPatch.two_patch_threshold`.
- `dispersal-commons-mean-field-balance` `1.0.0` (biological, theorem): In the dispersal model's resource accounting, time-averaged total consumption equals total renewal minus the change in stock.
  Theorem `Delphi.LeanBio.Cancer.DispersalCommonsCapacity.mean_field_balance`.

For every one of the twelve the checker reported: compiles with no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` only, a non-vacuity witness, and its mutants rejected. None is mapped to
a constraint, none is accepted, and none has been read by an assessor from a provider other than the builder's
(all twelve statements and their English were written by one model, Claude). A proof here shows that a statement
follows from a named model; for several of these laws the model built on it found that the measured systems do
not satisfy the model's premises. The laws are not yet linked to claims in `docs/claims.json`, because the claim
project is not yet registered there. Mirrored to `fractastical/leanbio` (branch `feat/cancer-cooperation-laws`).
Law set `1.8.1` is unchanged.

## Proposal note (2026-12-02, no law set change)

Extends the NeuroEval computational-neuroscience evaluation rubric (`doi:10.5281/zenodo.20690622`,
Neural-Coding / Information-Theoretic Rigor dimension) with a machine-checked LIF spiking-neuron
state-space module:

- `lif-spiking-state-bounds` `1.0.0` (biological, `candidate`, `approval: null`) added via
  `propose.mjs --write` (`lean/Delphi/LeakyIntegrateFire.lean`): defines the hybrid phase space
  (`NeuronPhase`, `AdmissibleState`, `RefractorySpikeTrain`) under `LIFNeuron` (`E_L < V_th`,
  `V_reset < V_th`, `g_L > 0`, `C_m > 0`, `tau_ref > 0`), proves exact subthreshold exponential
  trapping under time-varying input `I(t) <= I_rh` (`subthreshold_exp_bound`, `subthreshold_trapping`),
  exact suprathreshold `f-I` monotonicity and refractory firing-rate ceiling (`firingRate_lt_rmax`,
  `firingRate_strictMono`, `refractory_spike_count_le`), and binary spike-train entropy ceilings
  including the Rieke–Strong per-spike bound and refractory monotonicity tightening
  (`binaryEntropy_le_one`, `binaryEntropy_le_rieke_bound`, `binaryEntropy_mono_on_half`,
  `refractory_entropy_rate_le`).
- Three eliminating lemmas mapped as constraints `NE1` (`subthreshold_spike_rules_out`), `NE2`
  (`refractory_rate_rules_out`), and `NE3` (`spike_capacity_rules_out`) in `lean/constraints.json`.
- Non-vacuity witness (`lifNeuron_nonvacuous`) at cortical pyramidal parameters (`E_L = -70 mV`,
  `V_reset = -65 mV`, `V_th = -50 mV`, `g_L = 10 nS`, `C_m = 200 pF`, `tau_ref = 2 ms`). All
  checker steps passed, only `[propext, Classical.choice, Quot.sound]`, and 5 of 5 structure
  inequality mutants rejected (`proposals/lif-spiking-state-bounds/result.json`). Linked to claims
  `hodgkin1952-01`, `hodgkin1952-04`, `levin-2022-tame-25`, `levin-2023-glue-06`. Mirrored
  symmetrically to `fractastical/leanbio`. Law set `1.8.1` is unchanged.

## Proposal note (2026-12-02, no law set change)

Added `passive-rc-network` `1.0.0` (biological, `candidate`, `approval: null`) via `propose.mjs --write`
for passive RC gap-junction networks (`lean/Delphi/PassiveRCNetwork.lean`, constraints `RC1`, `RC2`, `RC3`):

- Proves the discrete maximum principle (`network_upper_bound`, `network_lower_bound`, eliminating lemma
  `envelope_exit_rules_out` / `RC1`), symmetric-coupling spatial-mean exponential decay at `tau = C_m / g_leak`
  independently of contact topology (`meanVoltage_decay`, eliminating lemma `mean_decay_mismatch_rules_out` / `RC2`),
  and uncoupled rest invariance (`uncoupled_rest_invariant`, eliminating lemma `uncoupled_spread_rules_out` / `RC3`),
  with non-vacuity witness `passiveRCCell_nonvacuous` at PhysiCell spheroid parameters (`C_m = 1e-11 F`,
  `g_leak = 2e-11 S`, `E_leak = -70 mV`, `tau = 0.5 s`).
- All `propose.mjs` gates passed (standard axioms only, bridge equivalence, joint consistency with law set `1.8.1`,
  and 2 of 2 statement mutants rejected).
- Wired into `lean/constraints.json`, `lean/eliminate/browser-check-passive-rc.fragment.mjs`,
  `lean/eliminate/browser-check.mjs`, `/api/lean/`, `docs/laws/`, and the PhysiCell spheroid replay checker
  `scripts/spheroid/check-replay.mjs`. Mirror to `fractastical/leanbio` pending approval. Law set `1.8.1` is unchanged.

## Constraint note (2026-12-01, no law set change)

`bioelectric-bistable-memory` 1.0.0 (biological, candidate) gains three eliminating lemmas and its first
constraints. The law itself is unchanged: it entered fractastical/leanbio directly (leanbio PR #7, 2026-11-30) and
was mirrored here unchanged on 2026-12-01; `propose.mjs --write` was re-run here against law set 1.8.1 and gives
`candidate` with the same content hash (`b761ab46...`), all checker steps passing and 3 of 3 statement mutants
rejected (`proposals/bioelectric-bistable-memory/result.json`, which replaces the record of the leanbio run
against 1.6.0).

New in this change, and mirrored to leanbio the same day: three eliminating lemmas in
`lean/Delphi/BioelectricMemory.lean`, mapped as constraints of this law in `lean/constraints.json`:

- BM1 `subthreshold_flip_rules_out`: a depolarizing shift smaller than `V_thresh - V_hyper` cannot be followed by
  a potential at or above the threshold.
- BM2 `subthreshold_reset_rules_out`: the mirror from the depolarized state.
- BM3 `cut_basin_exit_rules_out`: in a fragment whose cells are all on one side of the threshold, no cut,
  excision or gap-junction blockade moves a cell across it.

Each uses only `propext`, `Classical.choice`, `Quot.sound`, and four deliberately broken variants failed to
compile (strict to non-strict in BM1 and BM2, the all-cells premise weakened to one cell in BM3, the flip claim
weakened in BM1). The rows are evaluated by `lean/eliminate/browser-check-bioelectric.fragment.mjs`
(hand-written, because a declarative `browser_check` block carries one relation and its id may not be a
`constraints.json` id, which an eliminating lemma must have). Every potential is a design input in mV; nothing
is defaulted. A fragment with cells on both sides of the threshold is `cannot-evaluate`: the mixed-state case is
not proved.

Not done: the law is not accepted (`approval: null`), no faithfulness assessment has run (the builder wrote the
lemmas, so it cannot assess them), and the law is in no law set. Until a release pins it, `lean_check` lists
BM1 to BM3 under `excluded` ("not in lawset 1.8.1") and judges no design with them; the evaluator's own verdict
is in `computed_verdict` of `check()`. A release was not cut here because it would also pin every other candidate
that is in no law set (eighteen today) and move `development-growth-asymptote` and `elastic-similarity` to new
versions (`release.mjs 1.9.0 --dry-run`), which is a decision for the project lead. The law is linked through
`claims` to levin-2016-allen-whitepaper-08 and -12 and levin-2022-tame-15 and -21, the four named in the
proposal; the link says the law formalizes a model of what those sentences assert, not that they are tested.

## Proposal & scope refinement note (2026-12-01, no law set change)

Triggered by the CalculiX 2.24 finite-element comparison in `tracks/compare/bilayer/REPORT.md` (#333):

- `bilayer-curvature` bumped `1.0.0 → 1.1.0` (`1.0.0` archived in `law-versions/bilayer-curvature@1.0.0.json`),
  adding the explicit narrow-strip uniaxial plane-stress scope condition (`w ≪ h`; CalculiX width sweep gives
  `+0.6%` at `w/h = 0.3`, `+6.5%` at `w/h = 1`, `1.300×` at `w/h = 100` for `ν = 0.3`) and porting the narrow-strip
  modulus-independent ceiling and optimality theorems (`timoshenkoCoefficient_le`,
  `timoshenkoCoefficient_eq_of_optimal`, `bilayerCurvature_optimal`, `bilayerCurvature_le_ceiling`,
  `bilayerCurvature_impossible_above_ceiling`) into `lean/Delphi/Hygromorphs.lean`. Status remains `candidate`
  (`approval: null`).
- `bilayer-curvature-wide-strip` `1.0.0` (physical, `candidate`, `approval: null`) added via `propose.mjs --write`:
  proves the wide-strip plane-strain equilibrium law (`ε_z = 0`, equal Poisson's ratio `−1 < ν < 1`),
  `Delphi.Hygromorphs.bilayerCurvature_planeStrain_ofEquilibrium`, its exact ceiling `(3 (1 + ν) / (2 h)) Δε`
  (`1.300×` narrow ceiling at `ν = 0.3`), optimality at `m² n = 1`, strict exceedance over the narrow-strip ceiling
  for `ν > 0, Δε > 0`, and non-vacuity witness at `ν = 3/10`. All checker steps passed and 8 of 8 statement mutants
  were rejected (`proposals/bilayer-curvature-wide-strip/result.json`). Linked to claim `hygromorph-bilayer-curvature`.
  Mirrored symmetrically to `fractastical/leanbio`. Law set `1.8.1` is unchanged.

## Citation note (2026-11-21, no law set change)

`twelve-pentagons` 1.0.0 cited the wrong source: "chapter XVI (claim thompson1917-ch16-14)", which is Thompson's
claim about fish vertebral processes set at 120°. Its `sources` and `evidence.sources` now cite chapter IX and
the three claims that the Lean report of the original module
(`claim-sources/thompson-growth-form/lean/reports/TwelvePentagons.json`) relates the theorem to:
thompson1917-ch09-07, -14 and -15. The report marks all three `not-formalized`, so they are cited in the prose
(join route `mentioned` on `docs/laws/`) and no `claims` array was added. The same two strings were corrected in
`proposals/twelve-pentagons/meta.json`; `result.json` there is the record of the Nov 3 run and still carries the
old text. The header comment of `lean/Delphi/CellGeometry.lean` was corrected to match (a comment only: no
statement changed; the module's file hash moved and its pin status is ok). Both fields are outside the content
hash: version, hash and status are unchanged, and 1.6.0 is unchanged. Not mirrored to fractastical/leanbio.

## Proposal note (2026-11-13, no law set change)

`bilayer-curvature` 1.0.0 (physical, candidate) added to `laws/` by `propose.mjs --write`: Timoshenko's
bilayer curvature, `Delphi.Hygromorphs.bilayerCurvature_ofEquilibrium`, ported unchanged from
`claim-sources/thompson-growth-form/lean/ThompsonLaws/Hygromorphs.lean`. All checker steps passed and 8 of 8
statement mutants were rejected (`proposals/bilayer-curvature/result.json`). It is linked to the claim
`hygromorph-bilayer-curvature` through `claims`. It is not accepted (`approval: null`), maps to no constraint,
and is in no law set: 1.6.0 is unchanged. It has not been mirrored to fractastical/leanbio.

## Checker note (2026-11-02, propose.mjs mutants)

`propose.mjs` now flips bare `=` to `≠` in a proposal's statement as well as the order relations (its header
had promised this since the start; the code only did `≤ < ≥ >`). A law whose statement is an equality, such
as `twelve-pentagons`, previously got "no relation in the statement to mutate" and could not reach
`candidate` without `--no-mutants`. `:=`, `=>`, `==`, `!=`, `<=`, `>=` are left alone; order relations are
mutated first so the cap of eight still reaches them. No law version, hash or status changed by this note.

## 1.6.0 (2026-11-01)

E3 1.0.0 -> 2.0.0: the Fick aerobic envelope widened after a measured zebrafish broke it (Palstra et al. 2010, PMC3013094: MO2max at Ucrit 2630 mg O2 kg^-1 h^-1, about 2x the per-kg delivery v1 allowed). v2 bounds eta <= 0.23 (Gladman and Askew 2024) and O2 delivery Q*Ca <= 0.0187 ml O2/s at 0.06 kg (1600 mg O2 kg^-1 h^-1), ceiling 0.0458 -> 0.0833 W, wording rescoped from every teleost to its sources; v1 stays compiled and pinned by law sets 1.0.0-1.5.0, and v2 is proved a weakening of v1 (TeleostAerobic.toV2). Flying-fish powered-flight shortfall: 16x on the new envelope, about 10 to 29x (central about 20x) across corrected inputs, 38x with the original snapper proxies; still ruled out by an order of magnitude. perturb-current 1.1.0 adds a P2b scope assumption (aerobic only below about 0.8 Ucrit; taxon-appropriate ceiling); fick-principle 1.1.0 adds a scope note (taxon-appropriate MO2max or Q). The three new versions carry approval role carried-forward-pending-review: no person has reviewed them yet. Report: physics/FICK-CEILING-CHECK.md.

### Added
- added `maynardsmith-hitchhiking` 1.0.0 (biological, candidate)

### Changed
- `E3` 1.0.0 -> 2.0.0
- `fick-principle` 1.0.0 -> 1.1.0
- `perturb-current` 1.0.0 -> 1.1.0

## Checker note (2026-11-01, no law set change)

Floating-point tolerance in lean/eliminate/browser-check.mjs (generator and fragments), not a law change: no law
version, hash or status changed, and law set 1.5.0 stands. A correct unpowered glide in a 3 m/s headwind was red
on P4b because the distance and the bound, the same formula in a different operation order, differed by one ulp
(3.1678027110201326 vs 3.167802711020132). Every comparison of a design value against a COMPUTED bound now uses
a relative tolerance of 1e-9 of the larger magnitude (`leTol`, `geTol`, exported `REL_TOL`; sign-safe for
negative bounds such as a climb bound). That covers C9, C15, C16, C14, C8c, the scaling bands (C7b, C2a, C8e,
C9c), P1b, P2b, P3, P4, P4b, P5, E2, E3, E4, G4 and G5. Comparisons of raw inputs with fixed constants (P1
window, P2 U_crit, P3b depth cap, E5) and integer comparisons (G1, G3, E7) stay exact. A design 0.1 percent over
a bound is still red.

## 1.5.0 (2026-11-01)

Five perturbation laws promoted from candidate to accepted by human approval (approved_by_role human:project-lead, 2026-11-01: approved by the project lead in the hub session after review of sources and mutation results): perturb-thermal (P1, P1b), perturb-current (P2, P2b), perturb-isa-vmin (P4), perturb-wind-glide (P4b), perturb-energy-balance (P5). Their violations are now red. Not approved and unchanged: perturb-pressure 2.0.0 (candidate) and perturb-depth-cap (contested).

### Status
- `perturb-current` candidate -> accepted
- `perturb-energy-balance` candidate -> accepted
- `perturb-isa-vmin` candidate -> accepted
- `perturb-thermal` candidate -> accepted
- `perturb-wind-glide` candidate -> accepted

## 1.4.0 (2026-11-01)

perturb-pressure 1.0.0 -> 2.0.0: Boyle's law for a closed swim bladder now takes pressure from the water column, P(d) = p0 + rho g d, with p0, rho and g as named hypotheses (Delphi.Hydro.WaterColumn, lean/Delphi/Hydrostatics.lean). Version 1.0.0 fixed the gradient at 1 atm per 10 m; in sea water (1025 kg/m^3) the real gradient is 10053 Pa/m, below 10132.5, so v1 called a correct Boyle volume violated by 0.5 to 1 percent. The v1 case is the instance oneAtmPer10m. v1 is superseded, not deleted: law-versions/perturb-pressure@1.0.0.json, and its Lean statement stays compiled. Constraint P3 now uses Delphi.Hydro.closed_bladder_rules_out; 4 new statement mutants are rejected (61/61 overall, 19/19 controls).

### Changed
- `perturb-pressure` 1.0.0 -> 2.0.0

## 1.3.0 (2026-11-01)

perturb-depth-cap stays contested, now with the contradiction compiled in Lean (lean/registry/lean/P3bContested.lean: OsmolyteDepthCap applied to a teleost at 8336 m proves False, standard axioms only; the same statement at 8100 m is rejected) and the observation's PMID 41822858 and primary DOI 10.1016/j.dsr.2023.104132 recorded. The law and the observation are both kept. No law version or hash changed.

No law changes.

## 1.2.0 (2026-11-01)

perturb-depth-cap contested: a teleost (Pseudoliparis sp., Liparidae) recorded at 8336 m in the Izu-Ogasawara Trench (Jamieson et al. 2026, BDJ 14:e182172, citing Jamieson et al. 2023b) lies below the law's 8200 m teleost cap, inside the law's own scope (Teleostei). P3b rows now give 'contested' (amber), never red. The law and the observation are both kept.

### Status
- `perturb-depth-cap` candidate -> contested

## 1.1.0 (2026-11-01)

Adds the seven perturbation laws of lean/Delphi/Perturb.lean (candidate), three machine-discovered regularities that passed propose.mjs (candidate), one machine-discovered regularity that contradicts E1 and E2 (contested). Scopes (including the per-constraint scopes of the reference-relative checks C7b, C2a, C8e, C9c, C8c) are as in 1.0.0.

### Added
- added `disc-flying-fish-fin-ratio-gap` 1.0.0 (biological, candidate)
- added `disc-heterurus-mass-exponent` 1.0.0 (biological, contested)
- added `disc-measured-wing-loading-band` 1.0.0 (biological, candidate)
- added `disc-pectoral-length-allometry` 1.0.0 (biological, candidate)
- added `perturb-current` 1.0.0 (biological, candidate)
- added `perturb-depth-cap` 1.0.0 (biological, candidate)
- added `perturb-energy-balance` 1.0.0 (biological, candidate)
- added `perturb-isa-vmin` 1.0.0 (physical, candidate)
- added `perturb-pressure` 1.0.0 (physical, candidate)
- added `perturb-thermal` 1.0.0 (biological, candidate)
- added `perturb-wind-glide` 1.0.0 (physical, candidate)

## 1.0.0 (2026-10-31)

Bootstrap from lean/laws.json, lean/constraints.json, lean/empirical.json and the Lean modules (commit
f66dfeb9). 41 laws: 31 accepted (20 biological, 11 physical), 1 contested (`haldane-cost-of-selection`:
Haldane's cost accounting, contested in the literature since 1957; lean/laws.json already carried it as a
named hypothesis never proved), 2 retired (`muscle-power-premise`, superseded by `aerobic-power-bound` for
the Studio; `E8`, a restatement of the proved theorem `genotype-developmental-ordering`), 7 proposed (the
"not formalised" gaps: they enter no law set's red verdicts until formalised and run through propose.mjs).
Accepted laws carry `approval.approved_by_role: "bootstrap-grandfathered"`: they were in force before the
registry existed and no per-law human review is recorded here.
