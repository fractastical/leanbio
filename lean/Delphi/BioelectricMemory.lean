/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
/-
# Bistable bioelectric pattern memory and cutting invariance in non-excitable cell networks

Formalizes the mathematical core of resting-membrane-potential (`V_mem`) bistability and
gap-junction-coupled pattern memory cited in the 2016 Allen Discovery Center White Paper
("Reading and Writing the Morphogenetic Code", Michael Levin, pp. 4, 7–8, 10, refs [56, 93, 103]):

* Law, R. & Levin, M. (2015). Bioelectric memory: modeling resting potential bistability in
  amphibian embryos and mammalian cells. *Theor. Biol. Med. Model.* 12(1):22.
  doi:10.1186/s12976-015-0019-9.
* Cervera, J., Manzanares, J. A. & Mafé, S. (2015). Electrical coupling in ensembles of
  nonexcitable cells: modeling the spatial map of single cell potentials. *J. Phys. Chem. B*
  119(7):2968–2978. doi:10.1021/jp512900x.
* Oviedo, N. J. et al. (2010). Long-range neural and gap junction protein-mediated cues control
  polarity during planarian regeneration. *Dev. Biol.* 339(1):188–199.
  doi:10.1016/j.ydbio.2009.12.012.

## Units and scope

* Membrane potentials `V`, `V_hyper`, `V_thresh`, `V_depol` are real-valued voltages in `mV`
  with `V_hyper < V_thresh < V_depol` (e.g., `-65 mV < -42 mV < -20 mV`).
* Effective cubic ionic conductance factor `g > 0` has units `nS / mV²` (or `pA / mV³` with unit
  membrane capacitance `C_m = 1` absorbed into the time scale).
* Pairwise gap-junctional conductances `G i j ≥ 0` between cells `i, j : Fin n` have units `nS`
  (with `C_m = 1` absorbed into time).
* Scope: deterministic continuous-time ODEs with cubic N-shaped single-cell current–voltage
  (`I–V`) characteristic and passive linear resistive gap-junctional coupling (`G i j ≥ 0`).

## What is proved here, and from what

All biophysical premises are carried as explicit fields of the structures `BistableVmem` and
`GapJunctionNetwork` (never `axiom`). From `BistableVmem` (`V_hyper < V_thresh < V_depol`,
`0 < g`) and `GapJunctionNetwork` (`∀ i j, 0 ≤ G i j`), we prove:

1. **Exact equilibrium and stability classification** (`equilibrium_iff`, `ionicSlope_hyper_pos`,
   `ionicSlope_thresh_neg`, `ionicSlope_depol_pos`, `hasDerivAt_drift`): the cubic autonomous drift
   `dV/dt = -g (V - V_hyper)(V - V_thresh)(V - V_depol)` vanishes iff `V ∈ {V_hyper, V_thresh,
   V_depol}`, with strictly stabilizing linearized slope (`d(drift)/dV < 0`) at `V_hyper` and
   `V_depol` and strictly destabilizing slope (`d(drift)/dV > 0`) at `V_thresh`.
2. **Basin sign structure and autonomous no-crossing barrier** (`drift_basin_hyper_lyapunov`,
   `drift_basin_depol_lyapunov`, `no_autonomous_crossing_above`, `no_autonomous_crossing_below`):
   any differentiable single-cell solution `V : ℝ → ℝ` starting strictly below `V_thresh` remains
   strictly below `V_thresh` for all `t ≥ t₀`, and any solution starting strictly above `V_thresh`
   remains strictly above `V_thresh` for all `t ≥ t₀`.
3. **Threshold-crossing switching criterion** (`subthreshold_returns_to_hyper`,
   `suprathreshold_switches_to_depol`): an external depolarizing shift `ΔV` from `V_hyper`
   reverses the autonomous drift into the `V_depol` basin iff `V_thresh - V_hyper < ΔV`, whereas
   any positive sub-threshold perturbation (`0 < ΔV < V_thresh - V_hyper`) has negative drift back
   toward `V_hyper`.
4. **Gap-junctional consensus, cutting invariance, and network basin invariance**
   (`uniform_depol_equilibrium`, `uniform_hyper_equilibrium`, `cut_fragment_preserves_depol_memory`,
   `network_depol_basin_invariant`, `network_hyper_basin_invariant`): on any `n`-cell graph with
   nonnegative gap-junction conductances `G i j ≥ 0`, every intercellular current vanishes on a
   uniform memory state, so restricting to any tissue fragment or deleting any edges (a surgical
   cut or gap-junction blockade) preserves the equilibrium exactly; moreover, by a discrete
   maximum-principle argument, even spatially non-uniform states with all cells above `V_thresh`
   (or all below `V_thresh`) stay trapped in their respective memory basin for all `t ≥ t₀`.
5. **Non-vacuity** (`physiological`, `bistableVmem_nonvacuous`): witnessed by realistic somatic
   potentials `V_hyper = -65 mV`, `V_thresh = -42 mV`, `V_depol = -20 mV`, `g = 1`.
6. **Eliminating lemmas** (`subthreshold_flip_rules_out`, `subthreshold_reset_rules_out`,
   `cut_basin_exit_rules_out`): the same barriers restated as what a committed intervention
   cannot do. Each concludes `False` from the hypotheses plus a candidate's commitment, so a
   design that commits those numbers is eliminated under the model: a depolarizing shift smaller
   than `V_thresh - V_hyper` followed by a claimed flip; a hyperpolarizing shift smaller than
   `V_depol - V_thresh` followed by a claimed reset; and a cell leaving its basin after a cut or
   a gap-junction blockade of a tissue whose cells all started on one side of `V_thresh`. They
   are the constraints BM1, BM2 and BM3 of `lean/constraints.json`, which `lean_check` evaluates
   for a committed design. A tissue with cells on both sides of `V_thresh` (a mixed state)
   satisfies none of their premises: nothing is ruled out for it.

## What is not proved here

* **Nothing about real organisms or cells**: whether planarian neoblasts, *Xenopus* blastomeres,
  or mammalian epithelia actually obey a cubic autonomous `I–V` curve or maintain two-headed
  polarity solely via `V_mem` bistability is an empirical question, not settled by this file.
* **No stochastic noise or voltage-dependent channel gating dynamics**: thermal/channel noise,
  slow transcriptional feedback, voltage-gated gap-junction rectification (`G(ΔV)`), and spatially
  heterogeneous stable domain walls (which require finite coupling strength relative to ionic
  conductance) are outside this module.
* **No convergence rate or global ODE existence**: the barrier theorems constrain any
  differentiable solution `V` that exists on `[t₀, t₁]`; they do not assert global existence or
  compute relaxation times.

No `sorry`, no additional axioms: only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open Finset Filter Topology

namespace Delphi
namespace BioelectricMemory

/-- Named biophysical hypothesis for a bistable non-excitable cell: resting hyperpolarized state
`V_hyper` (mV), unstable voltage threshold `V_thresh` (mV), depolarized state `V_depol` (mV), and
positive cubic ionic conductance scale `g` (nS/mV²). -/
structure BistableVmem where
  V_hyper : ℝ
  V_thresh : ℝ
  V_depol : ℝ
  g : ℝ
  h_lo : V_hyper < V_thresh
  h_hi : V_thresh < V_depol
  hg : 0 < g

namespace BistableVmem

variable (S : BistableVmem)

/-- Cubic ionic restoring current `I(V) = g (V - V_hyper) (V - V_thresh) (V - V_depol)`. -/
def ionicCurrent (V : ℝ) : ℝ :=
  S.g * (V - S.V_hyper) * (V - S.V_thresh) * (V - S.V_depol)

/-- Autonomous single-cell voltage drift `dV/dt = -I(V)` (with unit capacitance `C_m = 1`). -/
def drift (V : ℝ) : ℝ := -S.ionicCurrent V

/-- Analytical derivative `I'(V)` of the cubic ionic restoring current. -/
def ionicSlope (V : ℝ) : ℝ :=
  S.g * ((V - S.V_thresh) * (V - S.V_depol)
    + (V - S.V_hyper) * (V - S.V_depol)
    + (V - S.V_hyper) * (V - S.V_thresh))

/-- The cubic ionic current has derivative `ionicSlope V` at every `V : ℝ`. -/
theorem hasDerivAt_ionicCurrent (V : ℝ) : HasDerivAt S.ionicCurrent (S.ionicSlope V) V := by
  have h1 : HasDerivAt (fun x : ℝ => x - S.V_hyper) 1 V := (hasDerivAt_id V).sub_const S.V_hyper
  have h2 : HasDerivAt (fun x : ℝ => x - S.V_thresh) 1 V := (hasDerivAt_id V).sub_const S.V_thresh
  have h3 : HasDerivAt (fun x : ℝ => x - S.V_depol) 1 V := (hasDerivAt_id V).sub_const S.V_depol
  have hprod := (((h1.const_mul S.g).mul h2).mul h3)
  convert hprod using 1
  · funext x; simp [ionicCurrent, mul_assoc]
  · simp only [ionicSlope, Pi.mul_apply]; ring

/-- The autonomous voltage drift `dV/dt = -I(V)` has derivative `-ionicSlope V` at every `V : ℝ`. -/
theorem hasDerivAt_drift (V : ℝ) : HasDerivAt S.drift (-S.ionicSlope V) V :=
  (S.hasDerivAt_ionicCurrent V).neg

/-- **Equilibrium classification**: autonomous single-cell drift vanishes if and only if `V` is one
of the three equilibria `V_hyper`, `V_thresh`, or `V_depol`. -/
theorem equilibrium_iff (V : ℝ) :
    S.drift V = 0 ↔ V = S.V_hyper ∨ V = S.V_thresh ∨ V = S.V_depol := by
  have hgne : S.g ≠ 0 := S.hg.ne'
  simp only [drift, ionicCurrent, neg_eq_zero, mul_eq_zero, hgne, false_or, sub_eq_zero]
  tauto

/-- **Hyperpolarized stability**: the restoring slope `I'(V_hyper)` is strictly positive (so
`d(drift)/dV < 0` at `V_hyper`). -/
theorem ionicSlope_hyper_pos : 0 < S.ionicSlope S.V_hyper := by
  have h1 : S.V_hyper - S.V_thresh < 0 := sub_neg.mpr S.h_lo
  have h2 : S.V_hyper - S.V_depol < 0 := sub_neg.mpr (S.h_lo.trans S.h_hi)
  have hprod : 0 < (S.V_hyper - S.V_thresh) * (S.V_hyper - S.V_depol) := mul_pos_of_neg_of_neg h1 h2
  have hsimp : S.ionicSlope S.V_hyper = S.g * ((S.V_hyper - S.V_thresh) * (S.V_hyper - S.V_depol)) := by
    simp [ionicSlope]
  rw [hsimp]
  exact mul_pos S.hg hprod

/-- **Threshold instability**: the restoring slope `I'(V_thresh)` is strictly negative (so
`d(drift)/dV > 0` at the separatrix `V_thresh`). -/
theorem ionicSlope_thresh_neg : S.ionicSlope S.V_thresh < 0 := by
  have h1 : 0 < S.V_thresh - S.V_hyper := sub_pos.mpr S.h_lo
  have h2 : S.V_thresh - S.V_depol < 0 := sub_neg.mpr S.h_hi
  have hprod : (S.V_thresh - S.V_hyper) * (S.V_thresh - S.V_depol) < 0 := mul_neg_of_pos_of_neg h1 h2
  have hsimp : S.ionicSlope S.V_thresh = S.g * ((S.V_thresh - S.V_hyper) * (S.V_thresh - S.V_depol)) := by
    simp [ionicSlope]
  rw [hsimp]
  exact mul_neg_of_pos_of_neg S.hg hprod

/-- **Depolarized stability**: the restoring slope `I'(V_depol)` is strictly positive (so
`d(drift)/dV < 0` at `V_depol`). -/
theorem ionicSlope_depol_pos : 0 < S.ionicSlope S.V_depol := by
  have h1 : 0 < S.V_depol - S.V_hyper := sub_pos.mpr (S.h_lo.trans S.h_hi)
  have h2 : 0 < S.V_depol - S.V_thresh := sub_pos.mpr S.h_hi
  have hprod : 0 < (S.V_depol - S.V_hyper) * (S.V_depol - S.V_thresh) := mul_pos h1 h2
  have hsimp : S.ionicSlope S.V_depol = S.g * ((S.V_depol - S.V_hyper) * (S.V_depol - S.V_thresh)) := by
    simp [ionicSlope]
  rw [hsimp]
  exact mul_pos S.hg hprod

/-- Drift is strictly positive below `V_hyper` (restores upward toward `V_hyper`). -/
lemma drift_pos_of_lt_hyper {V : ℝ} (hV : V < S.V_hyper) : 0 < S.drift V := by
  have h1 : V - S.V_hyper < 0 := sub_neg.mpr hV
  have h2 : V - S.V_thresh < 0 := sub_neg.mpr (hV.trans S.h_lo)
  have h3 : V - S.V_depol < 0 := sub_neg.mpr (hV.trans (S.h_lo.trans S.h_hi))
  have hI : S.ionicCurrent V < 0 := by
    unfold ionicCurrent
    have h12 : 0 < (V - S.V_hyper) * (V - S.V_thresh) := mul_pos_of_neg_of_neg h1 h2
    have hg12 : 0 < S.g * (V - S.V_hyper) * (V - S.V_thresh) := by
      rw [mul_assoc]; exact mul_pos S.hg h12
    exact mul_neg_of_pos_of_neg hg12 h3
  unfold drift; linarith

/-- Drift is strictly negative on `(V_hyper, V_thresh)` (restores downward toward `V_hyper`). -/
lemma drift_neg_of_between_hyper_thresh {V : ℝ} (h1 : S.V_hyper < V) (h2 : V < S.V_thresh) :
    S.drift V < 0 := by
  have ha : 0 < V - S.V_hyper := sub_pos.mpr h1
  have hb : V - S.V_thresh < 0 := sub_neg.mpr h2
  have hc : V - S.V_depol < 0 := sub_neg.mpr (h2.trans S.h_hi)
  have hI : 0 < S.ionicCurrent V := by
    unfold ionicCurrent
    have hbc : 0 < (V - S.V_thresh) * (V - S.V_depol) := mul_pos_of_neg_of_neg hb hc
    have hga : 0 < S.g * (V - S.V_hyper) := mul_pos S.hg ha
    calc
      0 < (S.g * (V - S.V_hyper)) * ((V - S.V_thresh) * (V - S.V_depol)) := mul_pos hga hbc
      _ = S.g * (V - S.V_hyper) * (V - S.V_thresh) * (V - S.V_depol) := by ring
  unfold drift; linarith

/-- Drift is strictly positive on `(V_thresh, V_depol)` (drives upward toward `V_depol`). -/
lemma drift_pos_of_between_thresh_depol {V : ℝ} (h1 : S.V_thresh < V) (h2 : V < S.V_depol) :
    0 < S.drift V := by
  have ha : 0 < V - S.V_hyper := sub_pos.mpr (S.h_lo.trans h1)
  have hb : 0 < V - S.V_thresh := sub_pos.mpr h1
  have hc : V - S.V_depol < 0 := sub_neg.mpr h2
  have hI : S.ionicCurrent V < 0 := by
    unfold ionicCurrent
    have hgab : 0 < S.g * (V - S.V_hyper) * (V - S.V_thresh) :=
      mul_pos (mul_pos S.hg ha) hb
    exact mul_neg_of_pos_of_neg hgab hc
  unfold drift; linarith

/-- Drift is strictly negative above `V_depol` (restores downward toward `V_depol`). -/
lemma drift_neg_of_gt_depol {V : ℝ} (hV : S.V_depol < V) : S.drift V < 0 := by
  have ha : 0 < V - S.V_hyper := sub_pos.mpr ((S.h_lo.trans S.h_hi).trans hV)
  have hb : 0 < V - S.V_thresh := sub_pos.mpr (S.h_hi.trans hV)
  have hc : 0 < V - S.V_depol := sub_pos.mpr hV
  have hI : 0 < S.ionicCurrent V := by
    unfold ionicCurrent
    exact mul_pos (mul_pos (mul_pos S.hg ha) hb) hc
  unfold drift; linarith

/-- **Lyapunov contraction on the hyperpolarized basin**: for every `V < V_thresh` with
`V ≠ V_hyper`, the squared distance `(V - V_hyper)²` has strictly negative autonomous rate of
change `2 (V - V_hyper) · drift(V) < 0`. -/
theorem drift_basin_hyper_lyapunov {V : ℝ} (hV : V < S.V_thresh) (hne : V ≠ S.V_hyper) :
    (V - S.V_hyper) * S.drift V < 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (S.drift_pos_of_lt_hyper hlt)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (S.drift_neg_of_between_hyper_thresh hgt hV)

/-- **Lyapunov contraction on the depolarized basin**: for every `V > V_thresh` with
`V ≠ V_depol`, the squared distance `(V - V_depol)²` has strictly negative autonomous rate of
change `2 (V - V_depol) · drift(V) < 0`. -/
theorem drift_basin_depol_lyapunov {V : ℝ} (hV : S.V_thresh < V) (hne : V ≠ S.V_depol) :
    (V - S.V_depol) * S.drift V < 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (S.drift_pos_of_between_thresh_depol hV hlt)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (S.drift_neg_of_gt_depol hgt)

/-- **Threshold switching criterion (sub-threshold decay)**: a positive depolarizing perturbation
`ΔV` applied from `V_hyper` that stays below the threshold gap `V_thresh - V_hyper` yields
strictly negative autonomous drift back toward `V_hyper`. -/
theorem subthreshold_returns_to_hyper {ΔV : ℝ} (hpos : 0 < ΔV)
    (hsub : ΔV < S.V_thresh - S.V_hyper) :
    S.drift (S.V_hyper + ΔV) < 0 :=
  S.drift_neg_of_between_hyper_thresh (by linarith) (by linarith)

/-- **Threshold switching criterion (supra-threshold capture)**: a depolarizing perturbation `ΔV`
from `V_hyper` exceeding `V_thresh - V_hyper` (and not overshooting `V_depol`) flips the drift
strictly positive toward `V_depol`. -/
theorem suprathreshold_switches_to_depol {ΔV : ℝ} (hsup : S.V_thresh - S.V_hyper < ΔV)
    (hbelow : S.V_hyper + ΔV < S.V_depol) :
    0 < S.drift (S.V_hyper + ΔV) :=
  S.drift_pos_of_between_thresh_depol (by linarith) hbelow

/-- Helper: if `f` has strictly negative derivative at `s`, then `f τ > f s` for some `τ < s`
arbitrarily close to `s`. -/
lemma exists_lt_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {d s t₀ : ℝ}
    (hf : HasDerivAt f d s) (hd : d < 0) (ht₀ : t₀ < s) :
    ∃ τ ∈ Set.Ico t₀ s, f s < f τ := by
  have htend := hf.tendsto_slope_zero_left
  have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), h⁻¹ * (f (s + h) - f s) < 0 :=
    htend.eventually (gt_mem_nhds hd)
  have hioo : ∀ᶠ h in 𝓝[<] (0 : ℝ), h ∈ Set.Ioo (t₀ - s) 0 :=
    Ioo_mem_nhdsLT (by linarith)
  obtain ⟨h, hh_neg, hh_ioo⟩ := (hev.and hioo).exists
  refine ⟨s + h, ⟨by linarith [hh_ioo.1], by linarith [hh_ioo.2]⟩, ?_⟩
  have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_ioo.2
  have hdiff_pos : 0 < f (s + h) - f s := by
    by_contra hle; push Not at hle
    have : 0 ≤ h⁻¹ * (f (s + h) - f s) := mul_nonneg_of_nonpos_of_nonpos hinv_neg.le hle
    linarith
  linarith

/-- Helper: if `f` has strictly positive derivative at `s`, then `f τ < f s` for some `τ < s`
arbitrarily close to `s`. -/
lemma exists_lt_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d s t₀ : ℝ}
    (hf : HasDerivAt f d s) (hd : 0 < d) (ht₀ : t₀ < s) :
    ∃ τ ∈ Set.Ico t₀ s, f τ < f s := by
  have hneg : HasDerivAt (fun x => -f x) (-d) s := hf.neg
  obtain ⟨τ, hτ, hgt⟩ := exists_lt_gt_of_hasDerivAt_neg hneg (by linarith) ht₀
  exact ⟨τ, hτ, by linarith⟩

/-- **Autonomous barrier (hyperpolarized basin)**: no differentiable solution of `V' = drift(V)`
starting strictly below `V_thresh` can reach or cross `V_thresh` at any later time `t₁ ≥ t₀`. -/
theorem no_autonomous_crossing_above {V : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt V (S.drift (V t)) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinit : V t₀ < S.V_thresh) :
    V t₁ < S.V_thresh := by
  by_contra hge
  push Not at hge
  set M := (max (V t₀) S.V_hyper + S.V_thresh) / 2 with hMdef
  have hM_gt_init : V t₀ < M := by
    have : V t₀ ≤ max (V t₀) S.V_hyper := le_max_left _ _
    have : max (V t₀) S.V_hyper < S.V_thresh := max_lt hinit S.h_lo
    linarith
  have hM_gt_hyper : S.V_hyper < M := by
    have : S.V_hyper ≤ max (V t₀) S.V_hyper := le_max_right _ _
    have : max (V t₀) S.V_hyper < S.V_thresh := max_lt hinit S.h_lo
    linarith
  have hM_lt_thresh : M < S.V_thresh := by
    have : max (V t₀) S.V_hyper < S.V_thresh := max_lt hinit S.h_lo
    linarith
  have hcont : Continuous V := continuous_iff_continuousAt.mpr fun t => (hode t).continuousAt
  set K : Set ℝ := Set.Icc t₀ t₁ ∩ V ⁻¹' Set.Ici M
  have hK_compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hcont)
  have hK_ne : K.Nonempty := ⟨t₁, ⟨⟨ht, le_rfl⟩, le_trans hM_lt_thresh.le hge⟩⟩
  obtain ⟨s, hsK, hs_min⟩ := hK_compact.exists_isMinOn hK_ne continuousOn_id
  have ht₀_lt_s : t₀ < s := by
    rcases eq_or_lt_of_le hsK.1.1 with rfl | hlt
    · have hgeM : M ≤ V t₀ := hsK.2
      linarith
    · exact hlt
  have hbelow : ∀ τ ∈ Set.Ico t₀ s, V τ < M := by
    intro τ hτ
    by_contra hMle; push Not at hMle
    have hτK : τ ∈ K := ⟨⟨hτ.1, hτ.2.le.trans hsK.1.2⟩, hMle⟩
    exact not_le_of_gt hτ.2 (hs_min hτK)
  have hVs_eq : V s = M := by
    apply le_antisymm _ hsK.2
    have htend : Tendsto V (𝓝[<] s) (𝓝 (V s)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ τ in 𝓝[<] s, V τ ≤ M := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_s] with τ hτ
      exact (hbelow τ ⟨hτ.1.le, hτ.2⟩).le
    exact le_of_tendsto htend hev
  have hderiv_neg : S.drift (V s) < 0 := by
    rw [hVs_eq]
    exact S.drift_neg_of_between_hyper_thresh hM_gt_hyper hM_lt_thresh
  obtain ⟨τ, hτ, hgt⟩ := exists_lt_gt_of_hasDerivAt_neg (hode s) hderiv_neg ht₀_lt_s
  rw [hVs_eq] at hgt
  exact not_lt_of_gt (hbelow τ hτ) hgt

/-- **Autonomous barrier (depolarized basin)**: no differentiable solution of `V' = drift(V)`
starting strictly above `V_thresh` can drop to or below `V_thresh` at any later time `t₁ ≥ t₀`. -/
theorem no_autonomous_crossing_below {V : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt V (S.drift (V t)) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinit : S.V_thresh < V t₀) :
    S.V_thresh < V t₁ := by
  by_contra hle
  push Not at hle
  set M := (S.V_thresh + min (V t₀) S.V_depol) / 2 with hMdef
  have hmin_gt : S.V_thresh < min (V t₀) S.V_depol := lt_min hinit S.h_hi
  have hM_lt_init : M < V t₀ := by
    have : min (V t₀) S.V_depol ≤ V t₀ := min_le_left _ _
    linarith
  have hM_lt_depol : M < S.V_depol := by
    have : min (V t₀) S.V_depol ≤ S.V_depol := min_le_right _ _
    linarith
  have hM_gt_thresh : S.V_thresh < M := by linarith
  have hcont : Continuous V := continuous_iff_continuousAt.mpr fun t => (hode t).continuousAt
  set K : Set ℝ := Set.Icc t₀ t₁ ∩ V ⁻¹' Set.Iic M
  have hK_compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hcont)
  have hK_ne : K.Nonempty := ⟨t₁, ⟨⟨ht, le_rfl⟩, le_trans hle hM_gt_thresh.le⟩⟩
  obtain ⟨s, hsK, hs_min⟩ := hK_compact.exists_isMinOn hK_ne continuousOn_id
  have ht₀_lt_s : t₀ < s := by
    rcases eq_or_lt_of_le hsK.1.1 with rfl | hlt
    · have hleM : V t₀ ≤ M := hsK.2
      linarith
    · exact hlt
  have habove : ∀ τ ∈ Set.Ico t₀ s, M < V τ := by
    intro τ hτ
    by_contra hleM; push Not at hleM
    have hτK : τ ∈ K := ⟨⟨hτ.1, hτ.2.le.trans hsK.1.2⟩, hleM⟩
    exact not_le_of_gt hτ.2 (hs_min hτK)
  have hVs_eq : V s = M := by
    apply le_antisymm hsK.2
    have htend : Tendsto V (𝓝[<] s) (𝓝 (V s)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ τ in 𝓝[<] s, M ≤ V τ := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_s] with τ hτ
      exact (habove τ ⟨hτ.1.le, hτ.2⟩).le
    exact ge_of_tendsto htend hev
  have hderiv_pos : 0 < S.drift (V s) := by
    rw [hVs_eq]
    exact S.drift_pos_of_between_thresh_depol hM_gt_thresh hM_lt_depol
  obtain ⟨τ, hτ, hlt⟩ := exists_lt_lt_of_hasDerivAt_pos (hode s) hderiv_pos ht₀_lt_s
  rw [hVs_eq] at hlt
  exact not_lt_of_gt (habove τ hτ) hlt

/-! ### Eliminating lemmas: what a committed single-cell intervention cannot do -/

/-- **A sub-threshold depolarization cannot flip a cell (constraint BM1).** A candidate commits
that a cell was left at `V_hyper + ΔV` at time `t₀` by a shift smaller than the gap to threshold
(`ΔV < V_thresh - V_hyper`; `ΔV` may be negative), that it then followed the autonomous
dynamics, and that at some later time `t₁` it sat at or above `V_thresh`. Under `BistableVmem`
those commitments are contradictory. -/
theorem subthreshold_flip_rules_out {V : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt V (S.drift (V t)) t)
    {t₀ t₁ ΔV : ℝ} (ht : t₀ ≤ t₁) (hstart : V t₀ = S.V_hyper + ΔV)
    (hsub : ΔV < S.V_thresh - S.V_hyper) (hflip : S.V_thresh ≤ V t₁) : False := by
  have hbelow : V t₁ < S.V_thresh :=
    S.no_autonomous_crossing_above hode ht (by rw [hstart]; linarith)
  linarith

/-- **A sub-threshold hyperpolarization cannot reset a cell (constraint BM2).** The mirror of
`subthreshold_flip_rules_out` for the stored state: a cell left at `V_depol - ΔV` by a shift
smaller than the gap to threshold (`ΔV < V_depol - V_thresh`) cannot later sit at or below
`V_thresh` under the autonomous dynamics. -/
theorem subthreshold_reset_rules_out {V : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt V (S.drift (V t)) t)
    {t₀ t₁ ΔV : ℝ} (ht : t₀ ≤ t₁) (hstart : V t₀ = S.V_depol - ΔV)
    (hsub : ΔV < S.V_depol - S.V_thresh) (hreset : V t₁ ≤ S.V_thresh) : False := by
  have habove : S.V_thresh < V t₁ :=
    S.no_autonomous_crossing_below hode ht (by rw [hstart]; linarith)
  linarith

end BistableVmem

/-! ### Gap-junction-coupled cell networks, tissue cutting, and multicellular memory retention -/

/-- A network of `n` non-excitable cells sharing bistable kinetics `cell` and coupled by
nonnegative pairwise gap-junction conductances `G i j ≥ 0` (nS). -/
structure GapJunctionNetwork (n : ℕ) where
  cell : BistableVmem
  G : Fin n → Fin n → ℝ
  hG : ∀ i j, 0 ≤ G i j

namespace GapJunctionNetwork

variable {n : ℕ} (N : GapJunctionNetwork n)

/-- Net gap-junctional current entering cell `i` from all coupled neighbors. -/
def gapCurrent (V : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, N.G i j * (V j - V i)

/-- Coupled tissue voltage drift `dV_i/dt = -I_ion(V_i) + ∑_j G_{ij} (V_j - V_i)`. -/
def networkDrift (V : Fin n → ℝ) (i : Fin n) : ℝ :=
  N.cell.drift (V i) + N.gapCurrent V i

/-- On any spatially uniform voltage profile, every gap-junctional current vanishes identically,
independent of the conductance matrix `G`. -/
lemma gapCurrent_uniform (v : ℝ) (i : Fin n) : N.gapCurrent (fun _ => v) i = 0 := by
  simp [gapCurrent]

/-- **Uniform depolarized memory equilibrium**: the uniform depolarized tissue state is an exact
equilibrium for every gap-junctional network topology. -/
theorem uniform_depol_equilibrium (i : Fin n) :
    N.networkDrift (fun _ => N.cell.V_depol) i = 0 := by
  rw [networkDrift, gapCurrent_uniform, add_zero]
  exact (N.cell.equilibrium_iff N.cell.V_depol).mpr (Or.inr (Or.inr rfl))

/-- **Uniform hyperpolarized memory equilibrium**: the uniform hyperpolarized tissue state is an
exact equilibrium for every gap-junctional network topology. -/
theorem uniform_hyper_equilibrium (i : Fin n) :
    N.networkDrift (fun _ => N.cell.V_hyper) i = 0 := by
  rw [networkDrift, gapCurrent_uniform, add_zero]
  exact (N.cell.equilibrium_iff N.cell.V_hyper).mpr (Or.inl rfl)

/-- Deleting any subset of intercellular gap-junction edges (e.g., partial pharmacological
blockade or an internal surgical incision) yields a valid `GapJunctionNetwork`. -/
def cutEdges (keep : Fin n → Fin n → Bool) : GapJunctionNetwork n where
  cell := N.cell
  G i j := if keep i j then N.G i j else 0
  hG i j := by
    split_ifs
    · exact N.hG i j
    · exact le_rfl

/-- Excising a tissue fragment of `m` cells embedded via `frag : Fin m → Fin n` yields a valid
`GapJunctionNetwork` on the fragment alone. -/
def fragment {m : ℕ} (frag : Fin m → Fin n) : GapJunctionNetwork m where
  cell := N.cell
  G a b := N.G (frag a) (frag b)
  hG a b := N.hG (frag a) (frag b)

/-- **Tissue-cutting invariance of stored bioelectric memory**: if a tissue holds a spatially
uniform depolarized memory state (`V_depol`), then excising any fragment `frag : Fin m → Fin n`
and deleting any subset of gap-junction edges `keep` preserves the depolarized state as an exact
equilibrium on the fragment. (Mathematical core of persistent two-headed planarian regeneration
under re-cutting, Oviedo et al. 2010 / Law & Levin 2015.) -/
theorem cut_fragment_preserves_depol_memory {m : ℕ} (frag : Fin m → Fin n)
    (keep : Fin m → Fin m → Bool) (a : Fin m) :
    ((N.fragment frag).cutEdges keep).networkDrift (fun _ => N.cell.V_depol) a = 0 :=
  ((N.fragment frag).cutEdges keep).uniform_depol_equilibrium a

/-- **Tissue-cutting invariance (hyperpolarized memory)**: cutting any fragment and deleting any
edges likewise preserves the uniform hyperpolarized equilibrium. -/
theorem cut_fragment_preserves_hyper_memory {m : ℕ} (frag : Fin m → Fin n)
    (keep : Fin m → Fin m → Bool) (a : Fin m) :
    ((N.fragment frag).cutEdges keep).networkDrift (fun _ => N.cell.V_hyper) a = 0 :=
  ((N.fragment frag).cutEdges keep).uniform_hyper_equilibrium a

/-- **Multicellular depolarized-basin invariance (discrete maximum principle)**: in any `n`-cell
gap-junction-coupled network (`G i j ≥ 0`), if every cell starts strictly above `V_thresh` at
`t₀` (even with spatially non-uniform voltages), then no cell can drop to or below `V_thresh` at
any later time `t₁ ≥ t₀`. -/
theorem network_depol_basin_invariant {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinit : ∀ i, N.cell.V_thresh < V t₀ i) :
    ∀ i, N.cell.V_thresh < V t₁ i := by
  intro i_target
  by_contra hle
  push Not at hle
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i_target, Finset.mem_univ _⟩
  set vMin := (Finset.univ : Finset (Fin n)).inf' hne (fun i => V t₀ i)
  have hvMin_gt : N.cell.V_thresh < vMin := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hinit i
  set M := (N.cell.V_thresh + min vMin N.cell.V_depol) / 2 with hMdef
  have hmin_gt : N.cell.V_thresh < min vMin N.cell.V_depol := lt_min hvMin_gt N.cell.h_hi
  have hM_gt_thresh : N.cell.V_thresh < M := by linarith
  have hM_lt_depol : M < N.cell.V_depol := by
    have : min vMin N.cell.V_depol ≤ N.cell.V_depol := min_le_right _ _
    linarith
  have hM_lt_init : ∀ i, M < V t₀ i := by
    intro i
    have h1 : min vMin N.cell.V_depol ≤ vMin := min_le_left _ _
    have h2 : vMin ≤ V t₀ i := Finset.inf'_le (fun j => V t₀ j) (Finset.mem_univ i)
    linarith
  have hcont : ∀ i, Continuous (fun τ => V τ i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hode t i).continuousAt
  set K : Set ℝ := Set.Icc t₀ t₁ ∩ ⋃ i : Fin n, (fun τ => V τ i) ⁻¹' Set.Iic M
  have hK_compact : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    exact isClosed_iUnion_of_finite fun i => isClosed_Iic.preimage (hcont i)
  have hK_ne : K.Nonempty :=
    ⟨t₁, ⟨⟨ht, le_rfl⟩, Set.mem_iUnion.mpr ⟨i_target, le_trans hle hM_gt_thresh.le⟩⟩⟩
  obtain ⟨s, hsK, hs_min⟩ := hK_compact.exists_isMinOn hK_ne continuousOn_id
  obtain ⟨i₀, hi₀_le⟩ := Set.mem_iUnion.mp hsK.2
  have ht₀_lt_s : t₀ < s := by
    rcases eq_or_lt_of_le hsK.1.1 with rfl | hlt
    · have hleM : V t₀ i₀ ≤ M := hi₀_le
      linarith [hM_lt_init i₀]
    · exact hlt
  have habove : ∀ τ ∈ Set.Ico t₀ s, ∀ j, M < V τ j := by
    intro τ hτ j
    by_contra hleM; push Not at hleM
    have hτK : τ ∈ K := ⟨⟨hτ.1, hτ.2.le.trans hsK.1.2⟩, Set.mem_iUnion.mpr ⟨j, hleM⟩⟩
    exact not_le_of_gt hτ.2 (hs_min hτK)
  have hVs_ge : ∀ j, M ≤ V s j := by
    intro j
    have htend : Tendsto (fun τ => V τ j) (𝓝[<] s) (𝓝 (V s j)) :=
      (hcont j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ τ in 𝓝[<] s, M ≤ V τ j := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_s] with τ hτ
      exact (habove τ ⟨hτ.1.le, hτ.2⟩ j).le
    exact ge_of_tendsto htend hev
  have hVs_eq : V s i₀ = M := le_antisymm hi₀_le (hVs_ge i₀)
  have hgap_nonneg : 0 ≤ N.gapCurrent (V s) i₀ := by
    unfold gapCurrent
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (N.hG i₀ j) (by linarith [hVs_ge j, hVs_eq])
  have hcell_pos : 0 < N.cell.drift (V s i₀) := by
    rw [hVs_eq]
    exact N.cell.drift_pos_of_between_thresh_depol hM_gt_thresh hM_lt_depol
  have hderiv_pos : 0 < N.networkDrift (V s) i₀ := by
    unfold networkDrift; linarith
  obtain ⟨τ, hτ, hlt⟩ :=
    BistableVmem.exists_lt_lt_of_hasDerivAt_pos (hode s i₀) hderiv_pos ht₀_lt_s
  rw [hVs_eq] at hlt
  exact not_lt_of_gt (habove τ hτ i₀) hlt

/-- **Multicellular hyperpolarized-basin invariance (discrete maximum principle)**: in any
`n`-cell gap-junction-coupled network (`G i j ≥ 0`), if every cell starts strictly below
`V_thresh` at `t₀`, then no cell can reach or cross `V_thresh` at any later time `t₁ ≥ t₀`. -/
theorem network_hyper_basin_invariant {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinit : ∀ i, V t₀ i < N.cell.V_thresh) :
    ∀ i, V t₁ i < N.cell.V_thresh := by
  intro i_target
  by_contra hge
  push Not at hge
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i_target, Finset.mem_univ _⟩
  set vMax := (Finset.univ : Finset (Fin n)).sup' hne (fun i => V t₀ i)
  have hvMax_lt : vMax < N.cell.V_thresh := by
    rw [Finset.sup'_lt_iff]; intro i _; exact hinit i
  set M := (max vMax N.cell.V_hyper + N.cell.V_thresh) / 2 with hMdef
  have hmax_lt : max vMax N.cell.V_hyper < N.cell.V_thresh := max_lt hvMax_lt N.cell.h_lo
  have hM_lt_thresh : M < N.cell.V_thresh := by linarith
  have hM_gt_hyper : N.cell.V_hyper < M := by
    have : N.cell.V_hyper ≤ max vMax N.cell.V_hyper := le_max_right _ _
    linarith
  have hM_gt_init : ∀ i, V t₀ i < M := by
    intro i
    have h1 : vMax ≤ max vMax N.cell.V_hyper := le_max_left _ _
    have h2 : V t₀ i ≤ vMax := Finset.le_sup' (fun j => V t₀ j) (Finset.mem_univ i)
    linarith
  have hcont : ∀ i, Continuous (fun τ => V τ i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hode t i).continuousAt
  set K : Set ℝ := Set.Icc t₀ t₁ ∩ ⋃ i : Fin n, (fun τ => V τ i) ⁻¹' Set.Ici M
  have hK_compact : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    exact isClosed_iUnion_of_finite fun i => isClosed_Ici.preimage (hcont i)
  have hK_ne : K.Nonempty :=
    ⟨t₁, ⟨⟨ht, le_rfl⟩, Set.mem_iUnion.mpr ⟨i_target, le_trans hM_lt_thresh.le hge⟩⟩⟩
  obtain ⟨s, hsK, hs_min⟩ := hK_compact.exists_isMinOn hK_ne continuousOn_id
  obtain ⟨i₀, hi₀_ge⟩ := Set.mem_iUnion.mp hsK.2
  have ht₀_lt_s : t₀ < s := by
    rcases eq_or_lt_of_le hsK.1.1 with rfl | hlt
    · have hgeM : M ≤ V t₀ i₀ := hi₀_ge
      linarith [hM_gt_init i₀]
    · exact hlt
  have hbelow : ∀ τ ∈ Set.Ico t₀ s, ∀ j, V τ j < M := by
    intro τ hτ j
    by_contra hgeM; push Not at hgeM
    have hτK : τ ∈ K := ⟨⟨hτ.1, hτ.2.le.trans hsK.1.2⟩, Set.mem_iUnion.mpr ⟨j, hgeM⟩⟩
    exact not_le_of_gt hτ.2 (hs_min hτK)
  have hVs_le : ∀ j, V s j ≤ M := by
    intro j
    have htend : Tendsto (fun τ => V τ j) (𝓝[<] s) (𝓝 (V s j)) :=
      (hcont j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ τ in 𝓝[<] s, V τ j ≤ M := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_s] with τ hτ
      exact (hbelow τ ⟨hτ.1.le, hτ.2⟩ j).le
    exact le_of_tendsto htend hev
  have hVs_eq : V s i₀ = M := le_antisymm (hVs_le i₀) hi₀_ge
  have hgap_nonpos : N.gapCurrent (V s) i₀ ≤ 0 := by
    unfold gapCurrent
    apply Finset.sum_nonpos
    intro j _
    exact mul_nonpos_of_nonneg_of_nonpos (N.hG i₀ j) (by linarith [hVs_le j, hVs_eq])
  have hcell_neg : N.cell.drift (V s i₀) < 0 := by
    rw [hVs_eq]
    exact N.cell.drift_neg_of_between_hyper_thresh hM_gt_hyper hM_lt_thresh
  have hderiv_neg : N.networkDrift (V s) i₀ < 0 := by
    unfold networkDrift; linarith
  obtain ⟨τ, hτ, hgt⟩ :=
    BistableVmem.exists_lt_gt_of_hasDerivAt_neg (hode s i₀) hderiv_neg ht₀_lt_s
  rw [hVs_eq] at hgt
  exact not_lt_of_gt (hbelow τ hτ i₀) hgt

/-- **Cutting or blocking gap junctions cannot move a cell out of a tissue-wide basin
(constraint BM3).** Take any excised fragment `frag` of the tissue with any subset `keep` of its
gap junctions left open (a cut, a partial or a total blockade), and let it follow the coupled
dynamics. A candidate commits either that every cell of the fragment started strictly above
`V_thresh` and some cell `a` is later at or below it, or that every cell started strictly below
`V_thresh` and some cell `a` is later at or above it. Under `GapJunctionNetwork` both
commitments are contradictory. The premise is about every cell of the fragment: a fragment with
cells on both sides of `V_thresh` is not covered. -/
theorem cut_basin_exit_rules_out {m : ℕ} (frag : Fin m → Fin n) (keep : Fin m → Fin m → Bool)
    {V : ℝ → Fin m → ℝ}
    (hode : ∀ t a, HasDerivAt (fun τ => V τ a)
      (((N.fragment frag).cutEdges keep).networkDrift (V t) a) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (a : Fin m)
    (hexit : ((∀ b, N.cell.V_thresh < V t₀ b) ∧ V t₁ a ≤ N.cell.V_thresh) ∨
      ((∀ b, V t₀ b < N.cell.V_thresh) ∧ N.cell.V_thresh ≤ V t₁ a)) : False := by
  rcases hexit with ⟨hinit, hle⟩ | ⟨hinit, hge⟩
  · have hstay : N.cell.V_thresh < V t₁ a :=
      ((N.fragment frag).cutEdges keep).network_depol_basin_invariant hode ht hinit a
    exact absurd hstay (not_lt.mpr hle)
  · have hstay : V t₁ a < N.cell.V_thresh :=
      ((N.fragment frag).cutEdges keep).network_hyper_basin_invariant hode ht hinit a
    exact absurd hstay (not_lt.mpr hge)

end GapJunctionNetwork

/-! ### Headline combined law and physiological non-vacuity witness -/

/-- **Bioelectric bistable memory law**: for any `BistableVmem` system `S` and any `n`-cell
gap-junction-coupled tissue `N` with cell kinetics `S`, (1) `V_hyper` and `V_depol` are linearly
stable (`I' > 0`) while `V_thresh` is linearly unstable (`I' < 0`), (2) every autonomous
single-cell trajectory is strictly prevented from crossing `V_thresh` in either direction, and
(3) both uniform memory states remain exact equilibria on every excised tissue fragment and under
every gap-junction edge cut. -/
theorem bistable_memory_law (S : BistableVmem) :
    (0 < S.ionicSlope S.V_hyper ∧ S.ionicSlope S.V_thresh < 0 ∧ 0 < S.ionicSlope S.V_depol)
    ∧ (∀ {V : ℝ → ℝ}, (∀ t, HasDerivAt V (S.drift (V t)) t) →
        ∀ {t₀ t₁ : ℝ}, t₀ ≤ t₁ →
          (V t₀ < S.V_thresh → V t₁ < S.V_thresh) ∧
          (S.V_thresh < V t₀ → S.V_thresh < V t₁))
    ∧ (∀ {n m : ℕ} (N : GapJunctionNetwork n), N.cell = S →
        ∀ (frag : Fin m → Fin n) (keep : Fin m → Fin m → Bool) (a : Fin m),
          ((N.fragment frag).cutEdges keep).networkDrift (fun _ => S.V_depol) a = 0 ∧
          ((N.fragment frag).cutEdges keep).networkDrift (fun _ => S.V_hyper) a = 0) := by
  refine ⟨⟨S.ionicSlope_hyper_pos, S.ionicSlope_thresh_neg, S.ionicSlope_depol_pos⟩, ?_, ?_⟩
  · intro V hode t₀ t₁ ht
    exact ⟨S.no_autonomous_crossing_above hode ht, S.no_autonomous_crossing_below hode ht⟩
  · intro n m N hcell frag keep a
    subst hcell
    exact ⟨N.cut_fragment_preserves_depol_memory frag keep a,
      N.cut_fragment_preserves_hyper_memory frag keep a⟩

/-- Concrete physiological non-excitable cell bistability instance
(`V_hyper = -65 mV`, `V_thresh = -42 mV`, `V_depol = -20 mV`, `g = 1 nS/mV²`). -/
def physiological : BistableVmem where
  V_hyper := -65
  V_thresh := -42
  V_depol := -20
  g := 1
  h_lo := by norm_num
  h_hi := by norm_num
  hg := by norm_num

/-- Non-vacuity witness for `BistableVmem`: realistic somatic resting potentials satisfy all
hypotheses of `BistableVmem`. -/
theorem bistableVmem_nonvacuous : Nonempty BistableVmem := ⟨physiological⟩

/-- Concrete physiological switching threshold check: a `+25 mV` depolarization from `-65 mV`
(to `-40 mV > -42 mV`) crosses threshold and produces positive drift toward `-20 mV`, whereas a
`+10 mV` perturbation (to `-55 mV < -42 mV`) decays back toward `-65 mV`. -/
theorem physiological_switching_example :
    physiological.drift (physiological.V_hyper + 10) < 0 ∧
    0 < physiological.drift (physiological.V_hyper + 25) := by
  constructor
  · exact physiological.subthreshold_returns_to_hyper (by norm_num) (by simp [physiological]; norm_num)
  · exact physiological.suprathreshold_switches_to_depol (by simp [physiological]; norm_num)
      (by simp [physiological]; norm_num)

end BioelectricMemory
end Delphi
