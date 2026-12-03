/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
/-
# Leaky Integrate-and-Fire (LIF) spiking neuron: admissible states, refractory ceiling, and spike-train information capacity

Formalizes the dynamical possible-state space and information-theoretic ceilings of the canonical
leaky integrate-and-fire (LIF) spiking neuron, extending the NeuroEval evaluation framework
(doi:10.5281/zenodo.20690622) with machine-checked domain state constraints:

* Brunel, N. & van Rossum, M. C. W. (2007). Lapicque's 1907 paper: from frogs to integrate-and-fire.
  *Biol. Cybern.* 97:337–339. doi:10.1007/s00422-007-0190-0.
* Abbott, L. F. (1999). Lapicque's introduction of the integrate-and-fire model neuron (1907).
  *Brain Res. Bull.* 50(5–6):303–304. doi:10.1016/S0361-9230(99)00161-6.
* Brunel, N. (2000). Dynamics of sparsely connected networks of excitatory and inhibitory spiking
  neurons. *J. Comput. Neurosci.* 8:183–208. doi:10.1023/A:1008925309027.
* Potjans, T. C. & Diesmann, M. (2014). The cell-type specific cortical microcircuit: relating
  structure and activity in a full-scale spiking network model. *Cereb. Cortex* 24(3):785–806.
  doi:10.1093/cercor/bhs358.
* Strong, S. P., Koberle, R., de Ruyter van Steveninck, R. R. & Bialek, W. (1998). Entropy and
  information in neural spike trains. *Phys. Rev. Lett.* 80(1):197–200.
  doi:10.1103/PhysRevLett.80.197.
* Shannon, C. E. (1948). A mathematical theory of communication. *Bell Syst. Tech. J.*
  27(3):379–423. doi:10.1002/j.1538-7305.1948.tb01338.x.

## Units and scope

* Membrane potentials `E_L`, `V_reset`, `V_th` are real-valued voltages in `mV`, with
  `E_L < V_th` and `V_reset < V_th` (e.g., `E_L = -70 mV`, `V_reset = -65 mV`, `V_th = -50 mV`,
  matching standard cortical pyramidal LIF parameters as in Potjans & Diesmann 2014).
* Leak conductance `g_L > 0` has units `nS`; membrane capacitance `C_m > 0` has units `pF`;
  the membrane time constant `τ_m = C_m / g_L` has units `ms` (since `pF / nS = ms`).
* Input current `I` has units `pA` (`nS · mV = pA`); rheobase current is
  `I_rh = g_L * (V_th - E_L)` in `pA`.
* Absolute refractory period `tau_ref > 0` has units `ms`; the refractory firing-rate ceiling
  is `r_max = 1 / tau_ref` in `spikes / ms` (`kHz`).
* Bin width `Δt > 0` has units `ms`; binary entropy `binaryEntropy p` is in `bits / bin`, and
  information rate `R_info` is in `bits / ms` (`kbits / s`).
* Scope: deterministic subthreshold RC membrane ODE `C_m * dV/dt = -g_L * (V - E_L) + I(t)` with
  hard voltage threshold `V_th`, instantaneous reset to `V_reset`, absolute refractory clamp
  `tau_ref`, and discrete-time binary spike-train binning at resolution `Δt`.

## What is proved here, and from what

All biophysical premises are carried as explicit fields of the structure `LIFNeuron` (never
`axiom`). From `LIFNeuron` (`E_L < V_th`, `V_reset < V_th`, `0 < g_L`, `0 < C_m`, `0 < tau_ref`),
we define the admissible neuron phase space (`NeuronPhase`, `AdmissibleState`, `RefractorySpikeTrain`)
and prove:

1. **Subthreshold state-space invariance & rheobase barrier** (`subthreshold_exp_bound`,
   `subthreshold_trapping`, `subthreshold_spike_rules_out`): via the integrating factor
   `u(t) = exp((t - t₀)/τ_m) * (V(t) - V_th)`, any differentiable solution `V : ℝ → ℝ` to the
   time-varying LIF ODE `V'(t) = drift (I t) (V t)` with `∀ t ∈ [t₀, t₁], I t ≤ I_rh` that starts
   in the admissible subthreshold state `V t₀ < V_th` satisfies the exact exponential barrier
   `V t₁ - V_th ≤ (V t₀ - V_th) * exp(-(t₁ - t₀)/τ_m) < 0` and cannot reach threshold (`NE1`).
2. **Exact suprathreshold f–I curve & refractory firing-rate ceiling** (`isi_gt_tau_ref`,
   `firingRate_pos`, `firingRate_lt_rmax`, `firingRate_strictMono`, `refractory_spike_count_le`,
   `refractory_rate_rules_out`): for any constant suprathreshold current `I > I_rh`, the first-passage
   interspike interval `T_ISI(I) = τ_ref + τ_m * ln((V_∞(I) - V_reset)/(V_∞(I) - V_th))` strictly
   exceeds `τ_ref`, so the steady-state firing rate `f(I) = 1 / T_ISI(I)` is strictly increasing and
   strictly bounded below `1 / τ_ref`; moreover, any admissible finite spike train of `k` spikes
   whose refractory intervals fit inside `[t₀, t₀ + T]` satisfies `k / T ≤ 1 / τ_ref` (`NE2`).
3. **Binned spike-train entropy & information-rate ceiling** (`binaryEntropy_nonneg`,
   `binaryEntropy_le_one`, `binaryEntropy_le_rieke_bound`, `binaryEntropy_mono_on_half`,
   `refractory_entropy_rate_le`, `spike_capacity_rules_out`): for any binary binned spike train of
   width `Δt > 0` and firing probability `p = r * Δt ∈ (0, 1)`, the per-bin Shannon entropy
   satisfies `0 ≤ h₂(p) ≤ 1` bit/bin and obeys the Rieke–Strong per-spike ceiling
   `h₂(r * Δt) / Δt ≤ r * log₂(e / (r * Δt))` bits/ms (`NE3`); when `Δt ≤ τ_ref / 2` and
   `r ≤ 1 / τ_ref`, monotonicity of `h₂` on `[0, 1/2]` tightens the ceiling to
   `h₂(r * Δt) / Δt ≤ h₂(Δt / τ_ref) / Δt ≤ 1 / Δt`.
4. **Non-vacuity** (`physiological`, `lifNeuron_nonvacuous`): witnessed by realistic cortical
   pyramidal parameters `E_L = -70 mV`, `V_reset = -65 mV`, `V_th = -50 mV`, `g_L = 10 nS`,
   `C_m = 200 pF` (`τ_m = 20 ms`, `I_rh = 200 pA`), `tau_ref = 2 ms` (`r_max = 0.5 kHz = 500 Hz`).

## What is not proved here

* **Nothing about real cortical or invertebrate neurons**: whether a biological neuron obeys linear
  leak dynamics with a fixed voltage threshold `V_th`, instantaneous reset, and constant absolute
  refractory period (as opposed to Hodgkin–Huxley conductance kinetics, adaptive thresholds,
  dendritic compartments, or synaptic/channel noise) is an empirical question outside this file.
* **No stochastic diffusion or Poisson firing statistics**: subthreshold trapping assumes
  deterministic input `I(t) ≤ I_rh`; noise-driven subthreshold threshold crossings (fluctuation-driven
  regimes) violate that hypothesis by design.
* **No temporal-correlation entropy reduction**: `h₂(r * Δt) / Δt` is the single-bin marginal
  upper bound (independence ceiling); multi-bin interspike correlations can only lower true
  entropy rate further and are not tightened here beyond the refractory rate cap.

No `sorry`, no additional axioms: only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open Set Filter Topology

namespace Delphi
namespace LeakyIntegrateFire

/-- Named biophysical hypothesis for a leaky integrate-and-fire (LIF) spiking neuron:
leak reversal potential `E_L` (mV), post-spike reset potential `V_reset` (mV), firing threshold
`V_th` (mV), leak conductance `g_L` (nS), membrane capacitance `C_m` (pF), and absolute refractory
period `tau_ref` (ms). -/
structure LIFNeuron where
  E_L : ℝ
  V_reset : ℝ
  V_th : ℝ
  g_L : ℝ
  C_m : ℝ
  tau_ref : ℝ
  h_leak : E_L < V_th
  h_reset : V_reset < V_th
  h_gL : 0 < g_L
  h_Cm : 0 < C_m
  h_ref : 0 < tau_ref

/-- Discrete dynamical phase of a hybrid LIF neuron: either integrating subthreshold at membrane
potential `V` or clamped in its absolute refractory period with remaining time `rem`. -/
inductive NeuronPhase where
  | subthreshold (V : ℝ)
  | refractory (rem : ℝ)

namespace LIFNeuron

variable (N : LIFNeuron)

/-- Possible-state predicate characterizing the admissible hybrid phase space of a `LIFNeuron`:
subthreshold potentials stay strictly below `V_th`, and refractory clocks lie in `(0, tau_ref]`. -/
def AdmissibleState : NeuronPhase → Prop
  | NeuronPhase.subthreshold V => V < N.V_th
  | NeuronPhase.refractory rem => 0 < rem ∧ rem ≤ N.tau_ref

/-- Membrane time constant `τ_m = C_m / g_L` (ms). -/
noncomputable def tau_m : ℝ := N.C_m / N.g_L

/-- Rheobase current `I_rh = g_L * (V_th - E_L)` (pA): the minimum constant depolarizing current
whose asymptotic voltage reaches threshold `V_th`. -/
def I_rh : ℝ := N.g_L * (N.V_th - N.E_L)

/-- Subthreshold membrane potential drift `dV/dt = (-g_L * (V - E_L) + I) / C_m` (mV/ms). -/
noncomputable def drift (I V : ℝ) : ℝ := (-N.g_L * (V - N.E_L) + I) / N.C_m

/-- Asymptotic steady-state membrane potential `V_∞(I) = E_L + I / g_L` (mV) under constant
input current `I` (pA). -/
noncomputable def V_inf (I : ℝ) : ℝ := N.E_L + I / N.g_L

/-- Absolute refractory firing-rate ceiling `r_max = 1 / tau_ref` (spikes/ms = kHz). -/
noncomputable def r_max : ℝ := 1 / N.tau_ref

theorem tau_m_pos : 0 < N.tau_m := div_pos N.h_Cm N.h_gL

theorem I_rh_pos : 0 < N.I_rh := mul_pos N.h_gL (sub_pos.mpr N.h_leak)

theorem r_max_pos : 0 < N.r_max := div_pos one_pos N.h_ref

theorem rest_admissible : N.AdmissibleState (NeuronPhase.subthreshold N.E_L) := N.h_leak

theorem reset_admissible : N.AdmissibleState (NeuronPhase.subthreshold N.V_reset) := N.h_reset

theorem fullRefractory_admissible : N.AdmissibleState (NeuronPhase.refractory N.tau_ref) :=
  ⟨N.h_ref, le_rfl⟩

/-- Exact algebraic decomposition of the LIF drift relative to threshold `V_th` and rheobase
`I_rh`: `drift I V = -(V - V_th) / τ_m + (I - I_rh) / C_m`. -/
theorem drift_eq_rel_thresh (I V : ℝ) :
    N.drift I V = -(V - N.V_th) / N.tau_m + (I - N.I_rh) / N.C_m := by
  have hg : N.g_L ≠ 0 := ne_of_gt N.h_gL
  have hC : N.C_m ≠ 0 := ne_of_gt N.h_Cm
  simp only [drift, tau_m, I_rh]
  field_simp [hg, hC]
  ring

theorem drift_eq_zero_iff (I V : ℝ) : N.drift I V = 0 ↔ V = N.V_inf I := by
  have hg : N.g_L ≠ 0 := ne_of_gt N.h_gL
  have hC : N.C_m ≠ 0 := ne_of_gt N.h_Cm
  simp only [drift, V_inf]
  constructor
  · intro h
    have hnum : -N.g_L * (V - N.E_L) + I = 0 := (div_eq_zero_iff.mp h).resolve_right hC
    field_simp [hg]
    linarith
  · intro h
    rw [h]
    field_simp [hg, hC]
    ring

theorem V_inf_gt_thresh_iff (I : ℝ) : N.V_th < N.V_inf I ↔ N.I_rh < I := by
  have hg : 0 < N.g_L := N.h_gL
  simp only [V_inf, I_rh]
  constructor
  · intro h
    have h1 : N.V_th - N.E_L < I / N.g_L := by linarith
    have h2 := (lt_div_iff₀ hg).mp h1
    linarith
  · intro h
    have h1 : N.V_th - N.E_L < I / N.g_L := (lt_div_iff₀ hg).mpr (by linarith)
    linarith

theorem V_inf_le_thresh_iff (I : ℝ) : N.V_inf I ≤ N.V_th ↔ I ≤ N.I_rh := by
  rw [← not_lt, ← not_lt, N.V_inf_gt_thresh_iff]

/-! ### Part 1: Subthreshold state-space trapping and rheobase barrier -/

/-- **Exact exponential barrier under sub-rheobase time-varying input.**
If `V : ℝ → ℝ` obeys the LIF ODE `V'(t) = drift (I t) (V t)` on `[t₀, t₁]` with time-varying
input `I t ≤ I_rh` throughout `[t₀, t₁]`, then the integrating factor
`u(t) = exp((t - t₀) / τ_m) * (V t - V_th)` is nonincreasing on `[t₀, t₁]`, yielding
`V t₁ - V_th ≤ (V t₀ - V_th) * exp(-(t₁ - t₀) / τ_m)`. -/
theorem subthreshold_exp_bound {V I : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt V (N.drift (I t) (V t)) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hI : ∀ t ∈ Icc t₀ t₁, I t ≤ N.I_rh) :
    V t₁ - N.V_th ≤ (V t₀ - N.V_th) * Real.exp (-(t₁ - t₀) / N.tau_m) := by
  set u : ℝ → ℝ := fun t => Real.exp ((t - t₀) / N.tau_m) * (V t - N.V_th)
  have htau_ne : N.tau_m ≠ 0 := ne_of_gt N.tau_m_pos
  have hu_deriv : ∀ t, HasDerivAt u
      (Real.exp ((t - t₀) / N.tau_m) * ((I t - N.I_rh) / N.C_m)) t := by
    intro t
    have hlin : HasDerivAt (fun s => (s - t₀) / N.tau_m) (1 / N.tau_m) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).div_const N.tau_m
    have hexp : HasDerivAt (fun s => Real.exp ((s - t₀) / N.tau_m))
        (Real.exp ((t - t₀) / N.tau_m) * (1 / N.tau_m)) t :=
      hlin.exp
    have hV : HasDerivAt (fun s => V s - N.V_th) (N.drift (I t) (V t)) t :=
      (hode t).sub_const N.V_th
    have hmul := hexp.mul hV
    convert hmul using 1
    rw [N.drift_eq_rel_thresh]
    ring
  have hu_cont : ContinuousOn u (Icc t₀ t₁) :=
    fun t _ => (hu_deriv t).continuousAt.continuousWithinAt
  have hu_diff : DifferentiableOn ℝ u (interior (Icc t₀ t₁)) :=
    fun t _ => (hu_deriv t).differentiableAt.differentiableWithinAt
  have hu_nonpos : ∀ t ∈ interior (Icc t₀ t₁), deriv u t ≤ 0 := by
    intro t ht_int
    have ht_icc : t ∈ Icc t₀ t₁ := interior_subset ht_int
    rw [(hu_deriv t).deriv]
    have hexp_pos : 0 < Real.exp ((t - t₀) / N.tau_m) := Real.exp_pos _
    have hnum_nonpos : (I t - N.I_rh) / N.C_m ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hI t ht_icc)) (le_of_lt N.h_Cm)
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hexp_pos) hnum_nonpos
  have hanti : AntitoneOn u (Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hu_cont hu_diff hu_nonpos
  have hu_le : u t₁ ≤ u t₀ := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hu0 : u t₀ = V t₀ - N.V_th := by
    simp [u]
  rw [hu0] at hu_le
  have hpos : 0 < Real.exp ((t₁ - t₀) / N.tau_m) := Real.exp_pos _
  have hmul_le :
      Real.exp (-(t₁ - t₀) / N.tau_m) * (Real.exp ((t₁ - t₀) / N.tau_m) * (V t₁ - N.V_th))
        ≤ Real.exp (-(t₁ - t₀) / N.tau_m) * (V t₀ - N.V_th) :=
    mul_le_mul_of_nonneg_left hu_le (le_of_lt (Real.exp_pos _))
  have hcancel : Real.exp (-(t₁ - t₀) / N.tau_m) * Real.exp ((t₁ - t₀) / N.tau_m) = 1 := by
    rw [← Real.exp_add]
    have hsum : -(t₁ - t₀) / N.tau_m + (t₁ - t₀) / N.tau_m = 0 := by ring
    rw [hsum, Real.exp_zero]
  have hlhs :
      Real.exp (-(t₁ - t₀) / N.tau_m) * (Real.exp ((t₁ - t₀) / N.tau_m) * (V t₁ - N.V_th))
        = V t₁ - N.V_th := by
    rw [← mul_assoc, hcancel, one_mul]
  rw [hlhs] at hmul_le
  linarith [mul_comm (Real.exp (-(t₁ - t₀) / N.tau_m)) (V t₀ - N.V_th)]

/-- **Subthreshold trapping theorem.** Any differentiable LIF trajectory starting strictly below
threshold (`AdmissibleState (subthreshold (V t₀))`) under time-varying input bounded by rheobase
(`I t ≤ I_rh`) remains strictly below threshold for all `t₁ ≥ t₀`. -/
theorem subthreshold_trapping {V I : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt V (N.drift (I t) (V t)) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hinit : N.AdmissibleState (NeuronPhase.subthreshold (V t₀)))
    (hI : ∀ t ∈ Icc t₀ t₁, I t ≤ N.I_rh) :
    N.AdmissibleState (NeuronPhase.subthreshold (V t₁)) := by
  have hbound := N.subthreshold_exp_bound hode ht hI
  have hneg : (V t₀ - N.V_th) * Real.exp (-(t₁ - t₀) / N.tau_m) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hinit) (Real.exp_pos _)
  have : V t₁ - N.V_th < 0 := lt_of_le_of_lt hbound hneg
  exact sub_neg.mp this

/-- **A sub-rheobase input cannot trigger a deterministic LIF spike (constraint NE1).**
A candidate commits that a LIF neuron starts strictly below `V_th`, receives input `I t ≤ I_rh`
on `[t₀, t₁]`, obeys the LIF subthreshold ODE, and reaches or exceeds `V_th` at `t₁ ≥ t₀`.
Under `LIFNeuron` those commitments are contradictory. -/
theorem subthreshold_spike_rules_out {V I : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt V (N.drift (I t) (V t)) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hinit : V t₀ < N.V_th)
    (hI : ∀ t ∈ Icc t₀ t₁, I t ≤ N.I_rh)
    (hspike : N.V_th ≤ V t₁) : False := by
  have hstay : V t₁ < N.V_th := N.subthreshold_trapping hode ht hinit hI
  linarith

/-! ### Part 2: Suprathreshold f–I curve, refractory spike-train state space, and rate ceiling -/

/-- Constant-current first-passage interspike interval (ms) for a LIF neuron starting from
`V_reset` after an absolute refractory period `tau_ref`:
`T_ISI(I) = tau_ref + tau_m * ln((V_∞(I) - V_reset) / (V_∞(I) - V_th))`. -/
noncomputable def isi (I : ℝ) : ℝ :=
  N.tau_ref + N.tau_m * Real.log ((N.V_inf I - N.V_reset) / (N.V_inf I - N.V_th))

/-- Steady-state constant-current firing rate `f(I) = 1 / T_ISI(I)` (spikes/ms = kHz). -/
noncomputable def firingRate (I : ℝ) : ℝ := 1 / N.isi I

/-- For any suprathreshold constant current `I > I_rh`, the charging time is strictly positive,
so the interspike interval strictly exceeds `tau_ref`. -/
theorem isi_gt_tau_ref {I : ℝ} (hI : N.I_rh < I) : N.tau_ref < N.isi I := by
  have hV : N.V_th < N.V_inf I := (N.V_inf_gt_thresh_iff I).mpr hI
  have hden : 0 < N.V_inf I - N.V_th := sub_pos.mpr hV
  have hgt1 : 1 < (N.V_inf I - N.V_reset) / (N.V_inf I - N.V_th) := by
    rw [one_lt_div hden]
    linarith [N.h_reset]
  have hlog : 0 < Real.log ((N.V_inf I - N.V_reset) / (N.V_inf I - N.V_th)) :=
    Real.log_pos hgt1
  have hmul : 0 < N.tau_m * Real.log ((N.V_inf I - N.V_reset) / (N.V_inf I - N.V_th)) :=
    mul_pos N.tau_m_pos hlog
  simp only [isi]
  linarith

theorem isi_pos {I : ℝ} (hI : N.I_rh < I) : 0 < N.isi I :=
  lt_trans N.h_ref (N.isi_gt_tau_ref hI)

theorem firingRate_pos {I : ℝ} (hI : N.I_rh < I) : 0 < N.firingRate I :=
  div_pos one_pos (N.isi_pos hI)

/-- **Strict refractory rate ceiling on the deterministic LIF f–I curve.**
For every suprathreshold constant current `I > I_rh`, `firingRate I < 1 / tau_ref = r_max`. -/
theorem firingRate_lt_rmax {I : ℝ} (hI : N.I_rh < I) : N.firingRate I < N.r_max := by
  simp only [firingRate, r_max]
  exact one_div_lt_one_div_of_lt N.h_ref (N.isi_gt_tau_ref hI)

/-- **Strict monotonicity of the suprathreshold LIF f–I curve.**
Higher suprathreshold current strictly decreases the interspike interval and strictly increases
the steady-state firing rate. -/
theorem firingRate_strictMono {I₁ I₂ : ℝ} (hI₁ : N.I_rh < I₁) (h12 : I₁ < I₂) :
    N.firingRate I₁ < N.firingRate I₂ := by
  have hI₂ : N.I_rh < I₂ := lt_trans hI₁ h12
  have hV₁ : N.V_th < N.V_inf I₁ := (N.V_inf_gt_thresh_iff I₁).mpr hI₁
  have hV₂ : N.V_th < N.V_inf I₂ := (N.V_inf_gt_thresh_iff I₂).mpr hI₂
  have hV12 : N.V_inf I₁ < N.V_inf I₂ := by
    simp only [V_inf]
    have := div_lt_div_of_pos_right h12 N.h_gL
    linarith
  have hd1 : 0 < N.V_inf I₁ - N.V_th := sub_pos.mpr hV₁
  have hd2 : 0 < N.V_inf I₂ - N.V_th := sub_pos.mpr hV₂
  have hratio_lt :
      (N.V_inf I₂ - N.V_reset) / (N.V_inf I₂ - N.V_th)
        < (N.V_inf I₁ - N.V_reset) / (N.V_inf I₁ - N.V_th) := by
    rw [div_lt_div_iff₀ hd2 hd1]
    have hgap : 0 < N.V_th - N.V_reset := sub_pos.mpr N.h_reset
    nlinarith
  have hratio_pos : 0 < (N.V_inf I₂ - N.V_reset) / (N.V_inf I₂ - N.V_th) :=
    div_pos (by linarith [N.h_reset]) hd2
  have hlog_lt :
      Real.log ((N.V_inf I₂ - N.V_reset) / (N.V_inf I₂ - N.V_th))
        < Real.log ((N.V_inf I₁ - N.V_reset) / (N.V_inf I₁ - N.V_th)) :=
    Real.log_lt_log hratio_pos hratio_lt
  have hisi_lt : N.isi I₂ < N.isi I₁ := by
    simp only [isi]
    have := mul_lt_mul_of_pos_left hlog_lt N.tau_m_pos
    linarith
  simp only [firingRate]
  exact one_div_lt_one_div_of_lt (N.isi_pos hI₂) hisi_lt

/-- **Admissible finite spike train on `[t₀, t₀ + T]` under absolute refractoriness.**
Every spike `s i` occurs at or after `t₀`, consecutive spikes are separated by at least
`N.tau_ref`, and each spike's refractory window `[s i, s i + N.tau_ref]` fits inside `[t₀, t₀ + T]`. -/
structure RefractorySpikeTrain (k : ℕ) (t₀ T : ℝ) where
  spike : Fin k → ℝ
  h_start : ∀ i : Fin k, t₀ ≤ spike i
  h_end : ∀ i : Fin k, spike i + N.tau_ref ≤ t₀ + T
  h_sep : ∀ (i : Fin k) (j : Fin k), i.val + 1 = j.val → spike i + N.tau_ref ≤ spike j

/-- Induction lower bound on the `i`-th spike time in a `RefractorySpikeTrain`. -/
theorem refractory_spike_time_ge {k : ℕ} {t₀ T : ℝ}
    (tr : N.RefractorySpikeTrain k t₀ T) :
    ∀ i : Fin k, t₀ + (i.val : ℝ) * N.tau_ref ≤ tr.spike i := by
  intro ⟨n, hn⟩
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact tr.h_start ⟨0, hn⟩
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt hn
    have hprev := ih hm
    have hstep := tr.h_sep ⟨m, hm⟩ ⟨m + 1, hn⟩ rfl
    push_cast
    linarith

/-- **Refractory spike-count bound.** Any admissible `RefractorySpikeTrain` of `k` spikes on a
window of duration `T > 0` satisfies `k * tau_ref ≤ T`, hence observed firing rate
`(k : ℝ) / T ≤ 1 / tau_ref = r_max`. -/
theorem refractory_spike_count_le {k : ℕ} {t₀ T : ℝ} (hT : 0 < T)
    (tr : N.RefractorySpikeTrain k t₀ T) :
    (k : ℝ) / T ≤ N.r_max := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_div]
    exact le_of_lt N.r_max_pos
  | succ m =>
    have hlast_ge := N.refractory_spike_time_ge tr ⟨m, Nat.lt_succ_self m⟩
    have hlast_le := tr.h_end ⟨m, Nat.lt_succ_self m⟩
    have hprod : ((m + 1 : ℕ) : ℝ) * N.tau_ref ≤ T := by
      push_cast
      linarith
    simp only [r_max]
    rw [div_le_div_iff₀ hT N.h_ref]
    linarith

/-- **A firing rate above `1 / tau_ref` is ruled out under `LIFNeuron` (constraint NE2).**
A candidate commits a firing rate `r > 1 / tau_ref` that is either realized by an admissible
`RefractorySpikeTrain` of `k` spikes over duration `T > 0` (`r ≤ k / T`), or equals the
steady-state LIF `f–I` curve `N.firingRate I` for some suprathreshold current `I > I_rh`.
Both commitments are contradictory. -/
theorem refractory_rate_rules_out {r : ℝ} (hhigh : N.r_max < r)
    (hreal :
      (∃ (k : ℕ) (t₀ T : ℝ), 0 < T ∧ Nonempty (N.RefractorySpikeTrain k t₀ T) ∧ r ≤ (k : ℝ) / T) ∨
      (∃ I : ℝ, N.I_rh < I ∧ r = N.firingRate I)) : False := by
  rcases hreal with ⟨k, t₀, T, hT, ⟨tr⟩, hr⟩ | ⟨I, hI, rfl⟩
  · have hbound : (k : ℝ) / T ≤ N.r_max := N.refractory_spike_count_le hT tr
    linarith
  · have hbound : N.firingRate I < N.r_max := N.firingRate_lt_rmax hI
    linarith

/-! ### Part 3: Binned binary spike-train entropy and information-rate capacity ceiling -/

/-- Binary Shannon entropy `h₂(p) = (-p ln p - (1 - p) ln(1 - p)) / ln 2` in bits per bin.
Because `Real.log 0 = 0` in Mathlib, `binaryEntropy 0 = 0` and `binaryEntropy 1 = 0` hold
definitionally without a piecewise branch. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2

theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : p = 0
  · rw [h0, binaryEntropy_zero]
  by_cases h1 : p = 1
  · rw [h1, binaryEntropy_one]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hlp : Real.log p < 0 := Real.log_neg hp_pos (lt_of_le_of_ne hp1 h1)
  have hl1p : Real.log (1 - p) < 0 := Real.log_neg h1p_pos (by linarith)
  have ht1 : 0 < -p * Real.log p := by nlinarith
  have ht2 : 0 < -(1 - p) * Real.log (1 - p) := by nlinarith
  simp only [binaryEntropy]
  exact div_nonneg (by linarith) (le_of_lt hlog2)

/-- **One-bit-per-bin Shannon ceiling (`h₂(p) ≤ 1`).**
Proved directly from Gibbs' inequality `ln x ≤ x - 1` applied to `1 / (2 p)` and `1 / (2 (1 - p))`. -/
theorem binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : p = 0
  · rw [h0, binaryEntropy_zero]; norm_num
  by_cases h1 : p = 1
  · rw [h1, binaryEntropy_one]; norm_num
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hb1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hb2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog1 : Real.log (1 / (2 * p)) = -(Real.log 2 + Real.log p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp_pos)]
  have hlog2' : Real.log (1 / (2 * (1 - p))) = -(Real.log 2 + Real.log (1 - p)) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1p_pos)]
  rw [hlog1] at hb1
  rw [hlog2'] at hb2
  have hm1 : p * (-(Real.log 2 + Real.log p)) ≤ p * (1 / (2 * p) - 1) :=
    mul_le_mul_of_nonneg_left hb1 (le_of_lt hp_pos)
  have hm2 : (1 - p) * (-(Real.log 2 + Real.log (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
    mul_le_mul_of_nonneg_left hb2 (le_of_lt h1p_pos)
  have hr1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by
    have : p ≠ 0 := ne_of_gt hp_pos
    field_simp [this]
  have hr2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
    have : 1 - p ≠ 0 := ne_of_gt h1p_pos
    field_simp [this]
  rw [hr1] at hm1
  rw [hr2] at hm2
  have hsum : -p * Real.log p - (1 - p) * Real.log (1 - p) ≤ Real.log 2 := by linarith
  simp only [binaryEntropy]
  exact (div_le_one hlog2).mpr hsum

/-- **Rieke–Strong bits-per-spike upper bound.**
For any binary bin firing probability `p ∈ (0, 1)`,
`h₂(p) ≤ p * log₂(e / p)`. Dividing by `p = r * Δt` gives the canonical neural coding bound:
each spike carries at most `log₂(e / (r * Δt))` bits at firing rate `r` and bin precision `Δt`. -/
theorem binaryEntropy_le_rieke_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryEntropy p ≤ p * (Real.log (Real.exp 1 / p) / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hb : Real.log (1 / (1 - p)) ≤ 1 / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos h1p)
  rw [one_div, Real.log_inv] at hb
  have hm : (1 - p) * (-Real.log (1 - p)) ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hb (le_of_lt h1p)
  have hr : (1 - p) * ((1 - p)⁻¹ - 1) = p := by
    have hne : 1 - p ≠ 0 := ne_of_gt h1p
    field_simp [hne]
    ring
  rw [hr] at hm
  have hexp_log : Real.log (Real.exp 1 / p) = 1 - Real.log p := by
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hp0), Real.log_exp]
  have hnum : -p * Real.log p - (1 - p) * Real.log (1 - p) ≤ p * Real.log (Real.exp 1 / p) := by
    rw [hexp_log]
    linarith
  simp only [binaryEntropy]
  calc
    (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2
      ≤ (p * Real.log (Real.exp 1 / p)) / Real.log 2 :=
        div_le_div_of_nonneg_right hnum (le_of_lt hlog2)
    _ = p * (Real.log (Real.exp 1 / p) / Real.log 2) := by ring

/-- **Monotonicity of binary entropy on `[0, 1/2]`.**
On `(0, 1/2)`, `d/dp [-p ln p - (1 - p) ln(1 - p)] = ln((1 - p) / p) ≥ 0`, so `binaryEntropy` is
monotone nondecreasing on `[0, 1/2]`. -/
theorem binaryEntropy_mono_on_half {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    binaryEntropy p ≤ binaryEntropy q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set f : ℝ → ℝ := fun x => -x * Real.log x - (1 - x) * Real.log (1 - x)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (1 / 2)) := by
    have h1 : Continuous fun x : ℝ => -(x * Real.log x) := Real.continuous_mul_log.neg
    have h2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have h3 : Continuous f := by
      have heq : f = fun x => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
        ext x; simp [f]
      rw [heq]
      exact h1.sub h2
    exact h3.continuousOn
  have hf_deriv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt f (Real.log ((1 - x) / x)) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x_pos
    have hd1 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
      have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx_ne)
      convert h using 1
      field_simp [hx_ne]
    have hd2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
      have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log h1x_ne).comp x hsub
      have hmul := hsub.mul hlog
      convert hmul using 1
      field_simp [h1x_ne]
      ring
    have hsubf : HasDerivAt (fun t => -(t * Real.log t) - (1 - t) * Real.log (1 - t))
        (-(Real.log x + 1) - -(Real.log (1 - x) + 1)) x :=
      hd1.neg.sub hd2
    have heq : f = fun t => -(t * Real.log t) - (1 - t) * Real.log (1 - t) := by
      ext t; simp [f]
    rw [heq]
    convert hsubf using 1
    rw [Real.log_div h1x_ne hx_ne]
    ring
  have hf_diff : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) (1 / 2))) := by
    rw [interior_Icc]
    exact fun x hx => (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have hf_nonneg : ∀ x ∈ interior (Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv f x := by
    rw [interior_Icc]
    intro x hx
    rw [(hf_deriv x hx).deriv]
    have hge1 : 1 ≤ (1 - x) / x := by
      rw [one_le_div hx.1]
      linarith [hx.2]
    exact Real.log_nonneg hge1
  have hmono : MonotoneOn f (Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hf_cont hf_diff hf_nonneg
  have hfle : f p ≤ f q := hmono ⟨hp0, le_trans hpq hq⟩ ⟨le_trans hp0 hpq, hq⟩ hpq
  simp only [binaryEntropy]
  exact div_le_div_of_nonneg_right hfle (le_of_lt hlog2)

/-- **Refractory-tightened spike-train information-rate ceiling.**
At high temporal binning resolution `0 < Δt ≤ tau_ref / 2`, any neuron obeying the refractory rate
bound `0 ≤ r ≤ 1 / tau_ref` has per-bin spike probability `r * Δt ≤ Δt / tau_ref ≤ 1 / 2`, so its
marginal binary entropy rate `h₂(r * Δt) / Δt` (bits/ms) is strictly tighter than the unconstrained
`1 / Δt` ceiling: `h₂(r * Δt) / Δt ≤ h₂(Δt / tau_ref) / Δt ≤ 1 / Δt`. -/
theorem refractory_entropy_rate_le {r Δt : ℝ}
    (hΔt : 0 < Δt) (hres : Δt ≤ N.tau_ref / 2)
    (hr0 : 0 ≤ r) (hr : r ≤ N.r_max) :
    binaryEntropy (r * Δt) / Δt ≤ binaryEntropy (Δt / N.tau_ref) / Δt ∧
    binaryEntropy (Δt / N.tau_ref) / Δt ≤ 1 / Δt := by
  have hpq : r * Δt ≤ Δt / N.tau_ref := by
    have := mul_le_mul_of_nonneg_right hr (le_of_lt hΔt)
    simpa [r_max, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hqhalf : Δt / N.tau_ref ≤ 1 / 2 := by
    rw [div_le_div_iff₀ N.h_ref (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmono := binaryEntropy_mono_on_half (mul_nonneg hr0 (le_of_lt hΔt)) hpq hqhalf
  have hle1 := binaryEntropy_le_one (div_nonneg (le_of_lt hΔt) (le_of_lt N.h_ref)) (by linarith)
  exact ⟨div_le_div_of_nonneg_right hmono (le_of_lt hΔt),
    div_le_div_of_nonneg_right hle1 (le_of_lt hΔt)⟩

/-- **A claimed spike-train information rate exceeding the Rieke–Strong / refractory binary-bin
ceiling is ruled out (constraint NE3).**
A candidate commits a binned binary spike train of bin width `Δt > 0` and firing rate `r > 0`
(`r * Δt < 1`) whose information rate `R_info` is bounded by the single-bin marginal entropy rate
`R_info ≤ binaryEntropy (r * Δt) / Δt`, while claiming EITHER:
(a) `R_info > r * (ln(e / (r * Δt)) / ln 2)` (exceeding the Rieke–Strong bits-per-spike bound), OR
(b) `R_info > 1 / Δt` (exceeding 1 bit per binary bin), OR
(c) under refractory binning `Δt ≤ tau_ref / 2` and `r ≤ r_max`,
    `R_info > binaryEntropy (Δt / tau_ref) / Δt` (exceeding the refractory entropy ceiling).
Under `LIFNeuron` all three commitments are contradictory. -/
theorem spike_capacity_rules_out {r Δt R_info : ℝ}
    (hr0 : 0 < r) (hΔt : 0 < Δt) (hp1 : r * Δt < 1)
    (hinfo : R_info ≤ binaryEntropy (r * Δt) / Δt)
    (hexceed :
      r * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2) < R_info ∨
      1 / Δt < R_info ∨
      (Δt ≤ N.tau_ref / 2 ∧ r ≤ N.r_max ∧ binaryEntropy (Δt / N.tau_ref) / Δt < R_info)) :
    False := by
  have hp0 : 0 < r * Δt := mul_pos hr0 hΔt
  rcases hexceed with hrieke | hbit | ⟨hres, hrmax, href⟩
  · have hb := binaryEntropy_le_rieke_bound hp0 hp1
    have hdiv : binaryEntropy (r * Δt) / Δt
        ≤ (r * Δt) * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2) / Δt :=
      div_le_div_of_nonneg_right hb (le_of_lt hΔt)
    have hsimp : (r * Δt) * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2) / Δt
        = r * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2) := by
      have hne : Δt ≠ 0 := ne_of_gt hΔt
      field_simp [hne]
    rw [hsimp] at hdiv
    linarith
  · have hb := binaryEntropy_le_one (le_of_lt hp0) (le_of_lt hp1)
    have hdiv : binaryEntropy (r * Δt) / Δt ≤ 1 / Δt :=
      div_le_div_of_nonneg_right hb (le_of_lt hΔt)
    linarith
  · have hbound := (N.refractory_entropy_rate_le hΔt hres (le_of_lt hr0) hrmax).1
    linarith

end LIFNeuron

/-! ### Headline combined law and physiological non-vacuity witness -/

/-- **Combined LIF spiking possible-states law (`lif-spiking-state-bounds`).**
For every leaky integrate-and-fire neuron `N : LIFNeuron`:
(1) the resting and reset states are admissible subthreshold states and the full refractory clock
    is an admissible refractory state;
(2) any differentiable subthreshold trajectory under time-varying input `I(t) ≤ I_rh` starting
    strictly below `V_th` stays strictly below `V_th` for all `t₁ ≥ t₀`;
(3) every suprathreshold constant-current firing rate is strictly bounded below `1 / tau_ref` and
    every refractory-admissible finite spike train on duration `T > 0` satisfies `k / T ≤ 1 / tau_ref`;
(4) for every binary binned spike train with `0 < r * Δt < 1`, the marginal entropy rate obeys
    both the 1 bit/bin ceiling and the Rieke–Strong ceiling `r * log₂(e / (r * Δt))`, tightened
    by refractoriness to `h₂(Δt / tau_ref) / Δt` whenever `Δt ≤ tau_ref / 2` and `r ≤ 1 / tau_ref`. -/
theorem lif_spiking_state_bounds (N : LIFNeuron) :
    (N.AdmissibleState (NeuronPhase.subthreshold N.E_L) ∧
      N.AdmissibleState (NeuronPhase.subthreshold N.V_reset) ∧
      N.AdmissibleState (NeuronPhase.refractory N.tau_ref)) ∧
    (∀ (V I : ℝ → ℝ) {t₀ t₁ : ℝ},
      (∀ t, HasDerivAt V (N.drift (I t) (V t)) t) →
      t₀ ≤ t₁ → V t₀ < N.V_th → (∀ t ∈ Icc t₀ t₁, I t ≤ N.I_rh) → V t₁ < N.V_th) ∧
    ((∀ I : ℝ, N.I_rh < I → N.firingRate I < N.r_max) ∧
      (∀ (k : ℕ) (t₀ T : ℝ), 0 < T → N.RefractorySpikeTrain k t₀ T → (k : ℝ) / T ≤ N.r_max)) ∧
    ((∀ (r Δt : ℝ), 0 < r → 0 < Δt → r * Δt < 1 →
        LIFNeuron.binaryEntropy (r * Δt) / Δt ≤ 1 / Δt ∧
        LIFNeuron.binaryEntropy (r * Δt) / Δt
          ≤ r * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2)) ∧
      (∀ (r Δt : ℝ), 0 < Δt → Δt ≤ N.tau_ref / 2 → 0 ≤ r → r ≤ N.r_max →
        LIFNeuron.binaryEntropy (r * Δt) / Δt
          ≤ LIFNeuron.binaryEntropy (Δt / N.tau_ref) / Δt)) := by
  refine ⟨⟨N.rest_admissible, N.reset_admissible, N.fullRefractory_admissible⟩, ?_, ?_, ?_⟩
  · intro V I t₀ t₁ hode ht hinit hI
    exact N.subthreshold_trapping hode ht hinit hI
  · refine ⟨fun I hI => N.firingRate_lt_rmax hI, fun k t₀ T hT tr => N.refractory_spike_count_le hT tr⟩
  · refine ⟨?_, fun r Δt hΔt hres hr0 hr => (N.refractory_entropy_rate_le hΔt hres hr0 hr).1⟩
    intro r Δt hr0 hΔt hp1
    have hp0 : 0 < r * Δt := mul_pos hr0 hΔt
    have h1 : LIFNeuron.binaryEntropy (r * Δt) / Δt ≤ 1 / Δt :=
      div_le_div_of_nonneg_right (LIFNeuron.binaryEntropy_le_one (le_of_lt hp0) (le_of_lt hp1))
        (le_of_lt hΔt)
    have h2 : LIFNeuron.binaryEntropy (r * Δt) / Δt
        ≤ r * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2) := by
      have hb := LIFNeuron.binaryEntropy_le_rieke_bound hp0 hp1
      have hdiv := div_le_div_of_nonneg_right hb (le_of_lt hΔt)
      have hne : Δt ≠ 0 := ne_of_gt hΔt
      have hsimp : (r * Δt) * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2) / Δt
          = r * (Real.log (Real.exp 1 / (r * Δt)) / Real.log 2) := by
        field_simp [hne]
      linarith
    exact ⟨h1, h2⟩

/-- Realistic cortical pyramidal LIF witness (cf. Potjans & Diesmann 2014):
`E_L = -70 mV`, `V_reset = -65 mV`, `V_th = -50 mV`, `g_L = 10 nS`, `C_m = 200 pF`
(`τ_m = 20 ms`, `I_rh = 200 pA`), `tau_ref = 2 ms` (`r_max = 0.5 kHz = 500 Hz`). -/
def physiological : LIFNeuron where
  E_L := -70
  V_reset := -65
  V_th := -50
  g_L := 10
  C_m := 200
  tau_ref := 2
  h_leak := by norm_num
  h_reset := by norm_num
  h_gL := by norm_num
  h_Cm := by norm_num
  h_ref := by norm_num

/-- Non-vacuity witness: `LIFNeuron` is inhabited by realistic physiological parameters. -/
theorem lifNeuron_nonvacuous : Nonempty LIFNeuron := ⟨physiological⟩

end LeakyIntegrateFire
end Delphi
