/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
/-
# Passive RC gap-junction network bounds for 3D tumor spheroids

Formalizes the exact invariants of a linear passive RC electrical circuit coupled across an
arbitrary `n`-cell gap-junction contact graph (`G i j ≥ 0`), matching the passive tumor-spheroid
model in `MesmerPrism/anatomical-compiler` (`review/visualisation-tools/spheroid/generate_replay.py`,
built on PhysiCell 1.14.2 and `tlcdv/bioelectrics`):

    C_m · dV_i/dt = -g_leak · (V_i - E_leak) + ∑_j G_{ij} · (V_j - V_i).

Unlike `Delphi.BioelectricMemory` (which proves single-basin invariance for cubic bistable
single-cell kinetics and leaves mixed-state tissues unconstrained), the bounds proved here apply
to **any** initial voltage field — including mixed surface/core tumor states such as 42 surface
cells at `-38 mV` and 817 interior cells at `-70 mV`.

## Units and scope

* Membrane potentials `V`, `E_leak`, `L`, `U` are real-valued voltages in `mV` (e.g., `-70 mV`, `-38 mV`).
* Membrane capacitance `C_m > 0` has units `F` (e.g., `1e-11 F`), passive leak conductance
  `g_leak > 0` has units `S` (e.g., `2e-11 S`), and pairwise gap-junction conductances
  `G i j ≥ 0` have units `S` (e.g., `7.5e-10 S`). The membrane time constant is `τ = C_m / g_leak`
  in seconds (`0.5 s` for the PhysiCell spheroid fixture).
* Scope: deterministic continuous-time ODEs with uniform linear leak `(g_leak, E_leak)`, uniform
  membrane capacitance `C_m > 0`, and passive nonnegative gap-junction conductances `G i j ≥ 0`.
  Theorem `meanVoltage_decay` additionally requires symmetric coupling `G i j = G j i`.

## What is proved here, and from what

All biophysical premises are carried as explicit fields of `PassiveRCCell` and `PassiveRCNetwork`
(never `axiom`):

1. **Voltage envelope invariance (`network_upper_bound`, `network_lower_bound`, constraint RC1)**:
   for any nonnegative coupling graph `G i j ≥ 0` and any bounds `L ≤ E_leak ≤ U` containing all
   initial cell voltages `V t₀ i ∈ [L, U]`, every cell remains in `[L, U]` for all `t₁ ≥ t₀`.
   This holds for arbitrary mixed initial states and arbitrary contact topologies.
2. **Topology-invariant spatial mean decay (`sum_gapCurrent_eq_zero`, `meanVoltage_decay`,
   constraint RC2)**: for any symmetric coupling graph (`G i j = G j i`) on `n > 0` cells, the
   intercellular currents sum to zero identically, so the tissue-averaged voltage deviation
   `meanVoltage (V t₁) - E_leak` decays at the exact topology-independent rate
   `exp (-(g_leak / C_m) * (t₁ - t₀))`. Changing which cells connect cannot change the tissue-mean
   voltage decay; it can only redistribute depolarization spatially (e.g., into the spheroid core).
3. **Uncoupled control invariance (`uncoupled_cell_decay`, `uncoupled_rest_invariant`,
   constraint RC3)**: when `G i j = 0` for all `j`, cell `i` decays exponentially to `E_leak` on
   its own, and if `V t₀ i = E_leak` then `V t₁ i = E_leak` for all `t₁ ≥ t₀`.
4. **Non-vacuity (`physicell_spheroid_cell`, `passiveRCCell_nonvacuous`)**: witnessed by the
   PhysiCell spheroid parameters `C_m = 1e-11 F`, `g_leak = 2e-11 S`, `E_leak = -70 mV`.
5. **Eliminating lemmas (`envelope_exit_rules_out`, `mean_decay_mismatch_rules_out`,
   `uncoupled_spread_rules_out`)**: the constraints RC1, RC2 and RC3 of `lean/constraints.json`.

## What is not proved here

* **Nothing about real tumors or living spheroids**: whether biological gap junctions are passive,
  symmetric, or equal-conductance, or whether active ion channels dominate in vivo, is empirical.
* **No local core peak formula**: `meanVoltage_decay` fixes the tissue mean across all `n` cells,
  not the peak shift of a core subset — which depends strongly on contact topology.
* **No numerical discretization error bound**: the theorems constrain exact differentiable ODE
  solutions; floating-point replay checks use an explicit rounding/solver tolerance.

No `sorry`, no additional axioms: only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open Finset Filter Topology

namespace Delphi
namespace PassiveRC

noncomputable section

/-- Named biophysical hypothesis for a uniform linear passive RC cell membrane:
positive capacitance `C_m` (F), positive passive leak conductance `g_leak` (S),
and leak reversal potential `E_leak` (mV). -/
structure PassiveRCCell where
  C_m : ℝ
  g_leak : ℝ
  E_leak : ℝ
  hCm : 0 < C_m
  hg : 0 < g_leak

/-- An `n`-cell tissue of identical passive RC cells coupled by nonnegative pairwise
gap-junction conductances `G i j ≥ 0` (S). -/
structure PassiveRCNetwork (n : ℕ) where
  cell : PassiveRCCell
  G : Fin n → Fin n → ℝ
  hG : ∀ i j, 0 ≤ G i j

/-- Spatial mean voltage across an `n`-cell tissue. -/
def meanVoltage {n : ℕ} (V : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, V i) / (n : ℝ)

namespace PassiveRCNetwork

variable {n : ℕ} (N : PassiveRCNetwork n)

/-- Net passive gap-junctional current entering cell `i` from all coupled neighbors. -/
def gapCurrent (V : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, N.G i j * (V j - V i)

/-- Coupled passive RC drift `dV_i/dt = (-g_leak (V_i - E_leak) + ∑_j G_{ij} (V_j - V_i)) / C_m`. -/
def networkDrift (V : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-(N.cell.g_leak * (V i - N.cell.E_leak)) + N.gapCurrent V i) / N.cell.C_m

/-- Helper: if `f` has strictly negative derivative at `s`, then `f τ > f s` for some `τ ∈ [t₀, s)`. -/
private lemma exists_lt_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {d s t₀ : ℝ}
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

/-- Helper: if `f` has strictly positive derivative at `s`, then `f τ < f s` for some `τ ∈ [t₀, s)`. -/
private lemma exists_lt_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d s t₀ : ℝ}
    (hf : HasDerivAt f d s) (hd : 0 < d) (ht₀ : t₀ < s) :
    ∃ τ ∈ Set.Ico t₀ s, f τ < f s := by
  have hneg : HasDerivAt (fun x => -f x) (-d) s := hf.neg
  obtain ⟨τ, hτ, hgt⟩ := exists_lt_gt_of_hasDerivAt_neg hneg (by linarith) ht₀
  exact ⟨τ, hτ, by linarith⟩

/-- Strict upper envelope via discrete maximum principle: if `E_leak < M` and every cell starts
strictly below `M`, then no cell reaches or exceeds `M` at any later time `t₁ ≥ t₀`. -/
theorem network_upper_bound_strict {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ M : ℝ} (ht : t₀ ≤ t₁) (hE : N.cell.E_leak < M) (hinit : ∀ i, V t₀ i < M) :
    ∀ i, V t₁ i < M := by
  intro i_target
  by_contra hge
  push Not at hge
  have hcont : ∀ i, Continuous (fun τ => V τ i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hode t i).continuousAt
  set K : Set ℝ := Set.Icc t₀ t₁ ∩ ⋃ i : Fin n, (fun τ => V τ i) ⁻¹' Set.Ici M
  have hK_compact : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    exact isClosed_iUnion_of_finite fun i => isClosed_Ici.preimage (hcont i)
  have hK_ne : K.Nonempty :=
    ⟨t₁, ⟨⟨ht, le_rfl⟩, Set.mem_iUnion.mpr ⟨i_target, hge⟩⟩⟩
  obtain ⟨s, hsK, hs_min⟩ := hK_compact.exists_isMinOn hK_ne continuousOn_id
  obtain ⟨i₀, hi₀_ge⟩ := Set.mem_iUnion.mp hsK.2
  simp only [Set.mem_preimage, Set.mem_Ici] at hi₀_ge
  have ht₀_lt_s : t₀ < s := by
    rcases eq_or_lt_of_le hsK.1.1 with rfl | hlt
    · linarith [hinit i₀]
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
  have hleak_neg : -(N.cell.g_leak * (V s i₀ - N.cell.E_leak)) < 0 := by
    have hpos : 0 < N.cell.g_leak * (V s i₀ - N.cell.E_leak) :=
      mul_pos N.cell.hg (by linarith [hVs_eq, hE])
    linarith
  have hderiv_neg : N.networkDrift (V s) i₀ < 0 := by
    unfold networkDrift
    exact div_neg_of_neg_of_pos (by linarith) N.cell.hCm
  obtain ⟨τ, hτ, hgt⟩ := exists_lt_gt_of_hasDerivAt_neg (hode s i₀) hderiv_neg ht₀_lt_s
  rw [hVs_eq] at hgt
  exact not_lt_of_gt (hbelow τ hτ i₀) hgt

/-- Strict lower envelope via discrete maximum principle: if `M < E_leak` and every cell starts
strictly above `M`, then no cell drops to or below `M` at any later time `t₁ ≥ t₀`. -/
theorem network_lower_bound_strict {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ M : ℝ} (ht : t₀ ≤ t₁) (hE : M < N.cell.E_leak) (hinit : ∀ i, M < V t₀ i) :
    ∀ i, M < V t₁ i := by
  intro i_target
  by_contra hle
  push Not at hle
  have hcont : ∀ i, Continuous (fun τ => V τ i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hode t i).continuousAt
  set K : Set ℝ := Set.Icc t₀ t₁ ∩ ⋃ i : Fin n, (fun τ => V τ i) ⁻¹' Set.Iic M
  have hK_compact : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    exact isClosed_iUnion_of_finite fun i => isClosed_Iic.preimage (hcont i)
  have hK_ne : K.Nonempty :=
    ⟨t₁, ⟨⟨ht, le_rfl⟩, Set.mem_iUnion.mpr ⟨i_target, hle⟩⟩⟩
  obtain ⟨s, hsK, hs_min⟩ := hK_compact.exists_isMinOn hK_ne continuousOn_id
  obtain ⟨i₀, hi₀_le⟩ := Set.mem_iUnion.mp hsK.2
  simp only [Set.mem_preimage, Set.mem_Iic] at hi₀_le
  have ht₀_lt_s : t₀ < s := by
    rcases eq_or_lt_of_le hsK.1.1 with rfl | hlt
    · linarith [hinit i₀]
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
  have hleak_pos : 0 < -(N.cell.g_leak * (V s i₀ - N.cell.E_leak)) := by
    have hneg : N.cell.g_leak * (V s i₀ - N.cell.E_leak) < 0 :=
      mul_neg_of_pos_of_neg N.cell.hg (by linarith [hVs_eq, hE])
    linarith
  have hderiv_pos : 0 < N.networkDrift (V s) i₀ := by
    unfold networkDrift
    exact div_pos (by linarith) N.cell.hCm
  obtain ⟨τ, hτ, hlt⟩ := exists_lt_lt_of_hasDerivAt_pos (hode s i₀) hderiv_pos ht₀_lt_s
  rw [hVs_eq] at hlt
  exact not_lt_of_gt (habove τ hτ i₀) hlt

/-- **Upper voltage envelope**: if `E_leak ≤ U` and every cell starts at or below `U`,
then every cell stays at or below `U` for all `t₁ ≥ t₀` on any nonnegative contact graph. -/
theorem network_upper_bound {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ U : ℝ} (ht : t₀ ≤ t₁) (hE : N.cell.E_leak ≤ U) (hinit : ∀ i, V t₀ i ≤ U) :
    ∀ i, V t₁ i ≤ U := by
  intro i
  apply le_of_forall_pos_lt_add
  intro ε hε
  exact N.network_upper_bound_strict hode ht (by linarith) (fun j => by linarith [hinit j]) i

/-- **Lower voltage envelope**: if `L ≤ E_leak` and every cell starts at or above `L`,
then every cell stays at or above `L` for all `t₁ ≥ t₀` on any nonnegative contact graph. -/
theorem network_lower_bound {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ L : ℝ} (ht : t₀ ≤ t₁) (hE : L ≤ N.cell.E_leak) (hinit : ∀ i, L ≤ V t₀ i) :
    ∀ i, L ≤ V t₁ i := by
  intro i
  have h : ∀ ε > 0, L - ε < V t₁ i := fun ε hε =>
    N.network_lower_bound_strict hode ht (by linarith) (fun j => by linarith [hinit j]) i
  by_contra hlt
  push Not at hlt
  have hε : 0 < (L - V t₁ i) / 2 := by linarith
  have := h ((L - V t₁ i) / 2) hε
  linarith

/-- **Conservation of total gap-junction current**: for any symmetric conductance matrix
`G i j = G j i`, the intercellular currents sum to zero across the tissue. -/
theorem sum_gapCurrent_eq_zero (hSymm : ∀ i j, N.G i j = N.G j i) (V : Fin n → ℝ) :
    ∑ i : Fin n, N.gapCurrent V i = 0 := by
  have hswap : ∑ i : Fin n, ∑ j : Fin n, N.G i j * V j =
      ∑ i : Fin n, ∑ j : Fin n, N.G i j * V i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hSymm i j]
  calc
    ∑ i : Fin n, N.gapCurrent V i
        = ∑ i : Fin n, ∑ j : Fin n, (N.G i j * V j - N.G i j * V i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = (∑ i : Fin n, ∑ j : Fin n, N.G i j * V j) -
        (∑ i : Fin n, ∑ j : Fin n, N.G i j * V i) := by
          simp only [Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr hswap

/-- Derivative of the spatial mean voltage on any symmetric passive RC network:
`d(mean V)/dt = -(g_leak / C_m) * (mean V - E_leak)`, independent of `G`. -/
theorem meanVoltage_hasDerivAt (hn : 0 < n) (hSymm : ∀ i j, N.G i j = N.G j i)
    {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t) (t : ℝ) :
    HasDerivAt (fun τ => meanVoltage (V τ))
      (-(N.cell.g_leak / N.cell.C_m) * (meanVoltage (V t) - N.cell.E_leak)) t := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : HasDerivAt (fun τ => ∑ i : Fin n, V τ i)
      (∑ i : Fin n, N.networkDrift (V t) i) t := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => hode t i)
  have hdiv : HasDerivAt (fun τ => (∑ i : Fin n, V τ i) / (n : ℝ))
      ((∑ i : Fin n, N.networkDrift (V t) i) / (n : ℝ)) t :=
    hsum.div_const (n : ℝ)
  have hdrift_sum : ∑ i : Fin n, N.networkDrift (V t) i =
      -(N.cell.g_leak / N.cell.C_m) * ((∑ i : Fin n, V t i) - (n : ℝ) * N.cell.E_leak) := by
    have hgap0 : ∑ i : Fin n, N.gapCurrent (V t) i = 0 := N.sum_gapCurrent_eq_zero hSymm (V t)
    calc
      ∑ i : Fin n, N.networkDrift (V t) i
          = (∑ i : Fin n, (-(N.cell.g_leak * (V t i - N.cell.E_leak)) + N.gapCurrent (V t) i)) /
              N.cell.C_m := by
            unfold networkDrift
            rw [Finset.sum_div]
      _ = ((∑ i : Fin n, -(N.cell.g_leak * (V t i - N.cell.E_leak))) +
            ∑ i : Fin n, N.gapCurrent (V t) i) / N.cell.C_m := by
            rw [Finset.sum_add_distrib]
      _ = (∑ i : Fin n, -(N.cell.g_leak * (V t i - N.cell.E_leak))) / N.cell.C_m := by
            rw [hgap0, add_zero]
      _ = (-(N.cell.g_leak * ((∑ i : Fin n, V t i) - (n : ℝ) * N.cell.E_leak))) / N.cell.C_m := by
            congr 1
            simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = -(N.cell.g_leak / N.cell.C_m) * ((∑ i : Fin n, V t i) - (n : ℝ) * N.cell.E_leak) := by
            ring
  have hval : (∑ i : Fin n, N.networkDrift (V t) i) / (n : ℝ) =
      -(N.cell.g_leak / N.cell.C_m) * (meanVoltage (V t) - N.cell.E_leak) := by
    rw [hdrift_sum]
    unfold meanVoltage
    field_simp [hnR]
  rw [hval] at hdiv
  exact hdiv

/-- **Topology-invariant spatial mean decay (RC2 law)**: for any symmetric passive RC network on
`n > 0` cells, the tissue-mean voltage decays exponentially to `E_leak` with time constant
`C_m / g_leak`, identically across all contact graphs `G`. -/
theorem meanVoltage_decay (hn : 0 < n) (hSymm : ∀ i j, N.G i j = N.G j i)
    {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t) (t₀ t₁ : ℝ) :
    meanVoltage (V t₁) - N.cell.E_leak =
      (meanVoltage (V t₀) - N.cell.E_leak) * Real.exp (-(N.cell.g_leak / N.cell.C_m) * (t₁ - t₀)) := by
  set k := N.cell.g_leak / N.cell.C_m
  set F : ℝ → ℝ := fun τ => (meanVoltage (V τ) - N.cell.E_leak) * Real.exp (k * (τ - t₀))
  have hFderiv : ∀ τ, HasDerivAt F 0 τ := by
    intro τ
    have h1 : HasDerivAt (fun s => meanVoltage (V s) - N.cell.E_leak)
        (-k * (meanVoltage (V τ) - N.cell.E_leak)) τ :=
      (N.meanVoltage_hasDerivAt hn hSymm hode τ).sub_const N.cell.E_leak
    have h2 : HasDerivAt (fun s => Real.exp (k * (s - t₀))) (Real.exp (k * (τ - t₀)) * k) τ := by
      have hlin : HasDerivAt (fun s => k * (s - t₀)) k τ := by
        simpa using ((hasDerivAt_id τ).sub_const t₀).const_mul k
      simpa [mul_comm] using hlin.exp
    convert h1.mul h2 using 1
    ring
  have hconst : F t₁ = F t₀ :=
    is_const_of_deriv_eq_zero (fun τ => (hFderiv τ).differentiableAt) (fun τ => (hFderiv τ).deriv) t₁ t₀
  have hF0 : F t₀ = meanVoltage (V t₀) - N.cell.E_leak := by
    simp [F]
  rw [hF0] at hconst
  have hexp_pos : 0 < Real.exp (k * (t₁ - t₀)) := Real.exp_pos _
  have hmul : (meanVoltage (V t₁) - N.cell.E_leak) * Real.exp (k * (t₁ - t₀)) =
      meanVoltage (V t₀) - N.cell.E_leak := hconst
  calc
    meanVoltage (V t₁) - N.cell.E_leak
        = ((meanVoltage (V t₁) - N.cell.E_leak) * Real.exp (k * (t₁ - t₀))) *
            Real.exp (-(k * (t₁ - t₀))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = (meanVoltage (V t₀) - N.cell.E_leak) * Real.exp (-(k * (t₁ - t₀))) := by
          rw [hmul]
    _ = (meanVoltage (V t₀) - N.cell.E_leak) * Real.exp (-k * (t₁ - t₀)) := by
          congr 2; ring

/-- **Uncoupled single-cell decay**: if cell `i` has zero coupling (`∀ j, G i j = 0`), then its
voltage decays exponentially to `E_leak` independently of all other cells. -/
theorem uncoupled_cell_decay {V : ℝ → Fin n → ℝ}
    (hode : ∀ t k, HasDerivAt (fun τ => V τ k) (N.networkDrift (V t) k) t)
    {i : Fin n} (hzero : ∀ j, N.G i j = 0) (t₀ t₁ : ℝ) :
    V t₁ i - N.cell.E_leak =
      (V t₀ i - N.cell.E_leak) * Real.exp (-(N.cell.g_leak / N.cell.C_m) * (t₁ - t₀)) := by
  set k := N.cell.g_leak / N.cell.C_m
  set F : ℝ → ℝ := fun τ => (V τ i - N.cell.E_leak) * Real.exp (k * (τ - t₀))
  have hFderiv : ∀ τ, HasDerivAt F 0 τ := by
    intro τ
    have hgap : N.gapCurrent (V τ) i = 0 := by
      unfold gapCurrent
      simp [hzero]
    have hd : N.networkDrift (V τ) i = -k * (V τ i - N.cell.E_leak) := by
      unfold networkDrift
      rw [hgap, add_zero]
      dsimp [k]
      ring
    have h1 : HasDerivAt (fun s => V s i - N.cell.E_leak) (-k * (V τ i - N.cell.E_leak)) τ := by
      simpa [hd] using (hode τ i).sub_const N.cell.E_leak
    have h2 : HasDerivAt (fun s => Real.exp (k * (s - t₀))) (Real.exp (k * (τ - t₀)) * k) τ := by
      have hlin : HasDerivAt (fun s => k * (s - t₀)) k τ := by
        simpa using ((hasDerivAt_id τ).sub_const t₀).const_mul k
      simpa [mul_comm] using hlin.exp
    convert h1.mul h2 using 1
    ring
  have hconst : F t₁ = F t₀ :=
    is_const_of_deriv_eq_zero (fun τ => (hFderiv τ).differentiableAt) (fun τ => (hFderiv τ).deriv) t₁ t₀
  have hF0 : F t₀ = V t₀ i - N.cell.E_leak := by simp [F]
  rw [hF0] at hconst
  have hmul : (V t₁ i - N.cell.E_leak) * Real.exp (k * (t₁ - t₀)) =
      V t₀ i - N.cell.E_leak := hconst
  calc
    V t₁ i - N.cell.E_leak
        = ((V t₁ i - N.cell.E_leak) * Real.exp (k * (t₁ - t₀))) * Real.exp (-(k * (t₁ - t₀))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = (V t₀ i - N.cell.E_leak) * Real.exp (-(k * (t₁ - t₀))) := by rw [hmul]
    _ = (V t₀ i - N.cell.E_leak) * Real.exp (-k * (t₁ - t₀)) := by congr 2; ring

/-- **Uncoupled rest invariance**: if cell `i` has zero gap-junction conductance and starts at
`E_leak`, it remains identically at `E_leak` for all `t₁`. -/
theorem uncoupled_rest_invariant {V : ℝ → Fin n → ℝ}
    (hode : ∀ t k, HasDerivAt (fun τ => V τ k) (N.networkDrift (V t) k) t)
    {i : Fin n} (hzero : ∀ j, N.G i j = 0) {t₀ : ℝ} (hrest : V t₀ i = N.cell.E_leak) (t₁ : ℝ) :
    V t₁ i = N.cell.E_leak := by
  have h := N.uncoupled_cell_decay hode hzero t₀ t₁
  rw [hrest, sub_self, zero_mul] at h
  linarith

/-! ### Eliminating lemmas (RC1, RC2, RC3) -/

/-- **Voltage envelope cannot be exited (constraint RC1).** Under passive RC dynamics with
`G i j ≥ 0`, if `L ≤ E_leak ≤ U` and every cell starts in `[L, U]` at `t₀`, no cell can lie
strictly below `L` or strictly above `U` at any later `t₁ ≥ t₀`. -/
theorem envelope_exit_rules_out {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ L U : ℝ} (ht : t₀ ≤ t₁) (hLE : L ≤ N.cell.E_leak) (hEU : N.cell.E_leak ≤ U)
    (hlo : ∀ j, L ≤ V t₀ j) (hhi : ∀ j, V t₀ j ≤ U) (i : Fin n)
    (hexit : V t₁ i < L ∨ U < V t₁ i) : False := by
  rcases hexit with hlt | hgt
  · exact absurd (N.network_lower_bound hode ht hLE hlo i) (not_le.mpr hlt)
  · exact absurd (N.network_upper_bound hode ht hEU hhi i) (not_le.mpr hgt)

/-- **Spatial mean decay cannot depend on symmetric contact topology (constraint RC2).**
For any symmetric passive RC network on `n > 0` cells, any claimed tissue mean at `t₁` differing
from `E_leak + (meanVoltage (V t₀) - E_leak) * exp (-(g_leak / C_m) * (t₁ - t₀))` is contradictory. -/
theorem mean_decay_mismatch_rules_out (hn : 0 < n) (hSymm : ∀ i j, N.G i j = N.G j i)
    {V : ℝ → Fin n → ℝ}
    (hode : ∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t)
    {t₀ t₁ : ℝ}
    (hmis : meanVoltage (V t₁) ≠
      N.cell.E_leak + (meanVoltage (V t₀) - N.cell.E_leak) *
        Real.exp (-(N.cell.g_leak / N.cell.C_m) * (t₁ - t₀))) : False := by
  have h := N.meanVoltage_decay hn hSymm hode t₀ t₁
  exact hmis (by linarith)

/-- **Uncoupled cells at rest cannot shift (constraint RC3).** If cell `i` has zero coupling
(`∀ j, G i j = 0`) and starts at `E_leak`, any claimed `V t₁ i ≠ E_leak` is contradictory. -/
theorem uncoupled_spread_rules_out {V : ℝ → Fin n → ℝ}
    (hode : ∀ t k, HasDerivAt (fun τ => V τ k) (N.networkDrift (V t) k) t)
    {i : Fin n} (hzero : ∀ j, N.G i j = 0) {t₀ t₁ : ℝ}
    (hrest : V t₀ i = N.cell.E_leak) (hshift : V t₁ i ≠ N.cell.E_leak) : False :=
  hshift (N.uncoupled_rest_invariant hode hzero hrest t₁)

end PassiveRCNetwork

/-! ### Headline combined law and PhysiCell spheroid non-vacuity witness -/

/-- **Passive RC gap-junction network law**: for any `PassiveRCCell` `C` and any `n`-cell passive
network `N` with cell parameters `C`, (1) every cell stays within any interval `[L, U]` containing
`E_leak` and all initial voltages, (2) for symmetric coupling on `n > 0` cells the spatial mean
decays exponentially at the topology-independent rate `g_leak / C_m`, and (3) any uncoupled cell
starting at `E_leak` remains identically at `E_leak`. -/
theorem passive_rc_network_law (C : PassiveRCCell) :
    (∀ {n : ℕ} (N : PassiveRCNetwork n), N.cell = C →
      ∀ {V : ℝ → Fin n → ℝ}, (∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t) →
        ∀ {t₀ t₁ L U : ℝ}, t₀ ≤ t₁ → L ≤ C.E_leak → C.E_leak ≤ U →
          (∀ j, L ≤ V t₀ j) → (∀ j, V t₀ j ≤ U) →
          ∀ i, L ≤ V t₁ i ∧ V t₁ i ≤ U)
    ∧ (∀ {n : ℕ} (N : PassiveRCNetwork n), N.cell = C → 0 < n →
        (∀ i j, N.G i j = N.G j i) →
        ∀ {V : ℝ → Fin n → ℝ}, (∀ t i, HasDerivAt (fun τ => V τ i) (N.networkDrift (V t) i) t) →
          ∀ t₀ t₁ : ℝ,
            meanVoltage (V t₁) - C.E_leak =
              (meanVoltage (V t₀) - C.E_leak) * Real.exp (-(C.g_leak / C.C_m) * (t₁ - t₀)))
    ∧ (∀ {n : ℕ} (N : PassiveRCNetwork n), N.cell = C →
        ∀ {V : ℝ → Fin n → ℝ}, (∀ t k, HasDerivAt (fun τ => V τ k) (N.networkDrift (V t) k) t) →
          ∀ {i : Fin n}, (∀ j, N.G i j = 0) →
            ∀ {t₀ : ℝ}, V t₀ i = C.E_leak → ∀ t₁ : ℝ, V t₁ i = C.E_leak) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n N hcell V hode t₀ t₁ L U ht hLE hEU hlo hhi i
    subst hcell
    exact ⟨N.network_lower_bound hode ht hLE hlo i, N.network_upper_bound hode ht hEU hhi i⟩
  · intro n N hcell hn hSymm V hode t₀ t₁
    subst hcell
    exact N.meanVoltage_decay hn hSymm hode t₀ t₁
  · intro n N hcell V hode i hzero t₀ hrest t₁
    subst hcell
    exact N.uncoupled_rest_invariant hode hzero hrest t₁

/-- Concrete PhysiCell 1.14.2 spheroid witness (`C_m = 1e-11 F`, `g_leak = 2e-11 S`,
`E_leak = -70 mV`, giving membrane time constant `τ = C_m / g_leak = 0.5 s`). -/
def physicell_spheroid_cell : PassiveRCCell where
  C_m := 1e-11
  g_leak := 2e-11
  E_leak := -70
  hCm := by norm_num
  hg := by norm_num

/-- Non-vacuity witness for `PassiveRCCell`. -/
theorem passiveRCCell_nonvacuous : Nonempty PassiveRCCell := ⟨physicell_spheroid_cell⟩

/-- Check that the PhysiCell spheroid time constant `C_m / g_leak` equals `0.5 s`. -/
theorem physicell_spheroid_tau :
    physicell_spheroid_cell.C_m / physicell_spheroid_cell.g_leak = (1 : ℝ) / 2 := by
  simp [physicell_spheroid_cell]
  norm_num

end
end PassiveRC
end Delphi
