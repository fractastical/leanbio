import Mathlib

/-
  When polarized neighbours pull a depolarized cell back: coupling thresholds for a bistable
  membrane voltage, the deeper well, and the absence of mixed equilibria under strong mean-field
  coupling.

  Source of the model: the cubic bistable membrane voltage of the registry law
  `bioelectric-bistable-memory` (`lean/Delphi/BioelectricMemory.lean`, structure `BistableVmem`,
  after Law R, Levin M (2015) "Bioelectric memory: modeling resting potential bistability in
  amphibian embryos and mammalian cells", Theor Biol Med Model 12:22,
  doi:10.1186/s12976-015-0019-9, CC0, and Cervera, Manzanares, Mafe (2015),
  doi:10.1021/jp512900x, as cited there), with passive coupling to neighbours. The biological
  question it is put to comes from Chernet BT, Adams DS, Lobikin M, Levin M (2016) "Use of
  genetically encoded, light-gated ion translocators to control tumorigenesis", Oncotarget,
  doi:10.18632/oncotarget.8036 (CC BY; claims cancer-voltage-2016-optogenetic-tumor-04, -05, -06
  in claim-sources/cancer-cell-cooperation): oncogene-induced tumour-like structures in Xenopus
  are depolarized relative to their neighbours, and forcing their cells to hyperpolarize lowers
  their incidence. None of those papers states the rules below; they are consequences of the
  cubic model, written for the model `bistable-vmem-normalization`
  (claim-sources/cancer-cell-cooperation/models/bistable-vmem-normalization/model.md, R1 to R3).

  NAMED HYPOTHESIS: `BistableVmem`, restated here field for field from
  `Delphi.BioelectricMemory.BistableVmem` so that this file needs only Mathlib: a polarized
  resting voltage `V_hyper`, an unstable threshold `V_thresh` and a depolarized resting voltage
  `V_depol` (mV) with `V_hyper < V_thresh < V_depol`, and a positive scale `g` of the cubic ionic
  current (capacitance absorbed into time). Whether any embryonic or tumour cell has such a
  current-voltage curve is an empirical question that this file does not touch. The coupling is
  passive and constant: a conductance `κ` to neighbours held at one voltage (R1), or the same
  conductance `w` between every pair of `n` cells (R3, a mean-field tissue; two coupled cells are
  the case `n = 2`).

  PROVED from it:
    * R1, normalization threshold, sharp. A cell coupled with total conductance `κ` to neighbours
      held at `V_hyper` has `V_hyper` as its only equilibrium, and a net drift towards it from
      every voltage, when `κ > g (V_depol - V_thresh)^2 / 4`
      (`normalized_by_polarized_neighbours`); when `κ` is at or below that value a second
      equilibrium above the threshold exists (`subcritical_keeps_depolarized_equilibrium`).
      Mirror image for recruitment by neighbours held at `V_depol`, with
      `g (V_thresh - V_hyper)^2 / 4` (`recruited_by_depolarized_neighbours`,
      `subcritical_keeps_polarized_equilibrium`).
    * R2, the deeper well. With the potential `W` (`W' = -drift`),
      `W(V_depol) - W(V_hyper) = g (V_depol - V_hyper)^3 (2 V_thresh - V_hyper - V_depol) / 12`
      (`potential_gap`), so the polarized well is deeper exactly when the threshold lies above the
      midpoint, and exactly then the normalization threshold of R1 is below the recruitment
      threshold (`normalizing_easier_iff_polarized_well_deeper`).
    * R3, no mixed equilibria. `(drift x - drift y)(x - y) ≤ M (x - y)^2` with
      `M = g ((V_depol - V_hyper)^2 - (V_thresh - V_hyper)(V_depol - V_thresh)) / 3`
      (`drift_one_sided_lipschitz`). If `n` cells are coupled all-to-all with conductance `w` and
      `n w > M`, every equilibrium has all cells at the same voltage, and that voltage is one of
      the three single-cell equilibria (`meanfield_equilibria_uniform`). For two cells and a
      threshold at the midpoint the bound is attained: below it a mixed equilibrium exists
      (`two_cell_symmetric_mixed_equilibrium`).
    * `neighbour_normalization_law` bundles R1, R2 and R3.

  NOT established: anything about cells or embryos; that the mixed equilibrium below the bound is
  stable (for two symmetric cells it is stable only below two thirds of the bound, a computation
  in model.md that is not formalized); convergence of any trajectory or its rate; coupling on a
  lattice (ring, sheet, spheroid), where a mixed state can persist at couplings far above `M / n`
  because distant cells are not coupled directly (the model's script tests a spectral-gap
  condition numerically, unproved here); voltage-gated junctions, noise, cell death; and what
  happens along the way to equilibrium when a hyperpolarizing current is applied and removed (the
  existing law covers only starts with every cell on one side of the threshold).
-/

namespace Delphi.LeanBio.Cancer.BistableNormalization

open Finset

noncomputable section

/-- Named hypothesis for a bistable non-excitable cell, as in `Delphi.BioelectricMemory`:
polarized state `V_hyper`, unstable threshold `V_thresh`, depolarized state `V_depol` (mV) and a
positive scale `g` of the cubic ionic current. -/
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

/-- Single-cell voltage drift `dV/dt = -g (V - V_hyper)(V - V_thresh)(V - V_depol)`. -/
def drift (V : ℝ) : ℝ := -(S.g * (V - S.V_hyper) * (V - S.V_thresh) * (V - S.V_depol))

/-- Potential of the single-cell dynamics, normalized to `0` at `V_hyper`: `W' = -drift`. -/
def potential (V : ℝ) : ℝ :=
  S.g * ((V - S.V_hyper) ^ 4 / 4
    - ((S.V_thresh - S.V_hyper) + (S.V_depol - S.V_hyper)) * (V - S.V_hyper) ^ 3 / 3
    + (S.V_thresh - S.V_hyper) * (S.V_depol - S.V_hyper) * (V - S.V_hyper) ^ 2 / 2)

/-- Largest slope of the drift: `max_V d(drift)/dV`. -/
def maxSlope : ℝ :=
  S.g * ((S.V_depol - S.V_hyper) ^ 2 - (S.V_thresh - S.V_hyper) * (S.V_depol - S.V_thresh)) / 3

/-- Coupling a depolarized cell needs to be pulled back by neighbours held at `V_hyper`. -/
def normalizingThreshold : ℝ := S.g * (S.V_depol - S.V_thresh) ^ 2 / 4

/-- Coupling a polarized cell needs to be recruited by neighbours held at `V_depol`. -/
def recruitingThreshold : ℝ := S.g * (S.V_thresh - S.V_hyper) ^ 2 / 4

/-- The potential is a potential: its derivative is minus the drift. -/
theorem hasDerivAt_potential (V : ℝ) : HasDerivAt S.potential (-S.drift V) V := by
  have h1 : HasDerivAt (fun x : ℝ => x - S.V_hyper) 1 V := (hasDerivAt_id V).sub_const S.V_hyper
  have h4 := (h1.pow 4).div_const 4
  have h3 := ((h1.pow 3).const_mul
    ((S.V_thresh - S.V_hyper) + (S.V_depol - S.V_hyper))).div_const 3
  have h2 := ((h1.pow 2).const_mul
    ((S.V_thresh - S.V_hyper) * (S.V_depol - S.V_hyper))).div_const 2
  have h := ((h4.sub h3).add h2).const_mul S.g
  convert h using 1
  · funext x
    simp only [potential, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
  · simp only [drift]
    push_cast
    ring

/-- The drift vanishes exactly at the three single-cell equilibria. -/
theorem drift_eq_zero_iff (V : ℝ) :
    S.drift V = 0 ↔ V = S.V_hyper ∨ V = S.V_thresh ∨ V = S.V_depol := by
  have hg : S.g ≠ 0 := S.hg.ne'
  simp only [drift, neg_eq_zero, mul_eq_zero, hg, false_or, sub_eq_zero]
  tauto

/-! ### R1: one cell and neighbours held at one voltage -/

theorem clamp_hyper_factor (κ V : ℝ) :
    S.drift V + κ * (S.V_hyper - V)
      = -((V - S.V_hyper) * (S.g * ((V - S.V_thresh) * (V - S.V_depol)) + κ)) := by
  unfold drift; ring

theorem clamp_depol_factor (κ V : ℝ) :
    S.drift V + κ * (S.V_depol - V)
      = -((V - S.V_depol) * (S.g * ((V - S.V_hyper) * (V - S.V_thresh)) + κ)) := by
  unfold drift; ring

private lemma bracket_pos_hyper {κ : ℝ} (hκ : S.normalizingThreshold < κ) (V : ℝ) :
    0 < S.g * ((V - S.V_thresh) * (V - S.V_depol)) + κ := by
  have hsq : 0 ≤ S.g * (V - (S.V_thresh + S.V_depol) / 2) ^ 2 := mul_nonneg S.hg.le (sq_nonneg _)
  have hid : S.g * ((V - S.V_thresh) * (V - S.V_depol)) + S.normalizingThreshold
      = S.g * (V - (S.V_thresh + S.V_depol) / 2) ^ 2 := by
    unfold normalizingThreshold; ring
  linarith

private lemma bracket_pos_depol {κ : ℝ} (hκ : S.recruitingThreshold < κ) (V : ℝ) :
    0 < S.g * ((V - S.V_hyper) * (V - S.V_thresh)) + κ := by
  have hsq : 0 ≤ S.g * (V - (S.V_hyper + S.V_thresh) / 2) ^ 2 := mul_nonneg S.hg.le (sq_nonneg _)
  have hid : S.g * ((V - S.V_hyper) * (V - S.V_thresh)) + S.recruitingThreshold
      = S.g * (V - (S.V_hyper + S.V_thresh) / 2) ^ 2 := by
    unfold recruitingThreshold; ring
  linarith

/-- **R1, normalization.** Above the normalizing threshold, a cell whose neighbours are held at
`V_hyper` has no equilibrium but `V_hyper`, is driven down from every voltage above it and up
from every voltage below it. -/
theorem normalized_by_polarized_neighbours {κ : ℝ} (hκ : S.normalizingThreshold < κ) (V : ℝ) :
    (S.drift V + κ * (S.V_hyper - V) = 0 ↔ V = S.V_hyper) ∧
      (S.V_hyper < V → S.drift V + κ * (S.V_hyper - V) < 0) ∧
      (V < S.V_hyper → 0 < S.drift V + κ * (S.V_hyper - V)) := by
  have hb := S.bracket_pos_hyper hκ V
  rw [S.clamp_hyper_factor κ V]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h' : (V - S.V_hyper) * (S.g * ((V - S.V_thresh) * (V - S.V_depol)) + κ) = 0 := by
        linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · linarith
    · intro h
      rw [h]; ring
  · intro hV
    have : 0 < (V - S.V_hyper) * (S.g * ((V - S.V_thresh) * (V - S.V_depol)) + κ) :=
      mul_pos (by linarith) hb
    linarith
  · intro hV
    have : (V - S.V_hyper) * (S.g * ((V - S.V_thresh) * (V - S.V_depol)) + κ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hb
    linarith

/-- **R1, sharpness.** At or below the normalizing threshold a depolarized equilibrium (above
`V_thresh`) survives the coupling to polarized neighbours. -/
theorem subcritical_keeps_depolarized_equilibrium {κ : ℝ} (hκ : κ ≤ S.normalizingThreshold) :
    ∃ V : ℝ, S.V_thresh < V ∧ S.drift V + κ * (S.V_hyper - V) = 0 := by
  have hg : S.g ≠ 0 := S.hg.ne'
  have hr : 0 ≤ (S.V_depol - S.V_thresh) ^ 2 - 4 * κ / S.g := by
    have h1 : 4 * κ / S.g ≤ (S.V_depol - S.V_thresh) ^ 2 := by
      rw [div_le_iff₀ S.hg]
      unfold normalizingThreshold at hκ
      linarith
    linarith
  set s := Real.sqrt ((S.V_depol - S.V_thresh) ^ 2 - 4 * κ / S.g) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = (S.V_depol - S.V_thresh) ^ 2 - 4 * κ / S.g := Real.mul_self_sqrt hr
  refine ⟨(S.V_thresh + S.V_depol) / 2 + s / 2, ?_, ?_⟩
  · have := S.h_hi
    linarith
  · rw [S.clamp_hyper_factor]
    have hb : S.g * (((S.V_thresh + S.V_depol) / 2 + s / 2 - S.V_thresh)
        * ((S.V_thresh + S.V_depol) / 2 + s / 2 - S.V_depol)) + κ = 0 := by
      have e : ((S.V_thresh + S.V_depol) / 2 + s / 2 - S.V_thresh)
          * ((S.V_thresh + S.V_depol) / 2 + s / 2 - S.V_depol)
          = (s * s - (S.V_depol - S.V_thresh) ^ 2) / 4 := by ring
      rw [e, hss]
      field_simp
      ring
    rw [hb]; ring

/-- **R1, recruitment (mirror image).** Above the recruiting threshold, a cell whose neighbours
are held at `V_depol` has no equilibrium but `V_depol` and is driven up from every voltage below
it. -/
theorem recruited_by_depolarized_neighbours {κ : ℝ} (hκ : S.recruitingThreshold < κ) (V : ℝ) :
    (S.drift V + κ * (S.V_depol - V) = 0 ↔ V = S.V_depol) ∧
      (V < S.V_depol → 0 < S.drift V + κ * (S.V_depol - V)) := by
  have hb := S.bracket_pos_depol hκ V
  rw [S.clamp_depol_factor κ V]
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have h' : (V - S.V_depol) * (S.g * ((V - S.V_hyper) * (V - S.V_thresh)) + κ) = 0 := by
        linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · linarith
    · intro h
      rw [h]; ring
  · intro hV
    have : (V - S.V_depol) * (S.g * ((V - S.V_hyper) * (V - S.V_thresh)) + κ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hb
    linarith

/-- At or below the recruiting threshold a polarized equilibrium (below `V_thresh`) survives the
coupling to depolarized neighbours. -/
theorem subcritical_keeps_polarized_equilibrium {κ : ℝ} (hκ : κ ≤ S.recruitingThreshold) :
    ∃ V : ℝ, V < S.V_thresh ∧ S.drift V + κ * (S.V_depol - V) = 0 := by
  have hg : S.g ≠ 0 := S.hg.ne'
  have hr : 0 ≤ (S.V_thresh - S.V_hyper) ^ 2 - 4 * κ / S.g := by
    have h1 : 4 * κ / S.g ≤ (S.V_thresh - S.V_hyper) ^ 2 := by
      rw [div_le_iff₀ S.hg]
      unfold recruitingThreshold at hκ
      linarith
    linarith
  set s := Real.sqrt ((S.V_thresh - S.V_hyper) ^ 2 - 4 * κ / S.g) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = (S.V_thresh - S.V_hyper) ^ 2 - 4 * κ / S.g := Real.mul_self_sqrt hr
  refine ⟨(S.V_hyper + S.V_thresh) / 2 - s / 2, ?_, ?_⟩
  · have := S.h_lo
    linarith
  · rw [S.clamp_depol_factor]
    have hb : S.g * (((S.V_hyper + S.V_thresh) / 2 - s / 2 - S.V_hyper)
        * ((S.V_hyper + S.V_thresh) / 2 - s / 2 - S.V_thresh)) + κ = 0 := by
      have e : ((S.V_hyper + S.V_thresh) / 2 - s / 2 - S.V_hyper)
          * ((S.V_hyper + S.V_thresh) / 2 - s / 2 - S.V_thresh)
          = (s * s - (S.V_thresh - S.V_hyper) ^ 2) / 4 := by ring
      rw [e, hss]
      field_simp
      ring
    rw [hb]; ring

/-! ### R2: the deeper well -/

/-- Depth difference of the two wells. -/
theorem potential_gap :
    S.potential S.V_depol - S.potential S.V_hyper
      = S.g * (S.V_depol - S.V_hyper) ^ 3 * (2 * S.V_thresh - S.V_hyper - S.V_depol) / 12 := by
  unfold potential; ring

/-- The polarized well is the deeper one exactly when the threshold lies above the midpoint of
the two stable voltages. -/
theorem polarized_well_deeper_iff :
    S.potential S.V_hyper < S.potential S.V_depol ↔ S.V_hyper + S.V_depol < 2 * S.V_thresh := by
  have hΔ : 0 < S.V_depol - S.V_hyper := by have := S.h_lo; have := S.h_hi; linarith
  have hc : 0 < S.g * (S.V_depol - S.V_hyper) ^ 3 / 12 := by have := S.hg; positivity
  have hgap := S.potential_gap
  have e : S.potential S.V_depol - S.potential S.V_hyper
      = (S.g * (S.V_depol - S.V_hyper) ^ 3 / 12) * (2 * S.V_thresh - S.V_hyper - S.V_depol) := by
    rw [hgap]; ring
  constructor
  · intro h
    have hpos : 0 < (S.g * (S.V_depol - S.V_hyper) ^ 3 / 12)
        * (2 * S.V_thresh - S.V_hyper - S.V_depol) := by linarith
    have := (mul_pos_iff_of_pos_left hc).mp hpos
    linarith
  · intro h
    have hpos : 0 < (S.g * (S.V_depol - S.V_hyper) ^ 3 / 12)
        * (2 * S.V_thresh - S.V_hyper - S.V_depol) := mul_pos hc (by linarith)
    linarith

/-- **R2.** Normalization by polarized neighbours needs less coupling than recruitment by
depolarized neighbours exactly when the polarized well is the deeper one. -/
theorem normalizing_easier_iff_polarized_well_deeper :
    S.normalizingThreshold < S.recruitingThreshold
      ↔ S.potential S.V_hyper < S.potential S.V_depol := by
  rw [S.polarized_well_deeper_iff]
  have hΔ : 0 < S.V_depol - S.V_hyper := by have := S.h_lo; have := S.h_hi; linarith
  have hc : 0 < S.g * (S.V_depol - S.V_hyper) / 4 := by have := S.hg; positivity
  have e : S.recruitingThreshold - S.normalizingThreshold
      = (S.g * (S.V_depol - S.V_hyper) / 4) * (2 * S.V_thresh - S.V_hyper - S.V_depol) := by
    unfold recruitingThreshold normalizingThreshold; ring
  constructor
  · intro h
    have hpos : 0 < (S.g * (S.V_depol - S.V_hyper) / 4)
        * (2 * S.V_thresh - S.V_hyper - S.V_depol) := by linarith
    have := (mul_pos_iff_of_pos_left hc).mp hpos
    linarith
  · intro h
    have hpos : 0 < (S.g * (S.V_depol - S.V_hyper) / 4)
        * (2 * S.V_thresh - S.V_hyper - S.V_depol) := mul_pos hc (by linarith)
    linarith

/-! ### R3: no mixed equilibria under strong mean-field coupling -/

/-- One-sided Lipschitz bound of the cubic drift: its slope never exceeds `maxSlope`. -/
theorem drift_one_sided_lipschitz (x y : ℝ) :
    (S.drift x - S.drift y) * (x - y) ≤ S.maxSlope * (x - y) ^ 2 := by
  set c := (S.V_hyper + S.V_thresh + S.V_depol) / 3 with hc
  have hid : S.maxSlope * (x - y) ^ 2 - (S.drift x - S.drift y) * (x - y)
      = S.g * ((x - y) ^ 2 * ((x - c) ^ 2 + (x - c) * (y - c) + (y - c) ^ 2)) := by
    unfold maxSlope drift; rw [hc]; ring
  have hq : 0 ≤ (x - c) ^ 2 + (x - c) * (y - c) + (y - c) ^ 2 := by
    nlinarith [sq_nonneg ((x - c) + (y - c)), sq_nonneg (x - c), sq_nonneg (y - c)]
  have hnn : 0 ≤ S.g * ((x - y) ^ 2 * ((x - c) ^ 2 + (x - c) * (y - c) + (y - c) ^ 2)) :=
    mul_nonneg S.hg.le (mul_nonneg (sq_nonneg _) hq)
  linarith

/-- **R3.** `n` cells, every pair coupled with the same conductance `w`. If `n w` exceeds the
largest slope of the drift, an equilibrium of the coupled tissue has every cell at the same
voltage, and that voltage is one of the three single-cell equilibria: no mixed state is an
equilibrium. -/
theorem meanfield_equilibria_uniform {n : ℕ} {w : ℝ} (hw : S.maxSlope < n * w)
    (V : Fin n → ℝ) (heq : ∀ i, S.drift (V i) + ∑ j, w * (V j - V i) = 0) :
    (∀ i k, V i = V k) ∧ ∀ i, V i = S.V_hyper ∨ V i = S.V_thresh ∨ V i = S.V_depol := by
  have hsum : ∀ i, ∑ j, w * (V j - V i) = w * (∑ j, V j) - n * w * V i := by
    intro i
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have huni : ∀ i k, V i = V k := by
    intro i k
    have hi := heq i
    have hk := heq k
    rw [hsum] at hi hk
    have hdiff : S.drift (V i) - S.drift (V k) = n * w * (V i - V k) := by linarith
    have hL := S.drift_one_sided_lipschitz (V i) (V k)
    rw [hdiff] at hL
    have hsq : (n * w - S.maxSlope) * (V i - V k) ^ 2 ≤ 0 := by nlinarith
    have hpos : 0 < n * w - S.maxSlope := by linarith
    have hz : (V i - V k) ^ 2 ≤ 0 := by
      by_contra hcon
      have := mul_pos hpos (not_le.mp hcon)
      linarith
    have hz' : (V i - V k) ^ 2 = 0 := le_antisymm hz (sq_nonneg _)
    have : V i - V k = 0 := by simpa using hz'
    linarith
  refine ⟨huni, ?_⟩
  intro i
  have hi := heq i
  have hzero : ∑ j, w * (V j - V i) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [huni j i]; ring
  rw [hzero, add_zero] at hi
  exact (S.drift_eq_zero_iff (V i)).mp hi

/-- Two coupled cells are the case `n = 2` of R3. -/
theorem two_cell_equilibria_uniform {w : ℝ} (hw : S.maxSlope < 2 * w) (V₁ V₂ : ℝ)
    (h₁ : S.drift V₁ + w * (V₂ - V₁) = 0) (h₂ : S.drift V₂ + w * (V₁ - V₂) = 0) :
    V₁ = V₂ ∧ (V₁ = S.V_hyper ∨ V₁ = S.V_thresh ∨ V₁ = S.V_depol) := by
  have hdiff : S.drift V₁ - S.drift V₂ = 2 * w * (V₁ - V₂) := by linarith
  have hL := S.drift_one_sided_lipschitz V₁ V₂
  rw [hdiff] at hL
  have hsq : (2 * w - S.maxSlope) * (V₁ - V₂) ^ 2 ≤ 0 := by nlinarith
  have hpos : 0 < 2 * w - S.maxSlope := by linarith
  have hz : (V₁ - V₂) ^ 2 ≤ 0 := by
    by_contra hcon
    have := mul_pos hpos (not_le.mp hcon)
    linarith
  have hz' : (V₁ - V₂) ^ 2 = 0 := le_antisymm hz (sq_nonneg _)
  have h12 : V₁ = V₂ := by
    have : V₁ - V₂ = 0 := by simpa using hz'
    linarith
  refine ⟨h12, ?_⟩
  rw [h12] at h₁
  have : S.drift V₂ = 0 := by linarith
  rw [h12]
  exact (S.drift_eq_zero_iff V₂).mp this

/-- **Sharpness of R3 for two cells and a threshold at the midpoint.** Below the bound a mixed
equilibrium exists: one cell above the threshold and one below. -/
theorem two_cell_symmetric_mixed_equilibrium (hsym : 2 * S.V_thresh = S.V_hyper + S.V_depol)
    {w : ℝ} (hw : 2 * w < S.maxSlope) :
    ∃ V₁ V₂ : ℝ, V₂ < S.V_thresh ∧ S.V_thresh < V₁ ∧
      S.drift V₁ + w * (V₂ - V₁) = 0 ∧ S.drift V₂ + w * (V₁ - V₂) = 0 := by
  have hg : S.g ≠ 0 := S.hg.ne'
  set h := (S.V_depol - S.V_hyper) / 2 with hh
  have hM : S.maxSlope = S.g * h ^ 2 := by
    have e1 : S.V_thresh - S.V_hyper = h := by rw [hh]; linarith
    have e2 : S.V_depol - S.V_thresh = h := by rw [hh]; linarith
    have e3 : S.V_depol - S.V_hyper = 2 * h := by rw [hh]; ring
    unfold maxSlope
    rw [e1, e2, e3]; ring
  have hr : 0 < h ^ 2 - 2 * w / S.g := by
    have : 2 * w / S.g < h ^ 2 := by
      rw [div_lt_iff₀ S.hg]
      rw [hM] at hw
      linarith
    linarith
  set s := Real.sqrt (h ^ 2 - 2 * w / S.g) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hr
  have hss : s * s = h ^ 2 - 2 * w / S.g := Real.mul_self_sqrt hr.le
  have el : S.V_hyper = S.V_thresh - h := by rw [hh]; linarith
  have ed : S.V_depol = S.V_thresh + h := by rw [hh]; linarith
  have hkey : S.g * (s * s - h ^ 2) + 2 * w = 0 := by
    rw [hss]; field_simp; ring
  refine ⟨S.V_thresh + s, S.V_thresh - s, by linarith, by linarith, ?_, ?_⟩
  · have e : S.drift (S.V_thresh + s) + w * (S.V_thresh - s - (S.V_thresh + s))
        = -(s * (S.g * (s * s - h ^ 2) + 2 * w)) := by
      unfold drift; rw [el, ed]; ring
    rw [e, hkey]; ring
  · have e : S.drift (S.V_thresh - s) + w * (S.V_thresh + s - (S.V_thresh - s))
        = s * (S.g * (s * s - h ^ 2) + 2 * w) := by
      unfold drift; rw [el, ed]; ring
    rw [e, hkey]; ring

end BistableVmem

/-- **Neighbour normalization law.** For a bistable cell `S`: (1) coupling above
`g (V_depol - V_thresh)^2 / 4` to neighbours held at the polarized voltage leaves the polarized
voltage as the only equilibrium and gives a downward drift from every voltage above it, and at or
below that coupling a depolarized equilibrium survives; (2) that coupling is smaller than the one
needed for recruitment by depolarized neighbours exactly when the polarized well is deeper;
(3) in a tissue of `n` cells coupled all-to-all with conductance `w`, `n w` above the largest
slope of the drift leaves only uniform equilibria at one of the three single-cell equilibria. -/
theorem neighbour_normalization_law (S : BistableVmem) :
    (∀ κ : ℝ, S.g * (S.V_depol - S.V_thresh) ^ 2 / 4 < κ → ∀ V : ℝ,
        (S.drift V + κ * (S.V_hyper - V) = 0 ↔ V = S.V_hyper) ∧
        (S.V_hyper < V → S.drift V + κ * (S.V_hyper - V) < 0)) ∧
    (∀ κ : ℝ, κ ≤ S.g * (S.V_depol - S.V_thresh) ^ 2 / 4 →
        ∃ V : ℝ, S.V_thresh < V ∧ S.drift V + κ * (S.V_hyper - V) = 0) ∧
    (S.g * (S.V_depol - S.V_thresh) ^ 2 / 4 < S.g * (S.V_thresh - S.V_hyper) ^ 2 / 4
        ↔ S.potential S.V_hyper < S.potential S.V_depol) ∧
    (∀ (n : ℕ) (w : ℝ), S.maxSlope < n * w → ∀ V : Fin n → ℝ,
        (∀ i, S.drift (V i) + ∑ j, w * (V j - V i) = 0) →
        (∀ i k, V i = V k) ∧ ∀ i, V i = S.V_hyper ∨ V i = S.V_thresh ∨ V i = S.V_depol) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro κ hκ V
    have h := S.normalized_by_polarized_neighbours (κ := κ) hκ V
    exact ⟨h.1, h.2.1⟩
  · intro κ hκ
    exact S.subcritical_keeps_depolarized_equilibrium (κ := κ) hκ
  · exact S.normalizing_easier_iff_polarized_well_deeper
  · intro n w hw V heq
    exact S.meanfield_equilibria_uniform hw V heq

/-- The voltages used as an illustration by the registry law and by the private anatomical
compiler (`-65`, `-42`, `-20` mV, `g = 1`); assumed, not measured. -/
def illustrative : BistableVmem where
  V_hyper := -65
  V_thresh := -42
  V_depol := -20
  g := 1
  h_lo := by norm_num
  h_hi := by norm_num
  hg := by norm_num

/-- A model instance: a bistable cell together with a coupling to polarized neighbours above its
normalizing threshold (the premise of part (1) of the law). -/
structure Instance where
  cell : BistableVmem
  κ : ℝ
  strong : cell.g * (cell.V_depol - cell.V_thresh) ^ 2 / 4 < κ

/-- Non-vacuity: the illustrative cell with `κ = 122` (its normalizing threshold is `121`). -/
theorem witness : Nonempty Instance :=
  ⟨⟨illustrative, 122, by norm_num [illustrative]⟩⟩

/-- With the illustrative voltages the polarized well is the deeper one (the threshold, `-42`, is
above the midpoint `-42.5`), so normalization needs less coupling than recruitment:
`121 < 132.25`. -/
theorem illustrative_polarized_deeper :
    illustrative.normalizingThreshold < illustrative.recruitingThreshold := by
  norm_num [BistableVmem.normalizingThreshold, BistableVmem.recruitingThreshold, illustrative]

end

end Delphi.LeanBio.Cancer.BistableNormalization
