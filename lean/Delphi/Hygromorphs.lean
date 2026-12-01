/-
Copyright (c) 2026 Joel Dietz, Amit Shenoy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz, Amit Shenoy
-/
/-
# Bilayer curvature from a strain mismatch (Timoshenko 1925)

A two-layer strip whose layers change length by different amounts bends. Timoshenko derived the
curvature for a bimetal thermostat (J. Opt. Soc. Am. 11, 233, 1925); Reyssat and Mahadevan (2009)
apply the same formula to pine cone scales with the thermal strain replaced by a swelling strain.
This module is a port of the bilayer-curvature section of the Lean-checked plant-hygromorph claims in
`claim-sources/thompson-growth-form/lean/ThompsonLaws/Hygromorphs.lean` (claim
`hygromorph-bilayer-curvature`), so that the law is served by the registry. The statements are
unchanged; the witness is new.

## What is proved

* `bilayerCurvature_ofEquilibrium`: for a two-layer Euler–Bernoulli strip, force balance, moment
  balance and strain compatibility at the bonded interface leave exactly one curvature, and it is
  Timoshenko's coefficient times the strain mismatch.
* `bilayerCurvature_linear`, `bilayerCurvature_zero`: the curvature is proportional to the mismatch
  and vanishes without one.
* `bilayerCurvature_symmetric`: equal thicknesses and equal moduli give `κ = (3/2) Δε / h`.
* `timoshenkoCoefficient_pos`, `bilayerCurvature_sign`: for positive thickness and ratios the layer
  that lengthens more ends up on the convex side.
* `bilayerCurvature_ofEquilibrium_witness`: the three balance conditions can be met with positive
  thicknesses and moduli and a non-zero curvature, so the theorem is not vacuous.

## What is assumed, not proved

* Linear elasticity, small strains, and Euler–Bernoulli kinematics (plane sections, a slender strip
  bending in one direction). A wide strip, which curves across its width as well, is outside it.
* The layers are perfectly bonded and each has one uniform strain. A graded interface, a moisture
  gradient through a layer, or creep is outside it.
* Nothing is said about where the strain mismatch comes from. Whether a given pine cone scale, printed
  strip or bimetal meets the assumptions is a measurement, not a consequence of this module.
-/
import Mathlib

open Real

namespace Delphi.Hygromorphs

noncomputable section

/-- Timoshenko's geometric coefficient for a two-layer strip of total thickness `h`, thickness
ratio `m = h₁/h₂` and modulus ratio `n = E₁/E₂`. The curvature is this coefficient times the
strain mismatch. -/
def timoshenkoCoefficient (h m n : ℝ) : ℝ :=
  (1 / h) * (6 * (1 + m) ^ 2) / (3 * (1 + m) ^ 2 + (1 + m * n) * (m ^ 2 + 1 / (m * n)))

/-- Curvature of the bilayer under a strain mismatch `Δε` between its layers. -/
def bilayerCurvature (h m n Δε : ℝ) : ℝ := timoshenkoCoefficient h m n * Δε

/-- The curvature is proportional to the mismatch. -/
theorem bilayerCurvature_linear (h m n c Δε : ℝ) :
    bilayerCurvature h m n (c * Δε) = c * bilayerCurvature h m n Δε := by
  unfold bilayerCurvature; ring

/-- No mismatch, no curvature. -/
theorem bilayerCurvature_zero (h m n : ℝ) : bilayerCurvature h m n 0 = 0 := by
  simp [bilayerCurvature]

/-- Equal thicknesses and moduli (`m = n = 1`): `κ = (3/2) Δε / h`. -/
theorem bilayerCurvature_symmetric (h Δε : ℝ) (hh : h ≠ 0) :
    bilayerCurvature h 1 1 Δε = 3 / 2 * Δε / h := by
  unfold bilayerCurvature timoshenkoCoefficient
  field_simp
  ring

/-- For positive thickness and ratios the coefficient is positive. -/
theorem timoshenkoCoefficient_pos (h m n : ℝ) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) :
    0 < timoshenkoCoefficient h m n := by
  unfold timoshenkoCoefficient
  positivity

/-- Hence the curvature has the sign of the mismatch: the layer that lengthens more ends up on
the convex side. -/
theorem bilayerCurvature_sign (h m n Δε : ℝ) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) :
    (0 < Δε → 0 < bilayerCurvature h m n Δε) ∧
      (Δε < 0 → bilayerCurvature h m n Δε < 0) ∧
      (Δε = 0 → bilayerCurvature h m n Δε = 0) := by
  have hc := timoshenkoCoefficient_pos h m n hh hm hn
  unfold bilayerCurvature
  refine ⟨fun hε => mul_pos hc hε, fun hε => mul_neg_of_pos_of_neg hc hε, fun hε => ?_⟩
  simp [hε]

/-- Derivation of Timoshenko's formula from the equilibrium of a two-layer Euler–Bernoulli strip
(per unit width). Layer 1 (thickness `h₁`, modulus `E₁`, eigenstrain `ε₁`) sits on top of layer 2
(`h₂`, `E₂`, `ε₂`); `P₁`, `P₂` are the resultant axial forces in the layers and `κ` the common
curvature, positive when the top is stretched. The hypotheses are: force balance (`P₁ + P₂ = 0`);
moment balance about the interface, the couple of the axial forces against the layers' bending
moments `Eᵢ hᵢ³ κ / 12`; and strain compatibility at the bonded interface, where each layer's strain
is its eigenstrain plus the membrane strain `Pᵢ/(Eᵢ hᵢ)` plus the bending strain `κ y` at the
interface's offset `y` from the layer's own mid-plane (`−h₁/2` for the top layer, `+h₂/2` for the
bottom one). The unique curvature satisfying them is Timoshenko's. -/
theorem bilayerCurvature_ofEquilibrium (h₁ h₂ E₁ E₂ ε₁ ε₂ P₁ P₂ κ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hforce : P₁ + P₂ = 0)
    (hmoment : P₁ * (h₁ + h₂) / 2 + κ * (E₁ * h₁ ^ 3 / 12 + E₂ * h₂ ^ 3 / 12) = 0)
    (hcompat : ε₁ + P₁ / (E₁ * h₁) - κ * h₁ / 2 = ε₂ + P₂ / (E₂ * h₂) + κ * h₂ / 2) :
    κ = bilayerCurvature (h₁ + h₂) (h₁ / h₂) (E₁ / E₂) (ε₁ - ε₂) := by
  have hh : h₁ + h₂ ≠ 0 := by positivity
  have hP₂ : P₂ = -P₁ := by linarith
  subst hP₂
  have hP₁ : P₁ = -(2 * κ * (E₁ * h₁ ^ 3 / 12 + E₂ * h₂ ^ 3 / 12)) / (h₁ + h₂) := by
    rw [eq_div_iff hh]
    linear_combination 2 * hmoment
  subst hP₁
  -- the compatibility condition read as `Δε = κ · D`
  have hD : ε₁ - ε₂ = κ * ((h₁ + h₂) / 2
      + 2 * (E₁ * h₁ ^ 3 / 12 + E₂ * h₂ ^ 3 / 12) / (h₁ + h₂)
        * (1 / (E₁ * h₁) + 1 / (E₂ * h₂))) := by
    linear_combination hcompat
  -- Timoshenko's coefficient is `1 / D`
  have hcoef : timoshenkoCoefficient (h₁ + h₂) (h₁ / h₂) (E₁ / E₂) * ((h₁ + h₂) / 2
      + 2 * (E₁ * h₁ ^ 3 / 12 + E₂ * h₂ ^ 3 / 12) / (h₁ + h₂)
        * (1 / (E₁ * h₁) + 1 / (E₂ * h₂))) = 1 := by
    unfold timoshenkoCoefficient
    field_simp
    ring
  unfold bilayerCurvature
  rw [hD]
  linear_combination (-κ) * hcoef

/-- Non-vacuity: two unit layers of unit modulus, a mismatch of 4/3 and axial forces of ∓1/6 satisfy
force balance, moment balance and compatibility with curvature 1. -/
theorem bilayerCurvature_ofEquilibrium_witness :
    ∃ h₁ h₂ E₁ E₂ ε₁ ε₂ P₁ P₂ κ : ℝ, 0 < h₁ ∧ 0 < h₂ ∧ 0 < E₁ ∧ 0 < E₂ ∧ κ ≠ 0 ∧
      P₁ + P₂ = 0 ∧
      P₁ * (h₁ + h₂) / 2 + κ * (E₁ * h₁ ^ 3 / 12 + E₂ * h₂ ^ 3 / 12) = 0 ∧
      ε₁ + P₁ / (E₁ * h₁) - κ * h₁ / 2 = ε₂ + P₂ / (E₂ * h₂) + κ * h₂ / 2 := by
  refine ⟨1, 1, 1, 1, 4 / 3, 0, -(1 / 6), 1 / 6, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end

end Delphi.Hygromorphs
