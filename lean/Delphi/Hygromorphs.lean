/-
Copyright (c) 2026 Joel Dietz, Amit Shenoy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz, Amit Shenoy
-/
/-
# Bilayer curvature from a strain mismatch (Timoshenko 1925) — narrow-strip & plane-strain wide-strip

A two-layer strip whose layers change length by different amounts bends. Timoshenko derived the
curvature for a narrow bimetal thermostat in uniaxial plane stress (J. Opt. Soc. Am. 11, 233, 1925);
Reyssat and Mahadevan (2009) apply the same formula to pine cone scales with the thermal strain
replaced by a swelling strain.

Finite-element comparison against CalculiX 2.24 (`tracks/compare/bilayer/REPORT.md`, 2026-12-01)
confirmed Timoshenko's formula to 0.0015% on 25 narrow strips (`w ≪ h`), and showed that a wide
strip held flat across its width (plane strain, `ε_z = 0`, equal Poisson's ratio `ν`) curls
`(1 + ν)` times tighter (`1.300×` at `ν = 0.3`), with 13 of 25 wide-strip designs exceeding the
narrow-strip ceiling `3 Δε / (2 h)` (and a strip as wide as it is thick, `w / h = 1`, already 6.5%
over). This module proves both regimes from equilibrium, including their ceilings, optimality
conditions, and the fact that every optimal plane-strain strip with `ν > 0` strictly exceeds the
narrow-strip ceiling.

## What is proved

### Narrow strip (plane stress, free lateral strain, `w ≪ h`)
* `bilayerCurvature_ofEquilibrium`: force balance, moment balance and interface strain compatibility
  leave exactly one curvature, `bilayerCurvature (h₁ + h₂) (h₁ / h₂) (E₁ / E₂) (ε₁ - ε₂)`.
* `bilayerCurvature_linear`, `bilayerCurvature_zero`, `bilayerCurvature_symmetric`,
  `timoshenkoCoefficient_pos`, `bilayerCurvature_sign`: linearity, symmetry (`m = n = 1`), positivity.
* `timoshenkoCoefficient_le`, `timoshenkoCoefficient_eq_of_optimal`, `bilayerCurvature_optimal`,
  `bilayerCurvature_le_ceiling`, `bilayerCurvature_impossible_above_ceiling`: for every `h, m, n > 0`,
  `timoshenkoCoefficient h m n ≤ 3 / (2 * h)` with equality iff `m ^ 2 * n = 1`, so no choice of
  layer thicknesses or Young's moduli exceeds `κ = (3 / (2 * h)) * Δε` in plane stress.
* `bilayerCurvature_ofEquilibrium_witness`: concrete non-vacuity witness (`κ = 1`).

### Wide strip (plane strain, zero lateral strain `ε_z = 0`, `w ≫ h`, equal Poisson's ratio `ν`)
* `bilayerCurvature_planeStrain_ofEquilibrium`: with transverse strain restrained (`ε_z = 0`), each
  layer has effective plane-strain modulus `Eᵢ' = Eᵢ / (1 - ν²)` (preserving `n = E₁' / E₂' = E₁ / E₂`)
  and effective longitudinal eigenstrain `(1 + ν) εᵢ`, forcing
  `κ = (1 + ν) * bilayerCurvature (h₁ + h₂) (h₁ / h₂) (E₁ / E₂) (ε₁ - ε₂)`.
* `bilayerCurvature_planeStrain_le`, `bilayerCurvature_planeStrain_optimal`,
  `bilayerCurvature_planeStrain_impossible_above_ceiling`: the exact plane-strain ceiling is
  `κ ≤ (3 * (1 + ν) / (2 * h)) * Δε`, attained at `m ^ 2 * n = 1` (at `ν = 0.3`, `1.300×` the
  narrow-strip ceiling, matching CalculiX to seven digits).
* `bilayerCurvature_planeStrain_exceeds_narrow_ceiling`: for any `ν > 0` and `Δε > 0`, an optimal
  plane-strain strip (`m ^ 2 * n = 1`) strictly exceeds the narrow-strip ceiling `(3 / (2 * h)) * Δε`.
* `bilayerCurvature_planeStrain_ofEquilibrium_witness`: concrete non-vacuity witness at `ν = 3/10`
  (`κ = 13/10 = 1.3`).

## What is assumed, not proved

* Linear elasticity, small strains, and Euler–Bernoulli kinematics (plane sections).
* Narrow-strip theorems require uniaxial plane stress (`w ≪ h`, free lateral contraction/expansion);
  wide-strip theorems require plane strain (`ε_z = 0`, equal Poisson's ratio `ν ∈ (-1, 1)`). Strips of
  intermediate aspect ratio (`0.3 ≲ w / h ≲ 10`) or with unequal Poisson's ratios lie outside both
  closed forms.
* The layers are perfectly bonded and each carries one uniform eigenstrain. A graded interface, a
  moisture or temperature gradient through a layer, or creep is outside both laws.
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

/-! ### Narrow-strip (plane-stress) ceiling and optimality -/

private lemma amgm_step {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (1 + m) ^ 2 ≤ (1 + m * n) * (m ^ 2 + 1 / (m * n)) := by
  have hmn : 0 < m * n := mul_pos hm hn
  have hsq : 0 ≤ (m ^ 2 * n - 1) ^ 2 / (m * n) := by positivity
  have hid : (1 + m * n) * (m ^ 2 + 1 / (m * n)) - (1 + m) ^ 2 =
      (m ^ 2 * n - 1) ^ 2 / (m * n) := by
    field_simp
    ring
  linarith

/-- Narrow-strip modulus-independent ceiling: for any positive total thickness `h`, thickness ratio
`m = h₁/h₂`, and modulus ratio `n = E₁/E₂`, Timoshenko's geometric coefficient obeys
`timoshenkoCoefficient h m n ≤ 3 / (2 * h)`. Valid in uniaxial plane stress (`w ≪ h`). -/
theorem timoshenkoCoefficient_le (h m n : ℝ) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) :
    timoshenkoCoefficient h m n ≤ 3 / (2 * h) := by
  unfold timoshenkoCoefficient
  have hstep := amgm_step hm hn
  have hden_lb : 4 * (1 + m) ^ 2 ≤ 3 * (1 + m) ^ 2 + (1 + m * n) * (m ^ 2 + 1 / (m * n)) := by
    linarith
  have h1m_pos : 0 < (1 + m) ^ 2 := by positivity
  have hden_pos : 0 < 3 * (1 + m) ^ 2 + (1 + m * n) * (m ^ 2 + 1 / (m * n)) := by linarith
  have h2h_pos : 0 < 2 * h := by positivity
  rw [div_le_div_iff₀ hden_pos h2h_pos]
  have hrew : (1 / h) * (6 * (1 + m) ^ 2) * (2 * h) = 12 * (1 + m) ^ 2 := by
    field_simp
    ring
  rw [hrew]
  linarith

/-- Optimality condition: whenever `m ^ 2 * n = 1` (equal flexural stiffness per unit width,
`E₁ h₁² = E₂ h₂²`), the narrow-strip ceiling `3 / (2 * h)` is attained. -/
theorem timoshenkoCoefficient_eq_of_optimal (h m n : ℝ) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n)
    (hopt : m ^ 2 * n = 1) :
    timoshenkoCoefficient h m n = 3 / (2 * h) := by
  unfold timoshenkoCoefficient
  have hn_eq : n = 1 / m ^ 2 := by
    have hm2 : m ^ 2 ≠ 0 := by positivity
    field_simp [hm2]
    linarith
  subst hn_eq
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have h1m_ne : (1 + m) ^ 2 ≠ 0 := by positivity
  field_simp [hm_ne, hh_ne, h1m_ne]
  ring

/-- At the optimal stiffness-thickness matching `m ^ 2 * n = 1`, the narrow-strip curvature is
`(3 / 2) * Δε / h`, independent of the modulus ratio `n`. -/
theorem bilayerCurvature_optimal (h m n Δε : ℝ) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n)
    (hopt : m ^ 2 * n = 1) :
    bilayerCurvature h m n Δε = 3 / 2 * Δε / h := by
  unfold bilayerCurvature
  rw [timoshenkoCoefficient_eq_of_optimal h m n hh hm hn hopt]
  ring

/-- Narrow-strip curvature ceiling: for `0 ≤ Δε`, `bilayerCurvature h m n Δε ≤ (3 / (2 * h)) * Δε`. -/
theorem bilayerCurvature_le_ceiling (h m n Δε : ℝ) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n)
    (hΔε : 0 ≤ Δε) :
    bilayerCurvature h m n Δε ≤ 3 / (2 * h) * Δε := by
  unfold bilayerCurvature
  exact mul_le_mul_of_nonneg_right (timoshenkoCoefficient_le h m n hh hm hn) hΔε

/-- Narrow-strip impossibility above the ceiling: if a claimed curvature exceeds `3 / (2 * h) * Δε`,
no narrow-strip design (`m, n > 0`) in uniaxial plane stress can achieve it. -/
theorem bilayerCurvature_impossible_above_ceiling (h m n Δε κ_claimed : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hΔε : 0 ≤ Δε)
    (hclaim : 3 / (2 * h) * Δε < κ_claimed) :
    bilayerCurvature h m n Δε ≠ κ_claimed := by
  have hle := bilayerCurvature_le_ceiling h m n Δε hh hm hn hΔε
  linarith

/-! ### Wide-strip (plane-strain, `ε_z = 0`, equal Poisson's ratio `ν`) regime -/

/-- Wide-strip (plane-strain) bilayer curvature for two layers sharing Poisson's ratio `ν`
(`-1 < ν < 1`), held flat across the width (`ε_z = 0`). Restraining transverse contraction/expansion
multiplies the uniaxial Timoshenko curvature by `1 + ν`. -/
def planeStrainBilayerCurvature (h m n ν Δε : ℝ) : ℝ :=
  (1 + ν) * bilayerCurvature h m n Δε

/-- Derivation of the wide-strip (plane-strain) curvature from equilibrium of a two-layer
Euler–Bernoulli plate restrained across its width (`ε_z = 0`), where both layers share Poisson's
ratio `ν` with `-1 < ν` and `ν < 1`. In plane strain, the transverse stress `σ_z = ν σ_x - Eᵢ εᵢ`
gives effective longitudinal modulus `Eᵢ' = Eᵢ / (1 - ν²)` (preserving `E₁' / E₂' = E₁ / E₂`) and
effective longitudinal eigenstrain `εᵢ' = (1 + ν) εᵢ`. Force balance, moment balance, and interface
strain compatibility then uniquely force
`κ = (1 + ν) * bilayerCurvature (h₁ + h₂) (h₁ / h₂) (E₁ / E₂) (ε₁ - ε₂)`. -/
theorem bilayerCurvature_planeStrain_ofEquilibrium
    (h₁ h₂ E₁ E₂ ν ε₁ ε₂ P₁ P₂ κ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hν_lo : -1 < ν) (hν_hi : ν < 1)
    (hforce : P₁ + P₂ = 0)
    (hmoment : P₁ * (h₁ + h₂) / 2 +
      κ * ((E₁ / (1 - ν ^ 2)) * h₁ ^ 3 / 12 + (E₂ / (1 - ν ^ 2)) * h₂ ^ 3 / 12) = 0)
    (hcompat : (1 + ν) * ε₁ + (1 - ν ^ 2) * P₁ / (E₁ * h₁) - κ * h₁ / 2 =
      (1 + ν) * ε₂ + (1 - ν ^ 2) * P₂ / (E₂ * h₂) + κ * h₂ / 2) :
    κ = planeStrainBilayerCurvature (h₁ + h₂) (h₁ / h₂) (E₁ / E₂) ν (ε₁ - ε₂) := by
  have h1mν2 : 0 < 1 - ν ^ 2 := by nlinarith
  have hE₁' : 0 < E₁ / (1 - ν ^ 2) := div_pos hE₁ h1mν2
  have hE₂' : 0 < E₂ / (1 - ν ^ 2) := div_pos hE₂ h1mν2
  have hcompat' : (1 + ν) * ε₁ + P₁ / ((E₁ / (1 - ν ^ 2)) * h₁) - κ * h₁ / 2 =
      (1 + ν) * ε₂ + P₂ / ((E₂ / (1 - ν ^ 2)) * h₂) + κ * h₂ / 2 := by
    have h1 : P₁ / ((E₁ / (1 - ν ^ 2)) * h₁) = (1 - ν ^ 2) * P₁ / (E₁ * h₁) := by
      field_simp
    have h2 : P₂ / ((E₂ / (1 - ν ^ 2)) * h₂) = (1 - ν ^ 2) * P₂ / (E₂ * h₂) := by
      field_simp
    rw [h1, h2]
    exact hcompat
  have heq := bilayerCurvature_ofEquilibrium h₁ h₂ (E₁ / (1 - ν ^ 2)) (E₂ / (1 - ν ^ 2))
    ((1 + ν) * ε₁) ((1 + ν) * ε₂) P₁ P₂ κ hh₁ hh₂ hE₁' hE₂' hforce hmoment hcompat'
  have hratio : (E₁ / (1 - ν ^ 2)) / (E₂ / (1 - ν ^ 2)) = E₁ / E₂ := by
    have hne : 1 - ν ^ 2 ≠ 0 := ne_of_gt h1mν2
    field_simp [hne]
  have hdiff : (1 + ν) * ε₁ - (1 + ν) * ε₂ = (1 + ν) * (ε₁ - ε₂) := by ring
  rw [hratio, hdiff, bilayerCurvature_linear] at heq
  exact heq

/-- Non-vacuity for the plane-strain wide-strip law: two unit layers of unit modulus with Poisson's
ratio `ν = 3/10` (0.3), eigenstrain mismatch `4/3`, and axial forces `∓5/21` satisfy plane-strain
force balance, moment balance, and interface compatibility with curvature `κ = 13/10` (`1.300`,
matching the `1 + ν` factor over the narrow-strip witness `κ = 1`). -/
theorem bilayerCurvature_planeStrain_ofEquilibrium_witness :
    ∃ h₁ h₂ E₁ E₂ ν ε₁ ε₂ P₁ P₂ κ : ℝ,
      0 < h₁ ∧ 0 < h₂ ∧ 0 < E₁ ∧ 0 < E₂ ∧ -1 < ν ∧ ν < 1 ∧ κ ≠ 0 ∧
      P₁ + P₂ = 0 ∧
      P₁ * (h₁ + h₂) / 2 +
        κ * ((E₁ / (1 - ν ^ 2)) * h₁ ^ 3 / 12 + (E₂ / (1 - ν ^ 2)) * h₂ ^ 3 / 12) = 0 ∧
      (1 + ν) * ε₁ + (1 - ν ^ 2) * P₁ / (E₁ * h₁) - κ * h₁ / 2 =
        (1 + ν) * ε₂ + (1 - ν ^ 2) * P₂ / (E₂ * h₂) + κ * h₂ / 2 := by
  refine ⟨1, 1, 1, 1, 3 / 10, 4 / 3, 0, -(5 / 21), 5 / 21, 13 / 10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Wide-strip (plane-strain) curvature ceiling: for equal Poisson's ratio `ν > -1` and `0 ≤ Δε`,
`planeStrainBilayerCurvature h m n ν Δε ≤ (3 * (1 + ν) / (2 * h)) * Δε` independently of `m` and
`n`. At `ν = 0.3` this is `1.300 × (3 / (2 * h)) * Δε`. -/
theorem bilayerCurvature_planeStrain_le (h m n ν Δε : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hν : -1 < ν) (hΔε : 0 ≤ Δε) :
    planeStrainBilayerCurvature h m n ν Δε ≤ (3 * (1 + ν) / (2 * h)) * Δε := by
  unfold planeStrainBilayerCurvature
  have h1ν : 0 ≤ 1 + ν := by linarith
  have hle := bilayerCurvature_le_ceiling h m n Δε hh hm hn hΔε
  have hmul := mul_le_mul_of_nonneg_left hle h1ν
  have hrew : (1 + ν) * (3 / (2 * h) * Δε) = 3 * (1 + ν) / (2 * h) * Δε := by ring
  linarith

/-- At optimal stiffness-thickness matching `m ^ 2 * n = 1`, the wide-strip (plane-strain)
curvature attains the ceiling `(3 * (1 + ν) / (2 * h)) * Δε`. -/
theorem bilayerCurvature_planeStrain_optimal (h m n ν Δε : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hopt : m ^ 2 * n = 1) :
    planeStrainBilayerCurvature h m n ν Δε = (3 * (1 + ν) / (2 * h)) * Δε := by
  unfold planeStrainBilayerCurvature
  rw [bilayerCurvature_optimal h m n Δε hh hm hn hopt]
  ring

/-- Wide-strip impossibility above the plane-strain ceiling: no choice of `m, n > 0` in plane strain
with shared Poisson's ratio `ν > -1` can exceed `(3 * (1 + ν) / (2 * h)) * Δε`. -/
theorem bilayerCurvature_planeStrain_impossible_above_ceiling
    (h m n ν Δε κ_claimed : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hν : -1 < ν) (hΔε : 0 ≤ Δε)
    (hclaim : (3 * (1 + ν) / (2 * h)) * Δε < κ_claimed) :
    planeStrainBilayerCurvature h m n ν Δε ≠ κ_claimed := by
  have hle := bilayerCurvature_planeStrain_le h m n ν Δε hh hm hn hν hΔε
  linarith

/-- Strict exceedance of the narrow-strip ceiling: for any positive Poisson's ratio `ν > 0` and
positive mismatch `Δε > 0`, an optimal wide strip (`m ^ 2 * n = 1`, plane strain) strictly exceeds
the narrow-strip ceiling `(3 / (2 * h)) * Δε`. This formalizes why the narrow-strip ceiling must
carry a width/plane-stress scope condition. -/
theorem bilayerCurvature_planeStrain_exceeds_narrow_ceiling (h m n ν Δε : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hν : 0 < ν) (hΔε : 0 < Δε)
    (hopt : m ^ 2 * n = 1) :
    3 / (2 * h) * Δε < planeStrainBilayerCurvature h m n ν Δε := by
  rw [bilayerCurvature_planeStrain_optimal h m n ν Δε hh hm hn hopt]
  have hpos : 0 < 3 * ν / (2 * h) * Δε := by positivity
  have hid : 3 * (1 + ν) / (2 * h) * Δε - 3 / (2 * h) * Δε = 3 * ν / (2 * h) * Δε := by ring
  linarith

end

end Delphi.Hygromorphs
