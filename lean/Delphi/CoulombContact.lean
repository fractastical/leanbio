/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import Mathlib.Tactic

/-!
# Dry Coulomb ground contact on an inclined plane: normal force, stick threshold, and sliding acceleration

Formalizes the Coulomb dry-friction contact cone, static stick threshold (`tan θ ≤ μ`), and
kinetic downslope acceleration bounds checked against the pinned upstream MuJoCo ground-contact
solver (`ground-contact` in `studio/engineering/solvers/catalog.json`):

* Coulomb, C. A. (1785). Théorie des machines simples. *Mém. Math. Phys. Acad. R. Sci.* 10:161–331.
* Stewart, D. E. (2000). Rigid-body dynamics with friction and impact. *SIAM Review*
  42(1):3–39. doi:10.1137/S0036144599360110.
* Todorov, E., Erez, T. & Tassa, Y. (2012). MuJoCo: A physics engine for model-based control.
  *IEEE/RSJ IROS* 2012:5026–5033. doi:10.1109/IROS.2012.6386109.

## Units and scope

* `mass_kg > 0` (`kg`), `gravity_mps2 > 0` (`m/s^2`), friction coefficient `mu > 0` (dimensionless),
  incline direction cosines `sinTheta ≥ 0`, `cosTheta > 0`, `sinTheta^2 + cosTheta^2 = 1`.
* Scope: rigid block resting or sliding on a planar inclined surface under uniform gravity with
  isotropic dry Coulomb friction (`|F_t| ≤ μ F_n`, `F_n = m g cos θ`). Excludes wet/capillary
  adhesion, viscoelastic pad hysteresis, rolling resistance, and impact restitution.

No `sorry`, no custom axioms: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Delphi.CoulombContact

noncomputable section

/-- Named hypothesis: a rigid block of positive mass on an inclined rigid plane under uniform
gravity with positive dry Coulomb friction coefficient `mu`. -/
structure InclinedCoulombBlock where
  mass_kg : ℝ
  gravity_mps2 : ℝ
  mu : ℝ
  sinTheta : ℝ
  cosTheta : ℝ
  hMass : 0 < mass_kg
  hGrav : 0 < gravity_mps2
  hMu : 0 < mu
  hSin : 0 ≤ sinTheta
  hCos : 0 < cosTheta
  hUnit : sinTheta ^ 2 + cosTheta ^ 2 = 1

namespace InclinedCoulombBlock

/-- Equilibrium plane normal reaction `F_n = m g cos θ` (N). -/
def normalForce (b : InclinedCoulombBlock) : ℝ :=
  b.mass_kg * b.gravity_mps2 * b.cosTheta

/-- Downslope component of weight `W_t = m g sin θ` (N). -/
def downslopeWeight (b : InclinedCoulombBlock) : ℝ :=
  b.mass_kg * b.gravity_mps2 * b.sinTheta

/-- Maximum sustainable dry static friction `F_s,max = μ F_n` (N). -/
def maxStaticFriction (b : InclinedCoulombBlock) : ℝ :=
  b.mu * b.normalForce

/-- Net downslope sliding acceleration `a = g (sin θ - μ cos θ)` (m/s^2). -/
def slidingAccel (b : InclinedCoulombBlock) : ℝ :=
  b.gravity_mps2 * (b.sinTheta - b.mu * b.cosTheta)

/-- Normal force on a non-vertical plane is strictly positive. -/
theorem normalForce_pos (b : InclinedCoulombBlock) : 0 < b.normalForce := by
  unfold normalForce
  exact mul_pos (mul_pos b.hMass b.hGrav) b.hCos

/-- Maximum static friction is strictly positive. -/
theorem maxStaticFriction_pos (b : InclinedCoulombBlock) : 0 < b.maxStaticFriction := by
  unfold maxStaticFriction
  exact mul_pos b.hMu b.normalForce_pos

/-- Static stick criterion: downslope weight fits inside the Coulomb friction cone iff
`tan θ = sin θ / cos θ ≤ μ`. -/
theorem stick_iff_tan_le_mu (b : InclinedCoulombBlock) :
    b.downslopeWeight ≤ b.maxStaticFriction ↔ b.sinTheta / b.cosTheta ≤ b.mu := by
  unfold downslopeWeight maxStaticFriction normalForce
  have hmg : 0 < b.mass_kg * b.gravity_mps2 := mul_pos b.hMass b.hGrav
  have hcos : 0 < b.cosTheta := b.hCos
  rw [div_le_iff₀ hcos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Above the Coulomb stick threshold (`tan θ > μ`), sliding acceleration is strictly positive. -/
theorem slide_accel_pos (b : InclinedCoulombBlock) (hSlip : b.mu < b.sinTheta / b.cosTheta) :
    0 < b.slidingAccel := by
  unfold slidingAccel
  have hcos : 0 < b.cosTheta := b.hCos
  rw [lt_div_iff₀ hcos] at hSlip
  exact mul_pos b.hGrav (by linarith)

/-- Positive dry friction strictly reduces downslope acceleration below the frictionless value
`g sin θ`. -/
theorem slide_accel_lt_frictionless (b : InclinedCoulombBlock) :
    b.slidingAccel < b.gravity_mps2 * b.sinTheta := by
  unfold slidingAccel
  have hterm : 0 < b.gravity_mps2 * (b.mu * b.cosTheta) :=
    mul_pos b.hGrav (mul_pos b.hMu b.hCos)
  linarith

/-- Eliminating lemma `GC1`: any contact state whose tangential force magnitude strictly
exceeds `μ F_n` at equilibrium normal force `F_n = m g cos θ` rules out dry Coulomb contact. -/
theorem coulomb_cone_rules_out (b : InclinedCoulombBlock) (Fn Ft : ℝ)
    (hFn : Fn = b.normalForce) (hExceed : b.mu * Fn < |Ft|) :
    ¬ (|Ft| ≤ b.maxStaticFriction) := by
  unfold maxStaticFriction
  rw [← hFn]
  linarith

/-- Eliminating lemma `GC2`: any slope exceeding the friction angle (`tan θ > μ`) rules out
static dry-Coulomb stick equilibrium. -/
theorem incline_stick_rules_out (b : InclinedCoulombBlock)
    (hSlip : b.mu < b.sinTheta / b.cosTheta) :
    ¬ (b.downslopeWeight ≤ b.maxStaticFriction) := by
  rw [b.stick_iff_tan_le_mu]
  linarith

end InclinedCoulombBlock

/-- Headline law: under `InclinedCoulombBlock`, the normal reaction is strictly positive,
static stick holds iff `tan θ ≤ μ`, sliding acceleration above threshold is strictly positive,
and dry friction strictly reduces downslope acceleration below `g sin θ`. -/
theorem coulomb_contact_law (b : InclinedCoulombBlock) :
    0 < b.normalForce ∧
    (b.downslopeWeight ≤ b.maxStaticFriction ↔ b.sinTheta / b.cosTheta ≤ b.mu) ∧
    (b.mu < b.sinTheta / b.cosTheta → 0 < b.slidingAccel) ∧
    b.slidingAccel < b.gravity_mps2 * b.sinTheta :=
  ⟨b.normalForce_pos, b.stick_iff_tan_le_mu, b.slide_accel_pos, b.slide_accel_lt_frictionless⟩

/-- Non-vacuity witness: a 1 kg block on a 3–4–5 inclined plane (`sin θ = 3/5`, `cos θ = 4/5`,
`tan θ = 0.75`) with `g = 9.81 m/s^2` and `μ = 0.5`. -/
def blockInclineWitness : InclinedCoulombBlock where
  mass_kg := 1
  gravity_mps2 := 981 / 100
  mu := 1 / 2
  sinTheta := 3 / 5
  cosTheta := 4 / 5
  hMass := by norm_num
  hGrav := by norm_num
  hMu := by norm_num
  hSin := by norm_num
  hCos := by norm_num
  hUnit := by norm_num

theorem inclinedCoulombBlock_nonvacuous : Nonempty InclinedCoulombBlock :=
  ⟨blockInclineWitness⟩

end
end Delphi.CoulombContact
