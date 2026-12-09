/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import Mathlib.Tactic

/-!
# Rigid-body ballistic kinematics: energy conservation, apex ceiling, and flight range

Formalizes the conservative uniform-gravity ballistic kinematics bounds checked against
the pinned upstream MuJoCo 6-DOF rigid-body motion solver (`motion-rigid-body` in
`studio/engineering/solvers/catalog.json`):

* Goldstein, H., Poole, C. & Safko, J. (2002). *Classical Mechanics* (3rd ed.).
  Addison-Wesley, Ch. 1 & Ch. 4.
* Bennet-Clark, H. C. (1975). The energetics of the jump of the locust *Schistocerca gregaria*.
  *J. Exp. Biol.* 63(1):53–83. doi:10.1242/jeb.63.1.53.
* Todorov, E., Erez, T. & Tassa, Y. (2012). MuJoCo: A physics engine for model-based control.
  *IEEE/RSJ IROS* 2012:5026–5033. doi:10.1109/IROS.2012.6386109.

## Units and scope

* `mass_kg > 0` (`kg`), `gravity_mps2 > 0` (`m/s^2`), `initHeight_m` (`m`),
  `initVx_mps > 0` (`m/s`), `initVz_mps > 0` (`m/s`).
* Scope: point-center-of-mass trajectory of a free rigid body under uniform vertical gravity
  with zero aerodynamic drag (`z(t) = z0 + vz0 * t - 1/2 * g * t^2`, `vz(t) = vz0 - g * t`,
  `vx(t) = vx0`). Excludes air drag, buoyancy, Magnus lift, Coriolis forces, and ground impact.

No `sorry`, no custom axioms: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Delphi.RigidBodyKinematics

noncomputable section

/-- Named hypothesis: a free rigid body launched under uniform vertical gravity with positive
mass, gravity, and initial forward and upward velocity components. -/
structure FreeFallBody where
  mass_kg : ℝ
  gravity_mps2 : ℝ
  initHeight_m : ℝ
  initVx_mps : ℝ
  initVz_mps : ℝ
  hMass : 0 < mass_kg
  hGrav : 0 < gravity_mps2
  hVx : 0 < initVx_mps
  hVz : 0 < initVz_mps

namespace FreeFallBody

/-- Vertical position `z(t)` (m) under uniform gravity `g`. -/
def heightAt (b : FreeFallBody) (t : ℝ) : ℝ :=
  b.initHeight_m + b.initVz_mps * t - (1 / 2) * b.gravity_mps2 * t ^ 2

/-- Vertical velocity `vz(t)` (m/s) under uniform gravity `g`. -/
def vzAt (b : FreeFallBody) (t : ℝ) : ℝ :=
  b.initVz_mps - b.gravity_mps2 * t

/-- Translational mechanical energy `E = 1/2 m (vx^2 + vz^2) + m g z` (J). -/
def mechEnergy (b : FreeFallBody) (vx vz z : ℝ) : ℝ :=
  (1 / 2) * b.mass_kg * (vx ^ 2 + vz ^ 2) + b.mass_kg * b.gravity_mps2 * z

/-- Time to reach ballistic apex `t* = vz0 / g` (s). -/
def apexTime (b : FreeFallBody) : ℝ :=
  b.initVz_mps / b.gravity_mps2

/-- Exact ballistic apex height `H = z0 + vz0^2 / (2 g)` (m). -/
def apexHeight (b : FreeFallBody) : ℝ :=
  b.initHeight_m + b.initVz_mps ^ 2 / (2 * b.gravity_mps2)

/-- Level-ground flight duration `T = 2 vz0 / g` (s). -/
def flightTime (b : FreeFallBody) : ℝ :=
  2 * b.initVz_mps / b.gravity_mps2

/-- Level-ground ballistic range `R = 2 vx0 vz0 / g` (m). -/
def ballisticRange (b : FreeFallBody) : ℝ :=
  2 * b.initVx_mps * b.initVz_mps / b.gravity_mps2

/-- Exact mechanical energy conservation along the ballistic trajectory for all `t`. -/
theorem energy_conserved (b : FreeFallBody) (t : ℝ) :
    b.mechEnergy b.initVx_mps (b.vzAt t) (b.heightAt t) =
      b.mechEnergy b.initVx_mps b.initVz_mps b.initHeight_m := by
  unfold mechEnergy vzAt heightAt
  ring

/-- The ballistic height never exceeds `apexHeight` at any time `t`. -/
theorem height_le_apex (b : FreeFallBody) (t : ℝ) :
    b.heightAt t ≤ b.apexHeight := by
  unfold heightAt apexHeight
  have hg : 0 < b.gravity_mps2 := b.hGrav
  have hsq : 0 ≤ (b.gravity_mps2 * t - b.initVz_mps) ^ 2 / (2 * b.gravity_mps2) := by
    apply div_nonneg (sq_nonneg _)
    linarith
  have hid :
      b.initHeight_m + b.initVz_mps ^ 2 / (2 * b.gravity_mps2) -
        (b.initHeight_m + b.initVz_mps * t - (1 / 2) * b.gravity_mps2 * t ^ 2) =
      (b.gravity_mps2 * t - b.initVz_mps) ^ 2 / (2 * b.gravity_mps2) := by
    field_simp [ne_of_gt hg]
    ring
  linarith

/-- Apex height is attained exactly at `t = apexTime`. -/
theorem height_at_apex (b : FreeFallBody) :
    b.heightAt b.apexTime = b.apexHeight := by
  unfold heightAt apexTime apexHeight
  have hg : b.gravity_mps2 ≠ 0 := ne_of_gt b.hGrav
  field_simp [hg]
  ring

/-- At `t = flightTime`, the body returns to its launch height `initHeight_m`. -/
theorem height_return_level (b : FreeFallBody) :
    b.heightAt b.flightTime = b.initHeight_m := by
  unfold heightAt flightTime
  have hg : b.gravity_mps2 ≠ 0 := ne_of_gt b.hGrav
  field_simp [hg]
  ring

/-- Horizontal displacement over `flightTime` equals `ballisticRange`. -/
theorem range_eq_vx_mul_flightTime (b : FreeFallBody) :
    b.initVx_mps * b.flightTime = b.ballisticRange := by
  unfold flightTime ballisticRange
  ring

/-- Ballistic range is strictly positive for positive launch components. -/
theorem ballisticRange_pos (b : FreeFallBody) : 0 < b.ballisticRange := by
  unfold ballisticRange
  exact div_pos (by nlinarith [b.hVx, b.hVz]) b.hGrav

/-- Eliminating lemma `RB1`: any reported state whose mechanical energy differs from the
initial mechanical energy rules out a conservative uniform-gravity ballistic trajectory. -/
theorem ballistic_energy_rules_out (b : FreeFallBody) (t vx vz z : ℝ)
    (hDrift : b.mechEnergy vx vz z ≠ b.mechEnergy b.initVx_mps b.initVz_mps b.initHeight_m) :
    ¬ (vx = b.initVx_mps ∧ vz = b.vzAt t ∧ z = b.heightAt t) := by
  rintro ⟨rfl, rfl, rfl⟩
  exact hDrift (b.energy_conserved t)

/-- Eliminating lemma `RB2`: any reported height strictly above `apexHeight` rules out
a conservative uniform-gravity ballistic trajectory. -/
theorem ballistic_apex_rules_out (b : FreeFallBody) (t z : ℝ)
    (hOver : b.apexHeight < z) :
    z ≠ b.heightAt t := by
  intro hEq
  have hle := b.height_le_apex t
  linarith

end FreeFallBody

/-- Headline law: under `FreeFallBody`, mechanical energy is conserved at every time `t`,
height is bounded above by `apexHeight` and attains it at `apexTime`, the body returns to
`initHeight_m` at `flightTime`, and level-ground range is strictly positive. -/
theorem rigid_body_kinematics_law (b : FreeFallBody) :
    (∀ t : ℝ, b.mechEnergy b.initVx_mps (b.vzAt t) (b.heightAt t) =
      b.mechEnergy b.initVx_mps b.initVz_mps b.initHeight_m) ∧
    (∀ t : ℝ, b.heightAt t ≤ b.apexHeight) ∧
    b.heightAt b.apexTime = b.apexHeight ∧
    b.heightAt b.flightTime = b.initHeight_m ∧
    0 < b.ballisticRange :=
  ⟨b.energy_conserved, b.height_le_apex, b.height_at_apex,
   b.height_return_level, b.ballisticRange_pos⟩

/-- Non-vacuity witness: a 1 g locust-scale ballistic launch (`v_x = 2 m/s`, `v_z = 2 m/s`,
`g = 9.81 m/s^2`, `z_0 = 0 m`). -/
def insectJumpWitness : FreeFallBody where
  mass_kg := 1 / 1000
  gravity_mps2 := 981 / 100
  initHeight_m := 0
  initVx_mps := 2
  initVz_mps := 2
  hMass := by norm_num
  hGrav := by norm_num
  hVx := by norm_num
  hVz := by norm_num

theorem freeFallBody_nonvacuous : Nonempty FreeFallBody :=
  ⟨insectJumpWitness⟩

end
end Delphi.RigidBodyKinematics
