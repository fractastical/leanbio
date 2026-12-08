/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The picture of the Nautilus spiral, as a function on the plane

The mathematical definition of the image: a grey value for every point `(x, y)` with real
coordinates. Nothing here is computed.

A point at distance `r` from the pole would lie on the spiral `r = e^{kθ}` at the angle
`turn k x y = log r / k`. `align k x y` is the cosine of the angle between the direction of `(x, y)`
and that angle, so it lies between `-1` and `1` (`neg_one_le_align`, `align_le_one`). `shade` raises
`(1 + align) / 2` to the 64th power, which makes a bright band where `align` is near `1` and a dark
ground elsewhere, and never exceeds `1` (`shade_le_one`).

This file imports neither LeanBio nor `girving/interval`, because those two cannot be imported
together: `interval` declares a root-level `Interval`, and `LeanBio.Morphogenesis.Spirals` imports
all of Mathlib, which has its own `Interval` (`Mathlib.Order.Interval.Basic`). The definitions here are the
shared ground. `ProofOfRender.Spiral` imports this file and LeanBio and proves the bright curve is
LeanBio's logarithmic spiral; `ProofOfRender.SpiralCorrect` imports this file and `interval` and
proves the computed pixels approximate `shade`.
-/

namespace ProofOfRender.Spiral

open Real

noncomputable section

/-- The `k` of the logarithmic spiral whose successive whorls stand in the ratio `3`. -/
def nautilusK : ℝ := Real.log 3 / (2 * π)

/-- `nautilusK` is positive, so in particular not zero. -/
lemma nautilusK_pos : 0 < nautilusK :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- The angle at which the spiral `r = e^{kθ}` is as far from the pole as `(x, y)` is. -/
def turn (k x y : ℝ) : ℝ := Real.log (Real.sqrt (x ^ 2 + y ^ 2)) / k

/-- Cosine of the angle between the direction of `(x, y)` and the direction `turn k x y`. -/
def align (k x y : ℝ) : ℝ :=
  (x * Real.cos (turn k x y) + y * Real.sin (turn k x y)) / Real.sqrt (x ^ 2 + y ^ 2)

/-- The grey value of the picture at `(x, y)`: `1` on the spiral, falling off to `0` away from it. -/
def shade (k x y : ℝ) : ℝ :=
  ((((((((1 + align k x y) / 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2)

/-- `shade` is the 64th power of `(1 + align) / 2`. -/
lemma shade_eq (k x y : ℝ) : shade k x y = ((1 + align k x y) / 2) ^ 64 := by
  rw [shade]; ring

/-- `align` is a cosine, so it is at most `1`. -/
theorem align_le_one (k x y : ℝ) : align k x y ≤ 1 := by
  rw [align]
  rcases (Real.sqrt_nonneg (x ^ 2 + y ^ 2)).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]
    have hr2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hcs := Real.cos_sq_add_sin_sq (turn k x y)
    nlinarith [sq_nonneg (x * Real.sin (turn k x y) - y * Real.cos (turn k x y)),
      sq_nonneg (x * Real.cos (turn k x y) + y * Real.sin (turn k x y)
        - Real.sqrt (x ^ 2 + y ^ 2))]

/-- `align` is a cosine, so it is at least `-1`. -/
theorem neg_one_le_align (k x y : ℝ) : -1 ≤ align k x y := by
  rw [align]
  rcases (Real.sqrt_nonneg (x ^ 2 + y ^ 2)).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [le_div_iff₀ h]
    have hr2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hcs := Real.cos_sq_add_sin_sq (turn k x y)
    nlinarith [sq_nonneg (x * Real.sin (turn k x y) - y * Real.cos (turn k x y)),
      sq_nonneg (x * Real.cos (turn k x y) + y * Real.sin (turn k x y)
        + Real.sqrt (x ^ 2 + y ^ 2))]

/-- The grey value never exceeds `1`. -/
theorem shade_le_one (k x y : ℝ) : shade k x y ≤ 1 := by
  rw [shade_eq]
  have h1 := align_le_one k x y
  have h2 := neg_one_le_align k x y
  exact pow_le_one₀ (by linarith) (by linarith)

end

end ProofOfRender.Spiral
