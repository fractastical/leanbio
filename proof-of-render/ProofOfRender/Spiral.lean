/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import LeanBio.Morphogenesis.Spirals
import ProofOfRender.Shade

/-!
# The bright curve of the picture is LeanBio's logarithmic spiral

`ProofOfRender.Shade` defines the picture. This file ties it to LeanBio:

* `align_eq_one_iff`: away from the pole, `align k x y = 1` exactly when `(x, y)` is a point of
  `ThompsonLaws.Spirals.logSpiral 1 k`, the curve `r = e^{kθ}`.
* `shade_eq_one_iff`: so the picture has its largest possible grey value, `1`, exactly on that curve.
* `whorlRatio_nautilusK`: the `k` used has whorl ratio exactly `3`, Thompson's figure for the
  Nautilus, so `ThompsonLaws.Spirals.nautilus_constantAngle` applies to the spiral drawn.

What this does not say: nothing about a shell. The statements are about the curve `r = e^{kθ}`; that
a Nautilus follows it is Thompson's claim `thompson1917-ch11-10`, an empirical matter.
-/

namespace ProofOfRender.Spiral

open Real ThompsonLaws.Spirals

noncomputable section

/-- The spiral drawn has whorl ratio exactly `3`. -/
theorem whorlRatio_nautilusK : whorlRatio nautilusK = 3 := by
  have h : 2 * π * nautilusK = Real.log 3 := by
    unfold nautilusK
    field_simp
  rw [whorlRatio, h, Real.exp_log (by norm_num)]

/-- Away from the pole the distance to the pole is positive. -/
private lemma sqrt_pos_of_ne {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by
  apply Real.sqrt_pos.mpr
  rcases h with h | h
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]

/-- A point of the spiral is where `align` is `1`. -/
lemma align_logSpiral {k : ℝ} (hk : k ≠ 0) (θ : ℝ) :
    align k (logSpiral 1 k θ * Real.cos θ) (logSpiral 1 k θ * Real.sin θ) = 1 := by
  have hρ : 0 < logSpiral 1 k θ := by unfold logSpiral; positivity
  have hr : Real.sqrt ((logSpiral 1 k θ * Real.cos θ) ^ 2 + (logSpiral 1 k θ * Real.sin θ) ^ 2)
      = logSpiral 1 k θ := by
    have : (logSpiral 1 k θ * Real.cos θ) ^ 2 + (logSpiral 1 k θ * Real.sin θ) ^ 2
        = logSpiral 1 k θ ^ 2 := by
      linear_combination logSpiral 1 k θ ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [this, Real.sqrt_sq hρ.le]
  have ht : turn k (logSpiral 1 k θ * Real.cos θ) (logSpiral 1 k θ * Real.sin θ) = θ := by
    rw [turn, hr, logSpiral, one_mul, Real.log_exp, mul_div_cancel_left₀ _ hk]
  rw [align, ht, hr, div_eq_one_iff_eq hρ.ne']
  linear_combination logSpiral 1 k θ * Real.cos_sq_add_sin_sq θ

/-- Away from the pole, `align` is `1` only on the spiral. -/
lemma logSpiral_of_align {k x y : ℝ} (hk : k ≠ 0) (h0 : x ≠ 0 ∨ y ≠ 0) (h : align k x y = 1) :
    x = logSpiral 1 k (turn k x y) * Real.cos (turn k x y) ∧
      y = logSpiral 1 k (turn k x y) * Real.sin (turn k x y) := by
  have hr := sqrt_pos_of_ne h0
  have hr2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs : logSpiral 1 k (turn k x y) = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [logSpiral, one_mul, turn, mul_div_cancel₀ _ hk, Real.exp_log hr]
  rw [align, div_eq_one_iff_eq hr.ne'] at h
  have hcs := Real.cos_sq_add_sin_sq (turn k x y)
  rw [hs]
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  set c := Real.cos (turn k x y)
  set s := Real.sin (turn k x y)
  have hz : (x - r * c) ^ 2 + (y - r * s) ^ 2 = 0 := by
    linear_combination (-1 : ℝ) * hr2 + (-2 * r) * h + r ^ 2 * hcs
  constructor
  · nlinarith [sq_nonneg (x - r * c), sq_nonneg (y - r * s)]
  · nlinarith [sq_nonneg (x - r * c), sq_nonneg (y - r * s)]

/-- **The bright curve is the spiral.** Away from the pole, `align k x y = 1` exactly when `(x, y)`
is a point of LeanBio's logarithmic spiral `r = e^{kθ}`. -/
theorem align_eq_one_iff {k x y : ℝ} (hk : k ≠ 0) (h0 : x ≠ 0 ∨ y ≠ 0) :
    align k x y = 1 ↔
      ∃ θ, x = logSpiral 1 k θ * Real.cos θ ∧ y = logSpiral 1 k θ * Real.sin θ := by
  constructor
  · intro h
    exact ⟨turn k x y, logSpiral_of_align hk h0 h⟩
  · rintro ⟨θ, rfl, rfl⟩
    exact align_logSpiral hk θ

/-- The picture is brightest, with grey value `1`, exactly on the spiral. -/
theorem shade_logSpiral {k : ℝ} (hk : k ≠ 0) (θ : ℝ) :
    shade k (logSpiral 1 k θ * Real.cos θ) (logSpiral 1 k θ * Real.sin θ) = 1 := by
  rw [shade_eq, align_logSpiral hk θ]; norm_num

/-- **The brightest points are the spiral.** Away from the pole, the grey value is `1`, its largest
possible value (`shade_le_one`), exactly at the points of LeanBio's logarithmic spiral. -/
theorem shade_eq_one_iff {k x y : ℝ} (hk : k ≠ 0) (h0 : x ≠ 0 ∨ y ≠ 0) :
    shade k x y = 1 ↔
      ∃ θ, x = logSpiral 1 k θ * Real.cos θ ∧ y = logSpiral 1 k θ * Real.sin θ := by
  rw [← align_eq_one_iff hk h0, shade_eq]
  have h1 := align_le_one k x y
  have h2 := neg_one_le_align k x y
  constructor
  · intro h
    by_contra hne
    have hlt : (1 + align k x y) / 2 < 1 := by
      have : align k x y < 1 := lt_of_le_of_ne h1 hne
      linarith
    have := pow_lt_one₀ (by linarith : 0 ≤ (1 + align k x y) / 2) hlt (by norm_num : (64 : ℕ) ≠ 0)
    linarith
  · intro h
    rw [h]; norm_num

end

end ProofOfRender.Spiral
