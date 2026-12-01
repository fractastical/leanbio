/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz, Shingai Thornton
-/
import Mathlib

namespace ThompsonLaws.LimbBoneSimilarity

/-- Cross-sectional area of a circular limb bone from its diameter. -/
noncomputable def areaFromDiameter (diameter : ℝ → ℝ) (mass : ℝ) : ℝ :=
  Real.pi / 4 * diameter mass ^ 2

/-- Circumference of a circular limb bone from its diameter. -/
noncomputable def circumferenceFromDiameter (diameter : ℝ → ℝ) (mass : ℝ) : ℝ :=
  Real.pi * diameter mass

/-- A physical quantity follows a mass power law with the stated exponent. -/
def ScalesWithMass (quantity : ℝ → ℝ) (exponent : ℝ) : Prop :=
  ∃ coefficient > 0, ∀ mass > 0, quantity mass = coefficient * mass ^ exponent

/-- Squaring a diameter power law doubles its exponent in cross-sectional area. -/
theorem area_scales_from_diameter (diameter : ℝ → ℝ) (p k : ℝ) (hk : 0 < k)
    (hdiameter : ∀ mass > 0, diameter mass = k * mass ^ p) :
    ScalesWithMass (areaFromDiameter diameter) (2 * p) := by
  refine ⟨Real.pi / 4 * k ^ 2, by positivity, ?_⟩
  intro mass hmass
  have hpow : (mass ^ p) ^ 2 = mass ^ (2 * p) := by
    calc
      (mass ^ p) ^ 2 = (mass ^ p) ^ (2 : ℝ) :=
        (Real.rpow_natCast (mass ^ p) 2).symm
      _ = mass ^ (p * 2) := by rw [Real.rpow_mul hmass.le]
      _ = mass ^ (2 * p) := by ring_nf
  unfold areaFromDiameter
  rw [hdiameter mass hmass, mul_pow, hpow]
  ring

/-- A circumference has the same mass exponent as its diameter. -/
theorem circumference_scales_from_diameter (diameter : ℝ → ℝ) (p k : ℝ) (hk : 0 < k)
    (hdiameter : ∀ mass > 0, diameter mass = k * mass ^ p) :
    ScalesWithMass (circumferenceFromDiameter diameter) p := by
  refine ⟨Real.pi * k, by positivity, ?_⟩
  intro mass hmass
  unfold circumferenceFromDiameter
  rw [hdiameter mass hmass]
  ring

/-- thompson1917-ch02-03: under geometric similarity, diameter is proportional to
`mass^(1/3)`, hence area and circumference have exponents `2/3` and `1/3`.
This corrects the approach by making circular cross-sections and positive mass explicit. -/
theorem geometric_similarity_exponents (diameter : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hdiameter : ∀ mass > 0, diameter mass = k * mass ^ ((1 : ℝ) / 3)) :
    ScalesWithMass (areaFromDiameter diameter) ((2 : ℝ) / 3) ∧
      ScalesWithMass (circumferenceFromDiameter diameter) ((1 : ℝ) / 3) := by
  constructor
  · simpa only [show (2 : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] using
      area_scales_from_diameter diameter ((1 : ℝ) / 3) k hk hdiameter
  · exact circumference_scales_from_diameter diameter ((1 : ℝ) / 3) k hk hdiameter

/-- Under McMahon's elastic-similarity assumption `diameter ∝ mass^(3/8)`, area and
circumference have exponents `3/4` and `3/8`. The length exponent `1/4` is independent
of these two consequences and is therefore not added as an unused hypothesis. -/
theorem elastic_similarity_exponents (diameter : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hdiameter : ∀ mass > 0, diameter mass = k * mass ^ ((3 : ℝ) / 8)) :
    ScalesWithMass (areaFromDiameter diameter) ((3 : ℝ) / 4) ∧
      ScalesWithMass (circumferenceFromDiameter diameter) ((3 : ℝ) / 8) := by
  constructor
  · simpa only [show (2 : ℝ) * ((3 : ℝ) / 8) = (3 : ℝ) / 4 by norm_num] using
      area_scales_from_diameter diameter ((3 : ℝ) / 8) k hk hdiameter
  · exact circumference_scales_from_diameter diameter ((3 : ℝ) / 8) k hk hdiameter

/-- McMahon's elastic-similarity hypothesis, the first named hypothesis of the law: diameter is
proportional to `length^(3/2)`. This is an assumption about how limb bones are built, not a fact
proved here. -/
def ElasticProportion (diameter length : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∀ mass > 0, diameter mass = c * length mass ^ ((3 : ℝ) / 2)

/-- The second named hypothesis of the law: mass is proportional to `diameter^2 * length`, the
volume of a cylinder at a fixed density. -/
def CylinderMass (diameter length : ℝ → ℝ) : Prop :=
  ∃ ρ > 0, ∀ mass > 0, mass = ρ * diameter mass ^ 2 * length mass

/-- **Elastic similarity gives the `3/8` diameter exponent.** If diameter goes as `length^(3/2)`
(`ElasticProportion`) and mass as `diameter^2 * length` (`CylinderMass`), then diameter goes as
`mass^(3/8)`. This is the step from Eq. 4 to Eq. 5 of McMahon (1973), Science 179, p. 1203. The
theorem is conditional on those two hypotheses. The conclusion is
`ScalesWithMass diameter (3/8)` written out, so the statement can be read without unfolding a
definition. -/
theorem diameter_scales_of_elastic_similarity (diameter length : ℝ → ℝ)
    (hd : ElasticProportion diameter length) (hm : CylinderMass diameter length) :
    ∃ k > 0, ∀ mass > 0, diameter mass = k * mass ^ ((3 : ℝ) / 8) := by
  obtain ⟨c, hc, hd⟩ := hd
  obtain ⟨ρ, hρ, hm⟩ := hm
  refine ⟨c * (ρ * c ^ 2) ^ (-((3 : ℝ) / 8)), by positivity, ?_⟩
  intro mass hmass
  have hl : 0 < length mass := by
    by_contra hneg
    have h := hm mass hmass
    have hle : ρ * diameter mass ^ 2 * length mass ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
    linarith
  have hm4 : mass = (ρ * c ^ 2) * length mass ^ (4 : ℝ) := by
    have h := hm mass hmass
    rw [hd mass hmass] at h
    have e1 : (length mass ^ ((3 : ℝ) / 2)) ^ 2 = length mass ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; norm_num
    have e2 : length mass ^ (3 : ℝ) * length mass = length mass ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add hl, Real.rpow_one]
    calc mass = ρ * (c * length mass ^ ((3 : ℝ) / 2)) ^ 2 * length mass := h
      _ = ρ * c ^ 2 * ((length mass ^ ((3 : ℝ) / 2)) ^ 2 * length mass) := by ring
      _ = ρ * c ^ 2 * length mass ^ (4 : ℝ) := by rw [e1, e2]
  have hk : 0 < ρ * c ^ 2 := by positivity
  have hpow : mass ^ ((3 : ℝ) / 8) =
      (ρ * c ^ 2) ^ ((3 : ℝ) / 8) * length mass ^ ((3 : ℝ) / 2) := by
    calc mass ^ ((3 : ℝ) / 8) = ((ρ * c ^ 2) * length mass ^ (4 : ℝ)) ^ ((3 : ℝ) / 8) :=
          congrArg (· ^ ((3 : ℝ) / 8)) hm4
      _ = (ρ * c ^ 2) ^ ((3 : ℝ) / 8) * length mass ^ ((3 : ℝ) / 2) := by
          rw [Real.mul_rpow hk.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le]
          norm_num
  rw [hd mass hmass, hpow, Real.rpow_neg hk.le]
  field_simp

/-- The chain closed: the two elastic-similarity hypotheses give the area and circumference
exponents `3/4` and `3/8` of `elastic_similarity_exponents`, with no exponent assumed. -/
lemma elastic_similarity_exponents_of_hypotheses (diameter length : ℝ → ℝ)
    (hd : ElasticProportion diameter length) (hm : CylinderMass diameter length) :
    ScalesWithMass (areaFromDiameter diameter) ((3 : ℝ) / 4) ∧
      ScalesWithMass (circumferenceFromDiameter diameter) ((3 : ℝ) / 8) := by
  obtain ⟨k, hk, h⟩ := diameter_scales_of_elastic_similarity diameter length hd hm
  exact elastic_similarity_exponents diameter k hk h

/-- A concrete diameter and length satisfying both hypotheses of
`diameter_scales_of_elastic_similarity`. -/
structure ElasticSimilarityInstance where
  diameter : ℝ → ℝ
  length : ℝ → ℝ
  proportion : ElasticProportion diameter length
  cylinder : CylinderMass diameter length

/-- Non-vacuity witness: `diameter = mass^(3/8)` and `length = mass^(1/4)` satisfy
`ElasticProportion` and `CylinderMass`, both with constant 1. -/
theorem elasticSimilarity_witness : Nonempty ElasticSimilarityInstance :=
  ⟨{ diameter := fun m => m ^ ((3 : ℝ) / 8)
     length := fun m => m ^ ((1 : ℝ) / 4)
     proportion := ⟨1, one_pos, fun m hm => by
       show m ^ ((3 : ℝ) / 8) = 1 * (m ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)
       rw [← Real.rpow_mul hm.le]; norm_num⟩
     cylinder := ⟨1, one_pos, fun m hm => by
       show m = 1 * (m ^ ((3 : ℝ) / 8)) ^ 2 * m ^ ((1 : ℝ) / 4)
       rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, one_mul, ← Real.rpow_add hm]
       norm_num⟩ }⟩

/-- Under stress similarity, constant stress and force proportional to mass require area
proportional to mass. A circular section therefore has diameter and circumference
proportional to `mass^(1/2)`; that circular-shape hypothesis is explicit here. -/
theorem stress_similarity_exponents (diameter : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hdiameter : ∀ mass > 0, diameter mass = k * mass ^ ((1 : ℝ) / 2)) :
    ScalesWithMass (areaFromDiameter diameter) 1 ∧
      ScalesWithMass (circumferenceFromDiameter diameter) ((1 : ℝ) / 2) := by
  constructor
  · simpa only [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num] using
      area_scales_from_diameter diameter ((1 : ℝ) / 2) k hk hdiameter
  · exact circumference_scales_from_diameter diameter ((1 : ℝ) / 2) k hk hdiameter

/-- The geometric, elastic and stress-similarity area exponents are pairwise distinct. -/
theorem area_exponents_distinct :
    List.Pairwise (fun x y : ℝ => x ≠ y) [((2 : ℝ) / 3), ((3 : ℝ) / 4), 1] := by
  norm_num

/-- Effective mechanical advantage proportional to `mass^γ`. -/
noncomputable def mechanicalAdvantage (e mass γ : ℝ) : ℝ := e * mass ^ γ

/-- Area required to keep bone stress `stress` constant when body force is `w * mass`
and posture supplies the effective mechanical advantage. -/
noncomputable def postureRequiredArea (w e stress mass γ : ℝ) : ℝ :=
  (w * mass / mechanicalAdvantage e mass γ) / stress

/-- The posture correction: if effective mechanical advantage scales as `mass^γ`, constant
stress requires area proportional to `mass^(1-γ)`. The approach omitted the needed
positivity/nonzero assumptions on mass, advantage coefficient and stress; they are explicit. -/
theorem posture_area_exponent (w e stress mass γ : ℝ) (hmass : 0 < mass)
    (he : e ≠ 0) (hstress : stress ≠ 0) :
    postureRequiredArea w e stress mass γ =
      (w / (e * stress)) * mass ^ (1 - γ) := by
  unfold postureRequiredArea mechanicalAdvantage
  rw [Real.rpow_sub hmass, Real.rpow_one]
  have hp : mass ^ γ ≠ 0 := (Real.rpow_pos_of_pos hmass γ).ne'
  field_simp

end ThompsonLaws.LimbBoneSimilarity
