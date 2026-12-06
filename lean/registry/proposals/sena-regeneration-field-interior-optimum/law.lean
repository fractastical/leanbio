import Mathlib

/-
  A weak electric field helps root-tip regeneration and a stronger one harms it, so the best field
  lies strictly inside (0, 5) V/cm.
  Source: Kral N, Hanna Ougolnikova A, Sena G (2016) "Externally imposed electric field enhances
  plant root tip regeneration", Regeneration, doi:10.1002/reg2.59, PMC5011479 (CC BY), vendored as
  claim-sources/sena-plant-morphogenesis/inputs/2016-regeneration-field.txt; claims
  sena-2016-regeneration-field-02 and -04.

  One matched condition: Arabidopsis thaliana root stumps cut in the median meristem
  (d = 160 μm ± 10 μm), exposed for 30 min starting RT = 80 min after excision, aligned (tip to
  the negative electrode).
    * 2.5 V/cm: regeneration frequency above mock, RR = 1.19, CI [1.08, 1.30] (Fig. 2B);
    * 5.0 V/cm: regeneration frequency "drastically dropped compared to the mock" (Fig. S3; the
      text gives no RR).
  The two fields were run as separate series, each against its own mock; the hypothesis compares
  them through the mock, which is an assumption about comparability, stated here.

  NAMED HYPOTHESIS: `FieldDoseObs f`, where f E is the regeneration frequency in that condition
  after a 30-min field of E V/cm: f is continuous on [0, 5] (a modelling assumption, not measured)
  and f 0 < f 2.5, f 5 < f 0 (the two observations).

  PROVED from it:
    * f is neither monotone nor antitone on [0, 5]: no "more field, more regeneration" model and
      no "any field harms" model fits;
    * f attains its maximum over [0, 5] at some E strictly between 0 and 5, above the mock.

  NOT established: where the optimum is, that f is unimodal, anything about other cut positions or
  resting times (distal cuts showed no response at 2.5 V/cm), longer exposures, or other species.
-/

namespace Delphi.LeanBio.Sena.RegenerationFieldOptimum

/-- Named hypothesis: continuous dose response, a boost at 2.5 V/cm and a drop at 5.0 V/cm,
both relative to no field. -/
structure FieldDoseObs (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Set.Icc 0 5)
  boost : f 0 < f (5 / 2)
  inhibit : f 5 < f 0

/-- **Interior optimum for field-enhanced regeneration.** Under `FieldDoseObs f`, f is neither
monotone nor antitone on [0, 5], and its maximum over [0, 5] lies strictly inside, above the
no-field frequency. -/
theorem regeneration_field_interior_optimum {f : ℝ → ℝ} (h : FieldDoseObs f) :
    ¬ MonotoneOn f (Set.Icc 0 5) ∧ ¬ AntitoneOn f (Set.Icc 0 5) ∧
      ∃ E ∈ Set.Ioo (0 : ℝ) 5, (∀ x ∈ Set.Icc (0 : ℝ) 5, f x ≤ f E) ∧ f 0 < f E := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := ⟨le_refl _, by norm_num⟩
  have h5 : (5 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := ⟨by norm_num, le_refl _⟩
  have hm : (5 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
  have hb := h.boost
  have hi := h.inhibit
  refine ⟨?_, ?_, ?_⟩
  · intro hmono
    have := hmono h0 h5 (by norm_num)
    linarith
  · intro hanti
    have := hanti h0 hm (by norm_num)
    linarith
  · obtain ⟨E, hE, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ h.cont
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 5, f x ≤ f E := fun x hx => isMaxOn_iff.mp hmax x hx
    have hge := hle _ hm
    have hE0 : E ≠ 0 := by
      rintro rfl
      linarith
    have hE5 : E ≠ 5 := by
      rintro rfl
      linarith
    exact ⟨E, ⟨lt_of_le_of_ne hE.1 (Ne.symm hE0), lt_of_le_of_ne hE.2 hE5⟩, hle, by linarith⟩

/-- A model instance: a dose-response curve together with the named hypothesis. -/
structure Instance where
  f : ℝ → ℝ
  hyp : FieldDoseObs f

/-- Non-vacuity: an illustrative curve (not fitted to the data) satisfies the hypothesis. -/
theorem witness : Nonempty Instance :=
  ⟨⟨fun x => x * (5 - x) - x / 10,
    ⟨(by fun_prop : Continuous fun x : ℝ => x * (5 - x) - x / 10).continuousOn,
      by norm_num, by norm_num⟩⟩⟩

end Delphi.LeanBio.Sena.RegenerationFieldOptimum
