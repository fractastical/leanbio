import Mathlib

/-
  Root electrotropism depends on the history of the field, not only on the field now.
  Source: Salvalaio M, Sena G (2024) "Long-term root electrotropism reveals habituation and
  hysteresis", Plant Physiology, doi:10.1093/plphys/kiad686, PMC10980514 (CC BY), vendored as
  claim-sources/sena-plant-morphogenesis/inputs/2024-electrotropism-habituation.txt; claims
  sena-2024-electrotropism-habituation-08, -09, -10.

  The three measurements, as the paper reports them (Arabidopsis thaliana primary roots, V-box):
    * Fig. 3B vs 3C: the overshoot angle at 2.0 V/cm differs between roots first habituated at
      1.0 V/cm and roots with no previous field (t-test between the two maxima, P < 0.05);
    * Fig. 3B: habituated roots respond to a step from 1.0 to 2.0 V/cm with a second overshoot;
    * Supplementary Fig. S2: after 17 h at 2.0 V/cm, a step down to 1.0 V/cm gives no second
      response.

  NAMED HYPOTHESIS (the observations, as signs only; no angle is asserted): `HabituationObs`.

  PROVED from it (eliminations):
    * no model in which the response is a function of the CURRENT field alone fits, because two
      histories ending at the same 2.0 V/cm gave different responses;
    * no model in which the response is a function of the SIZE |ΔE| of the field step fits,
      because the up-step 1.0 -> 2.0 and the down-step 2.0 -> 1.0 have the same size and only
      one of them was answered.
  `signed_step_consistent` shows what survives: a response keyed to the signed step ΔE (the
  authors' reading, "depends ... on its step increase") fits all three observations.

  NOT established: which mechanism carries the memory, the shape of the step-response function,
  anything outside 1.0-2.0 V/cm, or anything about species other than Arabidopsis. "Different" is
  a P < 0.05 t-test and "no response" is the authors' reading of Supplementary Fig. S2; both are
  taken as given here, not re-tested.
-/

namespace Delphi.LeanBio.Sena.ElectrotropismHistory

/-- Named hypothesis: the 2024 habituation observations. `naive` is the overshoot at 2.0 V/cm with no
prior field, `pre` the overshoot after a step 1.0 -> 2.0 V/cm in roots habituated at 1.0 V/cm, and
`down` the response after a step 2.0 -> 1.0 V/cm in roots habituated at 2.0 V/cm (degrees toward the
cathode). -/
structure HabituationObs (naive pre down : ℝ) : Prop where
  history_matters : pre ≠ naive
  up_responds : 0 < pre
  down_silent : down = 0

/-- **History dependence of root electrotropism.** Under `HabituationObs`, no response function
of the current field (in V/cm) and no response function of the step size |ΔE| reproduces the
observations. -/
theorem electrotropism_history_rules_out {naive pre down : ℝ} (O : HabituationObs naive pre down) :
    (¬ ∃ g : ℝ → ℝ, naive = g 2 ∧ pre = g 2) ∧
    (¬ ∃ h : ℝ → ℝ, pre = h |(2 : ℝ) - 1| ∧ down = h |(1 : ℝ) - 2|) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, h1, h2⟩
    exact O.history_matters (h2.trans h1.symm)
  · rintro ⟨h, h1, h2⟩
    rw [abs_sub_comm (2 : ℝ) 1] at h1
    linarith [O.up_responds, O.down_silent, h1.trans h2.symm]

/-- What survives: a response keyed to the signed step ΔE (from 0 to 2, from 1 to 2, from 2 to 1)
fits all three observations. -/
theorem signed_step_consistent {naive pre down : ℝ} (_O : HabituationObs naive pre down) :
    ∃ s : ℝ → ℝ, naive = s (2 - 0) ∧ pre = s (2 - 1) ∧ down = s (1 - 2) := by
  refine ⟨fun x => if x = 2 then naive else if x = 1 then pre else down, ?_, ?_, ?_⟩ <;> norm_num

/-- A model instance: three response angles together with the named hypothesis. -/
structure Instance where
  naive : ℝ
  pre : ℝ
  down : ℝ
  hyp : HabituationObs naive pre down

/-- Non-vacuity: the observations are jointly satisfiable. The angles are illustrative, not
measured: the hypothesis asserts only their signs and the inequality. -/
theorem witness : Nonempty Instance :=
  ⟨⟨2, 1, 0, ⟨by norm_num, by norm_num, rfl⟩⟩⟩

end Delphi.LeanBio.Sena.ElectrotropismHistory
