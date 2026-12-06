import Mathlib

/-
  Competitive suppression of drug-resistant cells by drug-sensitive cells, and a comparison of
  on/off dosing with continuous dosing, in a two-population reduction of the adaptive abiraterone
  models.

  Source of the model: Zhang J, Cunningham JJ, Brown JS, Gatenby RA (2017) "Integrating
  evolutionary dynamics into treatment of metastatic castrate-resistant prostate cancer", Nature
  Communications 8:1816, doi:10.1038/s41467-017-01968-5 (PMC5703947, CC BY 4.0), Eq. 1:
  dx_i/dt = r_i x_i (1 - sum_j a_ij x_j / K_i), with abiraterone lowering the carrying capacity of
  the testosterone-producing cells TP from 10,000 to 100 and leaving that of the independent,
  resistant cells T- at 10,000; and Zhang J, Cunningham J, Brown J, Gatenby R (2022) eLife
  11:e76284, doi:10.7554/eLife.76284 (PMC9239688, CC BY 4.0), Eqs. 2-3, the same form for one
  sensitive and one resistant population. The authors' program for the 2017 paper advances the
  state by one explicit step per unit time (read at
  github.com/cunninghamjj/Integrating-evolutionary-dynamics-into-treatment-of-mCRPC, commit
  c40d71f, no licence, restated here, not copied).

  REDUCED MODEL, labelled as one: two populations S (sensitive) and R (resistant), advanced by the
  explicit one-step map
      S' = S + rS S (1 - (S + a R) / K(u)),   R' = R + rR R (1 - (R + b S) / KR),
  where u is "drug on" and K(on) = Kon <= K(off) = Koff. For the 2017 paper this is the pair TP, T-
  with the testosterone-dependent T+ cells left out; for the 2022 paper it is the model itself with
  a = 1, but the 2022 program integrates with a different scheme, to which the comparison part
  below does not apply.

  NAMED HYPOTHESIS: `Admissible P`. Positive rates and capacities, a >= 0, b > 0 (sensitive cells
  take resources from resistant cells), Kon <= Koff, and two step-size conditions
      rS (2 Koff + a KR) <= Kon,     rR (2 KR + b Koff) <= KR,
  which make the one-step map order-preserving on the box 0 <= S <= Koff, 0 <= R <= KR. They are
  conditions on the numerical step, not on biology; whether tumour cells compete as the model says
  is an empirical question nobody has measured in patients.

  PROVED from it (the statement registered as the law is `suppression_and_comparison`):
    1. suppression: the per-capita growth rate of R, rR (1 - (R + b S)/KR), is strictly decreasing
       in S;
    2. comparison: from the same start in the box, under ANY on/off schedule (the trial's
       stop-at-half, resume-at-baseline rule is one), at every step the sensitive population is at
       least, and the resistant population at most, what continuous dosing gives;
    3. hence if the resistant burden has reached a level by step n under the schedule, it has
       reached it by step n under continuous dosing: the time for the resistant population to
       reach any size is at least as long with treatment holidays as without;
    4. and whenever the resistant share R/(S+R) is at least phi under the schedule, it is at least
       phi at that step under continuous dosing (written without division).
  Also proved in this file, not part of the registered statement: `threePop_suppression`, the
  suppression rule for the T- equation of the three-population model.

  NOT established: anything about TOTAL burden or PSA (holidays let S regrow, so total burden can
  be larger under the schedule); the same comparison for the full three-population model or for
  the continuous-time equations (outside the step-size region the map need not be
  order-preserving); that tumours contain these populations, that they compete, or that resistance
  carries a cost; that competitive suppression is why patients on the adaptive rule in the pilot
  trial progressed later (the trial was not randomized and measured no resistant population).
-/

namespace Delphi.LeanBio.Cancer.AdaptiveSuppression

/-- Parameters of the two-population map. `rS`, `rR`: growth per step of sensitive and resistant
cells; `a`: effect of a resistant cell on sensitive cells; `b`: effect of a sensitive cell on
resistant cells; `Kon`, `Koff`: carrying capacity of sensitive cells with and without drug; `KR`:
carrying capacity of resistant cells. -/
structure Params where
  rS : ℝ
  rR : ℝ
  a : ℝ
  b : ℝ
  Kon : ℝ
  Koff : ℝ
  KR : ℝ

/-- Per-capita growth rate of the resistant population. -/
noncomputable def growthR (P : Params) (S R : ℝ) : ℝ := P.rR * (1 - (R + P.b * S) / P.KR)

/-- Carrying capacity of the sensitive population: `Kon` with drug, `Koff` without. -/
noncomputable def cap (P : Params) (u : Bool) : ℝ := if u then P.Kon else P.Koff

/-- One step for the sensitive population. -/
noncomputable def stepS (P : Params) (u : Bool) (S R : ℝ) : ℝ :=
  S + P.rS * S * (1 - (S + P.a * R) / cap P u)

/-- One step for the resistant population. -/
noncomputable def stepR (P : Params) (S R : ℝ) : ℝ := R + R * growthR P S R

/-- The trajectory `(S_n, R_n)` under a dosing schedule `u` (drug on at step `n` iff `u n`). -/
noncomputable def traj (P : Params) (u : ℕ → Bool) (S0 R0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (S0, R0)
  | n + 1 => (stepS P (u n) (traj P u S0 R0 n).1 (traj P u S0 R0 n).2,
      stepR P (traj P u S0 R0 n).1 (traj P u S0 R0 n).2)

/-- Named hypothesis: signs, and a step small enough for the map to preserve order on the box. -/
structure Admissible (P : Params) : Prop where
  rS_pos : 0 < P.rS
  rR_pos : 0 < P.rR
  a_nonneg : 0 ≤ P.a
  b_pos : 0 < P.b
  Kon_pos : 0 < P.Kon
  Kon_le : P.Kon ≤ P.Koff
  KR_pos : 0 < P.KR
  stepS_small : P.rS * (2 * P.Koff + P.a * P.KR) ≤ P.Kon
  stepR_small : P.rR * (2 * P.KR + P.b * P.Koff) ≤ P.KR

/-- A state inside the box of sizes the model allows. -/
structure InBox (P : Params) (S R : ℝ) : Prop where
  S_nonneg : 0 ≤ S
  S_le : S ≤ P.Koff
  R_nonneg : 0 ≤ R
  R_le : R ≤ P.KR

theorem Kon_le_cap {P : Params} (h : Admissible P) (u : Bool) : P.Kon ≤ cap P u := by
  unfold cap
  split
  · exact le_refl _
  · exact h.Kon_le

theorem cap_le_Koff {P : Params} (h : Admissible P) (u : Bool) : cap P u ≤ P.Koff := by
  unfold cap
  split
  · exact h.Kon_le
  · exact le_refl _

theorem cap_pos {P : Params} (h : Admissible P) (u : Bool) : 0 < cap P u :=
  lt_of_lt_of_le h.Kon_pos (Kon_le_cap h u)

theorem Koff_pos {P : Params} (h : Admissible P) : 0 < P.Koff := lt_of_lt_of_le h.Kon_pos h.Kon_le

/-- **Suppression.** More sensitive cells, strictly lower per-capita growth of resistant cells. -/
theorem growthR_strictAnti {P : Params} (h : Admissible P) {S S' : ℝ} (R : ℝ) (hS : S < S') :
    growthR P S' R < growthR P S R := by
  have key : growthR P S R - growthR P S' R = P.rR * P.b * (S' - S) / P.KR := by
    unfold growthR
    ring
  have pos : 0 < P.rR * P.b * (S' - S) / P.KR :=
    div_pos (mul_pos (mul_pos h.rR_pos h.b_pos) (sub_pos.mpr hS)) h.KR_pos
  linarith

/-- The sensitive step is increasing in the sensitive population on the box. -/
theorem stepS_mono_S {P : Params} (h : Admissible P) (u : Bool) {S1 S2 R : ℝ} (h12 : S1 ≤ S2)
    (h1 : S1 ≤ P.Koff) (h2 : S2 ≤ P.Koff) (hR : R ≤ P.KR) :
    stepS P u S1 R ≤ stepS P u S2 R := by
  have key : stepS P u S2 R - stepS P u S1 R
      = (S2 - S1) * (1 + P.rS - P.rS * (S1 + S2 + P.a * R) / cap P u) := by
    unfold stepS
    ring
  have haR : P.a * R ≤ P.a * P.KR := mul_le_mul_of_nonneg_left hR h.a_nonneg
  have hsum : S1 + S2 + P.a * R ≤ 2 * P.Koff + P.a * P.KR := by linarith
  have hnum : P.rS * (S1 + S2 + P.a * R) ≤ cap P u :=
    le_trans (le_trans (mul_le_mul_of_nonneg_left hsum (le_of_lt h.rS_pos)) h.stepS_small)
      (Kon_le_cap h u)
  have hfrac : P.rS * (S1 + S2 + P.a * R) / cap P u ≤ 1 := (div_le_one (cap_pos h u)).mpr hnum
  have hfac : 0 ≤ 1 + P.rS - P.rS * (S1 + S2 + P.a * R) / cap P u := by
    have := h.rS_pos
    linarith
  have hprod := mul_nonneg (sub_nonneg.mpr h12) hfac
  linarith

/-- The sensitive step is decreasing in the resistant population. -/
theorem stepS_anti_R {P : Params} (h : Admissible P) (u : Bool) {S R1 R2 : ℝ} (hS : 0 ≤ S)
    (h12 : R1 ≤ R2) : stepS P u S R2 ≤ stepS P u S R1 := by
  have key : stepS P u S R1 - stepS P u S R2 = P.rS * S * P.a * (R2 - R1) / cap P u := by
    unfold stepS
    ring
  have pos : 0 ≤ P.rS * S * P.a * (R2 - R1) / cap P u :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt h.rS_pos) hS) h.a_nonneg)
      (sub_nonneg.mpr h12)) (le_of_lt (cap_pos h u))
  linarith

/-- With the drug on the sensitive population steps to no more than with any other setting. -/
theorem stepS_on_le {P : Params} (h : Admissible P) (u : Bool) {S R : ℝ} (hS : 0 ≤ S)
    (hR : 0 ≤ R) : stepS P true S R ≤ stepS P u S R := by
  have key : stepS P u S R - stepS P true S R
      = P.rS * S * ((S + P.a * R) / cap P true - (S + P.a * R) / cap P u) := by
    unfold stepS
    ring
  have hnum : 0 ≤ S + P.a * R := add_nonneg hS (mul_nonneg h.a_nonneg hR)
  have hcap : cap P true = P.Kon := by simp [cap]
  have hdiv : (S + P.a * R) / cap P u ≤ (S + P.a * R) / cap P true := by
    rw [hcap]
    exact div_le_div_of_nonneg_left hnum h.Kon_pos (Kon_le_cap h u)
  have hprod := mul_nonneg (mul_nonneg (le_of_lt h.rS_pos) hS) (sub_nonneg.mpr hdiv)
  linarith

/-- The resistant step is increasing in the resistant population on the box. -/
theorem stepR_mono_R {P : Params} (h : Admissible P) {S R1 R2 : ℝ} (hS : S ≤ P.Koff)
    (h12 : R1 ≤ R2) (h1 : R1 ≤ P.KR) (h2 : R2 ≤ P.KR) : stepR P S R1 ≤ stepR P S R2 := by
  have key : stepR P S R2 - stepR P S R1
      = (R2 - R1) * (1 + P.rR - P.rR * (R1 + R2 + P.b * S) / P.KR) := by
    unfold stepR growthR
    ring
  have hbS : P.b * S ≤ P.b * P.Koff := mul_le_mul_of_nonneg_left hS (le_of_lt h.b_pos)
  have hsum : R1 + R2 + P.b * S ≤ 2 * P.KR + P.b * P.Koff := by linarith
  have hnum : P.rR * (R1 + R2 + P.b * S) ≤ P.KR :=
    le_trans (mul_le_mul_of_nonneg_left hsum (le_of_lt h.rR_pos)) h.stepR_small
  have hfrac : P.rR * (R1 + R2 + P.b * S) / P.KR ≤ 1 := (div_le_one h.KR_pos).mpr hnum
  have hfac : 0 ≤ 1 + P.rR - P.rR * (R1 + R2 + P.b * S) / P.KR := by
    have := h.rR_pos
    linarith
  have hprod := mul_nonneg (sub_nonneg.mpr h12) hfac
  linarith

/-- The resistant step is decreasing in the sensitive population: suppression, one step at a
time. -/
theorem stepR_anti_S {P : Params} (h : Admissible P) {S1 S2 R : ℝ} (hR : 0 ≤ R) (h12 : S1 ≤ S2) :
    stepR P S2 R ≤ stepR P S1 R := by
  have key : stepR P S1 R - stepR P S2 R = P.rR * R * P.b * (S2 - S1) / P.KR := by
    unfold stepR growthR
    ring
  have pos : 0 ≤ P.rR * R * P.b * (S2 - S1) / P.KR :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt h.rR_pos) hR) (le_of_lt h.b_pos))
      (sub_nonneg.mpr h12)) (le_of_lt h.KR_pos)
  linarith

/-- The box is invariant under one step, whatever the drug setting. -/
theorem step_inBox {P : Params} (h : Admissible P) (u : Bool) {S R : ℝ} (hb : InBox P S R) :
    InBox P (stepS P u S R) (stepR P S R) := by
  have hKoff := Koff_pos h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : stepS P u 0 R = 0 := by
      unfold stepS
      ring
    have := stepS_mono_S h u hb.S_nonneg (le_of_lt hKoff) hb.S_le hb.R_le
    linarith
  · have hA := stepS_mono_S h u hb.S_le hb.S_le (le_refl P.Koff) hb.R_le
    have hB := stepS_anti_R h u (le_of_lt hKoff) hb.R_nonneg
    have hone : 1 ≤ P.Koff / cap P u := (one_le_div (cap_pos h u)).mpr (cap_le_Koff h u)
    have hC : stepS P u P.Koff 0 = P.Koff - P.rS * P.Koff * (P.Koff / cap P u - 1) := by
      unfold stepS
      ring
    have hprod := mul_nonneg (mul_nonneg (le_of_lt h.rS_pos) (le_of_lt hKoff)) (sub_nonneg.mpr hone)
    linarith
  · have h0 : stepR P S 0 = 0 := by
      unfold stepR
      ring
    have := stepR_mono_R h hb.S_le hb.R_nonneg (le_of_lt h.KR_pos) hb.R_le
    linarith
  · have hA := stepR_mono_R h hb.S_le hb.R_le hb.R_le (le_refl P.KR)
    have hB := stepR_anti_S h (le_of_lt h.KR_pos) hb.S_nonneg
    have hself : P.KR / P.KR = 1 := div_self (ne_of_gt h.KR_pos)
    have hC : stepR P 0 P.KR = P.KR + P.KR * P.rR * (1 - P.KR / P.KR) := by
      unfold stepR growthR
      ring
    rw [hself] at hC
    linarith

/-- One step keeps the order between the continuously dosed state and any other state. -/
theorem step_compare {P : Params} (h : Admissible P) (u : Bool) {Sc Rc Su Ru : ℝ}
    (hc : InBox P Sc Rc) (hu : InBox P Su Ru) (hS : Sc ≤ Su) (hR : Ru ≤ Rc) :
    stepS P true Sc Rc ≤ stepS P u Su Ru ∧ stepR P Su Ru ≤ stepR P Sc Rc := by
  constructor
  · have h1 := stepS_mono_S h true hS hc.S_le hu.S_le hc.R_le
    have h2 := stepS_anti_R h true hu.S_nonneg hR
    have h3 := stepS_on_le h u hu.S_nonneg hu.R_nonneg
    linarith
  · have h1 := stepR_anti_S h hu.R_nonneg hS
    have h2 := stepR_mono_R h hc.S_le hR hu.R_le hc.R_le
    linarith

/-- The comparison, with the invariants the induction needs. -/
theorem traj_compare {P : Params} (h : Admissible P) (u : ℕ → Bool) {S0 R0 : ℝ}
    (hb : InBox P S0 R0) (n : ℕ) :
    InBox P (traj P (fun _ => true) S0 R0 n).1 (traj P (fun _ => true) S0 R0 n).2 ∧
    InBox P (traj P u S0 R0 n).1 (traj P u S0 R0 n).2 ∧
    (traj P (fun _ => true) S0 R0 n).1 ≤ (traj P u S0 R0 n).1 ∧
    (traj P u S0 R0 n).2 ≤ (traj P (fun _ => true) S0 R0 n).2 := by
  induction n with
  | zero => exact ⟨hb, hb, le_refl _, le_refl _⟩
  | succ n ih =>
    obtain ⟨hc, hu, hS, hR⟩ := ih
    have hstep := step_compare h (u n) hc hu hS hR
    exact ⟨step_inBox h true hc, step_inBox h (u n) hu, hstep.1, hstep.2⟩

/-- **Suppression and comparison.** Under `Admissible P`: (1) resistant per-capita growth falls
strictly as the sensitive population rises; (2) under any dosing schedule the sensitive population
is never below, and the resistant population never above, their values under continuous dosing;
(3) a resistant burden reached by step `n` under the schedule is reached by step `n` under
continuous dosing; (4) a resistant share reached at step `n` under the schedule is reached at step
`n` under continuous dosing. -/
theorem suppression_and_comparison {P : Params} (h : Admissible P) :
    (∀ S S' R : ℝ, S < S' → growthR P S' R < growthR P S R) ∧
    (∀ (u : ℕ → Bool) (S0 R0 : ℝ), InBox P S0 R0 → ∀ n : ℕ,
      (traj P (fun _ => true) S0 R0 n).1 ≤ (traj P u S0 R0 n).1 ∧
      (traj P u S0 R0 n).2 ≤ (traj P (fun _ => true) S0 R0 n).2) ∧
    (∀ (u : ℕ → Bool) (S0 R0 : ℝ), InBox P S0 R0 → ∀ (θ : ℝ) (n : ℕ),
      (∃ k, k ≤ n ∧ θ ≤ (traj P u S0 R0 k).2) →
        ∃ k, k ≤ n ∧ θ ≤ (traj P (fun _ => true) S0 R0 k).2) ∧
    (∀ (u : ℕ → Bool) (S0 R0 : ℝ), InBox P S0 R0 → ∀ (φ : ℝ) (n : ℕ), 0 ≤ φ → φ ≤ 1 →
      φ * ((traj P u S0 R0 n).1 + (traj P u S0 R0 n).2) ≤ (traj P u S0 R0 n).2 →
        φ * ((traj P (fun _ => true) S0 R0 n).1 + (traj P (fun _ => true) S0 R0 n).2)
          ≤ (traj P (fun _ => true) S0 R0 n).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S S' R hS
    exact growthR_strictAnti h R hS
  · intro u S0 R0 hb n
    exact (traj_compare h u hb n).2.2
  · intro u S0 R0 hb θ n hreach
    obtain ⟨k, hk, hθ⟩ := hreach
    exact ⟨k, hk, le_trans hθ (traj_compare h u hb k).2.2.2⟩
  · intro u S0 R0 hb φ n hφ0 hφ1 hshare
    have hcmp := (traj_compare h u hb n).2.2
    have hSmul := mul_le_mul_of_nonneg_left hcmp.1 hφ0
    have hRmul := mul_le_mul_of_nonneg_left hcmp.2 (sub_nonneg.mpr hφ1)
    linarith

/-- Per-capita growth rate of the resistant T- cells in the three-population model of the 2017
paper (Eq. 1, third row): `x1` = T+, `x2` = TP, `x3` = T-. -/
noncomputable def growthTminus (r3 K3 a31 a32 x1 x2 x3 : ℝ) : ℝ :=
  r3 * (1 - (a31 * x1 + a32 * x2 + x3) / K3)

/-- **Suppression in the three-population model.** With positive rate, capacity and competition
coefficients, the T- per-capita growth rate is strictly decreasing in the T+ population and in the
TP population. -/
theorem threePop_suppression {r3 K3 a31 a32 : ℝ} (hr : 0 < r3) (hK : 0 < K3) (h31 : 0 < a31)
    (h32 : 0 < a32) (x1 x2 x3 : ℝ) :
    (∀ x1' : ℝ, x1 < x1' → growthTminus r3 K3 a31 a32 x1' x2 x3 < growthTminus r3 K3 a31 a32 x1 x2 x3) ∧
    (∀ x2' : ℝ, x2 < x2' → growthTminus r3 K3 a31 a32 x1 x2' x3 < growthTminus r3 K3 a31 a32 x1 x2 x3) := by
  constructor
  · intro x1' hx
    have key : growthTminus r3 K3 a31 a32 x1 x2 x3 - growthTminus r3 K3 a31 a32 x1' x2 x3
        = r3 * a31 * (x1' - x1) / K3 := by
      unfold growthTminus
      ring
    have pos : 0 < r3 * a31 * (x1' - x1) / K3 :=
      div_pos (mul_pos (mul_pos hr h31) (sub_pos.mpr hx)) hK
    linarith
  · intro x2' hx
    have key : growthTminus r3 K3 a31 a32 x1 x2 x3 - growthTminus r3 K3 a31 a32 x1 x2' x3
        = r3 * a32 * (x2' - x2) / K3 := by
      unfold growthTminus
      ring
    have pos : 0 < r3 * a32 * (x2' - x2) / K3 :=
      div_pos (mul_pos (mul_pos hr h32) (sub_pos.mpr hx)) hK
    linarith

/-- The TP / T- pair of the 2017 model as the authors' program runs it for the matrix of
"representative patient #1" (Table 3): growth per step 0.01 x 0.34657 and 0.01 x 0.66542, effect
of T- on TP 0.5, effect of TP on T- 0.9, TP capacity 100 with abiraterone and 10,000 without, T-
capacity 10,000. The T+ population is left out: this is the reduction, not the paper's model. -/
noncomputable def zhang2017Pair : Params :=
  ⟨34657 / 10000000, 66542 / 10000000, 1 / 2, 9 / 10, 100, 10000, 10000⟩

/-- A model instance: parameters together with the named hypothesis. -/
structure Instance where
  P : Params
  hyp : Admissible P

/-- Non-vacuity: the 2017 TP / T- pair, at the step the authors' program uses, satisfies the
hypothesis (0.0034657 x 25,000 = 86.6 <= 100 and 0.0066542 x 29,000 = 193 <= 10,000). -/
theorem witness : Nonempty Instance :=
  ⟨⟨zhang2017Pair, ⟨by norm_num [zhang2017Pair], by norm_num [zhang2017Pair],
    by norm_num [zhang2017Pair], by norm_num [zhang2017Pair], by norm_num [zhang2017Pair],
    by norm_num [zhang2017Pair], by norm_num [zhang2017Pair], by norm_num [zhang2017Pair],
    by norm_num [zhang2017Pair]⟩⟩⟩

end Delphi.LeanBio.Cancer.AdaptiveSuppression
