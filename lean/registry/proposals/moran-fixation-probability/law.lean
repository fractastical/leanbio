import Mathlib

/-
  Fixation probability of one mutant lineage in a well-mixed compartment (the Moran process).

  Source of the model: Nowak MA, Michor F, Iwasa Y (2003) "The linear process of somatic evolution",
  PNAS 100(25):14966-14969, doi:10.1073/pnas.2535419100, PMC299861, the text before and the legend of
  Fig. 1a and the paragraph after it: a compartment of N cells; in one step a cell is drawn for
  division with probability proportional to its reproductive rate and a cell drawn at random is
  removed; the relative fitness of the mutant is r (the paper writes s); a single mutant takes over
  with probability (1 - 1/r)/(1 - 1/r^N), which is 1/N for a neutral mutant. The paper has no reuse
  licence, so only its abstract is in claim-sources/cancer-cell-cooperation
  (policing-2003-linear-process); the model was read from the free PMC page and is restated here,
  not quoted. The paper attributes the process to its reference 22 (Moran 1962, not fetched).

  MODELLING STATEMENT made here, not taken from the paper's text: with i mutants among N cells the
  number of mutants goes up with probability [r i/(r i + N - i)] [(N - i)/N] (a mutant divides, a
  wild-type cell is removed) and down with probability [(N - i)/(r i + N - i)] [i/N], the removed
  cell being drawn from all N cells. The probability x_i of ending with N mutants then satisfies
  x_0 = 0, x_N = 1 and the one-step recurrence written in `Solves`. This is the usual reading of
  the verbal rule, written out so that it can be checked. The statement is about this finite
  recurrence; no probability space is constructed.

  PROVED, for every r > 0 and N >= 1 (no hypothesis beyond the model):
    * the recurrence with its two boundary values has a solution, sum_{k<i} r^(-k) / sum_{k<N} r^(-k);
    * it has no other: every solution agrees with it at every i <= N;
    * for r != 1 the solution is (1 - r^(-i))/(1 - r^(-N)), and for r = 1 it is i/N; so one mutant
      fixes with probability (1 - 1/r)/(1 - 1/r^N), and 1/N if neutral;
    * for N >= 2 a fitter mutant (r > 1) fixes with probability above 1/N and a less fit one
      (r < 1) below 1/N;
    * the neutral value is the limit: as r -> 1 the fixation probability of one mutant tends to 1/N
      (`neutral_limit`, and for the expression (1 - 1/r)/(1 - 1/r^N) itself `neutral_limit_closed_form`).

  NOT established: that any tissue compartment is well mixed, what r is for a real mutation, or
  anything about mutation, changing compartment size or spatial structure. The times to fixation
  are not treated here. These are consequences of the model's bookkeeping, true whatever cells do.
-/

namespace Delphi.LeanBio.Cancer.MoranFixation

open Finset

/-- Probability that the number of mutants goes from `i` to `i + 1` in one step: a mutant is drawn
for division (weight `r` per mutant, `1` per wild-type cell) and a wild-type cell is removed. -/
noncomputable def pUp (r : ℝ) (N i : ℕ) : ℝ :=
  (r * i / (r * i + ((N : ℝ) - i))) * (((N : ℝ) - i) / N)

/-- Probability that the number of mutants goes from `i` to `i - 1` in one step: a wild-type cell
is drawn for division and a mutant is removed. -/
noncomputable def pDown (r : ℝ) (N i : ℕ) : ℝ :=
  (((N : ℝ) - i) / (r * i + ((N : ℝ) - i))) * ((i : ℝ) / N)

/-- `x i` is a fixation probability for the Moran process with relative fitness `r` in a
compartment of `N` cells: no mutants is lost, `N` mutants is fixed, and in between `x` satisfies
the one-step recurrence of the process. -/
structure Solves (r : ℝ) (N : ℕ) (x : ℕ → ℝ) : Prop where
  lost : x 0 = 0
  fixed : x N = 1
  step : ∀ i, 0 < i → i < N →
    x i = pUp r N i * x (i + 1) + pDown r N i * x (i - 1) + (1 - pUp r N i - pDown r N i) * x i

/-- The partial geometric sum `1 + 1/r + ... + 1/r^(i-1)`. -/
noncomputable def geom (r : ℝ) (i : ℕ) : ℝ := ∑ k ∈ range i, (r⁻¹) ^ k

/-- The candidate solution. -/
noncomputable def closedForm (r : ℝ) (N i : ℕ) : ℝ := geom r i / geom r N

/-- The one-step recurrence at `i` says that successive differences shrink by the factor `1/r`. -/
theorem step_iff {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi : 0 < i) (hiN : i < N) (a b c : ℝ) :
    b = pUp r N i * c + pDown r N i * a + (1 - pUp r N i - pDown r N i) * b ↔
      r * (c - b) = b - a := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hlt : (i : ℝ) < N := by exact_mod_cast hiN
  have hNi : (0 : ℝ) < (N : ℝ) - i := by linarith
  have hN : (0 : ℝ) < N := by linarith
  have hD : (0 : ℝ) < r * i + ((N : ℝ) - i) := add_pos (mul_pos hr hi') hNi
  have hD' := hD.ne'
  have hN' := hN.ne'
  have key : pUp r N i * c + pDown r N i * a + (1 - pUp r N i - pDown r N i) * b - b
      = ((i : ℝ) * ((N : ℝ) - i) / ((r * i + ((N : ℝ) - i)) * N)) * (r * (c - b) - (b - a)) := by
    unfold pUp pDown
    field_simp
    ring
  have hK : 0 < (i : ℝ) * ((N : ℝ) - i) / ((r * i + ((N : ℝ) - i)) * N) :=
    div_pos (mul_pos hi' hNi) (mul_pos hD hN)
  constructor
  · intro h
    have h0 : ((i : ℝ) * ((N : ℝ) - i) / ((r * i + ((N : ℝ) - i)) * N))
        * (r * (c - b) - (b - a)) = 0 := by
      rw [← key]; linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hK.ne'
    · linarith
  · intro h
    have h0 : r * (c - b) - (b - a) = 0 := by linarith
    rw [h0, mul_zero] at key
    linarith

theorem geom_zero (r : ℝ) : geom r 0 = 0 := by simp [geom]

theorem geom_one_step (r : ℝ) : geom r 1 = 1 := by simp [geom]

theorem geom_succ (r : ℝ) (i : ℕ) : geom r (i + 1) = geom r i + (r⁻¹) ^ i := by
  unfold geom; rw [Finset.sum_range_succ]

theorem geom_pos {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : 0 < i) : 0 < geom r i := by
  unfold geom
  apply Finset.sum_pos
  · intro k _; positivity
  · exact ⟨0, Finset.mem_range.mpr hi⟩

theorem inv_mul_pow {r : ℝ} (hr : 0 < r) (j : ℕ) : r * (r⁻¹) ^ (j + 1) = (r⁻¹) ^ j := by
  have hr' : r ≠ 0 := hr.ne'
  rw [pow_succ, ← mul_assoc, mul_comm r, mul_assoc, mul_inv_cancel₀ hr', mul_one]

/-- Every solution is its value at one mutant times the geometric sum. -/
theorem solves_eq_geom {r : ℝ} (hr : 0 < r) {N : ℕ} {x : ℕ → ℝ} (S : Solves r N x) :
    ∀ i, (i ≤ N → x i = x 1 * geom r i) ∧ (i + 1 ≤ N → x (i + 1) = x 1 * geom r (i + 1)) := by
  intro i
  induction i with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [S.lost, geom_zero, mul_zero]
    · rw [zero_add, geom_one_step, mul_one]
  | succ i ih =>
    refine ⟨ih.2, fun h => ?_⟩
    have h1 := ih.1 (by omega)
    have h2 := ih.2 (by omega)
    have hstep := S.step (i + 1) (Nat.succ_pos i) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    have hs := (step_iff hr (Nat.succ_pos i) (by omega : i + 1 < N) (x i) (x (i + 1))
      (x (i + 1 + 1))).mp hstep
    rw [h1, h2, geom_succ r i] at hs
    have h3 : r * (x (i + 1 + 1) - x 1 * (geom r i + (r⁻¹) ^ i))
        = r * (x 1 * (r⁻¹) ^ (i + 1)) := by
      rw [hs, mul_left_comm, inv_mul_pow hr]; ring
    have h4 := mul_left_cancel₀ hr.ne' h3
    rw [geom_succ r (i + 1), geom_succ r i]
    linarith

/-- Uniqueness: a solution is the closed form at every `i ≤ N`. -/
theorem unique {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N) {x : ℕ → ℝ} (S : Solves r N x) :
    ∀ i, i ≤ N → x i = closedForm r N i := by
  intro i hi
  have hG : 0 < geom r N := geom_pos hr (by omega)
  have hN' := (solves_eq_geom hr S N).1 le_rfl
  rw [S.fixed] at hN'
  have hx1 : x 1 = 1 / geom r N := eq_div_of_mul_eq hG.ne' hN'.symm
  rw [(solves_eq_geom hr S i).1 hi, hx1, closedForm]
  ring

/-- Existence: the closed form solves the recurrence with its boundary values. -/
theorem closedForm_solves {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N) :
    Solves r N (closedForm r N) := by
  have hG : 0 < geom r N := geom_pos hr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [closedForm, geom_zero]
  · exact div_self hG.ne'
  · intro i hi hiN
    rw [step_iff hr hi hiN]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel, closedForm]
    rw [geom_succ r (j + 1), geom_succ r j]
    have gen : ∀ a q0 q1 G : ℝ, r * q1 = q0 →
        r * ((a + q0 + q1) / G - (a + q0) / G) = (a + q0) / G - a / G := by
      intro a q0 q1 G h
      have e : r * ((a + q0 + q1) / G - (a + q0) / G) = (r * q1) / G := by ring
      rw [e, h]; ring
    exact gen _ _ _ _ (inv_mul_pow hr j)

theorem geom_neutral (i : ℕ) : geom 1 i = i := by simp [geom]

/-- A neutral mutant lineage of `i` cells fixes with probability `i / N`. -/
theorem closedForm_neutral (N i : ℕ) : closedForm 1 N i = (i : ℝ) / N := by
  simp [closedForm, geom_neutral]

/-- For `r ≠ 1` the solution is `(1 - r^(-i)) / (1 - r^(-N))`. -/
theorem closedForm_ne_one {r : ℝ} (h1 : r ≠ 1) (N i : ℕ) :
    closedForm r N i = (1 - (r⁻¹) ^ i) / (1 - (r⁻¹) ^ N) := by
  have hq : r⁻¹ ≠ 1 := by
    intro h
    exact h1 (inv_eq_one.mp h)
  have hq' : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hq
  have gen : ∀ a b c : ℝ, c ≠ 0 → a / c / (b / c) = (-a) / (-b) := by
    intro a b c hc
    rw [neg_div_neg_eq]
    by_cases hb : b = 0
    · simp [hb]
    · field_simp
  unfold closedForm geom
  rw [geom_sum_eq hq, geom_sum_eq hq, gen _ _ _ hq']
  congr 1 <;> ring

/-- A fitter mutant: the geometric sum is below `N`. -/
theorem geom_lt {r : ℝ} (hr : 1 < r) {N : ℕ} (hN : 2 ≤ N) : geom r N < N := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hq0 : 0 ≤ r⁻¹ := by positivity
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  calc geom r N = ∑ k ∈ range N, (r⁻¹) ^ k := rfl
    _ < ∑ _k ∈ range N, (1 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro k _; exact pow_le_one₀ hq0 hq1.le
        · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hq1⟩
    _ = N := by simp

/-- A less fit mutant: the geometric sum is above `N`. -/
theorem lt_geom {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) < geom r N := by
  have hq1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr
  calc (N : ℝ) = ∑ _k ∈ range N, (1 : ℝ) := by simp
    _ < ∑ k ∈ range N, (r⁻¹) ^ k := by
        apply Finset.sum_lt_sum
        · intro k _; exact one_le_pow₀ hq1.le
        · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hq1⟩
    _ = geom r N := rfl

theorem closedForm_one_mutant (r : ℝ) (N : ℕ) : closedForm r N 1 = 1 / geom r N := by
  rw [closedForm, geom_one_step]

/-- **Fixation probability in the Moran process.** For relative fitness `r > 0` in a compartment
of `N ≥ 1` cells, the one-step recurrence with `x 0 = 0`, `x N = 1` has the solution `closedForm`
and no other on `0..N`; it is `(1 - r^(-i))/(1 - r^(-N))` for `r ≠ 1` and `i/N` for `r = 1`; and for
`N ≥ 2` one mutant fixes with probability above `1/N` if `r > 1` and below `1/N` if `r < 1`. -/
theorem moran_fixation (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 1 ≤ N) :
    Solves r N (closedForm r N) ∧
    (∀ x, Solves r N x → ∀ i, i ≤ N → x i = closedForm r N i) ∧
    (r ≠ 1 → ∀ i, closedForm r N i = (1 - (r⁻¹) ^ i) / (1 - (r⁻¹) ^ N)) ∧
    (r = 1 → ∀ i, closedForm r N i = (i : ℝ) / N) ∧
    (1 < r → 2 ≤ N → 1 / (N : ℝ) < closedForm r N 1) ∧
    (r < 1 → 2 ≤ N → closedForm r N 1 < 1 / (N : ℝ)) := by
  refine ⟨closedForm_solves hr hN, fun x S => unique hr hN S, fun h1 i => closedForm_ne_one h1 N i,
    ?_, ?_, ?_⟩
  · intro h1 i
    subst h1
    exact closedForm_neutral N i
  · intro h1 h2
    rw [closedForm_one_mutant]
    exact one_div_lt_one_div_of_lt (geom_pos hr (by omega)) (geom_lt h1 h2)
  · intro h1 h2
    rw [closedForm_one_mutant]
    have hNpos : (0 : ℝ) < N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact one_div_lt_one_div_of_lt hNpos (lt_geom hr h1 h2)

/-- **Neutral limit.** As the relative fitness tends to one, the fixation probability of a single
mutant tends to `1/N`. -/
theorem neutral_limit (N : ℕ) :
    Filter.Tendsto (fun r : ℝ => closedForm r N 1) (nhds 1) (nhds (1 / (N : ℝ))) := by
  have hc : ContinuousAt (fun r : ℝ => geom r N) 1 := by
    unfold geom
    show Filter.Tendsto (fun r : ℝ => ∑ k ∈ range N, (r⁻¹) ^ k) (nhds 1)
      (nhds (∑ k ∈ range N, ((1 : ℝ)⁻¹) ^ k))
    exact tendsto_finsetSum _ (fun k _ => ((continuousAt_inv₀ one_ne_zero).pow k).tendsto)
  have h1 : (fun r : ℝ => closedForm r N 1) = fun r : ℝ => (geom r N)⁻¹ := by
    funext r
    rw [closedForm_one_mutant, one_div]
  rw [h1]
  by_cases hN : N = 0
  · subst hN
    simp [geom]
  · have hne : geom 1 N ≠ 0 := by
      rw [geom_neutral]
      exact_mod_cast hN
    have h2 : Filter.Tendsto (fun r : ℝ => (geom r N)⁻¹) (nhds 1) (nhds ((geom 1 N)⁻¹)) :=
      hc.inv₀ hne
    rw [geom_neutral] at h2
    rw [one_div]
    exact h2

/-- The same limit for the expression `(1 - 1/r)/(1 - 1/r^N)` itself, taken over `r ≠ 1`. -/
theorem neutral_limit_closed_form (N : ℕ) :
    Filter.Tendsto (fun r : ℝ => (1 - r⁻¹) / (1 - (r⁻¹) ^ N)) (nhdsWithin 1 {1}ᶜ)
      (nhds (1 / (N : ℝ))) := by
  have h := (neutral_limit N).mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr1 : r ≠ 1 := by simpa using hr
  rw [closedForm_ne_one hr1 N 1, pow_one]

/-- A model instance: a fitness, a compartment size and a solution of the recurrence. -/
structure Instance where
  r : ℝ
  N : ℕ
  x : ℕ → ℝ
  sol : Solves r N x

/-- Non-vacuity: relative fitness two in a compartment of ten cells (a cell of the paper's Table 1)
has a fixation-probability function. -/
theorem witness : Nonempty Instance :=
  ⟨⟨2, 10, closedForm 2 10, closedForm_solves two_pos (by norm_num)⟩⟩

end Delphi.LeanBio.Cancer.MoranFixation
