import Mathlib

/-
  Total consumption equals total renewal: the mean-field balance of the dispersal model of Aktipis,
  Maley and Pepper, and the number of cells it allows.

  Source of the model: Aktipis CA, Maley CC, Pepper JW (2012) "Dispersal evolution in neoplasms: the
  role of disregulated metabolism in the evolution of cell motility", Cancer Prevention Research
  5(2):266-275, doi:10.1158/1940-6207.CAPR-11-0004, PMC3273626, Methods (Process overview and
  scheduling), Table 1 and Appendix (Model Schedule): at every time step each cell adds its
  metabolic rate to its energy and the resource of its patch declines by the same amount; then every
  patch is renewed by a fixed amount; then a fixed proportion of each patch's resource is passed to
  its eight neighbours on a grid that wraps around. The paper has no reuse licence, so only its
  abstract is in claim-sources/cancer-cell-cooperation (game-2012-dispersal-evolution); the rules
  were read from the free PMC text and are restated here, not quoted.

  MODELLING STATEMENT made here, not taken from the paper's text: a cell's draw is not limited by
  what its patch holds (the Appendix states both updates without a condition), so the total drawn
  in a step is the sum of the metabolic rates of the cells alive at the start of that step; and
  diffusion on a wrapped grid moves resource without creating or destroying it. The whole grid then
  has one account: the total stock S goes up by P r (P patches, renewal r) and down by the total
  consumption C t.

  PROVED from that recursion (no further hypothesis), for any sequence of cell numbers:
    * `mean_field_balance` (the registered statement): over T >= 1 steps the time-averaged total
      consumption is the total renewal minus the change of the stock per step,
      (sum of C) / T = P r - (S_T - S_0) / T; and if the stock at the end equals the stock at the
      start, the average is exactly P r;
    * `one_type_capacity`: with one cell type drawing c > 0 per cell and a stationary stock, the
      time-averaged number of cells is P r / c;
    * `two_type_capacity`: with two types drawing c1 and c2 and a stationary stock, the averages
      satisfy c1 N1 + c2 N2 = P r;
    * `capacity_antitone`: with P r > 0, P r / c is strictly smaller for a larger c.

  NOT established: that a population persists at all (a population that dies out leaves the stock
  growing, and the balance then says only that); which movement probability evolves; anything about
  real cells. This is an identity of the model's accounting, true whatever tumours do, and it is
  uninformative about them. The paper reports its cell numbers as falling "in a logistical fashion";
  whether they sit at P r / c is a comparison made in the model's result file, not here.
-/

namespace Delphi.LeanBio.Cancer.DispersalCommonsCapacity

open Finset

/-- The grid as one account: `P` patches (a count, written as a real), each renewed by `r` per
step. -/
structure Grid where
  P : ℝ
  r : ℝ

/-- Total resource at the start of step `t`, when the cells alive at the start of step `s` draw
`C s` in total: the stock goes down by the consumption and up by the renewal of all patches. -/
noncomputable def stock (F : Grid) (S0 : ℝ) (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => S0
  | t + 1 => stock F S0 C t - C t + F.P * F.r

/-- The balance, telescoped: consumption so far is renewal so far minus the change of the stock. -/
theorem stock_sum (F : Grid) (S0 : ℝ) (C : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, C t = T * (F.P * F.r) - (stock F S0 C T - S0) := by
  induction T with
  | zero => simp [stock]
  | succ n ih =>
    have h : stock F S0 C (n + 1) = stock F S0 C n - C n + F.P * F.r := rfl
    rw [Finset.sum_range_succ, ih, h]
    push_cast
    ring

/-- **Mean-field balance.** Over `T ≥ 1` steps the time-averaged total consumption equals the total
renewal minus the change of the resource stock per step; with a stationary stock it equals the
total renewal `P r`. -/
theorem mean_field_balance (F : Grid) (S0 : ℝ) (C : ℕ → ℝ) (T : ℕ) (hT : 0 < T) :
    ((∑ t ∈ range T, C t) / T = F.P * F.r - (stock F S0 C T - S0) / T) ∧
      (stock F S0 C T = S0 → (∑ t ∈ range T, C t) / T = F.P * F.r) := by
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  have hsum := stock_sum F S0 C T
  refine ⟨?_, ?_⟩
  · rw [hsum, sub_div, mul_div_cancel_left₀ _ hT']
  · intro hstat
    rw [hsum, hstat, sub_self, sub_zero, mul_div_cancel_left₀ _ hT']

/-- One cell type drawing `c > 0` per cell: with a stationary stock the time-averaged number of
cells is `P r / c`. -/
theorem one_type_capacity (F : Grid) (S0 c : ℝ) (N : ℕ → ℝ) (T : ℕ) (hT : 0 < T) (hc : 0 < c)
    (hstat : stock F S0 (fun t => c * N t) T = S0) :
    (∑ t ∈ range T, N t) / T = F.P * F.r / c := by
  have h := (mean_field_balance F S0 (fun t => c * N t) T hT).2 hstat
  rw [← Finset.mul_sum] at h
  have hc' : c ≠ 0 := hc.ne'
  rw [eq_div_iff hc']
  rw [← h]
  ring

/-- Two cell types drawing `c1` and `c2` per cell: with a stationary stock the time-averaged
numbers satisfy `c1 N1 + c2 N2 = P r`. -/
theorem two_type_capacity (F : Grid) (S0 c1 c2 : ℝ) (N1 N2 : ℕ → ℝ) (T : ℕ) (hT : 0 < T)
    (hstat : stock F S0 (fun t => c1 * N1 t + c2 * N2 t) T = S0) :
    c1 * ((∑ t ∈ range T, N1 t) / T) + c2 * ((∑ t ∈ range T, N2 t) / T) = F.P * F.r := by
  have h := (mean_field_balance F S0 (fun t => c1 * N1 t + c2 * N2 t) T hT).2 hstat
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [← h]
  ring

/-- With a positive total renewal, the number of cells a stationary stock allows is strictly
smaller for a larger consumption per cell. -/
theorem capacity_antitone (F : Grid) (c c' : ℝ) (hPr : 0 < F.P * F.r) (hc : 0 < c) (hcc : c < c') :
    F.P * F.r / c' < F.P * F.r / c :=
  div_lt_div_of_pos_left hPr hc hcc

/-- A model instance with a stationary stock: the hypothesis of the second part of
`mean_field_balance` is satisfiable with a positive number of cells. -/
structure Instance where
  F : Grid
  S0 : ℝ
  C : ℕ → ℝ
  T : ℕ
  T_pos : 0 < T
  consuming : ∀ t, 0 < C t
  stationary : stock F S0 C T = S0

/-- Non-vacuity: 2601 patches renewed by 1, total consumption 2601 at every step (2601 cells
drawing 1, or 1734 drawing 3/2), one step: the stock returns to where it started. -/
theorem witness : Nonempty Instance :=
  ⟨⟨⟨2601, 1⟩, 100, fun _ => 2601, 1, by norm_num, fun _ => by norm_num, by
    show (100 : ℝ) - 2601 + 2601 * 1 = 100
    norm_num⟩⟩

end Delphi.LeanBio.Cancer.DispersalCommonsCapacity
