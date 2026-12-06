import Mathlib

/-
  A wider sharing group holds fewer producers, when one producer is enough.

  Source of the model: Archetti M, Ferraro DA, Christofori G (2015) "Heterogeneity for IGF-II
  production maintained by public goods dynamics in neuroendocrine pancreatic cancer", PNAS,
  doi:10.1073/pnas.1414653112, PMC4330744, Materials and Methods, "Public Goods Game": a cell is a
  producer or a non-producer of the growth factor; producers pay a fixed cost c; a cell benefits
  from the factor produced by all cells in its group of size n; the benefits of a producer and a
  non-producer are V(j + 1) and V(j), with j the number of producers among the other n - 1 cells.
  The paper takes V sigmoid; nothing below assumes a particular V. The paper has no reuse licence,
  so only its abstract is in claim-sources/cancer-cell-cooperation (game-2015-igf2-public-goods);
  the model was read from the free PMC page and is restated here, not quoted.

  MODELLING STATEMENT made here, not taken from the paper's text: in a well-mixed population with
  producer frequency x, the number j of producers among the m = n - 1 other group members is
  binomial(m, x). The paper says groups "are updated at every generation" and refers to its
  reference 23 for the theory; the binomial form is the usual reading of that, written out so it
  can be checked.

  The third handle of the game is the group size. The paper reports, from simulations on Voronoi
  networks, that a larger diffusion range of the growth factor lowers the share of producers
  "because it increases the size of the group that benefits from a cell's production". This file
  proves that statement exactly in one limit of the paper's benefit function: the good is fully
  made as soon as one group member produces it (the volunteer's dilemma; in the paper's
  parametrization, inflection point h near 0 and steepness s large).

  NAMED HYPOTHESIS: `SharedGoodEquilibria c m n x y`. The cost satisfies 0 < c < 1; x is a mixed
  equilibrium of the one-producer-suffices game when each cell shares with m others, and y is one
  when each cell shares with n > m others.

  PROVED from it: y < x. The equilibrium share of producers is strictly lower in the larger group.

  HOW COUPLING WOULD ENTER, as an ASSUMPTION and not a result: if stronger cell-cell coupling
  (gap junctions, tumour microtubes) lets a good made by one cell reach more cells, coupling raises
  the group size, and by this file lowers the producer share. That reading fits goods that pass
  through junctions (small molecules such as cGAMP or calcium); it does not fit IGF-II, a secreted
  protein whose range is set by diffusion outside the cells. No paper in
  claim-sources/cancer-cell-cooperation measures a sharing-group size as a function of coupling.

  NOT established: the same ordering for a general sigmoid benefit (the paper shows it only by
  simulation), existence of the equilibria (assumed in the hypothesis; the witness gives one pair),
  or any effect of coupling in a real tissue.
-/

namespace Delphi.LeanBio.Cancer.PublicGoodsSharingRange

open Finset

/-- A public goods game among cells. `b j` is the benefit each member of a group receives when the
group holds `j` producers, `c` is the cost each producer pays, and `m` is the number of OTHER cells
in the group (group size `m + 1`; the paper's `n` is `m + 1`). -/
structure Game where
  b : ℕ → ℝ
  c : ℝ
  m : ℕ

/-- Probability that exactly `j` of the `m` other group members are producers when producers have
frequency `x` in a well-mixed population (binomial sampling of group members). -/
noncomputable def weight (m : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j)

/-- Expected fitness of a producer: its group holds the `j` other producers and itself, and it pays
the cost. -/
noncomputable def fitP (G : Game) (x : ℝ) : ℝ :=
  ∑ j ∈ range (G.m + 1), weight G.m x j * G.b (j + 1) - G.c

/-- Expected fitness of a non-producer: its group holds only the `j` other producers. -/
noncomputable def fitN (G : Game) (x : ℝ) : ℝ :=
  ∑ j ∈ range (G.m + 1), weight G.m x j * G.b j

/-- Gain from switching: the expected extra benefit that one more producer adds to its own group. -/
noncomputable def gain (G : Game) (x : ℝ) : ℝ :=
  ∑ j ∈ range (G.m + 1), weight G.m x j * (G.b (j + 1) - G.b j)

/-- A producer's fitness advantage is the gain from switching minus the cost. -/
theorem fit_diff (G : Game) (x : ℝ) : fitP G x - fitN G x = gain G x - G.c := by
  unfold fitP fitN gain
  have : ∑ j ∈ range (G.m + 1), weight G.m x j * (G.b (j + 1) - G.b j)
      = ∑ j ∈ range (G.m + 1), weight G.m x j * G.b (j + 1) - ∑ j ∈ range (G.m + 1), weight G.m x j * G.b j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [this]
  ring

/-- One producer suffices: every member of a group with at least one producer gets benefit one. -/
noncomputable def volunteer (c : ℝ) (m : ℕ) : Game := ⟨fun j => if j = 0 then 0 else 1, c, m⟩

/-- In that game the gain from switching is the chance that nobody else in the group produces. -/
theorem gain_volunteer (c : ℝ) (m : ℕ) (x : ℝ) : gain (volunteer c m) x = (1 - x) ^ m := by
  unfold gain volunteer
  simp only []
  rw [Finset.sum_eq_single 0]
  · simp [weight]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

/-- Named hypothesis: two mixed equilibria of the one-producer-suffices game at the same cost, one
for a group with `m` other members and one for a larger group with `n` other members. -/
structure SharedGoodEquilibria (c : ℝ) (m n : ℕ) (x y : ℝ) : Prop where
  cost_pos : 0 < c
  cost_lt_one : c < 1
  larger : m < n
  x_mem : 0 ≤ x ∧ x ≤ 1
  y_mem : 0 ≤ y ∧ y ≤ 1
  eq_small : fitP (volunteer c m) x = fitN (volunteer c m) x
  eq_large : fitP (volunteer c n) y = fitN (volunteer c n) y

/-- **A wider sharing group holds fewer producers.** Under `SharedGoodEquilibria c m n x y` the
equilibrium producer frequency `y` of the larger group is strictly below that of the smaller one. -/
theorem sharing_range_lowers_producer_share {c : ℝ} {m n : ℕ} {x y : ℝ}
    (h : SharedGoodEquilibria c m n x y) : y < x := by
  have hx : (1 - x) ^ m = c := by
    have h1 := fit_diff (volunteer c m) x
    rw [gain_volunteer] at h1
    have h2 := h.eq_small
    have h3 : (volunteer c m).c = c := rfl
    rw [h3] at h1
    linarith
  have hy : (1 - y) ^ n = c := by
    have h1 := fit_diff (volunteer c n) y
    rw [gain_volunteer] at h1
    have h2 := h.eq_large
    have h3 : (volunteer c n).c = c := rfl
    rw [h3] at h1
    linarith
  have hp0 : 0 ≤ 1 - x := by linarith [h.x_mem.2]
  have hp1 : 1 - x < 1 := by
    by_contra hcon
    have hx0 : x = 0 := by linarith [h.x_mem.1]
    rw [hx0] at hx
    simp at hx
    linarith [h.cost_lt_one]
  have hppos : 0 < 1 - x := by
    rcases lt_or_eq_of_le hp0 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hx
      have hm : m ≠ 0 := by
        intro hm0
        rw [hm0] at hx
        simp at hx
        linarith [h.cost_lt_one]
      rw [zero_pow hm] at hx
      linarith [h.cost_pos]
  by_contra hcon
  have hle : 1 - y ≤ 1 - x := by linarith
  have hq0 : 0 ≤ 1 - y := by linarith [h.y_mem.2]
  have h1 : (1 - y) ^ n ≤ (1 - x) ^ n := pow_le_pow_left₀ hq0 hle n
  have h2 : (1 - x) ^ n < (1 - x) ^ m := pow_lt_pow_right_of_lt_one₀ hppos hp1 h.larger
  linarith

/-- A model instance: a cost, two group sizes and their equilibria, with the hypothesis. -/
structure Instance where
  c : ℝ
  m : ℕ
  n : ℕ
  x : ℝ
  y : ℝ
  hyp : SharedGoodEquilibria c m n x y

/-- Non-vacuity: cost one quarter; sharing with one other cell gives equilibrium three quarters,
sharing with two others gives one half. -/
theorem witness : Nonempty Instance :=
  ⟨⟨1 / 4, 1, 2, 3 / 4, 1 / 2,
    ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by
        have h := fit_diff (volunteer (1 / 4) 1) (3 / 4)
        rw [gain_volunteer] at h
        have h3 : (volunteer (1 / 4) 1).c = 1 / 4 := rfl
        rw [h3] at h
        norm_num at h
        linarith,
      by
        have h := fit_diff (volunteer (1 / 4) 2) (1 / 2)
        rw [gain_volunteer] at h
        have h3 : (volunteer (1 / 4) 2).c = 1 / 4 := rfl
        rw [h3] at h
        norm_num at h
        linarith⟩⟩⟩

end Delphi.LeanBio.Cancer.PublicGoodsSharingRange
