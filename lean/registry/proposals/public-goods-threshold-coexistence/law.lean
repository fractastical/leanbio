import Mathlib

/-
  A threshold and a stable mix of producers and non-producers in the public goods game.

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

  NAMED HYPOTHESIS: `ThresholdGood G`. The first producer does not repay its cost
  (b(1) - b(0) < c), the last producer does not repay its cost (b(m + 1) - b(m) < c), and at some
  mixed frequency one more producer more than repays its cost (c < gain). A sigmoid benefit with a
  cost that is "not too high" is the paper's case; whether a given growth factor satisfies the
  three inequalities is an empirical question.

  PROVED from it: there are frequencies 0 < x_u < x_s < 1 with equal fitness of the two types at
  both, such that
    * below x_u non-producers are fitter (producers started below the threshold are lost),
    * above x_s non-producers are fitter (a producer population is invaded and pulled back to x_s),
    * somewhere between them producers are fitter.
  So the pure non-producer state resists invasion by rare producers, the pure producer state does
  not resist non-producers, and the two types are held together at x_s from above. This is the
  bistability and coexistence the paper describes for its Fig. 3.

  NOT established: that x_s attracts from below everywhere on (x_u, x_s) (the gain could touch c
  in between), uniqueness of the two equilibria, convergence of any dynamics (only the sign of the
  fitness difference is proved), or that the hypothesis holds for IGF-II in the paper's cells.
-/

namespace Delphi.LeanBio.Cancer.PublicGoodsCoexistence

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

/-- With no other producers around, the gain is the first increment of the benefit. -/
theorem gain_zero (G : Game) : gain G 0 = G.b 1 - G.b 0 := by
  unfold gain
  rw [Finset.sum_eq_single 0]
  · simp [weight]
  · intro j _ hj
    simp [weight, hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos G.m)) h

/-- With every other cell a producer, the gain is the last increment of the benefit. -/
theorem gain_one (G : Game) : gain G 1 = G.b (G.m + 1) - G.b G.m := by
  unfold gain
  rw [Finset.sum_eq_single G.m]
  · simp [weight]
  · intro j hj hjm
    have hlt : j < G.m + 1 := Finset.mem_range.mp hj
    have hne : G.m - j ≠ 0 := by omega
    simp [weight, hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self G.m)) h

/-- The gain is a polynomial in the producer frequency, hence continuous. -/
theorem gain_continuous (G : Game) : Continuous (fun x => gain G x) := by
  unfold gain weight
  fun_prop

/-- Last crossing of a level by a continuous function that starts above it and ends below it. -/
theorem exists_last_crossing {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ} (hab : a ≤ b)
    (ha : c < g a) (hb : g b < c) :
    ∃ s, a < s ∧ s < b ∧ g s = c ∧ ∀ x, s < x → x ≤ b → g x < c := by
  have hSc : IsCompact (Set.Icc a b ∩ {x | c ≤ g x}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hg)
  have hSne : (Set.Icc a b ∩ {x | c ≤ g x}).Nonempty := ⟨a, ⟨le_refl a, hab⟩, le_of_lt ha⟩
  have hmem := hSc.sSup_mem hSne
  have hbdd := hSc.bddAbove
  obtain ⟨⟨hsa, hsb'⟩, hsc⟩ := hmem
  have hsc' : c ≤ g (sSup (Set.Icc a b ∩ {x | c ≤ g x})) := hsc
  have habove : ∀ x, sSup (Set.Icc a b ∩ {x | c ≤ g x}) < x → x ≤ b → g x < c := by
    intro x hsx hxb
    by_contra hcon
    have hxS : x ∈ Set.Icc a b ∩ {x | c ≤ g x} := ⟨⟨le_trans hsa (le_of_lt hsx), hxb⟩, not_lt.mp hcon⟩
    have := le_csSup hbdd hxS
    linarith
  have hsb : sSup (Set.Icc a b ∩ {x | c ≤ g x}) < b := by
    rcases lt_or_eq_of_le hsb' with h | h
    · exact h
    · exfalso
      rw [h] at hsc'
      linarith
  have hgs : g (sSup (Set.Icc a b ∩ {x | c ≤ g x})) = c := by
    apply le_antisymm _ hsc'
    by_contra hcon
    have hcon' : c < g (sSup (Set.Icc a b ∩ {x | c ≤ g x})) := not_le.mp hcon
    have hc : c ∈ Set.Icc (g b) (g (sSup (Set.Icc a b ∩ {x | c ≤ g x}))) := ⟨le_of_lt hb, le_of_lt hcon'⟩
    obtain ⟨y, hy, hyc⟩ := intermediate_value_Icc' (le_of_lt hsb) hg.continuousOn hc
    have hys : sSup (Set.Icc a b ∩ {x | c ≤ g x}) ≠ y := by
      intro h
      rw [← h] at hyc
      linarith
    have := habove y (lt_of_le_of_ne hy.1 hys) hy.2
    linarith
  have has : a < sSup (Set.Icc a b ∩ {x | c ≤ g x}) := by
    rcases lt_or_eq_of_le hsa with h | h
    · exact h
    · exfalso
      rw [← h] at hgs
      linarith
  exact ⟨_, has, hsb, hgs, habove⟩

/-- First crossing of a level by a continuous function that starts below it and ends above it. -/
theorem exists_first_crossing {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ} (hab : a ≤ b)
    (ha : g a < c) (hb : c < g b) :
    ∃ s, a < s ∧ s < b ∧ g s = c ∧ ∀ x, a ≤ x → x < s → g x < c := by
  have hg' : Continuous (fun y => g (-y)) := hg.comp continuous_neg
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := exists_last_crossing hg' (a := -b) (b := -a) (c := c)
    (by linarith) (by simpa using hb) (by simpa using ha)
  refine ⟨-s, by linarith, by linarith, hs3, ?_⟩
  intro x hax hxs
  have := hs4 (-x) (by linarith) (by linarith)
  simpa using this

/-- Named hypothesis: neither the first nor the last producer repays its cost, but at some mixed
frequency one more producer more than repays it. -/
structure ThresholdGood (G : Game) : Prop where
  first_small : G.b 1 - G.b 0 < G.c
  last_small : G.b (G.m + 1) - G.b G.m < G.c
  some_large : ∃ x, 0 < x ∧ x < 1 ∧ G.c < gain G x

/-- **Threshold and coexistence.** Under `ThresholdGood G` there are a threshold frequency `xu` and
a coexistence frequency `xs`, both equilibria, with non-producers fitter below `xu` and above
`xs` and producers fitter somewhere in between. -/
theorem threshold_and_coexistence {G : Game} (h : ThresholdGood G) :
    ∃ xu xs : ℝ, 0 < xu ∧ xu < xs ∧ xs < 1 ∧
      fitP G xu = fitN G xu ∧ fitP G xs = fitN G xs ∧
      (∀ x, 0 ≤ x → x < xu → fitP G x < fitN G x) ∧
      (∀ x, xs < x → x ≤ 1 → fitP G x < fitN G x) ∧
      (∃ x, xu < x ∧ x < xs ∧ fitN G x < fitP G x) := by
  obtain ⟨x1, h0, h1, hx⟩ := h.some_large
  have hg := gain_continuous G
  obtain ⟨xs, hs1, hs2, hs3, hs4⟩ := exists_last_crossing hg (a := x1) (b := 1) (c := G.c)
    (le_of_lt h1) hx (by rw [gain_one]; exact h.last_small)
  obtain ⟨xu, hu1, hu2, hu3, hu4⟩ := exists_first_crossing hg (a := 0) (b := x1) (c := G.c)
    (le_of_lt h0) (by rw [gain_zero]; exact h.first_small) hx
  have hs3' : gain G xs = G.c := hs3
  have hu3' : gain G xu = G.c := hu3
  refine ⟨xu, xs, hu1, by linarith, hs2, ?_, ?_, ?_, ?_, ⟨x1, hu2, hs1, ?_⟩⟩
  · have := fit_diff G xu
    linarith
  · have := fit_diff G xs
    linarith
  · intro x hx0 hxu
    have h2 := fit_diff G x
    have h3 : gain G x < G.c := hu4 x hx0 hxu
    linarith
  · intro x hxs hx1
    have h2 := fit_diff G x
    have h3 : gain G x < G.c := hs4 x hxs hx1
    linarith
  · have := fit_diff G x1
    linarith

/-- A step benefit in a group of three: the good is made only when at least two members produce;
the cost is one quarter. Illustrative, not fitted to any data. -/
noncomputable def stepGame : Game := ⟨fun j => if 2 ≤ j then 1 else 0, 1 / 4, 2⟩

theorem gain_stepGame (x : ℝ) : gain stepGame x = 2 * x * (1 - x) := by
  unfold gain stepGame weight
  simp [Finset.sum_range_succ, Nat.choose]

/-- A model instance: a game together with the named hypothesis. -/
structure Instance where
  G : Game
  hyp : ThresholdGood G

/-- Non-vacuity: the step game satisfies the hypothesis (its gain at one half is one half). -/
theorem witness : Nonempty Instance :=
  ⟨⟨stepGame, ⟨by norm_num [stepGame], by norm_num [stepGame],
    ⟨1 / 2, by norm_num, by norm_num, by rw [gain_stepGame]; norm_num [stepGame]⟩⟩⟩⟩

end Delphi.LeanBio.Cancer.PublicGoodsCoexistence
