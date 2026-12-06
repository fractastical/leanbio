import Mathlib

/-
  The population grows fastest at a mixed producer frequency in the public goods game.

  Source of the model: Archetti M, Ferraro DA, Christofori G (2015) "Heterogeneity for IGF-II
  production maintained by public goods dynamics in neuroendocrine pancreatic cancer", PNAS,
  doi:10.1073/pnas.1414653112, PMC4330744, Materials and Methods, "Public Goods Game": a cell is a
  producer or a non-producer of the growth factor; producers pay a fixed cost c; a cell benefits
  from the factor produced by all cells in its group of size n; the benefits of a producer and a
  non-producer are V(j + 1) and V(j), with j the number of producers among the other n - 1 cells.
  The paper takes V sigmoid; nothing below assumes a particular V. The paper has no reuse licence,
  so only its abstract is in claim-sources/cancer-cell-cooperation (game-2015-igf2-public-goods);
  the model was read from the free PMC page and is restated here, not quoted. The paper's Fig. 4
  draws the mean fitness of a mixed population and reports that measured growth is highest at an
  intermediate fraction of producers (claim cancer-game-2015-igf2-public-goods-03).

  MODELLING STATEMENT made here, not taken from the paper's text: in a well-mixed population with
  producer frequency x, the number j of producers among the m = n - 1 other group members is
  binomial(m, x), and the mean fitness of the population is x * (producer fitness) +
  (1 - x) * (non-producer fitness).

  NAMED HYPOTHESIS: `CostlySaturatingGood G`. (i) In a group made only of producers, the last
  producer adds less benefit to the whole group than its own cost: (m + 1) * (b(m+1) - b(m)) < c.
  (ii) A group made only of producers still does better, net of the cost, than a group with none:
  c < b(m+1) - b(0). A benefit that has saturated by the time every cell produces, with a cost that
  is neither negligible nor prohibitive, is the paper's case; whether a given growth factor
  satisfies the two inequalities is an empirical question.

  PROVED from it: there is a frequency 0 < x* < 1 at which the mean fitness is at least as high as
  at every frequency in [0, 1] and strictly higher than in a population of only producers and than
  in a population of only non-producers.

  The other four public-goods laws (invasion conditions, threshold and coexistence, cost-to-benefit
  ratio, sharing range) are about the SIGN of the fitness difference between the two types. This
  one is about the LEVEL of the population's mean fitness, which those four do not mention.

  NOT established: where x* lies relative to the stable mixed equilibrium (in the paper's Fig. 4A
  the peak is above it), uniqueness of the maximiser, that any dynamics reach x*, or that the
  hypothesis holds for IGF-II in the paper's cells.
-/

namespace Delphi.LeanBio.Cancer.PublicGoodsGrowthPeak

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

/-- Mean fitness of a population with producer frequency `x`. -/
noncomputable def meanFit (G : Game) (x : ℝ) : ℝ :=
  x * fitP G x + (1 - x) * fitN G x

/-- With no producers around, a non-producer gets the benefit of an empty group. -/
theorem fitN_zero (G : Game) : fitN G 0 = G.b 0 := by
  unfold fitN
  rw [Finset.sum_eq_single 0]
  · simp [weight]
  · intro j _ hj
    simp [weight, hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos G.m)) h

/-- With every other cell a producer, a non-producer gets the benefit of `m` producers. -/
theorem fitN_one (G : Game) : fitN G 1 = G.b G.m := by
  unfold fitN
  rw [Finset.sum_eq_single G.m]
  · simp [weight]
  · intro j hj hjm
    have hlt : j < G.m + 1 := Finset.mem_range.mp hj
    have hne : G.m - j ≠ 0 := by omega
    simp [weight, hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self G.m)) h

/-- The part of a producer's expected benefit that comes from groups with at least one
non-producer among the others, with one factor `1 - x` taken out. -/
noncomputable def rest (G : Game) (x : ℝ) : ℝ :=
  ∑ j ∈ range G.m, (G.m.choose j : ℝ) * x ^ j * (1 - x) ^ (G.m - 1 - j) * G.b (j + 1)

/-- Splitting a producer's fitness: groups with a non-producer among the others carry a factor
`1 - x`; the group of producers only has probability `x ^ m`. -/
theorem fitP_split (G : Game) (x : ℝ) :
    fitP G x = (1 - x) * rest G x + x ^ G.m * G.b (G.m + 1) - G.c := by
  unfold fitP rest
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hlast : weight G.m x G.m = x ^ G.m := by simp [weight]
  rw [hlast]
  have hsum : ∑ j ∈ range G.m, weight G.m x j * G.b (j + 1)
      = ∑ j ∈ range G.m, (1 - x) * ((G.m.choose j : ℝ) * x ^ j * (1 - x) ^ (G.m - 1 - j) * G.b (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < G.m := Finset.mem_range.mp hj
    have hexp : G.m - j = (G.m - 1 - j) + 1 := by omega
    unfold weight
    rw [hexp, pow_succ]
    ring
  rw [hsum]

/-- With every other cell a producer, only the group with exactly one non-producer among the
others contributes to `rest`, and there are `m` ways to choose that cell. -/
theorem rest_one (G : Game) : rest G 1 = (G.m : ℝ) * G.b G.m := by
  unfold rest
  rcases Nat.eq_zero_or_pos G.m with h0 | hpos
  · simp [h0]
  · obtain ⟨k, hk⟩ : ∃ k, G.m = k + 1 := ⟨G.m - 1, by omega⟩
    rw [hk, Finset.sum_eq_single k]
    · simp [Nat.choose_succ_self_right]
    · intro j hj hjk
      have hlt : j < k + 1 := Finset.mem_range.mp hj
      have hne : k - j ≠ 0 := by omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

/-- What is left of the mean-fitness difference to the all-producer population after the factor
`1 - x` is taken out. -/
noncomputable def slope (G : Game) (x : ℝ) : ℝ :=
  x * rest G x - (∑ i ∈ range (G.m + 1), x ^ i) * G.b (G.m + 1) + G.c + fitN G x

/-- Mean fitness at frequency `x`, compared with a population of producers only. -/
theorem meanFit_factor (G : Game) (x : ℝ) :
    meanFit G x - (G.b (G.m + 1) - G.c) = (1 - x) * slope G x := by
  have hgeom : (∑ i ∈ range (G.m + 1), x ^ i) * (1 - x) = 1 - x ^ (G.m + 1) := geom_sum_mul_neg x (G.m + 1)
  unfold meanFit slope
  rw [fitP_split]
  linear_combination (G.b (G.m + 1)) * hgeom

/-- A population of producers only: every group is full and every cell pays. -/
theorem meanFit_one (G : Game) : meanFit G 1 = G.b (G.m + 1) - G.c := by
  have h := meanFit_factor G 1
  linarith

/-- A population of non-producers only gets the benefit of an empty group. -/
theorem meanFit_zero (G : Game) : meanFit G 0 = G.b 0 := by
  unfold meanFit
  rw [fitN_zero]
  ring

/-- At `x = 1` the remaining factor is the cost minus what the last producer adds to the whole
group. -/
theorem slope_one (G : Game) :
    slope G 1 = G.c - ((G.m : ℝ) + 1) * (G.b (G.m + 1) - G.b G.m) := by
  unfold slope
  rw [rest_one, fitN_one]
  simp
  ring

/-- Mean fitness is a polynomial in the producer frequency, hence continuous. -/
theorem meanFit_continuous (G : Game) : Continuous (fun x => meanFit G x) := by
  unfold meanFit fitP fitN weight
  fun_prop

theorem slope_continuous (G : Game) : Continuous (fun x => slope G x) := by
  unfold slope rest fitN weight
  fun_prop

/-- Named hypothesis: in a group of producers only, the last producer adds less to the whole group
than it costs, and yet such a group does better, net of the cost, than a group with no producer. -/
structure CostlySaturatingGood (G : Game) : Prop where
  last_small : ((G.m : ℝ) + 1) * (G.b (G.m + 1) - G.b G.m) < G.c
  worth : G.c < G.b (G.m + 1) - G.b 0

/-- **Growth peaks at a mixed frequency.** Under `CostlySaturatingGood G` there is a producer
frequency strictly between 0 and 1 at which the population's mean fitness is at least as high as at
every frequency, and strictly higher than with producers only and than with non-producers only. -/
theorem growth_peaks_at_mixed_frequency {G : Game} (h : CostlySaturatingGood G) :
    ∃ xm : ℝ, 0 < xm ∧ xm < 1 ∧
      (∀ x, 0 ≤ x → x ≤ 1 → meanFit G x ≤ meanFit G xm) ∧
      meanFit G 1 < meanFit G xm ∧ meanFit G 0 < meanFit G xm := by
  -- near x = 1 the remaining factor is positive
  have hs1 : 0 < slope G 1 := by
    rw [slope_one]
    linarith [h.last_small]
  have hopen : IsOpen {x : ℝ | 0 < slope G x} := isOpen_lt continuous_const (slope_continuous G)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 hs1
  -- a frequency just below 1 where the population does better than producers alone
  obtain ⟨x1, hx0, hx1, hbetter⟩ : ∃ x1 : ℝ, 0 < x1 ∧ x1 < 1 ∧ meanFit G 1 < meanFit G x1 := by
    refine ⟨1 - min (ε / 2) (1 / 2), ?_, ?_, ?_⟩
    · have := min_le_right (ε / 2) (1 / 2 : ℝ)
      linarith
    · have : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
      linarith
    · have hpos : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
      have hle : min (ε / 2) (1 / 2 : ℝ) ≤ ε / 2 := min_le_left _ _
      have hmem : (1 - min (ε / 2) (1 / 2 : ℝ)) ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : (1 - min (ε / 2) (1 / 2 : ℝ)) - 1 = -min (ε / 2) (1 / 2 : ℝ) := by ring
        rw [this, abs_neg, abs_of_pos hpos]
        linarith
      have hsl : 0 < slope G (1 - min (ε / 2) (1 / 2 : ℝ)) := hball hmem
      have hfac := meanFit_factor G (1 - min (ε / 2) (1 / 2 : ℝ))
      have hprod : 0 < (1 - (1 - min (ε / 2) (1 / 2 : ℝ))) * slope G (1 - min (ε / 2) (1 / 2 : ℝ)) :=
        mul_pos (by linarith) hsl
      rw [meanFit_one]
      linarith
  -- the mean fitness has a maximiser on [0, 1]
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, by norm_num, by norm_num⟩ (meanFit_continuous G).continuousOn
  have hge : meanFit G x1 ≤ meanFit G xm := hmax ⟨le_of_lt hx0, le_of_lt hx1⟩
  have h1 : meanFit G 1 < meanFit G xm := lt_of_lt_of_le hbetter hge
  have h0 : meanFit G 0 < meanFit G xm := by
    rw [meanFit_zero]
    rw [meanFit_one] at h1
    linarith [h.worth]
  have hne0 : xm ≠ 0 := by
    intro hz
    rw [hz] at h0
    exact lt_irrefl _ h0
  have hne1 : xm ≠ 1 := by
    intro hz
    rw [hz] at h1
    exact lt_irrefl _ h1
  refine ⟨xm, lt_of_le_of_ne hxm.1 (Ne.symm hne0), lt_of_le_of_ne hxm.2 hne1, ?_, h1, h0⟩
  intro x hx0' hx1'
  exact hmax ⟨hx0', hx1'⟩

/-- A step benefit in a group of three: the good is made only when at least two members produce;
the cost is one quarter. Illustrative, not fitted to any data. -/
noncomputable def stepGame : Game := ⟨fun j => if 2 ≤ j then 1 else 0, 1 / 4, 2⟩

/-- A model instance: a game together with the named hypothesis. -/
structure Instance where
  G : Game
  hyp : CostlySaturatingGood G

/-- Non-vacuity: in the step game a third producer adds nothing, and three producers are worth
more than the cost. -/
theorem witness : Nonempty Instance :=
  ⟨⟨stepGame, ⟨by norm_num [stepGame], by norm_num [stepGame]⟩⟩⟩

end Delphi.LeanBio.Cancer.PublicGoodsGrowthPeak
