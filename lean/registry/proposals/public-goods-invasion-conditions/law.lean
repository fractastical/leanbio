import Mathlib

/-
  Invasion conditions of the producer / non-producer public goods game.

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

  PROVED, for ANY benefit function b, cost c and group size m + 1 (no hypothesis beyond the model):
    * with no producers around, a producer's fitness advantage is b(1) - b(0) - c: producers
      invade a non-producer population exactly when the first producer repays its cost;
    * with everyone else producing, it is b(m + 1) - b(m) - c: non-producers invade a producer
      population exactly when the last producer does not repay its cost;
    * if every increment b(j + 1) - b(j) is below c, non-producers are fitter at every producer
      frequency in [0, 1]; if every increment is above c, producers are;
    * if every increment equals the same d (a linear benefit), the advantage is d - c at every
      frequency, so there is no frequency at which selection changes direction and the two types
      cannot be held together by this game.

  NOT established: that any tumour's cells play this game, what b and c are for a real growth
  factor, or anything about spatial structure, mutation, drift or changing population size. These
  are consequences of the model's bookkeeping, true whatever the organism does.
-/

namespace Delphi.LeanBio.Cancer.PublicGoodsInvasion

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

/-- The binomial weights sum to one. -/
theorem weight_sum (m : ℕ) (x : ℝ) : ∑ j ∈ range (m + 1), weight m x j = 1 := by
  calc ∑ j ∈ range (m + 1), weight m x j
      = ∑ j ∈ range (m + 1), x ^ j * (1 - x) ^ (m - j) * (m.choose j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold weight
        ring
    _ = (x + (1 - x)) ^ m := (add_pow x (1 - x) m).symm
    _ = 1 := by rw [show x + (1 - x) = 1 by ring, one_pow]

theorem weight_nonneg (m : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (j : ℕ) : 0 ≤ weight m x j := by
  unfold weight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (pow_nonneg (by linarith) _)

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

theorem gain_le (G : Game) {x d : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ∀ j ≤ G.m, G.b (j + 1) - G.b j ≤ d) : gain G x ≤ d := by
  have hle : gain G x ≤ ∑ j ∈ range (G.m + 1), weight G.m x j * d := by
    unfold gain
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (weight_nonneg G.m h0 h1 j)
  rw [← Finset.sum_mul, weight_sum, one_mul] at hle
  exact hle

theorem gain_ge (G : Game) {x d : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ∀ j ≤ G.m, d ≤ G.b (j + 1) - G.b j) : d ≤ gain G x := by
  have hle : ∑ j ∈ range (G.m + 1), weight G.m x j * d ≤ gain G x := by
    unfold gain
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (weight_nonneg G.m h0 h1 j)
  rw [← Finset.sum_mul, weight_sum, one_mul] at hle
  exact hle

/-- The gain is a weighted average of the increments, so it stays below any bound on all of them. -/
theorem gain_lt (G : Game) {x c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ∀ j ≤ G.m, G.b (j + 1) - G.b j < c) : gain G x < c := by
  have hne : (range (G.m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos G.m)⟩
  have hdc : (range (G.m + 1)).sup' hne (fun j => G.b (j + 1) - G.b j) < c := by
    rw [Finset.sup'_lt_iff]
    intro j hj
    exact h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hg := gain_le G h0 h1 (d := (range (G.m + 1)).sup' hne (fun j => G.b (j + 1) - G.b j))
    (fun j hj => Finset.le_sup' (fun j => G.b (j + 1) - G.b j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  linarith

theorem gain_gt (G : Game) {x c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ∀ j ≤ G.m, c < G.b (j + 1) - G.b j) : c < gain G x := by
  have hne : (range (G.m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos G.m)⟩
  have hdc : c < (range (G.m + 1)).inf' hne (fun j => G.b (j + 1) - G.b j) := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    exact h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hg := gain_ge G h0 h1 (d := (range (G.m + 1)).inf' hne (fun j => G.b (j + 1) - G.b j))
    (fun j hj => Finset.inf'_le (fun j => G.b (j + 1) - G.b j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  linarith

/-- If every increment is the same, the gain does not depend on the producer frequency. -/
theorem gain_linear (G : Game) {d : ℝ} (h : ∀ j ≤ G.m, G.b (j + 1) - G.b j = d) (x : ℝ) :
    gain G x = d := by
  have heq : gain G x = ∑ j ∈ range (G.m + 1), weight G.m x j * d := by
    unfold gain
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [heq, ← Finset.sum_mul, weight_sum, one_mul]

/-- **Invasion conditions of the public goods game.** A producer's fitness advantage at the two
edges is the first, respectively last, increment of the benefit minus the cost; increments all
below (above) the cost make non-producers (producers) fitter at every frequency; and a linear
benefit gives the same advantage at every frequency. -/
theorem invasion_conditions (G : Game) :
    (fitP G 0 - fitN G 0 = G.b 1 - G.b 0 - G.c) ∧
    (fitP G 1 - fitN G 1 = G.b (G.m + 1) - G.b G.m - G.c) ∧
    ((∀ j ≤ G.m, G.b (j + 1) - G.b j < G.c) → ∀ x, 0 ≤ x → x ≤ 1 → fitP G x < fitN G x) ∧
    ((∀ j ≤ G.m, G.c < G.b (j + 1) - G.b j) → ∀ x, 0 ≤ x → x ≤ 1 → fitN G x < fitP G x) ∧
    (∀ d, (∀ j ≤ G.m, G.b (j + 1) - G.b j = d) → ∀ x, fitP G x - fitN G x = d - G.c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fit_diff, gain_zero]
  · rw [fit_diff, gain_one]
  · intro h x h0 h1
    have h2 := fit_diff G x
    have h3 := gain_lt G h0 h1 h
    linarith
  · intro h x h0 h1
    have h2 := fit_diff G x
    have h3 := gain_gt G h0 h1 h
    linarith
  · intro d h x
    rw [fit_diff, gain_linear G h x]

/-- A model instance in which the conditional parts apply: every increment is below the cost. -/
structure Instance where
  G : Game
  dilemma : ∀ j ≤ G.m, G.b (j + 1) - G.b j < G.c

/-- Non-vacuity: a linear benefit of one quarter per producer, cost one, group of four. -/
theorem witness : Nonempty Instance :=
  ⟨⟨⟨fun j => (j : ℝ) / 4, 1, 3⟩, by intro j _; simp only []; push_cast; linarith⟩⟩

end Delphi.LeanBio.Cancer.PublicGoodsInvasion
