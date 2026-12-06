import Mathlib

/-
  What a state variable can do to the public goods game: only the cost-to-benefit ratio matters,
  raising it narrows the band where producers win, and past the peak producers collapse.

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

  The game has three handles: the cost c, the benefit function b and the group size. This file
  takes the first two. A state variable v (serum concentration in the paper; membrane voltage or
  junctional coupling in the question this was written for) is allowed to scale every benefit by
  a(v) > 0 and to set the cost k(v), with the shape of b and the group size left alone.

  NAMED HYPOTHESIS: `StateModulation G a k xp`. The scale a(v) is positive for every v, and xp in
  [0, 1) is a producer frequency at which the gain from switching is largest on [0, 1].
    * For v = serum this is the paper's own reading of its experiment: more serum lowers the
      relative benefit of the IGF-II the cells make, "and thus increases its cost/benefit ratio".
    * For v = membrane voltage or gap-junction coupling it is an ASSUMPTION. No paper in
      claim-sources/cancer-cell-cooperation reports the cost or the benefit of producing a growth
      factor as a function of either. It is written down so that its consequences are exact.

  PROVED from it, with adv v x the producer's fitness advantage at state v and frequency x, and
  r(v) = k(v) / a(v):
    1. adv v x = a(v) * (gain x - r(v)). A state variable that scales the benefit and one that sets
       the cost cannot be told apart by this game: only r(v) enters the sign of selection.
    2. If r(v) exceeds the largest gain, non-producers are fitter at every frequency in [0, 1].
    3. If r(v) lies between the last increment of b and the largest gain, there is an equilibrium
       xs with xp < xs < 1 above which non-producers are fitter. So while producers persist, their
       share stays above xp; it cannot be driven smoothly to zero by raising r.
    4. If r(v) < r(v'), and at v producers are not favoured at or below xu nor at or above xs,
       then every equilibrium of the game at v' lies strictly between xu and xs. Raising the
       ratio raises the threshold and lowers the coexistence share, the paper's stated prediction.

  NOT established: that voltage or coupling changes a or k at all, in which direction, or by how
  much; that a state variable leaves the shape of b and the group size alone (if it does not, this
  file says nothing); convergence of any dynamics; anything about real tumours.
-/

namespace Delphi.LeanBio.Cancer.PublicGoodsRatio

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

/-- The same game with every benefit multiplied by `a` and the cost set to `k`. -/
def modulate (G : Game) (a k : ℝ) : Game := ⟨fun j => a * G.b j, k, G.m⟩

/-- Scaling the benefit scales the gain. -/
theorem gain_modulate (G : Game) (a k x : ℝ) : gain (modulate G a k) x = a * gain G x := by
  unfold gain modulate
  simp only []
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The producer's fitness advantage at state `v` and producer frequency `x`, when the state scales
the benefit by `a v` and sets the cost `k v`. -/
noncomputable def adv (G : Game) (a k : ℝ → ℝ) (v x : ℝ) : ℝ :=
  fitP (modulate G (a v) (k v)) x - fitN (modulate G (a v) (k v)) x

/-- Named hypothesis: the state variable scales the benefit by a positive factor, and `xp` is a
producer frequency in `[0, 1)` at which the gain from switching is largest. -/
structure StateModulation (G : Game) (a k : ℝ → ℝ) (xp : ℝ) : Prop where
  scale_pos : ∀ v, 0 < a v
  peak_mem : 0 ≤ xp ∧ xp < 1
  peak_max : ∀ x, 0 ≤ x → x ≤ 1 → gain G x ≤ gain G xp

/-- **The cost-to-benefit ratio controls the outcome.** Under `StateModulation G a k xp`, at every
state `v`: the advantage is `a v * (gain - k v / a v)`; a ratio above the largest gain makes
non-producers fitter everywhere; a ratio between the last increment and the largest gain leaves an
equilibrium above `xp` with non-producers fitter beyond it; and a higher ratio at `v'` puts every
equilibrium strictly inside the band where producers could win at `v`. -/
theorem ratio_controls_outcome {G : Game} {a k : ℝ → ℝ} {xp : ℝ} (h : StateModulation G a k xp)
    (v : ℝ) :
    (∀ x, adv G a k v x = a v * (gain G x - k v / a v)) ∧
    (gain G xp < k v / a v → ∀ x, 0 ≤ x → x ≤ 1 → adv G a k v x < 0) ∧
    (G.b (G.m + 1) - G.b G.m < k v / a v → k v / a v < gain G xp →
      ∃ xs, xp < xs ∧ xs < 1 ∧ adv G a k v xs = 0 ∧ ∀ x, xs < x → x ≤ 1 → adv G a k v x < 0) ∧
    (∀ v' xu xs y, k v / a v < k v' / a v' →
      (∀ x, 0 ≤ x → x ≤ xu → adv G a k v x ≤ 0) → (∀ x, xs ≤ x → x ≤ 1 → adv G a k v x ≤ 0) →
      0 ≤ y → y ≤ 1 → adv G a k v' y = 0 → xu < y ∧ y < xs) := by
  have key : ∀ w x, adv G a k w x = a w * (gain G x - k w / a w) := by
    intro w x
    have hne : a w ≠ 0 := ne_of_gt (h.scale_pos w)
    unfold adv
    rw [fit_diff, gain_modulate]
    show a w * gain G x - k w = a w * (gain G x - k w / a w)
    field_simp
  have ha := h.scale_pos v
  refine ⟨key v, ?_, ?_, ?_⟩
  · intro hgt x h0 h1
    rw [key v x]
    have h3 := h.peak_max x h0 h1
    exact mul_neg_of_pos_of_neg ha (by linarith)
  · intro hlast hlt
    obtain ⟨xs, hs1, hs2, hs3, hs4⟩ := exists_last_crossing (gain_continuous G) (a := xp) (b := 1)
      (c := k v / a v) (le_of_lt h.peak_mem.2) hlt (by rw [gain_one]; exact hlast)
    have hs3' : gain G xs = k v / a v := hs3
    refine ⟨xs, hs1, hs2, ?_, ?_⟩
    · rw [key v xs, hs3']
      simp
    · intro x hx hx1
      rw [key v x]
      have h3 : gain G x < k v / a v := hs4 x hx hx1
      exact mul_neg_of_pos_of_neg ha (by linarith)
  · intro v' xu xs y hr hlow hhigh hy0 hy1 hy
    have ha' := h.scale_pos v'
    have hgy : gain G y = k v' / a v' := by
      rw [key v' y] at hy
      rcases mul_eq_zero.mp hy with h0 | h0
      · linarith
      · linarith
    have below : ∀ x, adv G a k v x ≤ 0 → gain G x ≤ k v / a v := by
      intro x hx
      rw [key v x] at hx
      by_contra hcon
      have : 0 < a v * (gain G x - k v / a v) := mul_pos ha (by linarith)
      linarith
    constructor
    · by_contra hcon
      have := below y (hlow y hy0 (not_lt.mp hcon))
      linarith
    · by_contra hcon
      have := below y (hhigh y (not_lt.mp hcon) hy1)
      linarith

/-- A step benefit in a group of three: the good is made only when at least two members produce.
Illustrative, not fitted to any data. -/
noncomputable def stepGame : Game := ⟨fun j => if 2 ≤ j then 1 else 0, 1 / 4, 2⟩

theorem gain_stepGame (x : ℝ) : gain stepGame x = 2 * x * (1 - x) := by
  unfold gain stepGame weight
  simp [Finset.sum_range_succ, Nat.choose]

/-- A model instance: a game, a benefit scale, a cost and a peak frequency, with the hypothesis. -/
structure Instance where
  G : Game
  a : ℝ → ℝ
  k : ℝ → ℝ
  xp : ℝ
  hyp : StateModulation G a k xp

/-- Non-vacuity: the step game with constant scale one and cost equal to the state variable; its
gain `2 x (1 - x)` peaks at one half. -/
theorem witness : Nonempty Instance :=
  ⟨⟨stepGame, fun _ => 1, fun v => v, 1 / 2,
    ⟨fun _ => one_pos, ⟨by norm_num, by norm_num⟩, by
      intro x _ _
      rw [gain_stepGame, gain_stepGame]
      nlinarith [sq_nonneg (x - 1 / 2)]⟩⟩⟩

end Delphi.LeanBio.Cancer.PublicGoodsRatio
