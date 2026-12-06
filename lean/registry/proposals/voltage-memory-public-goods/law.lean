import Mathlib

/-
  If the cost-to-benefit ratio of producing a shared growth factor rises with membrane voltage, the
  two memory states of a bistable tissue hold two different stable shares of producers, and the
  depolarized one holds strictly fewer.

  Source of the game: Archetti M, Ferraro DA, Christofori G (2015) "Heterogeneity for IGF-II
  production maintained by public goods dynamics in neuroendocrine pancreatic cancer", PNAS,
  doi:10.1073/pnas.1414653112, PMC4330744, Materials and Methods, "Public Goods Game": a cell is a
  producer or a non-producer of the growth factor; producers pay a fixed cost c; a cell benefits
  from the factor produced by all cells in its group of size n; the benefits of a producer and a
  non-producer are V(j + 1) and V(j), with j the number of producers among the other n - 1 cells.
  The paper takes V sigmoid; nothing below assumes a particular V. The paper has no reuse licence,
  so only its abstract is in claim-sources/cancer-cell-cooperation (game-2015-igf2-public-goods);
  the model was read from the free PMC page and is restated here, not quoted.

  Source of the voltage model: the cubic bistable drift
  dV/dt = -g (V - V_hyper)(V - V_thresh)(V - V_depol) of `Delphi.BioelectricMemory` (law
  bioelectric-bistable-memory; Law and Levin 2015, doi:10.1186/s12976-015-0019-9, and Cervera,
  Manzanares and Mafe 2015, doi:10.1021/jp512900x, as cited there), which the tumour-spheroid
  voltage library of MesmerPrism/anatomical-compiler runs on a cell contact graph with
  V_hyper = -65 mV, V_thresh = -42 mV, V_depol = -20 mV (its generate_bistable.py). The drift is
  restated here so that this file imports Mathlib only; the barrier theorems (a tissue wholly on
  one side of the threshold stays there, on any gap-junction graph) are in `Delphi.BioelectricMemory`
  and are not re-proved.

  MODELLING STATEMENT made here, not taken from the paper's text: in a well-mixed population with
  producer frequency x, the number j of producers among the m = n - 1 other group members is
  binomial(m, x) (the same statement as in PublicGoodsRatio.lean).

  NAMED HYPOTHESIS: `VoltageCostCoupling a k g Vh Vt Vd`. The voltage model is bistable
  (0 < g, Vh < Vt < Vd); membrane voltage v scales every benefit by a(v) > 0 and sets the cost
  k(v); and the cost-to-benefit ratio k(v)/a(v) is strictly increasing in v (depolarization makes
  production relatively dearer).
    * This is an ASSUMPTION with no measurement behind it. No paper in
      claim-sources/cancer-cell-cooperation reports the cost or the benefit of producing a growth
      factor as a function of membrane voltage, in either direction. It is written down so that
      its consequences are exact and an experiment could refute them.
    * The opposite direction (ratio strictly decreasing in v) is `VoltageCostCouplingAnti`; the
      conclusion then reverses (`memory_state_orders_producer_share_anti`).

  PROVED from it, with adv v x the producer's fitness advantage at voltage v and producer
  frequency x:
    1. Both memory states are rest states of the voltage drift (drift = 0 at Vh and at Vd).
    2. Between Vh and Vt the drift is negative, between Vt and Vd it is positive: a tissue held at
       a uniform voltage relaxes to the memory state on its side of the threshold, so "uniformly
       hyperpolarized" and "uniformly depolarized" are the two states the game can sit in.
    3. If xh is the upper equilibrium at Vh (advantage zero at xh, negative above it), every
       equilibrium xd <= 1 at Vd satisfies xd < xh: the depolarized tissue holds strictly fewer
       producers than the hyperpolarized one. The two memory states never share a stable share.
    4. If the largest gain from switching lies strictly between the two ratios, producers are
       favoured at the peak frequency in the hyperpolarized state and are less fit at every
       frequency in the depolarized state: flipping the voltage memory flips the game between
       "producers can persist" and "producers are lost".
  Also proved, without the hypothesis (`whole_population_group_no_gain`): when every cell's sharing
  group is the whole population, a producer among P producers earns exactly c less than a
  non-producer, whatever the benefit function. The literal "share with everybody" limit of a finite
  population therefore loses its producers and is not the well-mixed limit described by `gain`.

  NOT established: that voltage changes a or k at all, in which direction, or by how much; that a
  real tissue is bistable; that voltage leaves the shape of b and the group size alone; existence
  of the equilibria (assumed in the statement; `premises_satisfiable` exhibits one pair);
  convergence of any dynamics; anything about a spatially structured spheroid (tested by
  simulation in models/spheroid-voltage-public-goods, not proved); anything about real tumours.
-/

namespace Delphi.LeanBio.Cancer.VoltagePublicGoods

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

/-- The producer's fitness advantage at membrane voltage `v` and producer frequency `x`, when the
voltage scales the benefit by `a v` and sets the cost `k v`. -/
noncomputable def adv (G : Game) (a k : ℝ → ℝ) (v x : ℝ) : ℝ :=
  fitP (modulate G (a v) (k v)) x - fitN (modulate G (a v) (k v)) x

/-- Only the cost-to-benefit ratio enters the sign of the advantage. -/
theorem adv_eq (G : Game) (a k : ℝ → ℝ) (v x : ℝ) (ha : 0 < a v) :
    adv G a k v x = a v * (gain G x - k v / a v) := by
  have hne : a v ≠ 0 := ne_of_gt ha
  unfold adv
  rw [fit_diff, gain_modulate]
  show a v * gain G x - k v = a v * (gain G x - k v / a v)
  field_simp

/-- The cubic bistable voltage drift `dV/dt = -g (V - Vh)(V - Vt)(V - Vd)` of
`Delphi.BioelectricMemory`, restated: `Vh` hyperpolarized memory state, `Vt` threshold, `Vd`
depolarized memory state, all in mV; `g` in 1/(mV² s). -/
def drift (g Vh Vt Vd V : ℝ) : ℝ := -(g * (V - Vh) * (V - Vt) * (V - Vd))

/-- Named hypothesis (H-cost, increasing): the tissue is bistable, voltage scales the benefit by a
positive factor, and the cost-to-benefit ratio of production rises strictly with voltage. -/
structure VoltageCostCoupling (a k : ℝ → ℝ) (g Vh Vt Vd : ℝ) : Prop where
  rate_pos : 0 < g
  hyper_lt_thresh : Vh < Vt
  thresh_lt_depol : Vt < Vd
  scale_pos : ∀ v, 0 < a v
  ratio_mono : ∀ v w, v < w → k v / a v < k w / a w

/-- **The voltage memory state fixes the stable producer share.** Under
`VoltageCostCoupling a k g Vh Vt Vd`: both memory states are rest states of the voltage drift; the
drift points to `Vh` below the threshold and to `Vd` above it; every equilibrium producer share of
the depolarized state lies strictly below the upper equilibrium of the hyperpolarized state; and
if the peak gain lies between the two ratios, producers are favoured somewhere when hyperpolarized
and nowhere when depolarized. -/
theorem memory_state_orders_producer_share {G : Game} {a k : ℝ → ℝ} {g Vh Vt Vd : ℝ}
    (h : VoltageCostCoupling a k g Vh Vt Vd) :
    (∀ V, Vh < V → V < Vt → drift g Vh Vt Vd V < 0) ∧
    (∀ V, Vt < V → V < Vd → 0 < drift g Vh Vt Vd V) ∧
    (∀ xh xd, (∀ x, xh < x → x ≤ 1 → adv G a k Vh x < 0) → xd ≤ 1 →
      adv G a k Vh xh = 0 → adv G a k Vd xd = 0 → xd < xh) ∧
    (∀ xp, (∀ x, 0 ≤ x → x ≤ 1 → gain G x ≤ gain G xp) → k Vh / a Vh < gain G xp →
      gain G xp < k Vd / a Vd →
      0 < adv G a k Vh xp ∧ ∀ x, 0 ≤ x → x ≤ 1 → adv G a k Vd x < 0) ∧
    (drift g Vh Vt Vd Vh = 0 ∧ drift g Vh Vt Vd Vd = 0) := by
  have e : ∀ V, drift g Vh Vt Vd V = -(g * (V - Vh) * ((V - Vt) * (V - Vd))) := by
    intro V
    unfold drift
    ring
  have hr : k Vh / a Vh < k Vd / a Vd :=
    h.ratio_mono Vh Vd (lt_trans h.hyper_lt_thresh h.thresh_lt_depol)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V h1 h2
    have p1 : 0 < g * (V - Vh) := mul_pos h.rate_pos (by linarith)
    have p2 : 0 < (V - Vt) * (V - Vd) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith [h.thresh_lt_depol])
    have p3 : 0 < g * (V - Vh) * ((V - Vt) * (V - Vd)) := mul_pos p1 p2
    rw [e V]
    linarith
  · intro V h1 h2
    have p1 : 0 < g * (V - Vh) := mul_pos h.rate_pos (by linarith [h.hyper_lt_thresh])
    have p2 : (V - Vt) * (V - Vd) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p3 : g * (V - Vh) * ((V - Vt) * (V - Vd)) < 0 := mul_neg_of_pos_of_neg p1 p2
    rw [e V]
    linarith
  · intro xh xd hup hxd1 hxh hxd
    have hgd : gain G xd = k Vd / a Vd := by
      rw [adv_eq G a k Vd xd (h.scale_pos Vd)] at hxd
      rcases mul_eq_zero.mp hxd with h0 | h0
      · exact absurd h0 (ne_of_gt (h.scale_pos Vd))
      · linarith
    have hgh : gain G xh = k Vh / a Vh := by
      rw [adv_eq G a k Vh xh (h.scale_pos Vh)] at hxh
      rcases mul_eq_zero.mp hxh with h0 | h0
      · exact absurd h0 (ne_of_gt (h.scale_pos Vh))
      · linarith
    by_contra hcon
    have hle : xh ≤ xd := not_lt.mp hcon
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hgh
      linarith
    · have hneg := hup xd hlt hxd1
      rw [adv_eq G a k Vh xd (h.scale_pos Vh)] at hneg
      have hpos : 0 < a Vh * (gain G xd - k Vh / a Vh) :=
        mul_pos (h.scale_pos Vh) (by linarith)
      linarith
  · intro xp hpeak hlo hhi
    constructor
    · rw [adv_eq G a k Vh xp (h.scale_pos Vh)]
      exact mul_pos (h.scale_pos Vh) (by linarith)
    · intro x h0 h1
      rw [adv_eq G a k Vd x (h.scale_pos Vd)]
      have h3 := hpeak x h0 h1
      exact mul_neg_of_pos_of_neg (h.scale_pos Vd) (by linarith)
  · constructor
    · unfold drift
      ring
    · unfold drift
      ring

/-- Named hypothesis (H-cost, decreasing): as `VoltageCostCoupling`, with the cost-to-benefit ratio
falling strictly with voltage (depolarization makes production relatively cheaper). -/
structure VoltageCostCouplingAnti (a k : ℝ → ℝ) (g Vh Vt Vd : ℝ) : Prop where
  rate_pos : 0 < g
  hyper_lt_thresh : Vh < Vt
  thresh_lt_depol : Vt < Vd
  scale_pos : ∀ v, 0 < a v
  ratio_anti : ∀ v w, v < w → k w / a w < k v / a v

/-- The mirror statement: if the ratio falls with voltage, every equilibrium producer share of the
hyperpolarized state lies strictly below the upper equilibrium of the depolarized state. The
direction of the difference between the two memory states is fixed by the direction of the
monotonicity, and by nothing else. -/
theorem memory_state_orders_producer_share_anti {G : Game} {a k : ℝ → ℝ} {g Vh Vt Vd : ℝ}
    (h : VoltageCostCouplingAnti a k g Vh Vt Vd) :
    ∀ xd xh, (∀ x, xd < x → x ≤ 1 → adv G a k Vd x < 0) → xh ≤ 1 →
      adv G a k Vd xd = 0 → adv G a k Vh xh = 0 → xh < xd := by
  have hr : k Vd / a Vd < k Vh / a Vh :=
    h.ratio_anti Vh Vd (lt_trans h.hyper_lt_thresh h.thresh_lt_depol)
  intro xd xh hup hxh1 hxd hxh
  have hgd : gain G xd = k Vd / a Vd := by
    rw [adv_eq G a k Vd xd (h.scale_pos Vd)] at hxd
    rcases mul_eq_zero.mp hxd with h0 | h0
    · exact absurd h0 (ne_of_gt (h.scale_pos Vd))
    · linarith
  have hgh : gain G xh = k Vh / a Vh := by
    rw [adv_eq G a k Vh xh (h.scale_pos Vh)] at hxh
    rcases mul_eq_zero.mp hxh with h0 | h0
    · exact absurd h0 (ne_of_gt (h.scale_pos Vh))
    · linarith
  by_contra hcon
  have hle : xd ≤ xh := not_lt.mp hcon
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hgd
    linarith
  · have hneg := hup xh hlt hxh1
    rw [adv_eq G a k Vd xh (h.scale_pos Vd)] at hneg
    have hpos : 0 < a Vd * (gain G xh - k Vd / a Vd) :=
      mul_pos (h.scale_pos Vd) (by linarith)
    linarith

/-- Payoff of a producer with `j` producers among the other members of its group. -/
def payP (G : Game) (j : ℕ) : ℝ := G.b (j + 1) - G.c

/-- Payoff of a non-producer with `j` producers among the other members of its group. -/
def payN (G : Game) (j : ℕ) : ℝ := G.b j

/-- **Sharing with everybody removes the producer's gain.** In a finite population holding `P ≥ 1`
producers in which every cell's group is the whole population, a producer sees `P - 1` producers
among the others and a non-producer sees `P`; both receive `b P`, so the producer earns exactly
its cost less, for any benefit function. -/
theorem whole_population_group_no_gain (G : Game) (P : ℕ) (hP : 0 < P) :
    payP G (P - 1) - payN G P = -G.c := by
  unfold payP payN
  have hsub : P - 1 + 1 = P := Nat.sub_add_cancel hP
  rw [hsub]
  ring

/-- A step benefit in a group of three: the good is made only when at least two members produce.
Illustrative, not fitted to any data (the same game as in PublicGoodsRatio.lean). -/
noncomputable def stepGame : Game := ⟨fun j => if 2 ≤ j then 1 else 0, 1 / 4, 2⟩

theorem gain_stepGame (x : ℝ) : gain stepGame x = 2 * x * (1 - x) := by
  unfold gain stepGame weight
  simp [Finset.sum_range_succ, Nat.choose]

/-- Illustrative benefit scale: voltage does not scale the benefit. -/
def scale0 : ℝ → ℝ := fun _ => 1

/-- Illustrative cost: 0.32 at -65 mV rising linearly to 0.42 at -20 mV. Not measured. -/
noncomputable def cost0 : ℝ → ℝ := fun v => 8 / 25 + (v + 65) / 450

/-- A model instance: a benefit scale, a cost and a bistable voltage model, with the hypothesis. -/
structure Instance where
  a : ℝ → ℝ
  k : ℝ → ℝ
  g : ℝ
  Vh : ℝ
  Vt : ℝ
  Vd : ℝ
  hyp : VoltageCostCoupling a k g Vh Vt Vd

/-- Non-vacuity of the hypothesis: the spheroid library's voltages (-65, -42, -20 mV, cubic rate
2/1035 per mV² s), no benefit scaling, and the illustrative linear cost. -/
theorem witness : Nonempty Instance :=
  ⟨⟨scale0, cost0, 2 / 1035, -65, -42, -20,
    ⟨by norm_num, by norm_num, by norm_num, fun _ => by unfold scale0; norm_num, by
      intro v w hvw
      simp only [scale0, cost0, div_one]
      linarith⟩⟩⟩

/-- Non-vacuity of the premises of the ordering: for the step game with the witness's scale and
cost, 4/5 is the upper equilibrium at -65 mV (advantage zero there, negative above), 7/10 is an
equilibrium at -20 mV, and indeed 7/10 < 4/5. -/
theorem premises_satisfiable :
    adv stepGame scale0 cost0 (-65) (4 / 5) = 0 ∧
    (∀ x, (4 / 5 : ℝ) < x → x ≤ 1 → adv stepGame scale0 cost0 (-65) x < 0) ∧
    adv stepGame scale0 cost0 (-20) (7 / 10) = 0 := by
  have e : ∀ v x, adv stepGame scale0 cost0 v x = 2 * x * (1 - x) - (8 / 25 + (v + 65) / 450) := by
    intro v x
    rw [adv_eq stepGame scale0 cost0 v x (by unfold scale0; norm_num), gain_stepGame]
    simp only [scale0, cost0]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    norm_num
  · intro x hx hx1
    rw [e]
    nlinarith [mul_pos (sub_pos.mpr hx) (show (0 : ℝ) < x - 1 / 5 by linarith)]
  · rw [e]
    norm_num

end Delphi.LeanBio.Cancer.VoltagePublicGoods
