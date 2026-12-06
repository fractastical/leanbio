import Mathlib

/-
  When does moving pay? A two-patch reduction of the dispersal model of Aktipis, Maley and Pepper.

  Source of the model: Aktipis CA, Maley CC, Pepper JW (2012) "Dispersal evolution in neoplasms: the
  role of disregulated metabolism in the evolution of cell motility", Cancer Prevention Research
  5(2):266-275, doi:10.1158/1940-6207.CAPR-11-0004, PMC3273626, Methods (Process overview and
  scheduling), Table 1 and Appendix (Model Schedule): every patch of a grid is renewed by a fixed
  amount of resource per time step; a cell draws its metabolic rate from the patch it is on at every
  step; a cell on a patch whose resource is below the death threshold dies; a cell moves with a
  heritable probability per step, without sensing resource. The paper has no reuse licence, so only
  its abstract is in claim-sources/cancer-cell-cooperation (game-2012-dispersal-evolution); the
  rules were read from the free PMC text and are restated here, not quoted.

  THE REDUCTION, made here and not in the paper. Two patches, each renewed by r > 0 per step; no
  diffusion between them; no upper limit on a patch's resource; one focal cell that draws c > 0 per
  step from the patch it is on; no births, no mutation, no energy account. Within a step the order
  is the paper's: the cell draws, the death rule is checked, the patches are renewed. The cell is
  FED at a step when its own draw leaves the patch at or above the threshold theta. In the paper's
  model that is necessary for surviving the step, whatever the order in which the cells on a patch
  draw, because the other cells can only lower the level it sees.
    * A STAYER never moves. Other cells on its patch draw an arbitrary extra amount e t >= 0 at step
      t. Its patch follows  x, x - c - e 0 + r, ...
    * A COMMUTER changes patch after every step and is alone on both.

  PROVED from the recursions (no hypothesis beyond the reduction):
    * `stayer_doomed`: if c > r, a stayer is unfed at every step t with t (c - r) > x - theta - c,
      whatever the other cells on its patch do;
    * `two_patch_threshold` (the registered statement): if c <= 2r and both patches start high
      enough, the commuter is fed at every step, and a lone stayer is fed at every step up to H
      exactly when H (c - r) <= x - theta - c. The right side is the stock the cell can live on at
      home; the left side is the depletion it causes there in H steps;
    * `moving_favoured_iff`: so, over a horizon of H steps, the commuter is fed throughout and the
      stayer is not exactly when x - theta - c < H (c - r);
    * `favoured_widens`: the set of home surpluses s = x - theta - c >= 0 at which moving is
      favoured grows with c, strictly once c exceeds r and H >= 1;
    * `commuter_doomed`: if c > 2r even the commuter is eventually unfed (two patches are not
      enough).

  NOT established: the value of the movement probability that evolves in the agent-based model
  (that depends on births, mutation and the risk of landing on a poor patch, none of which is
  here); the same ordering for a single relocation to a poorer patch (it is false there: a hungrier
  cell also empties its refuge faster; see the model's model.md); anything about real cells. These
  are consequences of the reduction's bookkeeping, true whatever tumours do.
-/

namespace Delphi.LeanBio.Cancer.DispersalCommonsTwoPatch

/-- The two-patch commons: `r` is the resource added to each patch per step, `c` the resource one
cell draws per step, `θ` the level below which a cell on the patch dies. -/
structure Commons where
  r : ℝ
  c : ℝ
  θ : ℝ
  r_pos : 0 < r
  c_pos : 0 < c

/-- Level of the home patch at the start of step `t` for a cell that never moves, when the other
cells on the patch draw `e s` at step `s`. One step: the cell draws `c`, the others draw `e t`, the
patch is renewed by `r`. -/
noncomputable def stay (M : Commons) (x : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | t + 1 => stay M x e t - M.c - e t + M.r

/-- The stayer is fed at step `t`: its own draw leaves the patch at or above the threshold. -/
def stayFed (M : Commons) (x : ℝ) (e : ℕ → ℝ) (t : ℕ) : Prop :=
  M.θ ≤ stay M x e t - M.c

/-- Levels of (the patch the commuter is on, the other patch) at the start of step `t`. One step:
the cell draws `c` from the patch it is on, both patches are renewed by `r`, the cell changes
patch. -/
noncomputable def commute (M : Commons) (x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x, y)
  | t + 1 => ((commute M x y t).2 + M.r, (commute M x y t).1 - M.c + M.r)

/-- The commuter is fed at step `t`. -/
def commuteFed (M : Commons) (x y : ℝ) (t : ℕ) : Prop :=
  M.θ ≤ (commute M x y t).1 - M.c

/-- No other cells on the patch. -/
def alone : ℕ → ℝ := fun _ => 0

/-- With co-residents drawing nonnegative amounts, the home patch is never above the level it
would have with the focal cell alone. -/
theorem stay_le (M : Commons) (x : ℝ) (e : ℕ → ℝ) (he : ∀ s, 0 ≤ e s) (t : ℕ) :
    stay M x e t ≤ x - t * (M.c - M.r) := by
  induction t with
  | zero => simp [stay]
  | succ n ih =>
    have h := he n
    simp only [stay]
    push_cast
    linarith

/-- The home patch of a lone stayer loses `c - r` per step. -/
theorem stay_alone (M : Commons) (x : ℝ) (t : ℕ) :
    stay M x alone t = x - t * (M.c - M.r) := by
  induction t with
  | zero => simp [stay]
  | succ n ih =>
    have h : stay M x alone (n + 1) = stay M x alone n - M.c - alone n + M.r := rfl
    rw [h, ih]
    simp only [alone]
    push_cast
    ring

/-- **A stayer above the renewal rate is doomed.** If a cell draws more than its patch is renewed
by, it is unfed at every step `t` with `t (c - r) > x - θ - c`, whatever its co-residents do. -/
theorem stayer_doomed (M : Commons) (x : ℝ) (e : ℕ → ℝ) (he : ∀ s, 0 ≤ e s) (t : ℕ)
    (ht : x - M.θ - M.c < t * (M.c - M.r)) : ¬ stayFed M x e t := by
  intro hfed
  unfold stayFed at hfed
  have h := stay_le M x e he t
  linarith

/-- After two steps both patches of the commuter have gained `2r - c`. -/
theorem commute_two (M : Commons) (x y : ℝ) (t : ℕ) :
    commute M x y (t + 1 + 1) =
      ((commute M x y t).1 + (2 * M.r - M.c), (commute M x y t).2 + (2 * M.r - M.c)) := by
  have h1 : commute M x y (t + 1 + 1) =
      ((commute M x y (t + 1)).2 + M.r, (commute M x y (t + 1)).1 - M.c + M.r) := rfl
  have h2 : commute M x y (t + 1) =
      ((commute M x y t).2 + M.r, (commute M x y t).1 - M.c + M.r) := rfl
  rw [h1, h2]
  refine Prod.ext ?_ ?_ <;> (dsimp only; ring)

/-- A commuter that draws at most two renewals is fed for ever, given a start that feeds it on its
first visit to each patch. -/
theorem commuter_fed (M : Commons) (x y : ℝ) (hc : M.c ≤ 2 * M.r) (hx : M.θ ≤ x - M.c)
    (hy : M.θ ≤ y + M.r - M.c) : ∀ t, commuteFed M x y t := by
  have key : ∀ t, commuteFed M x y t ∧ commuteFed M x y (t + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · show M.θ ≤ x - M.c
        exact hx
      · show M.θ ≤ y + M.r - M.c
        exact hy
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h2 := commute_two M x y n
      have h1 := ih.1
      unfold commuteFed at h1 ⊢
      rw [h2]
      dsimp only
      linarith
  exact fun t => (key t).1

/-- Level of the patch the commuter is on at the even steps. -/
theorem commute_even (M : Commons) (x y : ℝ) (m : ℕ) :
    (commute M x y (2 * m)).1 = x - m * (M.c - 2 * M.r) := by
  induction m with
  | zero => simp [commute]
  | succ n ih =>
    have h2 := commute_two M x y (2 * n)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h2]
    dsimp only
    rw [ih]
    push_cast
    ring

/-- **Two patches are not enough above two renewals.** A commuter that draws more than `2r` is
unfed at some step. -/
theorem commuter_doomed (M : Commons) (x y : ℝ) (hc : 2 * M.r < M.c) :
    ∃ t, ¬ commuteFed M x y t := by
  have hpos : 0 < M.c - 2 * M.r := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((x - M.θ - M.c) / (M.c - 2 * M.r))
  refine ⟨2 * m, ?_⟩
  intro hfed
  unfold commuteFed at hfed
  rw [commute_even] at hfed
  have h : x - M.θ - M.c < m * (M.c - 2 * M.r) := by
    rw [div_lt_iff₀ hpos] at hm
    exact hm
  linarith

/-- A lone stayer is fed at every step up to `H` exactly when it is fed at step 0 and the depletion
it causes in `H` steps does not exceed its surplus. -/
theorem stayer_fed_iff (M : Commons) (x : ℝ) (H : ℕ) (hx : M.θ ≤ x - M.c) :
    (∀ t ≤ H, stayFed M x alone t) ↔ H * (M.c - M.r) ≤ x - M.θ - M.c := by
  constructor
  · intro h
    have hH := h H le_rfl
    unfold stayFed at hH
    rw [stay_alone] at hH
    linarith
  · intro h t ht
    unfold stayFed
    rw [stay_alone]
    have htH : (t : ℝ) ≤ H := by exact_mod_cast ht
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    by_cases hcr : M.c ≤ M.r
    · have h0 : 0 ≤ (t : ℝ) * (M.r - M.c) := mul_nonneg ht0 (sub_nonneg.mpr hcr)
      linarith
    · have hpos : 0 ≤ M.c - M.r := by linarith
      have : (t : ℝ) * (M.c - M.r) ≤ H * (M.c - M.r) := mul_le_mul_of_nonneg_right htH hpos
      linarith

/-- **Threshold for moving in the two-patch commons.** If the cell draws at most two renewals and
both patches start high enough to feed it on its first visit, then the commuter is fed at every
step, and a lone stayer is fed at every step up to `H` exactly when the depletion it causes at home
in `H` steps, `H (c - r)`, does not exceed its home surplus `x - θ - c`. -/
theorem two_patch_threshold (M : Commons) (x y : ℝ) (H : ℕ) (hc : M.c ≤ 2 * M.r)
    (hx : M.θ ≤ x - M.c) (hy : M.θ ≤ y + M.r - M.c) :
    (∀ t, commuteFed M x y t) ∧
      ((∀ t ≤ H, stayFed M x alone t) ↔ H * (M.c - M.r) ≤ x - M.θ - M.c) :=
  ⟨commuter_fed M x y hc hx hy, stayer_fed_iff M x H hx⟩

/-- Over a horizon of `H` steps, moving is favoured (the commuter is fed throughout, the lone stayer
is not) exactly when the home surplus is smaller than the depletion over the horizon. -/
theorem moving_favoured_iff (M : Commons) (x y : ℝ) (H : ℕ) (hc : M.c ≤ 2 * M.r)
    (hx : M.θ ≤ x - M.c) (hy : M.θ ≤ y + M.r - M.c) :
    ((∀ t ≤ H, commuteFed M x y t) ∧ ¬ (∀ t ≤ H, stayFed M x alone t)) ↔
      x - M.θ - M.c < H * (M.c - M.r) := by
  have h := two_patch_threshold M x y H hc hx hy
  constructor
  · rintro ⟨_, hs⟩
    by_contra hn
    exact hs (h.2.mpr (not_lt.mp hn))
  · intro hlt
    exact ⟨fun t _ => h.1 t, fun hs => absurd (h.2.mp hs) (not_le.mpr hlt)⟩

/-- **Higher consumption widens the condition.** With the same renewal, any home surplus `s` at
which moving is favoured for consumption `c` is one at which it is favoured for a larger `c'`; and
once `c'` exceeds the renewal rate and the horizon is at least one step, there is a nonnegative
surplus at which moving is favoured for `c'` and not for `c`. -/
theorem favoured_widens (r c c' : ℝ) (H : ℕ) (hcc : c < c') :
    (∀ s : ℝ, s < H * (c - r) → s < H * (c' - r)) ∧
      (r < c' → 1 ≤ H → ∃ s : ℝ, 0 ≤ s ∧ ¬ (s < H * (c - r)) ∧ s < H * (c' - r)) := by
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  refine ⟨?_, ?_⟩
  · intro s hs
    have : (H : ℝ) * (c - r) ≤ H * (c' - r) := mul_le_mul_of_nonneg_left (by linarith) hH0
    linarith
  · intro hr hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hHpos : (0 : ℝ) < H := by linarith
    have hlt : (H : ℝ) * (c - r) < H * (c' - r) := mul_lt_mul_of_pos_left (by linarith) hHpos
    have hpos : 0 < (H : ℝ) * (c' - r) := mul_pos hHpos (by linarith)
    refine ⟨max 0 (H * (c - r)), le_max_left _ _, ?_, ?_⟩
    · exact not_lt.mpr (le_max_right _ _)
    · exact max_lt hpos hlt

/-- A model instance in which moving is favoured: the hypotheses of `two_patch_threshold` hold and
the lone stayer is not fed through the horizon. -/
structure Instance where
  M : Commons
  x : ℝ
  y : ℝ
  H : ℕ
  within_two_renewals : M.c ≤ 2 * M.r
  home_start : M.θ ≤ x - M.c
  away_start : M.θ ≤ y + M.r - M.c
  favoured : x - M.θ - M.c < H * (M.c - M.r)

/-- Non-vacuity: renewal 1, consumption 3/2, threshold 1, both patches at 10, horizon 20 steps
(the stayer's surplus is 15/2 and it depletes 10 in 20 steps). -/
theorem witness : Nonempty Instance :=
  ⟨⟨⟨1, 3 / 2, 1, by norm_num, by norm_num⟩, 10, 10, 20, by norm_num, by norm_num, by norm_num,
    by norm_num⟩⟩

end Delphi.LeanBio.Cancer.DispersalCommonsTwoPatch
