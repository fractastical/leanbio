import Mathlib

/-
  The linear process of somatic evolution: a line of cells with one stem position cancels selection.

  Source of the model: Nowak MA, Michor F, Iwasa Y (2003) "The linear process of somatic evolution",
  PNAS 100(25):14966-14969, doi:10.1073/pnas.2535419100, PMC299861, the definition of the linear
  process before its Table 1 and the legend of Fig. 1b: N cells in a row; in one step a cell is drawn
  for division with probability proportional to its reproductive rate; its two daughters take its
  position and the next one; every cell further along moves up one position; the cell in the last
  position is lost. The paper states that a mutation is fixed only if it occurs in the first
  position, and then with probability one whatever the reproductive rates. The paper has no reuse
  licence, so only its abstract is in claim-sources/cancer-cell-cooperation
  (policing-2003-linear-process); the model was read from the free PMC page and is restated here,
  not quoted.

  MODELLING STATEMENT made here, not taken from the paper's text: a configuration is a function from
  the positions 0..n (n + 1 = N cells; position 0 is the paper's position 1, the stem position) to
  {wild type, mutant}; the step with dividing position k keeps positions 0..k and gives every later
  position the former content of the position before it. Fixation probability is stated as a finite
  recurrence: a `DivisionLaw` gives, for every configuration, the probability that each position
  divides next (non-negative, summing to one, positive for the stem position); a fixation
  probability is a function on configurations that is 1 on the all-mutant configuration, 0 on the
  all-wild-type one and equal at every configuration to its average after one step. No probability
  space is constructed; the statement "with probability one" below means "the unique solution of
  this recurrence is 1 (or 0)". Premature cell death (the paper's extension) is NOT in this file.

  PROVED, for every n and every division law (in particular for the paper's, `fitnessLaw`, with any
  positive reproductive rates of the two cell types):
    * for EVERY sequence of dividing positions: the stem position never changes type, and once the
      stem cell has divided n times (other divisions interleaved in any way) every cell of the
      compartment has the stem's type (`washout`);
    * the recurrence has a solution, the indicator that the stem position holds a mutant, and no
      other: a mutant in the stem position fixes with probability one, a mutant in any other
      position is lost with probability one (`fixation_eq_stemInd`);
    * if one mutant is placed at a random position with distribution pi, the fixation probability
      is pi(stem); so it is at most 1/N whenever the stem position is hit with probability at most
      1/N (exactly 1/N for a uniformly random cell), whatever the fitness;
    * for every r > 1 and N >= 2 this is strictly below (1 - 1/r)/(1 - 1/r^N), the fixation
      probability of one mutant of relative fitness r in a well-mixed compartment of N cells. That
      this expression IS the well-mixed (Moran) fixation probability is law
      moran-fixation-probability (MoranFixation.lean), not re-proved here.

  NOT established: that any tissue is a linear process (intestinal crypts are reported to have
  several stem cells that replace one another), why tissues are organized as they are, or anything
  about premature cell death, mutation during the process, changing compartment size, or cells that
  change position. These are consequences of the update rule, true whatever cells do.
-/

namespace Delphi.LeanBio.Cancer.LinearProcess

open Finset

variable {n : ℕ}

/-- A compartment of `n + 1` cells in a row. `true` is a mutant, `false` a wild-type cell.
Position `0` is the stem position (the paper's `i = 1`). -/
abbrev Config (n : ℕ) := Fin (n + 1) → Bool

/-- One step of the linear process: the cell in position `k` divides. Positions up to `k` keep
their content (the parent's place is taken by one daughter), every later position receives the
former content of the position before it (the other daughter, then the shifted cells), and the
content of the last position is lost. -/
def step (k : Fin (n + 1)) (c : Config n) : Config n :=
  fun i => if _h : i.val ≤ k.val then c i else c ⟨i.val - 1, by have := i.isLt; omega⟩

/-- The configuration after a sequence of divisions (first element first). -/
def run (ks : List (Fin (n + 1))) (c : Config n) : Config n :=
  ks.foldl (fun c k => step k c) c

/-- One mutant in position `j`, wild-type cells elsewhere. -/
def single (j : Fin (n + 1)) : Config n := fun i => decide (i = j)

/-- The first `m` positions hold the same type as the stem position. -/
def StemPrefix (m : ℕ) (c : Config n) : Prop := ∀ i : Fin (n + 1), i.val < m → c i = c 0

theorem run_cons (k : Fin (n + 1)) (ks : List (Fin (n + 1))) (c : Config n) :
    run (k :: ks) c = run ks (step k c) := rfl

/-- The stem position is never displaced. -/
theorem step_stem (k : Fin (n + 1)) (c : Config n) : step k c 0 = c 0 := by
  simp [step]

theorem run_stem (ks : List (Fin (n + 1))) (c : Config n) : run ks c 0 = c 0 := by
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih => rw [run_cons, ih, step_stem]

/-- A prefix that agrees with the stem survives every division. -/
theorem stemPrefix_step {m : ℕ} {c : Config n} (h : StemPrefix m c) (k : Fin (n + 1)) :
    StemPrefix m (step k c) := by
  intro i hi
  rw [step_stem]
  by_cases hik : i.val ≤ k.val
  · have e : step k c i = c i := by simp [step, hik]
    rw [e]; exact h i hi
  · have e : step k c i = c ⟨i.val - 1, by have := i.isLt; omega⟩ := by simp [step, hik]
    rw [e]; exact h _ (by show i.val - 1 < m; omega)

/-- A division inside the prefix lengthens it by one cell. -/
theorem stemPrefix_grow {m : ℕ} {c : Config n} (h : StemPrefix m c) {k : Fin (n + 1)}
    (hk : k.val < m) : StemPrefix (m + 1) (step k c) := by
  intro i hi
  rw [step_stem]
  by_cases hik : i.val ≤ k.val
  · have e : step k c i = c i := by simp [step, hik]
    rw [e]; exact h i (by omega)
  · have e : step k c i = c ⟨i.val - 1, by have := i.isLt; omega⟩ := by simp [step, hik]
    rw [e]; exact h _ (by show i.val - 1 < m; omega)

theorem stemPrefix_one (c : Config n) : StemPrefix 1 c := by
  intro i hi
  have e : i = 0 := Fin.ext (by have : (0 : Fin (n + 1)).val = 0 := rfl; omega)
  rw [e]

theorem stemPrefix_run {m : ℕ} (hm : 1 ≤ m) (ks : List (Fin (n + 1))) :
    ∀ c : Config n, StemPrefix m c → StemPrefix (m + ks.count 0) (run ks c) := by
  induction ks generalizing m with
  | nil => intro c h; simpa [run] using h
  | cons k ks ih =>
    intro c h
    rw [run_cons]
    by_cases hk : k = 0
    · subst hk
      have h' : StemPrefix (m + 1) (step 0 c) :=
        stemPrefix_grow h (k := 0) (by have : (0 : Fin (n + 1)).val = 0 := rfl; omega)
      have h'' := ih (m := m + 1) (by omega) (step 0 c) h'
      have e : ((0 : Fin (n + 1)) :: ks).count 0 = ks.count 0 + 1 := by simp
      have e' : m + (ks.count 0 + 1) = m + 1 + ks.count 0 := by omega
      rw [e, e']; exact h''
    · have h'' := ih hm (step k c) (stemPrefix_step h k)
      have e : (k :: ks).count 0 = ks.count 0 := by simp [hk]
      rw [e]; exact h''

/-- **Washing out, for every division sequence.** Once the stem cell has divided `n` times, with
any other divisions before, between and after, every cell of the compartment has the stem's type.
Reproductive rates only change how likely a sequence is; they do not appear. -/
theorem washout (ks : List (Fin (n + 1))) (c : Config n) (h : n ≤ ks.count 0) :
    run ks c = fun _ => c 0 := by
  have hp := stemPrefix_run (m := 1) le_rfl ks c (stemPrefix_one c)
  funext i
  rw [hp i (by have := i.isLt; omega), run_stem]

/-- A division law: in configuration `c`, position `k` is the next to divide with probability
`w c k`. The stem position divides with positive probability in every configuration. -/
structure DivisionLaw (n : ℕ) where
  w : Config n → Fin (n + 1) → ℝ
  nonneg : ∀ c k, 0 ≤ w c k
  total : ∀ c, ∑ k, w c k = 1
  stem_pos : ∀ c, 0 < w c 0

/-- `h c` is the probability that mutants take over the compartment from configuration `c`:
it is one when all cells are mutants, zero when none is, and at every configuration it equals its
expectation after one step. -/
structure IsFixationProb (D : DivisionLaw n) (h : Config n → ℝ) : Prop where
  fixed : h (fun _ => true) = 1
  lost : h (fun _ => false) = 0
  harmonic : ∀ c, h c = ∑ k, D.w c k * h (step k c)

/-- One if the stem position holds a mutant, zero otherwise. -/
def stemInd (c : Config n) : ℝ := if c 0 = true then 1 else 0

/-- Existence: the stem indicator is a fixation probability for every division law. -/
theorem stemInd_isFixationProb (D : DivisionLaw n) : IsFixationProb D stemInd := by
  refine ⟨by simp [stemInd], by simp [stemInd], fun c => ?_⟩
  have e : ∀ k, D.w c k * stemInd (step k c) = D.w c k * stemInd c := by
    intro k; simp [stemInd, step_stem]
  rw [Finset.sum_congr rfl (fun k _ => e k), ← Finset.sum_mul, D.total, one_mul]

/-- A function that equals its one-step expectation everywhere and vanishes on the configurations
in which all cells have the same type vanishes everywhere. Downward induction on the length of the
prefix that agrees with the stem: among the configurations with a prefix of length `m`, the one
where `|g|` is largest satisfies `|g| ≤ (1 - w(stem)) |g|`, because a stem division leads to a
longer prefix, where `g` is already known to vanish. -/
theorem harmonic_zero (D : DivisionLaw n) (g : Config n → ℝ)
    (g_harm : ∀ c, g c = ∑ k, D.w c k * g (step k c))
    (g_hom : ∀ c : Config n, (∀ i, c i = c 0) → g c = 0) :
    ∀ c, g c = 0 := by
  classical
  have key : ∀ d m : ℕ, 1 ≤ m → m + d = n + 1 → ∀ c : Config n, StemPrefix m c → g c = 0 := by
    intro d
    induction d with
    | zero =>
      intro m _ hmd c hc
      apply g_hom
      intro i
      exact hc i (by have := i.isLt; omega)
    | succ d ih =>
      intro m hm hmd c hc
      obtain ⟨c0, hc0S, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter (fun c : Config n => StemPrefix m c)) (fun c => |g c|)
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      have hc0 : StemPrefix m c0 := (Finset.mem_filter.mp hc0S).2
      have hmax' : ∀ c', StemPrefix m c' → |g c'| ≤ |g c0| :=
        fun c' hc' => hmax c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)
      have hstep0 : g (step 0 c0) = 0 :=
        ih (m + 1) (by omega) (by omega) _
          (stemPrefix_grow hc0 (k := 0) (by have : (0 : Fin (n + 1)).val = 0 := rfl; omega))
      have hsum : ∑ k, (D.w c0 k * |g c0| - if k = 0 then D.w c0 k * |g c0| else 0)
          = |g c0| - D.w c0 0 * |g c0| := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, D.total, one_mul]
        simp
      have hbound : |g c0| ≤ |g c0| - D.w c0 0 * |g c0| := by
        calc |g c0| = |∑ k, D.w c0 k * g (step k c0)| := by rw [← g_harm c0]
          _ ≤ ∑ k, |D.w c0 k * g (step k c0)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k, (D.w c0 k * |g c0| - if k = 0 then D.w c0 k * |g c0| else 0) := by
              apply Finset.sum_le_sum
              intro k _
              rw [abs_mul, abs_of_nonneg (D.nonneg c0 k)]
              by_cases hk : k = 0
              · subst hk
                simp [hstep0]
              · simp only [hk, ite_false, sub_zero]
                exact mul_le_mul_of_nonneg_left (hmax' _ (stemPrefix_step hc0 k))
                  (D.nonneg c0 k)
          _ = |g c0| - D.w c0 0 * |g c0| := hsum
      have habs : |g c0| = 0 := by
        by_contra hne
        have hpos : 0 < |g c0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have := mul_pos (D.stem_pos c0) hpos
        linarith
      have hle : |g c| ≤ 0 := by rw [← habs]; exact hmax' c hc
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  intro c
  exact key n 1 le_rfl (by omega) c (stemPrefix_one c)

/-- **Uniqueness.** Whatever the division law, the fixation probability is the stem indicator. -/
theorem fixation_eq_stemInd (D : DivisionLaw n) {h : Config n → ℝ} (hh : IsFixationProb D h) :
    ∀ c, h c = stemInd c := by
  have g_harm : ∀ c, h c - stemInd c = ∑ k, D.w c k * (h (step k c) - stemInd (step k c)) := by
    intro c
    have e3 : ∑ k, D.w c k * (h (step k c) - stemInd (step k c))
        = ∑ k, D.w c k * h (step k c) - ∑ k, D.w c k * stemInd (step k c) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [e3, ← hh.harmonic c, ← (stemInd_isFixationProb D).harmonic c]
  have g_hom : ∀ c : Config n, (∀ i, c i = c 0) → h c - stemInd c = 0 := by
    intro c hc
    cases hb : c 0 with
    | false =>
      have e : c = fun _ => false := funext (fun i => (hc i).trans hb)
      rw [e, hh.lost]; simp [stemInd]
    | true =>
      have e : c = fun _ => true := funext (fun i => (hc i).trans hb)
      rw [e, hh.fixed]; simp [stemInd]
  intro c
  have hz : h c - stemInd c = 0 := harmonic_zero D (fun c => h c - stemInd c) g_harm g_hom c
  linarith

theorem stemInd_single (j : Fin (n + 1)) : stemInd (single j) = if j = 0 then 1 else 0 := by
  unfold stemInd single
  by_cases hj : j = 0
  · subst hj; simp
  · have hj' : ¬ (0 : Fin (n + 1)) = j := fun h => hj h.symm
    simp [hj, hj']

/-- One mutant placed at a random position with distribution `π` fixes with probability `π 0`,
the probability that it was placed in the stem position. -/
theorem random_mutant (D : DivisionLaw n) {h : Config n → ℝ} (hh : IsFixationProb D h)
    (π : Fin (n + 1) → ℝ) : ∑ j, π j * h (single j) = π 0 := by
  have e : ∀ j, π j * h (single j) = if j = 0 then π j else 0 := by
    intro j
    rw [fixation_eq_stemInd D hh, stemInd_single]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
  rw [Finset.sum_congr rfl (fun j _ => e j)]
  simp

/-- The neutral value `1/N` is strictly below the well-mixed fixation probability of a fitter
mutant, `(1 - 1/r)/(1 - 1/r^N)`, for `N = n + 1 ≥ 2`. -/
theorem neutral_lt_moran {r : ℝ} (hr : 1 < r) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) < (1 - r⁻¹) / (1 - (r⁻¹) ^ (n + 1)) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hq0 : 0 < r⁻¹ := inv_pos.mpr hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hsum : ∑ k ∈ range (n + 1), (r⁻¹) ^ k < (n : ℝ) + 1 := by
    calc ∑ k ∈ range (n + 1), (r⁻¹) ^ k < ∑ _k ∈ range (n + 1), (1 : ℝ) := by
          apply Finset.sum_lt_sum
          · intro k _; exact pow_le_one₀ hq0.le hq1.le
          · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hq1⟩
      _ = (n : ℝ) + 1 := by simp
  have hq1' : r⁻¹ - 1 ≠ 0 := by linarith
  have hS := geom_sum_eq hq1.ne (n + 1)
  have hS' : (∑ k ∈ range (n + 1), (r⁻¹) ^ k) * (r⁻¹ - 1) = (r⁻¹) ^ (n + 1) - 1 :=
    (eq_div_iff hq1').mp hS
  have hpow : (r⁻¹) ^ (n + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)
  have hden : 0 < 1 - (r⁻¹) ^ (n + 1) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hnpos hden]
  have h5 := mul_lt_mul_of_pos_right hsum (by linarith : (0 : ℝ) < 1 - r⁻¹)
  linarith

/-- **The linear process cancels selection.** In a line of `N = n + 1` cells with any division
law: (1) after `n` stem divisions in any division sequence the compartment has the stem's type;
(2, 3) the fixation probability is one if the stem position holds a mutant and zero otherwise;
(4) a mutant placed at random fixes with the probability that it was placed in the stem position;
(5) so with probability at most `1/N` when the stem position is hit with probability at most `1/N`;
(6) which for every relative fitness `r > 1` and `N ≥ 2` is strictly below the well-mixed
fixation probability `(1 - 1/r)/(1 - 1/r^N)`. -/
theorem linear_process_cancels_selection (n : ℕ) (D : DivisionLaw n) (h : Config n → ℝ)
    (hh : IsFixationProb D h) :
    (∀ (ks : List (Fin (n + 1))) (c : Config n), n ≤ ks.count 0 → run ks c = fun _ => c 0) ∧
    (∀ c : Config n, c 0 = true → h c = 1) ∧
    (∀ c : Config n, c 0 = false → h c = 0) ∧
    (∀ π : Fin (n + 1) → ℝ, ∑ j, π j * h (single j) = π 0) ∧
    (∀ π : Fin (n + 1) → ℝ, π 0 ≤ 1 / ((n : ℝ) + 1) →
      ∑ j, π j * h (single j) ≤ 1 / ((n : ℝ) + 1)) ∧
    (∀ (r : ℝ) (π : Fin (n + 1) → ℝ), 1 < r → 1 ≤ n → π 0 ≤ 1 / ((n : ℝ) + 1) →
      ∑ j, π j * h (single j) < (1 - r⁻¹) / (1 - (r⁻¹) ^ (n + 1))) := by
  refine ⟨fun ks c hk => washout ks c hk, ?_, ?_, fun π => random_mutant D hh π, ?_, ?_⟩
  · intro c hc
    rw [fixation_eq_stemInd D hh c]
    simp [stemInd, hc]
  · intro c hc
    rw [fixation_eq_stemInd D hh c]
    simp [stemInd, hc]
  · intro π hπ
    rw [random_mutant D hh π]
    exact hπ
  · intro r π hr hn hπ
    rw [random_mutant D hh π]
    exact lt_of_le_of_lt hπ (neutral_lt_moran hr hn)

/-- Reproductive rate of a cell: `r2` for a mutant, `r1` for a wild-type cell. -/
noncomputable def fit (r1 r2 : ℝ) (b : Bool) : ℝ := if b = true then r2 else r1

theorem fit_pos {r1 r2 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) (b : Bool) : 0 < fit r1 r2 b := by
  cases b <;> simp [fit, h1, h2]

/-- The paper's division law: a cell is drawn with probability proportional to its reproductive
rate. Any positive rates give a division law, so the theorem covers every relative fitness. -/
noncomputable def fitnessLaw (n : ℕ) (r1 r2 : ℝ) (h1 : 0 < r1) (h2 : 0 < r2) : DivisionLaw n where
  w c k := fit r1 r2 (c k) / ∑ j, fit r1 r2 (c j)
  nonneg c k :=
    div_nonneg (fit_pos h1 h2 _).le (Finset.sum_nonneg (fun j _ => (fit_pos h1 h2 _).le))
  total c := by
    have hS : 0 < ∑ j, fit r1 r2 (c j) :=
      Finset.sum_pos (fun j _ => fit_pos h1 h2 _) Finset.univ_nonempty
    rw [← Finset.sum_div, div_self hS.ne']
  stem_pos c :=
    div_pos (fit_pos h1 h2 _) (Finset.sum_pos (fun j _ => fit_pos h1 h2 _) Finset.univ_nonempty)

/-- A model instance: a compartment size, a division law and a fixation probability for it. -/
structure Instance where
  n : ℕ
  D : DivisionLaw n
  h : Config n → ℝ
  sol : IsFixationProb D h

/-- Non-vacuity: ten cells, the paper's fitness-proportional division law with a mutant twice as
fit as the wild type (a cell of the paper's Table 1), and its fixation probability. -/
theorem witness : Nonempty Instance :=
  ⟨⟨9, fitnessLaw 9 1 2 one_pos two_pos, stemInd, stemInd_isFixationProb _⟩⟩

end Delphi.LeanBio.Cancer.LinearProcess
