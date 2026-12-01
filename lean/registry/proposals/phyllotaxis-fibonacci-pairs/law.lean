/-
# Gate: the phyllotactic lattice (On Growth and Form, chapter XIV)

Theorems about the exact lattice in `Patterns/Phyllotaxis.lean`, the object `PhyllotaxisRun.lean` draws.

* `pos_shift`, `parastichy_difference`: the lattice is translation-invariant, so the pattern around every
  primordium is the same (`thompson1917-ch14-03`), and the vector from primordium `m` to primordium `n` is
  the parastichy vector of order `n − m`. The latter is the geometric content of Tait's step
  `(m, n) ↦ (n, m − n)` in `thompson1917-ch14-07`: whenever parastichies `m` and `n` are present, so is `n − m`.
* `fibonacci_pairs` (kernel-evaluated): with the divergence fixed at `34/89` (the golden angle's convergent),
  the conspicuous pair is `(1,2), (2,3), (3,5), (5,8), (8,13)` as the rise falls from `1/8` to `1/340`. The
  angle never changes; the visible spirals do. That is `thompson1917-ch14-09` (conspicuousness depends on the
  proportions of the parts, not the divergence) and `ch14-05` (parastichy numbers vary with the size of the
  structure) in one table, and every pair is consecutive Fibonacci (`fibonacci_pairs_consecutive`).
* `tThree_pairs` and `tThree_pairs_not_fibonacci`: for the `t = 3` divergence `8/29` the same rises give
  `(1,3), (3,4), (4,7), (7,11), (11,18)`: Thompson's series for `t = 3` (`tSeries_three`), and none of them
  is a consecutive Fibonacci pair (`thompson1917-ch14-08`).
* `fib_eq`, `tSeries_two_fib`: the executable's Fibonacci and `t`-series agree with Mathlib's `Nat.fib`.

What this does not say: nothing about which divergence a plant has, or why. The lattice is Thompson's model
of "similar parts, similarly placed, at similar intervals"; the theorems are about the model. The claim that
cones and sunflowers *are* such lattices is `thompson1917-ch14-04`/`-05`, an empirical matter for the
claim tests. `ThompsonLaws.HornsLeavesEggs` (Thompson Lake project) proves the arithmetic of Tait's step and
the golden-mean limit of the fractions; this file adds the lattice those statements are about.
-/
import Mathlib
import Patterns.Phyllotaxis

namespace Patterns.PhyllotaxisGate

open Patterns.Phyllotaxis

theorem fib_eq (n : ℕ) : fib n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih => rw [fib, ih n (by omega), ih (n + 1) (by omega), Nat.fib_add_two]

/-- Thompson's `t = 2` series is the Fibonacci series `1, 2, 3, 5, 8, …`. -/
theorem tSeries_two_fib (n : ℕ) : tSeries 2 n = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih => rw [tSeries, ih n (by omega), ih (n + 1) (by omega), Nat.fib_add_two (n := n + 2)]

/-- The `t = 3` series runs `1, 3, 4, 7, 11, 18, 29`. -/
theorem tSeries_three : (List.range 7).map (tSeries 3) = [1, 3, 4, 7, 11, 18, 29] := by decide

/-! ## Translation invariance (`ch14-03`) and Tait's step (`ch14-07`) -/

/-- The angular position of primordium `n + m` is that of `n` advanced by the vector of order `m`. -/
theorem pos_shift (L : Lattice) (n m : ℕ) : L.pos (n + m) ≡ L.pos n + L.pos m [MOD L.q] := by
  unfold Lattice.pos
  calc (n + m) * L.p % L.q ≡ (n + m) * L.p [MOD L.q] := Nat.mod_modEq _ _
    _ = n * L.p + m * L.p := by ring
    _ ≡ n * L.p % L.q + m * L.p % L.q [MOD L.q] :=
        Nat.ModEq.add (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm

/-- The vector from primordium `m` to primordium `n` is the parastichy vector of order `n − m`: if
parastichies of orders `m` and `n` pass through a primordium, so does one of order `n − m`. -/
theorem parastichy_difference (L : Lattice) (m n : ℕ) (h : m ≤ n) :
    L.pos n ≡ L.pos m + L.pos (n - m) [MOD L.q] := by
  have := pos_shift L m (n - m)
  rwa [Nat.add_sub_cancel' h] at this

/-- The rise is exactly additive, so the same holds for the vertical component. -/
theorem rise_difference (L : Lattice) (m n : ℕ) (h : m ≤ n) :
    (n : ℚ) * (L.a / L.b) = m * (L.a / L.b) + (n - m : ℕ) * (L.a / L.b) := by
  rw [Nat.cast_sub h]; ring

/-! ## The conspicuous pair, kernel-evaluated -/

/-- Golden-angle convergent `34/89`: the pair walks up the Fibonacci series as the rise shrinks. -/
theorem fibonacci_pairs :
    (⟨34, 89, 1, 8⟩ : Lattice).pair = (1, 2) ∧ (⟨34, 89, 1, 20⟩ : Lattice).pair = (2, 3) ∧
    (⟨34, 89, 1, 50⟩ : Lattice).pair = (3, 5) ∧ (⟨34, 89, 1, 130⟩ : Lattice).pair = (5, 8) ∧
    (⟨34, 89, 1, 340⟩ : Lattice).pair = (8, 13) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem fibonacci_pairs_consecutive :
    (1, 2) = (Nat.fib 2, Nat.fib 3) ∧ (2, 3) = (Nat.fib 3, Nat.fib 4) ∧ (3, 5) = (Nat.fib 4, Nat.fib 5) ∧
    (5, 8) = (Nat.fib 5, Nat.fib 6) ∧ (8, 13) = (Nat.fib 6, Nat.fib 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `t = 3` divergence `8/29`, same rises: the pair walks up Thompson's `t = 3` series. -/
theorem tThree_pairs :
    (⟨8, 29, 1, 8⟩ : Lattice).pair = (1, 3) ∧ (⟨8, 29, 1, 20⟩ : Lattice).pair = (3, 4) ∧
    (⟨8, 29, 1, 50⟩ : Lattice).pair = (4, 7) ∧ (⟨8, 29, 1, 130⟩ : Lattice).pair = (7, 11) ∧
    (⟨8, 29, 1, 340⟩ : Lattice).pair = (11, 18) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tThree_pairs_in_series :
    [(1, 3), (3, 4), (4, 7), (7, 11), (11, 18)] =
      (List.range 5).map (fun k => (tSeries 3 k, tSeries 3 (k + 1))) := by decide

/-- None of the `t = 3` pairs is a consecutive Fibonacci pair, for any index. -/
theorem tThree_pairs_not_fibonacci (k : ℕ) :
    (Nat.fib k, Nat.fib (k + 1)) ∉ [(1, 3), (3, 4), (4, 7), (7, 11), (11, 18)] := by
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> decide
  · have : Nat.fib 8 ≤ Nat.fib k := Nat.fib_mono h
    have h8 : Nat.fib 8 = 21 := rfl
    intro hmem
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

end Patterns.PhyllotaxisGate
