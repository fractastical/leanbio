/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.SpiralCorrect
namespace Mutant
open ProofOfRender.Spiral
/-- Mutant 2: `sin` and `cos` exchanged in the program. -/
def alignI (k x y : Interval) : Interval :=
  (x * (turnI k x y).sin + y * (turnI k x y).cos) / (x.sqr + y.sqr).sqrt
example {k x y : Interval} {k' x' y' : ℝ} (hk : approx k k') (hx : approx x x')
    (hy : approx y y') : approx (alignI k x y) (align k' x' y') := by
  have ht := approx_turnI hk hx hy
  rw [alignI, align]
  approx
end Mutant
