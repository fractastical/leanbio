/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.SpiralCorrect
namespace Mutant
open ProofOfRender.Spiral
/-- Mutant 1: five squarings where the definition of `shade` has six. -/
def shadeI (k x y : Interval) : Interval := (1 + alignI k x y).div2.sqr.sqr.sqr.sqr.sqr
example {k x y : Interval} {k' x' y' : ℝ} (hk : approx k k') (hx : approx x x')
    (hy : approx y y') : approx (shadeI k x y) (shade k' x' y') := by
  have ha := approx_alignI hk hx hy
  rw [shadeI, shade]
  approx
end Mutant
