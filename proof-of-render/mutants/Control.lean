/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.SpiralCorrect
namespace Control
open ProofOfRender.Spiral
/-- Control: the unmutated statement, proved the same way in the same harness. -/
example {k x y : Interval} {k' x' y' : ℝ} (hk : approx k k') (hx : approx x x')
    (hy : approx y y') : approx (shadeI k x y) (shade k' x' y') := by
  have ha := approx_alignI hk hx hy
  rw [shadeI, shade]
  approx
end Control
