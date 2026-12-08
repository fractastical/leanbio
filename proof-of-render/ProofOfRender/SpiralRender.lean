/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import Interval.Interval.Division
import Interval.Interval.Log
import Interval.Interval.Pi
import Interval.Interval.Sincos
import Interval.Interval.Sqrt
import ProofOfRender.Quantize

/-!
# Computing the picture of the Nautilus spiral

The program. Each function mirrors one in `ProofOfRender.Shade`, with `Interval` (conservative
interval arithmetic over software floating point, from `girving/interval`) in place of `ℝ`. Lean's
built-in `Float` is not used anywhere.

A picture is `n × n` sample points of the square `[-w, w]²`, one per pixel, at the pixel centres.
Each sample is one rational point: no pixel is an average over its area.

The file written is a binary PPM (`P6`): a short text header followed by three bytes per pixel, rows
from the top. A certified grey level `v` is written as `(v, v, v)`. A pixel whose interval was too
wide to certify is written as pure red `(255, 0, 0)`, which no grey pixel can be.
-/

namespace ProofOfRender.Spiral

/-- `nautilusK = log 3 / (2π)`, as an interval. -/
def nautilusKI : Interval := (3 : Interval).log / (2 * Interval.pi)

/-- Interval version of `turn`. -/
def turnI (k x y : Interval) : Interval := (x.sqr + y.sqr).sqrt.log / k

/-- Interval version of `align`. -/
def alignI (k x y : Interval) : Interval :=
  (x * (turnI k x y).cos + y * (turnI k x y).sin) / (x.sqr + y.sqr).sqrt

/-- Interval version of `shade`. -/
def shadeI (k x y : Interval) : Interval :=
  (1 + alignI k x y).div2.sqr.sqr.sqr.sqr.sqr.sqr

/-- The grey level computed for the rational point `c`, or `none` if it could not be certified. -/
def pixel (c : ℚ × ℚ) : Option UInt8 :=
  (shadeI nautilusKI (c.1 : Interval) (c.2 : Interval)).quantize

/-- The point sampled for pixel `(i, j)` of an `n × n` picture of `[-w, w]²`: the centre of the pixel,
with column `i` counted from the left and row `j` from the top. -/
def sample (n : ℕ) (w : ℚ) (i j : ℕ) : ℚ × ℚ :=
  (w * ((2 * i + 1 : ℕ) - (n : ℚ)) / n, w * ((n : ℚ) - (2 * j + 1 : ℕ)) / n)

/-- The three bytes written for a pixel: grey if certified, pure red if not. -/
def rgb : Option UInt8 → Fin 3 → UInt8
  | some v, _ => v
  | none, 0 => 255
  | none, _ => 0

/-- All pixels of the picture, row by row from the top. -/
def pixels (n : ℕ) (w : ℚ) : Array (Option UInt8) :=
  Array.ofFn (n := n * n) fun t => pixel (sample n w (t % n) (t / n))

/-- The pixel bytes of the file: three per pixel, in the order of `pixels`. -/
def body (n : ℕ) (w : ℚ) : Array UInt8 :=
  let p := pixels n w
  Array.ofFn (n := n * n * 3) fun t => rgb (p.getD (t / 3) none) ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The text header of the PPM file. -/
def header (n : ℕ) : String := s!"P6\n{n} {n}\n255\n"

/-- The whole file. -/
def ppm (n : ℕ) (w : ℚ) : ByteArray := (header n).toUTF8 ++ ⟨body n w⟩

end ProofOfRender.Spiral
