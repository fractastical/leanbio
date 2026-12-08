/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.Shade
import ProofOfRender.SpiralRender

/-!
# The computed picture approximates the defined one

Two facts, and their combination:

* `approx_pixel`: the grey level computed for a rational point is a conservative approximation of
  `shade nautilusK` at that point, or it is `none`.
* `body_getElem?`: the three bytes of pixel `(i, j)` in the file are the encoding of the grey level
  computed for that pixel's sample point.
* `render_correct`: so every pixel of the file is either pure red, or a grey level `v` with
  `|shade - (v + 1/2) / 256| ≤ 3 / 512` at the pixel's sample point.

Trust: every theorem here depends only on Lean's three standard axioms (`AuditCorrect.lean`). They
are statements about the functions `pixel` and `body`. That a file on disk holds the value of `ppm`
is established by running the program, which the kernel does not check.
-/

namespace ProofOfRender.Spiral

open Real

/-- `nautilusKI` contains `nautilusK`. -/
lemma approx_nautilusKI : approx nautilusKI nautilusK := by
  rw [nautilusKI, nautilusK]
  approx

/-- `turnI` is conservative. -/
lemma approx_turnI {k x y : Interval} {k' x' y' : ℝ} (hk : approx k k') (hx : approx x x')
    (hy : approx y y') : approx (turnI k x y) (turn k' x' y') := by
  rw [turnI, turn]
  approx

/-- `alignI` is conservative. -/
lemma approx_alignI {k x y : Interval} {k' x' y' : ℝ} (hk : approx k k') (hx : approx x x')
    (hy : approx y y') : approx (alignI k x y) (align k' x' y') := by
  have ht := approx_turnI hk hx hy
  rw [alignI, align]
  approx

/-- `shadeI` is conservative. -/
lemma approx_shadeI {k x y : Interval} {k' x' y' : ℝ} (hk : approx k k') (hx : approx x x')
    (hy : approx y y') : approx (shadeI k x y) (shade k' x' y') := by
  have ha := approx_alignI hk hx hy
  rw [shadeI, shade]
  approx

/-- **Each computed grey level is right.** The level computed for the rational point `c` is either
`none`, or a level `v` whose centre `(v + 1/2) / 256` is within `3 / 512` of `shade nautilusK` at `c`. -/
theorem approx_pixel (c : ℚ × ℚ) : approx (pixel c) (shade nautilusK c.1 c.2) := by
  rw [pixel]
  exact Interval.mem_approx_quantize (approx_shadeI approx_nautilusKI (by approx) (by approx))

/-- `approx_pixel` with the meaning of `approx` written out. -/
theorem pixel_error (c : ℚ × ℚ) (v : UInt8) (h : pixel c = some v) :
    |shade nautilusK c.1 c.2 - (v.toNat + 1 / 2) / 256| ≤ 3 / 512 := by
  have a := approx_pixel c
  rw [h, approx_some, UInt8.approx_def] at a
  simp only [UInt8.color, color_error, Set.mem_Icc] at a
  rw [abs_le]
  constructor <;> push_cast at a ⊢ <;> linarith [a.1, a.2]

/-- The picture has `n * n` pixels. -/
@[simp] lemma size_pixels (n : ℕ) (w : ℚ) : (pixels n w).size = n * n := by
  simp [pixels]

/-- Pixel `(i, j)` of `pixels` is the level computed for its sample point. -/
lemma pixels_getD (n : ℕ) (w : ℚ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (pixels n w).getD (j * n + i) none = pixel (sample n w i j) := by
  have hlt : j * n + i < n * n := by nlinarith
  have hm : (j * n + i) % n = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hd : (j * n + i) / n = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  simp [pixels, Array.getD, hlt, hm, hd]

/-- **The file holds the computed pixels.** Byte `c` of pixel `(i, j)` in the body of the file is the
encoding of the grey level computed for that pixel's sample point. -/
theorem body_getElem? (n : ℕ) (w : ℚ) (i j : ℕ) (hi : i < n) (hj : j < n) (c : Fin 3) :
    (body n w)[3 * (j * n + i) + c.val]? = some (rgb (pixel (sample n w i j)) c) := by
  have hlt : j * n + i < n * n := by nlinarith
  have hb : 3 * (j * n + i) + c.val < n * n * 3 := by omega
  have hq : (3 * (j * n + i) + c.val) / 3 = j * n + i := by omega
  have hr : (3 * (j * n + i) + c.val) % 3 = c.val := by omega
  simp only [body, Array.getElem?_ofFn, hb, ↓reduceDIte, hq, pixels_getD n w i j hi hj]
  congr 2
  exact Fin.ext hr

/-- **Proof of render, for the functions.** For every pixel `(i, j)` of the `n × n` picture, the grey
level `p` written to the file (`body_getElem?`) is either `none`, written as pure red, or `some v`
with `v` within the stated error of the defined picture at the pixel's sample point. -/
theorem render_correct (n : ℕ) (w : ℚ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    ∃ p : Option UInt8,
      (∀ c : Fin 3, (body n w)[3 * (j * n + i) + c.val]? = some (rgb p c)) ∧
      ∀ v, p = some v →
        |shade nautilusK (sample n w i j).1 (sample n w i j).2 - (v.toNat + 1 / 2) / 256|
          ≤ 3 / 512 :=
  ⟨pixel (sample n w i j), fun c => body_getElem? n w i j hi hj c,
    fun v h => pixel_error _ v h⟩

end ProofOfRender.Spiral
