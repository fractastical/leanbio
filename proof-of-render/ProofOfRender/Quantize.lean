/-
Copyright (c) 2025 Geoffrey Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Irving
-/
import Interval.Floating.Floor
import Interval.Interval.Basic
import Interval.Interval.Conversion
import Interval.Interval.Mul
import Interval.Interval.Scale

/-!
# Quantizing an interval to one 8-bit channel, conservatively

Copied from [girving/ray-render](https://github.com/girving/ray-render), `Render/Color.lean` at commit
`9979eff532eed6eec997445810894c6d6338fbb5` (Apache 2.0): the scalar part of its "Quantized colors"
section, lines 110-115, 121-139, 172-179 and 185-252. Left out: the `Color` structure and its algebra
instances, which do not compile against the Mathlib commit LeanBio pins and are not needed for a
one-channel picture.

One change from the original: in `Interval.mem_approx_quantize`, the side goal that the constant
`half_color_error` is not `nan` is closed by `decide +kernel` where the original uses `native_decide`.
With that, the lemma depends only on Lean's three standard axioms. Everything else is verbatim.

It is copied, not required as a Lake dependency, because ray-render is on an older toolchain and
resolving it moves the shared Mathlib dependencies to the revisions in its manifest.

The meaning of `approx (v : UInt8) (t : ℝ)` is `|t - (v + 1/2) / 256| ≤ 3 / 512`: the true value is
within one and a half grey levels of the centre of level `v`. `Interval.quantize` returns `none` when
the interval is too wide to certify that, and `approx none t` is `True`.
-/

open Set

/-- Approximation interval radius.  With this error, quantized colors that aren't `nan`
    differ from the optimal `UInt8` value by at most `1`. -/
@[irreducible] def color_error : ℚ := 3 / 256

/-- Halved approximation radius -/
@[irreducible] def half_color_error : Interval := .ofRat (color_error / 2)

/-- Approximation midpoint for a color channel -/
noncomputable def UInt8.color (v : UInt8) : ℝ :=
  (v.toNat + 1/2) / 256

@[irreducible] def UInt8.approx' (v : UInt8) (v' : ℝ) : Prop :=
  let c : ℝ := v.color
  let e := color_error / 2
  v' ∈ Icc (c - e) (c + e)

/-- Approximation interval around a color channel, of width `color_error` -/
instance : Approx UInt8 ℝ where
  approx v v' := v.approx' v'

lemma UInt8.approx_def (v : UInt8) (v' : ℝ) : Approx.approx v v' ↔
    let c : ℝ := v.color
    let e := color_error / 2
    v' ∈ Icc (c - e) (c + e) := by
  simp only [Approx.approx]
  rw [approx']

/-- Send `none` to `univ` -/
instance : Approx (Option UInt8) ℝ where
  approx v v' := match v with
    | none => True
    | some v => approx v v'

@[simp] lemma approx_none {v' : ℝ} : approx (none : Option UInt8) v' := by simp only [approx]
@[simp] lemma approx_some (v : UInt8) {v' : ℝ} : approx (some v) v' = approx v v' := rfl

/-- Untrusted quantized interval -/
@[irreducible] def Interval.untrusted_quantize (x : Interval) : UInt8 :=
  let n := (((x.lo.add x.hi false).scaleB 7).add (.ofRat (1/2) false) false).floor
  (max 0 (min 255 n)).n.toUInt64.toUInt8

/-- Unquantize back to an interval midpoint.  This is exact.  -/
@[irreducible] def UInt8.unquantize (v : UInt8) : Floating :=
  (Floating.ofNat (2*v.toNat + 1) false).scaleB (-9)

/-- `UInt8.unquantize` is exact, if isn't nan (it never is, but we won't prove that) -/
@[simp] lemma UInt8.val_unquantize {v : UInt8} (n : v.unquantize ≠ nan) :
    v.unquantize.val = v.toNat / 256 + 1 / 512 := by
  rw [unquantize] at n ⊢
  have lt : 2 * v.toNat + 1 < 2^63 := by have h := v.toNat_lt; norm_num only at h ⊢; omega
  have e9 : ((-9 : Int64) : ℤ) = -9 := by decide
  simp only [Floating.val_scaleB n, Floating.val_ofNat' lt, e9, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, Int.reduceNeg, zpow_neg, add_mul, one_div]
  ring_nf

/-- Quantize an interval approximating a `[0,1]` value into a `UInt8` -/
@[irreducible] def Interval.quantize (x : Interval) : Option UInt8 :=
  -- Determine the best result
  let c := x.untrusted_quantize
  -- Check if we're accurate enough
  let m := c.unquantize
  let lo := m.sub half_color_error.lo true
  let hi := m.add half_color_error.lo false
  if lo ≠ nan ∧ hi ≠ nan ∧ lo ≤ x.lo ∧ x.hi ≤ hi then some c else none

/-- `UInt8`s convert to `Floating` exactly -/
@[simp] lemma Floating.val_ofUInt8 (v : UInt8) (up : Bool) :
    (Floating.ofNat v.toNat up).val = v.toNat :=
  Floating.val_ofNat' (lt_trans v.toNat_lt (by norm_num))

/-- `Interval.quantize` is conservative -/
@[approx] lemma Interval.mem_approx_quantize {x' : ℝ} {x : Interval} (xm : approx x x') :
    approx x.quantize x' := by
  rw [quantize]
  generalize hc : x.untrusted_quantize = c
  generalize hl : c.unquantize.sub half_color_error.lo true = lo
  generalize hh : c.unquantize.add half_color_error.lo false = hi
  simp only [ne_eq, Floating.val_le_val]
  by_cases n : lo = nan ∨ hi = nan
  · rcases n with n | n; all_goals simp [n]
  rcases not_or.mp n with ⟨n0,n1⟩
  simp only [n0, not_false_eq_true, n1, true_and]
  have mn : c.unquantize ≠ nan := by rw [← hl] at n0; exact (Floating.ne_nan_of_sub n0).1
  by_cases g : lo.val ≤ x.lo.val ∧ x.hi.val ≤ hi.val
  · have xn : x ≠ nan := by
      contrapose g
      simp only [g, lo_nan, hi_nan, Floating.val_nan_le, and_true, not_le, ← Floating.val_lt_val]
      exact Floating.nan_lt n0
    simp only [g, and_self, ↓reduceIte, UInt8.approx_def, approx_some]
    simp only [Rat.cast_div, Rat.cast_ofNat, mem_Icc, tsub_le_iff_right, UInt8.color, add_div]
    simp only [approx, lo_eq_nan, xn, false_or] at xm
    have e : half_color_error.lo.val ≤ color_error / 2 := by
      rw [half_color_error]
      apply lo_le (by decide +kernel)
      have e : (color_error : ℝ) / 2 = (color_error / 2 : ℚ) := by
        simp only [Rat.cast_div, Rat.cast_ofNat]
      rw [e]
      apply approx_ratCast
    simp only [← hl, ←hh] at n0 n1 mn g
    have le_lo := Floating.le_sub n0
    have le_hi := Floating.add_le n1
    simp only [UInt8.val_unquantize mn, tsub_le_iff_right, hl, hh] at le_lo le_hi g ⊢
    exact ⟨by linarith, by linarith⟩
  · simp only [g, ↓reduceIte, approx_none]
