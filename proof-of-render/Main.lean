/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.SpiralRender

/-!
# Write the picture to a file

`lake env lean --run Main.lean <n> <half-width> <out.ppm>` writes `ProofOfRender.Spiral.ppm n w`,
the value the theorems in `ProofOfRender.SpiralCorrect` are about, and reports how many pixels are
pure red (not certified). Run by Lean's interpreter, so no C compiler is involved. The count is
read back from the bytes written and is not itself covered by a theorem.
-/

open ProofOfRender.Spiral

/-- Number of pixels encoded as pure red in a file of `count` pixels, three bytes each, after a
header of `skip` bytes. -/
def redPixels (b : ByteArray) (skip count : Nat) : Nat := Id.run do
  let mut k := 0
  for t in [0:count] do
    if b[skip + 3 * t]! == 255 && b[skip + 3 * t + 1]! == 0 && b[skip + 3 * t + 2]! == 0 then
      k := k + 1
  return k

def main (args : List String) : IO UInt32 := do
  let some n := args[0]? >>= String.toNat? | do IO.eprintln "usage: <n> <half-width> <out.ppm>"; return 1
  let some w := args[1]? >>= String.toNat? | do IO.eprintln "usage: <n> <half-width> <out.ppm>"; return 1
  let some (out : String) := args[2]? | do IO.eprintln "usage: <n> <half-width> <out.ppm>"; return 1
  let file := ppm n (w : ℚ)
  IO.FS.writeBinFile (System.FilePath.mk out) file
  let red := redPixels file (file.size - n * n * 3) (n * n)
  IO.println s!"wrote {out}: {n} x {n} pixels of [-{w}, {w}]^2, {file.size} bytes, {red} not certified"
  return 0
