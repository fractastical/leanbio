/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.Quantize
import ProofOfRender.Shade
import ProofOfRender.SpiralRender
import ProofOfRender.SpiralCorrect

/-!
The pixel half of the proof-of-render test case. `ProofOfRender.Spiral`, the LeanBio half, is not
imported here: it cannot share an environment with `girving/interval` (see `ProofOfRender.Shade`).
Build both with `lake build ProofOfRender ProofOfRender.Spiral`.
-/
