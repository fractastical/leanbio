/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.SpiralCorrect

/-!
Axiom audit for the pixel half. Run `lake env lean AuditCorrect.lean` from `proof-of-render/`.
Every line must report only `propext`, `Classical.choice` and `Quot.sound`: no `native_decide`
axiom is reachable from these theorems, although `girving/interval` uses `native_decide` elsewhere.
-/

#print axioms ProofOfRender.Spiral.approx_pixel
#print axioms ProofOfRender.Spiral.pixel_error
#print axioms ProofOfRender.Spiral.body_getElem?
#print axioms ProofOfRender.Spiral.render_correct
