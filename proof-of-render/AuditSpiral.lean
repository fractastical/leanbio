/-
Copyright (c) 2026 Joel Dietz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz
-/
import ProofOfRender.Spiral

/-!
Axiom audit for the LeanBio half. Run `lake env lean AuditSpiral.lean` from `proof-of-render/`.
Every line must report only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms ProofOfRender.Spiral.align_le_one
#print axioms ProofOfRender.Spiral.align_eq_one_iff
#print axioms ProofOfRender.Spiral.neg_one_le_align
#print axioms ProofOfRender.Spiral.shade_le_one
#print axioms ProofOfRender.Spiral.shade_eq_one_iff
#print axioms ProofOfRender.Spiral.shade_logSpiral
#print axioms ProofOfRender.Spiral.whorlRatio_nautilusK
