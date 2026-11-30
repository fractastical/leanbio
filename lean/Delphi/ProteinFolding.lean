/-
Copyright (c) 2026 Joel Dietz, Amit Shenoy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joel Dietz, Amit Shenoy
-/
/-
# Protein folding on lattices (re-export of Ptyche)

Upstream: [Ptyche](https://github.com/bjoernkjoshanssen/ptyche) by Bjørn Kjos-Hanssen
(Apache-2.0, pinned in `lakefile.toml` to commit `1e6446535467d7a896f59b7486f73f1005589804`,
Lean / Mathlib `v4.35.0`). Discussion: `bjoernkjoshanssen/ptyche#1`, `fractastical/leanbio#4`.

## What is proved upstream, and from what

Ptyche formalizes the Dill hydrophobic-polar (HP) lattice protein-folding model in Lean 4
(`Ptyche.HydrophobicPolarModel`) together with verified backtracking counts
(`Ptyche.BacktrackingVerification`):

* `embeds_strongly_tri_quad` / `embeds_strongly_quad_hex`: strong lattice embeddings
  `tri ≼ rect` and `rect ≼ hex`.
* `HP_quad_bounds_tri` (`HP tri ph ≤ HP rect ph`) and `HP_hex_bounds_quad`
  (`HP rect ph ≤ HP hex ph`): optimal HP contact score is monotone across the triangular,
  square (rectangular), and hexagonal lattices for every hydrophobic-polar sequence `ph`.
* `P_tri_lin_bound`, `P_rect_lin_bound`, `P_hex_lin_bound`: linear upper bounds on contact
  counts as a function of chain length.

## What is not proved here

* Nothing about real polypeptide folding in solvent: the HP lattice model discretizes amino
  acids into two residue classes (`Bool`) on a 2D lattice and scores nearest-neighbor H-H
  contacts. Whether an actual protein folds like an HP lattice chain is an empirical question.
* Upstream theorems are re-exported here as a Lake dependency; they are not yet registered as
  versioned law-registry entries (see `lean/registry/README.md`).

No `sorry`, no additional axioms: see `lean/Delphi/Audit.lean`.
-/
import Ptyche
