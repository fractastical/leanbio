<div align="center">
<img src="logo.svg" alt="LeanBio" width="520">
</div>

<div align="center">

## Candidate laws of biology, machine-checked in Lean 4

[![](https://img.shields.io/badge/The-Laws-darkgreen)](https://delphibio.org/laws/)
[![](https://img.shields.io/badge/API-doc--gen4-darkgreen)](https://fractastical.github.io/leanbio/)
[![](https://img.shields.io/badge/Blog-Introducing_LeanBio-darkgreen)](https://delphibio.org/blog/introducing-leanbio.html)
[![](https://img.shields.io/badge/Delphi-delphibio.org-darkgreen)](https://delphibio.org)
[![](https://img.shields.io/badge/How_To-Contribute-darkgreen)](CONTRIBUTING.md)
[![](https://img.shields.io/badge/License-Apache_2.0-darkgreen)](LICENSE)

[![](https://img.shields.io/badge/Lean-v4.35.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.35.0)
[![](https://img.shields.io/badge/Law_set-1.8.1-blue)](lean/registry/lawsets/current.json)
[![build](https://github.com/fractastical/leanbio/actions/workflows/build.yml/badge.svg)](https://github.com/fractastical/leanbio/actions/workflows/build.yml)
[![Gitpod Ready-to-Code](https://img.shields.io/badge/Gitpod-ready--to--code-blue?logo=gitpod)](https://gitpod.io/#https://github.com/fractastical/leanbio)
[![Ask DeepWiki](https://img.shields.io/badge/Ask-DeepWiki-blue)](https://deepwiki.com/fractastical/leanbio)

</div>

<table>
<tr>
<td colspan="3" align="center">

<sub><b>UPSTREAM</b></sub> · [**Mathlib**](https://github.com/leanprover-community/mathlib4) ↑

</td>
</tr>
<tr>
<td colspan="3" align="center">

<sub><b>THIS REPOSITORY</b></sub>

</td>
</tr>
<tr>
<td width="33%" valign="top">

### [**LeanBio**](lean/LeanBio)

The Lean modules, organized by **biological domain** (Allometry, Bioelectricity, Biomechanics, Ecology, Morphogenesis, Physiology, PopulationGenetics, StructuralBiology, RelationalBiology, Meta) — never by historical source.

</td>
<td width="33%" valign="top">

### [**Certificates**](lean/Delphi/Certificates)

Elimination certificates, theorems of the form `*_rules_out`: a design violates a law under stated parameters.

</td>
<td width="33%" valign="top">

### [**Registry**](lean/registry)

One file per law, pinned to a module path and a statement hash. Laws move `proposed → candidate → accepted → contested → retired`, and are retired, never removed.

</td>
</tr>
<tr>
<td colspan="3" align="center">

<sub><b>ADJACENT</b></sub> · [**Physlib**](https://github.com/leanprover-community/physlib) · [**Delphi**](https://github.com/fractastical/delphi) →

</td>
</tr>
</table>

A proof here shows that a statement follows from a named model; whether organisms satisfy the model is an empirical question, answered elsewhere by data tests. LeanBio follows [Physlib](https://github.com/leanprover-community/physlib)'s conventions and shares its toolchain and Mathlib pin (`v4.35.0`), so a result can move between the two without a port. For the motivation and an overview of the library, read the [announcement post](https://delphibio.org/blog/introducing-leanbio.html); the laws, joined to the claims, data tests and images, are at [delphibio.org/laws](https://delphibio.org/laws/).

## What is in it

| path | what |
|---|---|
| `lean/LeanBio/` | canonical entrypoints and domain modules organized by **biological type** (`Allometry`, `Bioelectricity`, `Biomechanics`, `Ecology`, `Morphogenesis`, `Physiology`, `PopulationGenetics`, `StructuralBiology`, `RelationalBiology`, `Meta`), after Physlib |
| `lean/Delphi/` | registry-pinned Lean modules (`lean_ref.module` is hashed in law sets), re-exported by biological domain under `lean/LeanBio/` |
| `lean/Delphi/Certificates/` | elimination certificates: theorems of the form `*_rules_out` that show a design violates a law under stated parameters |
| `lean/DarwinLaws/`, `lean/ThompsonLaws/` | deprecated source-named compatibility shims re-exporting modules moved into `lean/LeanBio/<Domain>/` |
| `lean/registry/` | the law registry: one JSON file per law, pinned to a module path and a statement hash, tagged by `domain`, with a lifecycle (`proposed → candidate → accepted → contested → retired`) and versioned law sets. Nothing is ever deleted; laws are retired, never removed. See [lean/registry/README.md](lean/registry/README.md) |
| `lean/laws.json`, `lean/constraints.json`, `lean/empirical.json` | the pre-registry law list, the engineering constraints each law backs, and the empirical observations the registry was bootstrapped from |
| `lean/morphology-grounding.json` | the anatomy terms (Uberon) the theorems are grounded on |

Every theorem compiles with no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `lean/Delphi/Audit.lean` prints the axioms of every headline theorem.

## Claims, data tests and datasets for a law

The registry says what a law states and how it was proved. Which claims a law formalizes, which data
tests were run on those claims and which datasets those tests used is recorded in the Delphi claim
graph, outside this repository. [LAW-LINKS.md](LAW-LINKS.md) lists it for every law in the registry:

- the law's node in the public law graph, at `https://delphibio.org/laws/#<law_id>`;
- the claims linked to the law, each at `https://delphibio.org/claim-graph.html?claim=<claim_id>`;
- the data-test runs on those claims, with their verdicts and the datasets they used;
- the dataset records of the taxa in the law's scope.

A law with no claim, no data test or no dataset is listed as such, and so is a law that is not on
delphibio.org yet. A dataset listed under a law is associated with a claim or a taxon the law is linked
to; it is not evidence that the law holds.

The file is generated, never edited by hand: `node scripts/law-links/build.mjs` writes it from the law
files and a committed snapshot of the public law graph (`scripts/law-links/snapshot.json`). Run it again
after adding a law or changing a law's status or version. `--refresh` fetches a new snapshot, `--check`
exits 1 if the file is stale, and `--check-links` requests every URL in it.

## Build

### Use LeanBio in a Lean 4 project (`lakefile.toml`)

```toml
[[require]]
name = "leanbio"
git = "https://github.com/fractastical/leanbio.git"
rev = "v0.1.0"
```

### Build locally

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
lake exe cache get     # Mathlib's prebuilt cache, several GB
lake build
lake env lean lean/Delphi/Audit.lean
node lean/registry/test.mjs   # registry: schema, content hashes, statement pins
```

## Adding a law

Write the theorem in a Lean file with the header shown in [CONTRIBUTING.md](CONTRIBUTING.md), give its
hypotheses names, provide a non-vacuity witness, then:

```sh
node lean/registry/propose.mjs path/to/law.lean --meta meta.json --write
```

The script compiles the file, checks axioms, computes the content hash and writes the law as
`proposed`. Promotion to `accepted` is a human edit to the law file, recorded with a role, never a
personal identifier. `node lean/registry/release.mjs <semver> "<note>"` cuts a new law set.

## Status

Law set 1.8.1 pins 59 laws (36 accepted, 10 candidate, 7 proposed, 3 contested, 3 retired at release).
The registry (`lean/registry/laws/`) holds 82 law files in total (36 accepted, 34 candidate, 6 proposed,
3 contested, 3 retired) — the 59 pinned laws plus 23 unpinned `candidate` laws awaiting a law-set release
(and 2 pinned laws updated on disk since 1.8.1) — across allometry, bioelectricity, biomechanics,
morphogenesis, physiology, population genetics, relational biology, structural biology and meta.
The current list, with the claims, data tests and images each law is joined to, is at
[delphibio.org/laws](https://delphibio.org/laws/), and API documentation is at
[fractastical.github.io/leanbio](https://fractastical.github.io/leanbio/).

`lean/ThompsonLaws/` (12 modules: cell packing, spirals, Murray's law, hollow tubes, hygromorph mechanics,
magnitude) and `lean/DarwinLaws/` (4) are the theorem sets attached to *On Growth and Form* and *On the Origin
of Species* in Delphi, moved here 2026-11-12 with their namespaces. Not yet moved: `WolframLaws` (three modules
that do not compile and prove no claim) and the `Patterns` generators. Five of the laws are physics (Boyle, Fick, Bragg, the crystallographic restriction,
Plateau's rules). Checked against Physlib `31a3730` on 10 November 2026: Physlib has none of them,
so LeanBio still states them. Boyle is the nearest miss. Physlib proves `P V = n R T` and notes that
Boyle follows, without proving it, while LeanBio takes `P V` constant as a hypothesis of the
swim-bladder theorem rather than proving it. The search and the per-law result are in
[docs/physlib-overlap.md](docs/physlib-overlap.md). When Physlib ships one of the five, LeanBio
should depend on it instead of restating it.

For related Lean biology projects (FormalGen, LeanGenetics, Viridis Canon, K-Lean, Ptyche), our working paper with Tobias Kuhn, and the broader bibliography, see [fractastical/delphi `FURTHER_READING.md`](https://github.com/fractastical/delphi/blob/main/FURTHER_READING.md).

## License

Apache 2.0, as Mathlib and Physlib. See [LICENSE](LICENSE). Contributions, including AI-assisted
ones, follow [AI-POLICY.md](AI-POLICY.md).
