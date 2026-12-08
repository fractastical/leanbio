# Proof of render: one worked test case

An experiment for [#29](https://github.com/fractastical/leanbio/issues/29). It takes one picture, a
logarithmic spiral with Thompson's whorl ratio for the Nautilus, and proves in Lean what each pixel
of the file means. It is not part of the LeanBio library: nothing here is registered as a law, and
the default build does not touch it.

![The rendered spiral](out/nautilus-spiral-256.png)

The method is the one [girving/ray-render](https://github.com/girving/ray-render) uses for the
Mandelbrot set: compute every pixel with conservative interval arithmetic
([girving/interval](https://github.com/girving/interval)) and prove the result brackets a
mathematical definition of the image.

## What is proved

| Theorem | In plain words | File |
|---|---|---|
| `render_correct` | Every pixel of the file is either pure red, or a grey level `v` with the defined picture within `3/512` of `(v + 1/2)/256` at that pixel's sample point. | `ProofOfRender/SpiralCorrect.lean` |
| `approx_pixel`, `pixel_error` | The same statement for a single rational point. | `ProofOfRender/SpiralCorrect.lean` |
| `body_getElem?` | The three bytes of pixel `(i, j)` in the file are the encoding of the level computed for it. | `ProofOfRender/SpiralCorrect.lean` |
| `shade_eq_one_iff`, `shade_le_one` | The defined picture never exceeds `1`, and away from the pole it is `1` exactly on LeanBio's `ThompsonLaws.Spirals.logSpiral 1 k`. | `ProofOfRender/Spiral.lean`, `Shade.lean` |
| `whorlRatio_nautilusK` | The `k` drawn has `whorlRatio k = 3`, so `nautilus_constantAngle` applies to it. | `ProofOfRender/Spiral.lean` |

Every one of these depends only on `propext`, `Classical.choice` and `Quot.sound`
(`AuditCorrect.lean`, `AuditSpiral.lean`). No `native_decide` axiom is reachable from them.

## What is not proved

- **That the file on disk is the value of `ppm`.** The theorems are about the function. The file
  comes from running that function in Lean's interpreter, which the kernel does not check. The
  receipt pins the file by sha256 so anyone can rerun and compare.
- **Anything between sample points.** Each pixel is one rational point at the pixel centre, not an
  average over the pixel. The inner whorls are narrower than a pixel and alias.
- **One theorem joining the two halves.** See finding 3.
- **That a Nautilus follows this curve.** That is Thompson's claim `thompson1917-ch11-10`, which is
  empirical.
- **The PNG.** It is a copy for viewing, written by `receipt.mjs`.

## This run

From `out/nautilus-spiral-256.receipt.json`:

- 256 × 256 pixels of the square `[-3, 3]²`: 65,536 certified grey, 0 red.
- `out/nautilus-spiral-256.ppm`, 196,623 bytes, sha256 `76fd8be0d7a6d0f3ea1419d9406861db5756e8dec81c4ad0f68dbe7c14a709b5`.
- 872 seconds in the interpreter on one laptop, about 13 ms per pixel. Measured once.
- Independent check, not a proof: `receipt.mjs` recomputes all 65,536 pixels in double precision.
  Largest deviation 0.003906 against the bound 0.005859; no violations.
- Mutants (`mutants/check.sh`): the control compiles; a program with five squarings, one with
  `sin` and `cos` exchanged, and one with whorl ratio 2 are each rejected. Rejected means the proof
  no longer goes through.

## Run it

`lake` shares the parent project's packages, as `docbuild/` does, so build LeanBio first.

```sh
lake exe cache get && lake build                # in the repository root
cd proof-of-render
lake build ProofOfRender ProofOfRender.Spiral   # both halves
lake env lean AuditCorrect.lean                 # axioms, pixel half
lake env lean AuditSpiral.lean                  # axioms, LeanBio half
./mutants/check.sh
lake env lean --run Main.lean 256 3 out/nautilus-spiral-256.ppm
node receipt.mjs out/nautilus-spiral-256.ppm --half-width 3
```

`Main.lean 64 3 out/small.ppm` takes about a minute and is enough to see the picture.

## What integrating it showed

1. **`interval` drops in.** It pins the same Mathlib commit as LeanBio (`56a00585`, `v4.35.0`), so
   nothing is downloaded or rebuilt except `interval` itself. The modules needed built in 47 seconds
   here.
2. **`ray-render` cannot be a Lake dependency yet.** It is on Lean `v4.27.0-rc1`. Resolving it moved
   eight shared packages (batteries, aesop and others) to the revisions in its manifest, and its
   `Render/Color.lean` does not compile against our Mathlib. So 101 lines of it, the scalar quantizer,
   are copied into `ProofOfRender/Quantize.lean` with attribution, under the same Apache 2.0 licence.
3. **`interval` and LeanBio cannot be imported together.** `interval` declares a root-level
   `Interval`; `LeanBio.Morphogenesis.Spirals`, like most LeanBio modules, starts with
   `import Mathlib`, which brings in Mathlib's own `Interval`. The proof is therefore in two halves that share `ProofOfRender/Shade.lean`: one half
   imports LeanBio and proves the picture is the spiral, the other imports `interval` and proves the
   pixels are the picture. No single Lean environment holds both.
4. **`native_decide` is not needed for this picture.** `interval` uses it, but not in anything
   reached from square, square root, logarithm, sine, cosine, division or π. The copied quantizer used
   it once; `decide +kernel` closes the same goal. That one tactic is the only change to the copied
   code.
5. **It is slow.** The interpreter is used so that nothing has to be compiled to C and linked. A
   compiled executable was not tried; it would be much faster and would add the Lean compiler and a
   C toolchain to what is trusted.

## Not done

- No CI job. Nothing checks that another machine reproduces the same bytes; `interval` uses integer
  arithmetic only, so it should, but that has not been tested.
- No registry entry, and no claim that this is a law.
- One picture. The phyllotaxis milestone in #29 (levels A to C) is separate and untouched.
