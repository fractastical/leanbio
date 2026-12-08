#!/usr/bin/env node
// Copyright (c) 2026 Joel Dietz. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Writes the receipt for a picture produced by `lake env lean --run Main.lean <n> <w> <out.ppm>`.
//
//   node receipt.mjs out/nautilus-spiral-256.ppm --half-width 3 [--seconds 812]
//
// It records what the file is (sha256, size, pixel counts), which theorems are about it, what
// `#print axioms` says about them, and the exact versions used. It also recomputes every pixel with
// ordinary double-precision floats and compares: that is an independent check of this script's reading
// of the theorem (sample points, row order, error bound), not a proof, and is labelled as such.
// A PNG copy is written beside the PPM for viewing; the PNG is a convenience and is not covered.
import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { deflateSync, crc32 } from 'node:zlib';
import { spawnSync } from 'node:child_process';
import { dirname, join, basename, relative } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const flag = (name) => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : undefined; };
const ppmPath = args.find((a) => a.endsWith('.ppm'));
const halfWidth = Number(flag('--half-width'));
const seconds = flag('--seconds') === undefined ? null : Number(flag('--seconds'));
if (!ppmPath || !Number.isFinite(halfWidth)) {
  console.error('usage: node receipt.mjs <file.ppm> --half-width <w> [--seconds <s>]');
  process.exit(2);
}

const sha256 = (buf) => createHash('sha256').update(buf).digest('hex');
const file = readFileSync(ppmPath);

// ---- parse the P6 header: "P6\n<n> <n>\n255\n" ----
let pos = 0;
const line = () => { const e = file.indexOf(0x0a, pos); const s = file.subarray(pos, e).toString('ascii'); pos = e + 1; return s; };
const magic = line();
const [w, h] = line().split(' ').map(Number);
const maxval = line();
if (magic !== 'P6' || maxval !== '255' || w !== h) throw new Error(`unexpected header: ${magic} ${w} ${h} ${maxval}`);
const n = w;
const body = file.subarray(pos);
if (body.length !== n * n * 3) throw new Error(`body is ${body.length} bytes, expected ${n * n * 3}`);

// ---- recount, and recompute every pixel with doubles ----
const k = Math.log(3) / (2 * Math.PI);
const shade = (x, y) => {
  const r = Math.sqrt(x * x + y * y);
  const t = Math.log(r) / k;
  let s = (1 + (x * Math.cos(t) + y * Math.sin(t)) / r) / 2;
  for (let i = 0; i < 6; i++) s = s * s;
  return s;
};
const bound = 3 / 512;
let red = 0, grey = 0, notGrey = 0, violations = 0, maxDev = 0;
for (let j = 0; j < n; j++) {
  for (let i = 0; i < n; i++) {
    const o = 3 * (j * n + i);
    const [r, g, b] = [body[o], body[o + 1], body[o + 2]];
    if (r === 255 && g === 0 && b === 0) { red++; continue; }
    if (r !== g || g !== b) { notGrey++; continue; }
    grey++;
    const x = halfWidth * (2 * i + 1 - n) / n;
    const y = halfWidth * (n - (2 * j + 1)) / n;
    const dev = Math.abs(shade(x, y) - (r + 0.5) / 256);
    if (dev > maxDev) maxDev = dev;
    if (dev > bound + 1e-9) violations++;
  }
}

// ---- PNG copy for viewing (8-bit RGB, no filtering) ----
const chunk = (type, data) => {
  const head = Buffer.alloc(4); head.writeUInt32BE(data.length);
  const td = Buffer.concat([Buffer.from(type, 'ascii'), data]);
  const tail = Buffer.alloc(4); tail.writeUInt32BE(crc32(td) >>> 0);
  return Buffer.concat([head, td, tail]);
};
const ihdr = Buffer.alloc(13);
ihdr.writeUInt32BE(n, 0); ihdr.writeUInt32BE(n, 4); ihdr[8] = 8; ihdr[9] = 2;
const raw = Buffer.alloc(n * (n * 3 + 1));
for (let j = 0; j < n; j++) body.copy(raw, j * (n * 3 + 1) + 1, j * n * 3, (j + 1) * n * 3);
const png = Buffer.concat([
  Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
  chunk('IHDR', ihdr), chunk('IDAT', deflateSync(raw, { level: 9 })), chunk('IEND', Buffer.alloc(0)),
]);
const pngPath = ppmPath.replace(/\.ppm$/, '.png');
writeFileSync(pngPath, png);

// ---- axiom audits, as printed by Lean ----
const audit = (leanFile) => {
  const r = spawnSync('lake', ['env', 'lean', leanFile], { cwd: here, encoding: 'utf8' });
  const text = (r.stdout + r.stderr).trim();
  const entries = [...text.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)].map((m) => ({
    theorem: m[1],
    axioms: m[2].split(',').map((s) => s.trim()).filter(Boolean),
  }));
  const standard = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  return {
    command: `lake env lean ${leanFile}`,
    exit_code: r.status,
    entries,
    standard_axioms_only: r.status === 0 && entries.length > 0 && entries.every((e) => e.axioms.every((a) => standard.has(a))),
  };
};

const manifest = JSON.parse(readFileSync(join(here, 'lake-manifest.json'), 'utf8'));
const rev = (name) => manifest.packages.find((p) => p.name === name)?.rev ?? null;
const git = (...a) => spawnSync('git', a, { cwd: here, encoding: 'utf8' }).stdout.trim();
const sources = ['ProofOfRender/Shade.lean', 'ProofOfRender/Spiral.lean', 'ProofOfRender/Quantize.lean',
  'ProofOfRender/SpiralRender.lean', 'ProofOfRender/SpiralCorrect.lean', 'Main.lean', 'lakefile.toml', 'lake-manifest.json'];

const receipt = {
  schema: 'leanbio.proof-of-render-receipt/0.1.0',
  generated_at: new Date().toISOString(),
  picture: {
    what: 'Logarithmic spiral r = e^(k*theta) with whorl ratio 3 (Thompson\'s figure for the Nautilus), as a bright band on a dark ground',
    file: relative(here, ppmPath),
    format: 'binary PPM (P6), 8-bit RGB, rows from the top',
    sha256: sha256(file),
    bytes: file.length,
    width: n,
    height: n,
    square: `[-${halfWidth}, ${halfWidth}]^2, one sample at each pixel centre`,
    pixels: n * n,
    certified_grey: grey,
    not_certified_red: red,
    neither_grey_nor_red: notGrey,
  },
  produced_by: {
    command: `lake env lean --run Main.lean ${n} ${halfWidth} ${relative(here, ppmPath)}`,
    executor: 'Lean interpreter (no C compiler, no Float)',
    seconds_measured: seconds,
  },
  claim: {
    statement: 'Each pixel of the file is either pure red, or a grey level v such that the defined picture, shade nautilusK, at the pixel\'s sample point is within 3/512 of (v + 1/2)/256. The defined picture never exceeds 1, and away from the pole it equals 1 exactly on LeanBio\'s logSpiral 1 k, where k has whorl ratio exactly 3.',
    theorems: {
      pixel_half: ['ProofOfRender.Spiral.render_correct', 'ProofOfRender.Spiral.approx_pixel', 'ProofOfRender.Spiral.pixel_error', 'ProofOfRender.Spiral.body_getElem?'],
      leanbio_half: ['ProofOfRender.Spiral.shade_eq_one_iff', 'ProofOfRender.Spiral.shade_le_one', 'ProofOfRender.Spiral.align_eq_one_iff', 'ProofOfRender.Spiral.whorlRatio_nautilusK'],
    },
    not_established: [
      'That this file is the value of ProofOfRender.Spiral.ppm: that rests on running the program, which the kernel does not check.',
      'Anything between sample points: each pixel is one point, not an average over its area.',
      'That a Nautilus shell follows this curve (claim thompson1917-ch11-10 is empirical).',
      'A single theorem joining the two halves: they share the definitions in ProofOfRender.Shade but cannot be imported into one Lean environment.',
      'The PNG copy.',
    ],
  },
  axioms: {
    pixel_half: audit('AuditCorrect.lean'),
    leanbio_half: audit('AuditSpiral.lean'),
  },
  independent_float_check: {
    kind: 'corroboration, not proof: every grey pixel recomputed in double precision by this script',
    pixels_compared: grey,
    bound: '3/512',
    max_abs_deviation: maxDev,
    violations,
  },
  versions: {
    lean_toolchain: readFileSync(join(here, 'lean-toolchain'), 'utf8').trim(),
    mathlib: rev('mathlib'),
    interval: rev('interval'),
    quantize_copied_from: 'girving/ray-render@9979eff532eed6eec997445810894c6d6338fbb5 Render/Color.lean',
    leanbio_commit: git('rev-parse', 'HEAD'),
  },
  sources_sha256: Object.fromEntries(sources.map((p) => [p, sha256(readFileSync(join(here, p)))])),
  png_copy: { file: relative(here, pngPath), sha256: sha256(png), note: 'for viewing only; not covered by the theorems' },
};

const out = ppmPath.replace(/\.ppm$/, '.receipt.json');
writeFileSync(out, JSON.stringify(receipt, null, 2) + '\n');
console.log(`${basename(out)}: ${n}x${n}, ${grey} grey, ${red} red, float check max deviation ${maxDev.toExponential(3)} (bound ${bound.toExponential(3)}), violations ${violations}`);
console.log(`axioms standard only: pixel half ${receipt.axioms.pixel_half.standard_axioms_only}, LeanBio half ${receipt.axioms.leanbio_half.standard_axioms_only}`);
if (violations || notGrey || !receipt.axioms.pixel_half.standard_axioms_only || !receipt.axioms.leanbio_half.standard_axioms_only) process.exit(1);
