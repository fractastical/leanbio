#!/usr/bin/env node
// LAW-LINKS.md: for every law in lean/registry/laws/, the link to its node in the public law graph
// (https://delphibio.org/laws/) and what that graph joins to it: the claims it formalizes, the data tests on
// those claims with their verdicts, and the datasets of those tests and of the law's scope taxa.
//
//   node scripts/law-links/build.mjs                regenerate LAW-LINKS.md from the registry and snapshot.json (offline)
//   node scripts/law-links/build.mjs --refresh      fetch the two public files, rewrite snapshot.json, then regenerate
//   node scripts/law-links/build.mjs --check        exit 1 if LAW-LINKS.md differs from what would be written
//   node scripts/law-links/build.mjs --check-links  request every distinct URL in LAW-LINKS.md and check relative links on
//                                                   disk; print each status, write link-check.json, regenerate (the
//                                                   file ends with the URLs that failed); exit 1 if any failed
//
// The join between laws, claims, tests and taxa is not built here. It is built by the Delphi site and published as
// LAW_GRAPH_URL; the runs of a claim's data test and the names of the datasets they used are published only inside
// CLAIM_PAGE_URL (the `const DATA = {...}` line of the page). --refresh copies the fields this file uses from both
// into snapshot.json with the retrieval time, so regeneration and --check need no network and give the same bytes.
// Nothing about a law is typed here: ids, statuses, classes and Lean references come from the law files; claims,
// tests, verdicts, taxa and datasets come from the snapshot. No dependencies beyond Node (18 or later, for fetch).
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, '../..');
const LAWS_DIR = path.join(ROOT, 'lean/registry/laws');
const SNAPSHOT = path.join(HERE, 'snapshot.json');
const LINK_CHECK = path.join(HERE, 'link-check.json');
const OUT = path.join(ROOT, 'LAW-LINKS.md');
const rel = p => path.relative(ROOT, p).split(path.sep).join('/');
const SELF = rel(fileURLToPath(import.meta.url));

const LAW_GRAPH_URL = 'https://delphibio.org/laws/graph.json';
const CLAIM_PAGE_URL = 'https://delphibio.org/claim-graph.html';
// Deep links, as the two pages read them (confirmed in a browser on 2026-12-01): the laws page opens the law named
// by the URL fragment; the claim page opens the claim named by the `claim` query parameter (not by a fragment).
const lawUrl = id => `https://delphibio.org/laws/#${encodeURIComponent(id)}`;
const claimUrl = id => `${CLAIM_PAGE_URL}?claim=${encodeURIComponent(id)}`;

const args = new Set(process.argv.slice(2));
const readJson = p => JSON.parse(fs.readFileSync(p, 'utf8'));
const cmp = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
const sha256 = buf => crypto.createHash('sha256').update(buf).digest('hex');

function loadLaws() {
  return fs.readdirSync(LAWS_DIR).filter(f => f.endsWith('.json')).map(f => readJson(path.join(LAWS_DIR, f)))
    .sort((a, b) => cmp(a.law_id, b.law_id));
}

// ── --refresh: fetch the public files and keep only the fields used ─────────────────────────────────────────────
async function get(url) {
  const res = await fetch(url, { redirect: 'follow' });
  if (!res.ok) throw new Error(`${url}: HTTP ${res.status}`);
  const buf = Buffer.from(await res.arrayBuffer());
  return { buf, last_modified: res.headers.get('last-modified'), bytes: buf.length, sha256: sha256(buf) };
}

async function refresh(laws) {
  const retrieved_at = new Date().toISOString().replace(/\.\d+Z$/, 'Z');
  const g = await get(LAW_GRAPH_URL); // required: without the law graph there is nothing to link to
  const graph = JSON.parse(g.buf.toString('utf8'));
  if (!Array.isArray(graph.laws)) throw new Error(`${LAW_GRAPH_URL}: no "laws" array`);

  const snapLaws = graph.laws.map(l => ({
    law_id: l.law_id, version: l.version ?? null, status: l.status ?? null, label: l.label ?? null,
    claims: (l.claims || []).map(c => ({ id: c.id, label: c.label ?? null, via: c.via ?? null, status: c.status ?? null, proof: c.proof ?? null })),
    tests: (l.tests || []).map(t => ({ claim_id: t.claim_id ?? null, path: t.path ?? null, verdict: t.verdict ?? null, confidence: t.confidence ?? null, data_kind: t.data_kind ?? null })),
    taxa: (l.taxa || []).map(t => t.resolved
      ? { name: t.name, resolved: true, accepted_name: t.accepted_name ?? null, rank: t.rank ?? null, datasets_total: t.datasets_total ?? (t.datasets || []).length,
          datasets: (t.datasets || []).map(d => ({ id: d.id ?? null, label: d.label ?? null, identifier: d.identifier ?? null, doi: d.doi ?? null })) }
      : { name: t.name, resolved: false }),
  })).sort((a, b) => cmp(a.law_id, b.law_id));

  // Claims of interest: those the graph joins to a law, and those a law file in this repository declares.
  const wanted = new Set(snapLaws.flatMap(l => [...l.claims.map(c => c.id), ...l.tests.map(t => t.claim_id).filter(Boolean)]));
  for (const l of laws) for (const cid of l.claims || []) wanted.add(cid);

  // The claim page is optional: if it cannot be fetched or parsed, the snapshot says so and the runs fall back
  // to the one test per claim that the law graph carries, with the dataset names marked as not available.
  const claim_page = { url: CLAIM_PAGE_URL, retrieved_at, available: false };
  const claims = {};
  try {
    const p = await get(CLAIM_PAGE_URL);
    const m = /^const DATA = (\{.*\});?\s*$/m.exec(p.buf.toString('utf8'));
    if (!m) throw new Error('the page has no `const DATA = {...}` line');
    const data = JSON.parse(m[1]);
    if (!Array.isArray(data.claims)) throw new Error('the page data has no "claims" array');
    const byId = new Map(data.claims.map(c => [c.id, c]));
    for (const id of [...wanted].sort(cmp)) {
      const c = byId.get(id);
      if (!c) continue;
      claims[id] = { label: c.label ?? null, runs: (c.dataTests || []).map(t => ({
        path: t.path ?? null, verdict: t.verdict ?? null, confidence: t.confidence ?? null, data_kind: t.dataKind ?? null,
        prereg_status: t.preregStatus ?? null, faithfulness_status: t.faithfulnessStatus ?? null,
        datasets: Array.isArray(t.datasets) ? t.datasets.map(String) : null,
      })) };
    }
    Object.assign(claim_page, { available: true, last_modified: p.last_modified, bytes: p.bytes, sha256: p.sha256, built: data.built ?? null, claims_on_page: data.claims.length });
  } catch (e) {
    claim_page.error = String(e.message || e);
    console.error(`warning: claim page not used (${claim_page.error}); test runs come from the law graph only, without dataset names`);
  }

  const snapshot = {
    about: 'Snapshot of the fields scripts/law-links/build.mjs uses from two public Delphi files. Written by `node scripts/law-links/build.mjs --refresh`; do not edit. `laws` is from the law graph; `claims` (label, data-test runs, dataset names) is from the data embedded in the claim graph page, for the claims the law graph joins to a law or a law file here declares.',
    law_graph: { url: LAW_GRAPH_URL, retrieved_at, last_modified: g.last_modified, bytes: g.bytes, sha256: g.sha256, lawset: graph.lawset ?? null, source_fingerprint: graph.source_fingerprint ?? null, laws: graph.laws.length },
    claim_page,
    laws: snapLaws,
    claims,
  };
  fs.writeFileSync(SNAPSHOT, JSON.stringify(snapshot, null, 1) + '\n');
  console.log(`${rel(SNAPSHOT)}: ${snapLaws.length} laws from ${LAW_GRAPH_URL}; ${Object.keys(claims).length} claims from ${CLAIM_PAGE_URL}${claim_page.available ? '' : ' (not available)'}`);
}

// ── Markdown helpers ────────────────────────────────────────────────────────────────────────────────────────────
const esc = s => String(s ?? '').replace(/\s+/g, ' ').trim().replace(/([\\`*_[\]<>|~$])/g, '\\$1');
const code = s => '`' + String(s).replace(/`/g, "'") + '`';
const href = u => String(u).replace(/ /g, '%20').replace(/\(/g, '%28').replace(/\)/g, '%29');
const isUrl = u => typeof u === 'string' && /^https?:\/\/\S+$/.test(u);
const slug = h => h.toLowerCase().replace(/[^a-z0-9 _-]/g, '').replace(/ /g, '-'); // GitHub's heading anchor
const plural = (n, one, many = one + 's') => `${n} ${n === 1 ? one : many}`;
const runName = p => String(p || '').replace(/^test-data\/claim-tests\//, '').replace(/\/result\.json$/, '');
const tally = xs => { const m = new Map(); for (const x of xs) m.set(x, (m.get(x) || 0) + 1); return [...m].sort((a, b) => cmp(a[0], b[0])).map(([k, n]) => `${n} ${k}`).join(', '); };

// ── the join for one law, from the registry file and the snapshot ───────────────────────────────────────────────
function joinLaw(law, snap) {
  const pub = snap.byId.get(law.law_id) || null;
  // claims: what the law graph joins, then any id the law file declares that the graph does not (yet) join
  const claims = (pub?.claims || []).map(c => ({ ...c, onGraph: true }));
  for (const cid of law.claims || []) if (!claims.some(c => c.id === cid)) claims.push({ id: cid, label: snap.claims[cid]?.label ?? null, via: 'declared', status: null, proof: null, onGraph: false });
  claims.sort((a, b) => cmp(a.id, b.id));
  for (const c of claims) c.onClaimPage = snap.claimPage ? Object.hasOwn(snap.claims, c.id) : null; // null: not known

  // test runs: every run the claim page lists for a linked claim; otherwise the one test the law graph carries
  const graphTests = pub?.tests || [];
  const runs = [];
  const claimIds = [...new Set([...claims.map(c => c.id), ...graphTests.map(t => t.claim_id).filter(Boolean)])].sort(cmp);
  for (const cid of claimIds) {
    const pageRuns = snap.claims[cid]?.runs;
    if (pageRuns) for (const r of pageRuns) runs.push({ claim_id: cid, ...r, onGraph: graphTests.some(t => t.path === r.path) });
    for (const t of graphTests.filter(t => t.claim_id === cid)) if (!runs.some(r => r.path === t.path)) {
      runs.push({ claim_id: cid, path: t.path, verdict: t.verdict, confidence: t.confidence, data_kind: t.data_kind, prereg_status: null, faithfulness_status: null, datasets: null, onGraph: true });
    }
  }
  const testDatasets = [...new Set(runs.flatMap(r => r.datasets || []))];
  const taxa = pub?.taxa || [];
  const taxonDatasets = [...new Map(taxa.flatMap(t => t.datasets || []).map(d => [d.id ?? d.label, d])).values()];
  return { law, pub, claims, runs, testDatasets, taxa, taxonDatasets };
}

// ── render ──────────────────────────────────────────────────────────────────────────────────────────────────────
function render(laws, snapshot) {
  const snap = { byId: new Map(snapshot.laws.map(l => [l.law_id, l])), claims: snapshot.claims || {}, claimPage: !!snapshot.claim_page?.available };
  const joined = laws.map(l => joinLaw(l, snap));
  const localIds = new Set(laws.map(l => l.law_id));
  const publicOnly = snapshot.laws.filter(l => !localIds.has(l.law_id));
  const lawset = fs.existsSync(path.join(ROOT, 'lean/registry/lawsets/current.json')) ? readJson(path.join(ROOT, 'lean/registry/lawsets/current.json')).version : null;
  const n = f => joined.filter(f).length;
  const differs = joined.filter(j => j.pub && (j.pub.version !== j.law.version || j.pub.status !== j.law.status));
  const hasAny = j => j.claims.length || j.runs.length || j.testDatasets.length || j.taxonDatasets.length;
  const counts = {
    laws_in_registry: laws.length,
    on_public_law_graph: n(j => j.pub),
    not_on_public_law_graph: n(j => !j.pub),
    on_graph_with_different_version_or_status: differs.length,
    with_claim: n(j => j.claims.length),
    with_data_test: n(j => j.runs.length),
    with_test_dataset: n(j => j.testDatasets.length),
    with_taxon_dataset: n(j => j.taxonDatasets.length),
    with_any_dataset: n(j => j.testDatasets.length || j.taxonDatasets.length),
    with_none: n(j => !hasAny(j)),
    distinct_claims: new Set(joined.flatMap(j => j.claims.map(c => c.id))).size,
    distinct_test_runs: new Set(joined.flatMap(j => j.runs.map(r => r.path))).size,
    distinct_test_datasets: new Set(joined.flatMap(j => j.testDatasets)).size,
    distinct_taxon_datasets: new Set(joined.flatMap(j => j.taxonDatasets.map(d => d.id ?? d.label))).size,
    public_laws_not_in_registry: publicOnly.length,
  };

  const lg = snapshot.law_graph, cp = snapshot.claim_page;
  const o = [];
  o.push('# Law links: claims, data tests and datasets for each law', '');
  o.push(`<!-- GENERATED FILE, do not edit. Regenerate with: node ${SELF} (add --refresh to re-fetch the sources). -->`, '');
  o.push(`Generated by [${code(SELF)}](${SELF}) from the ${laws.length} law files in [${code('lean/registry/laws/')}](lean/registry/laws)${lawset ? ` (law set ${lawset})` : ''} and from [${code(rel(SNAPSHOT))}](${rel(SNAPSHOT)}), a snapshot of the fields used from two public files:`, '');
  o.push('| source | URL | retrieved (UTC) | build stamp of the source |', '|---|---|---|---|');
  o.push(`| law graph | <${lg.url}> | ${lg.retrieved_at} | law set ${esc(lg.lawset ?? 'not stated')}; source fingerprint ${code(lg.source_fingerprint ?? 'not stated')}; HTTP Last-Modified ${esc(lg.last_modified ?? 'not sent')} |`);
  o.push(`| claim graph page (its embedded data) | <${cp.url}> | ${cp.retrieved_at} | ${cp.available ? `built ${esc(cp.built ?? 'not stated')}; HTTP Last-Modified ${esc(cp.last_modified ?? 'not sent')}` : `not available at retrieval: ${esc(cp.error)}`} |`);
  o.push('');
  o.push('How to read this file:', '');
  o.push('- The join from a law to its claims, data tests and taxa is not built in this repository. It is built by the Delphi site and published at [delphibio.org/laws](https://delphibio.org/laws/); this file repeats it per law, as of the retrieval time above. Each law below links to its node there (the law id is the URL fragment) and each claim links to the [claim graph](https://delphibio.org/claim-graph.html) (the claim id is the `claim` query parameter).');
  o.push('- Status, class, kind, version and the Lean reference are read from the law file in this repository. A status is a registry decision, not a truth value. Where a law has a Lean proof, the proof shows that the statement follows from its named hypotheses, not that organisms satisfy them.');
  o.push('- A claim\'s proof status is the claim graph\'s own field, repeated as it stands: `proved` with the route (`lean` or `literature`), `partial`, `refuted`, or `untested`. There `untested` means that no proof is recorded for the claim; it says nothing about data tests.');
  o.push('- A data test is a test of a claim, not of the law. Its verdict (`supports`, `mixed`, `refutes`, `inconclusive`) is the verdict of that run on that claim. Pre-registration and faithfulness-review status are shown as the claim graph reports them.');
  o.push('- A dataset listed under a law is associated with a claim the law is linked to (a data-test run on that claim used it) or with a taxon in the law\'s scope (a record for that taxon in the Delphi organism inventory, such as a name-resolution or occurrence lookup). It does not mean the dataset confirms the law.');
  o.push('- "Linked via" is the route by which the law graph joined the claim: `declared` (the law file\'s `claims` field names it), `same-id` (the law id is the claim id), `leanbio` (linked by the LeanBio pipeline), `mentioned` (the claim id appears in the law file\'s sources or scope text).');
  o.push('- Empty slots are real gaps and are shown: a law with no claim, no data test or no dataset says so, and a law that is not in the snapshot of the law graph says "not yet on delphibio.org".');
  o.push('- Test result files and the organism inventory are in a repository that is not public, so a test run is named, not linked. Dataset names of test runs are given as the claim graph page gives them, without links; taxon dataset records carry the link or DOI the law graph gives.');
  if (!cp.available) o.push('- The claim graph page could not be read at retrieval time, so only the one test per claim that the law graph carries is listed, and the datasets of test runs are not known.');
  o.push('');

  o.push('## Counts', '');
  o.push('| | laws |', '|---|---|');
  o.push(`| law files in this registry | ${counts.laws_in_registry} |`);
  o.push(`| on the public law graph | ${counts.on_public_law_graph} |`);
  o.push(`| on the public law graph with a different version or status than here | ${counts.on_graph_with_different_version_or_status} |`);
  o.push(`| not yet on delphibio.org | ${counts.not_on_public_law_graph} |`);
  o.push(`| with at least one linked claim | ${counts.with_claim} |`);
  o.push(`| with at least one data-test run on a linked claim | ${counts.with_data_test} |`);
  o.push(`| with at least one dataset named by such a run | ${counts.with_test_dataset} |`);
  o.push(`| with at least one dataset record for a scope taxon | ${counts.with_taxon_dataset} |`);
  o.push(`| with at least one dataset of either kind | ${counts.with_any_dataset} |`);
  o.push(`| with no claim, no data test and no dataset | ${counts.with_none} |`);
  o.push(`| on the public law graph but with no law file here | ${counts.public_laws_not_in_registry} |`);
  o.push('');
  o.push(`Across all laws: ${plural(counts.distinct_claims, 'distinct claim')}, ${plural(counts.distinct_test_runs, 'distinct data-test run')}, ${plural(counts.distinct_test_datasets, 'distinct test dataset name')}, ${plural(counts.distinct_taxon_datasets, 'distinct taxon dataset record')}. By registry status: ${tally(laws.map(l => l.status))}.`, '');

  o.push('## Index', '');
  o.push('| law | status | class | law graph | claims | data-test runs | test datasets | taxon dataset records |', '|---|---|---|---|---|---|---|---|');
  for (const j of joined) {
    const l = j.law, empty = j.pub ? 'none' : 'not known';
    const testDs = j.testDatasets.length || (j.runs.some(r => r.datasets === null) ? 'not known' : j.runs.length ? 'none' : empty);
    o.push(`| [${code(l.law_id)}](#${slug(l.law_id)}) | ${esc(l.status)} | ${esc(l.class)} | ${j.pub ? `[open](${lawUrl(l.law_id)})` : 'not yet on delphibio.org'} | ${j.claims.length || empty} | ${j.runs.length ? `${j.runs.length}: ${tally(j.runs.map(r => r.verdict || 'no verdict'))}` : empty} | ${testDs} | ${j.taxonDatasets.length || empty} |`);
  }
  o.push('');

  o.push('## Laws', '');
  const taken = new Set(['counts', 'index', 'laws', slug('On delphibio.org but not in this registry'), slug('Link check')]);
  for (const j of joined) {
    // the index links to each law's heading by GitHub's anchor rule, so two headings must never share an anchor
    if (taken.has(slug(j.law.law_id))) throw new Error(`heading anchor "${slug(j.law.law_id)}" is used twice (law ${j.law.law_id})`);
    taken.add(slug(j.law.law_id));
    const l = j.law, ref = l.lean_ref || {};
    o.push(`### ${l.law_id}`, '');
    o.push(esc(l.label), '');
    o.push(`- Registry: status ${code(l.status)}, class ${code(l.class)}, kind ${code(l.kind)}, version ${esc(l.version)}; [law file](${rel(path.join(LAWS_DIR, l.law_id + '.json'))})`);
    if (ref.module) {
      const there = fs.existsSync(path.join(ROOT, ref.module));
      const decl = [ref.theorem && code(ref.theorem), ref.structure && `structure ${code(ref.structure)}`].filter(Boolean).join(', ');
      o.push(`- Lean: ${there ? `[${code(ref.module)}](${href(ref.module)})` : `${code(ref.module)} (file not found in this repository)`}${decl ? `, ${decl}` : ''}`);
    } else o.push('- Lean: none; the law file names no Lean module');
    if (!j.pub) {
      o.push(`- Law graph: not yet on delphibio.org (no node with this id in the snapshot retrieved ${lg.retrieved_at})`);
    } else {
      const d = [];
      if (j.pub.version !== l.version) d.push(`version ${esc(j.pub.version)} there, ${esc(l.version)} here`);
      if (j.pub.status !== l.status) d.push(`status ${code(j.pub.status)} there, ${code(l.status)} here`);
      o.push(`- Law graph: <${lawUrl(l.law_id)}>${d.length ? `. The law graph has a different copy of this law: ${d.join('; ')}. The claims, tests and taxa below are those joined to the copy there` : ''}`);
    }

    const off = j.pub ? '' : ' The join is built on delphibio.org and this law is not there yet.';
    if (!j.claims.length) o.push(`- Claims: ${j.pub ? 'none linked' : 'not known.' + off}`);
    else {
      o.push(`- Claims (${j.claims.length}):`);
      for (const c of j.claims) {
        const name = c.onClaimPage === false ? `${code(c.id)} (not in the claim graph page data in the snapshot, so not linked)` : `[${code(c.id)}](${claimUrl(c.id)})`;
        const st = c.status ? ` Proof status of the claim in the claim graph: ${code(c.status)}${c.proof ? ` (${code(c.proof)})` : ''}.` : '';
        o.push(`  - ${name}${c.label ? `: ${esc(c.label)}.` : '.'} Linked via ${code(c.via)}${c.onGraph ? '' : ' in the law file here; the law graph in the snapshot does not join it'}.${st}`);
      }
    }
    if (!j.runs.length) o.push(`- Data tests: ${!j.pub ? 'not known.' + off : j.claims.length ? 'none; no linked claim has a data-test run' : 'none, because no claim is linked'}`);
    else {
      o.push(`- Data tests (${plural(j.runs.length, 'run')} on ${plural(new Set(j.runs.map(r => r.claim_id)).size, 'claim')}):`);
      for (const r of j.runs) {
        const bits = [`verdict ${code(r.verdict ?? 'none')}`];
        if (r.data_kind) bits.push(`data kind ${code(r.data_kind)}`);
        if (r.confidence != null) bits.push(`confidence ${esc(r.confidence)}`);
        if (r.prereg_status) bits.push(`pre-registration ${code(r.prereg_status)}`);
        if (r.faithfulness_status) bits.push(`faithfulness review ${code(r.faithfulness_status)}`);
        o.push(`  - Run ${code(runName(r.path))} on claim ${code(r.claim_id)}: ${bits.join('; ')}.${r.onGraph ? ' This is the run the law graph shows.' : ''}`);
        if (r.datasets === null) o.push('    - Datasets: not known (the snapshot has no dataset list for this run)');
        else if (!r.datasets.length) o.push('    - Datasets: none recorded for this run');
        else { o.push(`    - Datasets (${r.datasets.length}):`); for (const d of r.datasets) o.push(`      - ${esc(d)}`); }
      }
    }
    if (!j.pub) o.push(`- Scope taxa and their dataset records: not known.${off} The law file's scope names: ${(l.scope?.taxa || []).map(code).join(', ') || 'no taxon'}`);
    else if (!j.taxa.length) o.push('- Scope taxa and their dataset records: the law names no taxon');
    else {
      o.push(`- Scope taxa and their dataset records (${plural(j.taxa.length, 'taxon', 'taxa')}):`);
      for (const t of j.taxa) {
        if (!t.resolved) { o.push(`  - ${code(t.name)}: ${t.name === 'any' ? 'applies to any taxon; no taxon dataset records' : 'not in the organism inventory; no dataset records'}`); continue; }
        const ds = t.datasets || [];
        o.push(`  - ${esc(t.accepted_name ?? t.name)}${t.rank ? ` (${esc(t.rank)})` : ''}${t.accepted_name && t.accepted_name.toLowerCase() !== String(t.name).toLowerCase() ? `, written ${code(t.name)} in the law file` : ''}: ${ds.length ? `${plural(t.datasets_total ?? ds.length, 'dataset record')} in the organism inventory${(t.datasets_total ?? ds.length) > ds.length ? `, of which the law graph lists ${ds.length}` : ''}` : 'no dataset records in the organism inventory'}`);
        for (const d of ds) o.push(`    - ${isUrl(d.identifier) ? `[${esc(d.label ?? d.id)}](${href(d.identifier)})` : esc(d.label ?? d.id)}${d.doi ? ` ([doi:${esc(d.doi)}](https://doi.org/${href(d.doi)}))` : ''}`);
      }
    }
    o.push('');
  }

  o.push('## On delphibio.org but not in this registry', '');
  if (!publicOnly.length) o.push(`None: every law in the snapshot of the law graph has a law file here.`, '');
  else {
    o.push(`The law graph snapshot has ${plural(publicOnly.length, 'law')} with no law file in ${code('lean/registry/laws/')}:`, '');
    for (const p of publicOnly) o.push(`- ${code(p.law_id)} (status ${code(p.status)} there): ${esc(p.label)}. <${lawUrl(p.law_id)}>`);
    o.push('');
  }
  return { text: o.join('\n'), counts, differs: differs.map(j => j.law.law_id) };
}

// ── link check ──────────────────────────────────────────────────────────────────────────────────────────────────
// Every link target in the text: http(s) URLs, and relative links and anchors.
function linkTargets(text) {
  const targets = new Set();
  for (const m of text.matchAll(/\]\(([^)\s]+)\)/g)) targets.add(m[1]);
  for (const m of text.matchAll(/<(https?:\/\/[^>\s]+)>/g)) targets.add(m[1]);
  const urls = [...targets].filter(isUrl).sort(cmp);
  // A fragment is not sent to a server, so URLs that differ only by fragment are one request. What the fragment
  // (a law id) or the claim parameter selects is taken from the snapshot; a status cannot confirm it.
  return { urls, requests: [...new Set(urls.map(u => u.split('#')[0]))].sort(cmp), local: [...targets].filter(t => !isUrl(t)).sort(cmp) };
}

// --check-links: request every distinct URL, check relative links on disk, write LINK_CHECK. Returns the failures.
async function checkLinks(text) {
  const { urls, requests, local } = linkTargets(text);
  const headings = new Set(text.split('\n').filter(l => /^#{1,6} /.test(l)).map(l => slug(l.replace(/^#+ /, ''))));
  const missing = local.filter(t => !(t.startsWith('#') ? headings.has(t.slice(1)) : fs.existsSync(path.join(ROOT, decodeURIComponent(t.split('#')[0])))));
  for (const t of missing) console.log(`MISSING  ${t}`);
  console.log(`${local.length} relative links and anchors checked on disk, ${missing.length} missing`);

  const headers = { 'user-agent': 'leanbio-law-links-check (+https://github.com/fractastical/leanbio)' };
  const probe = async url => {
    for (const method of ['HEAD', 'GET']) { // GET only when HEAD is refused or fails
      try {
        const res = await fetch(url, { method, redirect: 'follow', headers, signal: AbortSignal.timeout(45000) });
        if (method === 'GET') await res.body?.cancel();
        if (res.ok || method === 'GET') return { url, status: res.status, method, final_url: res.url.split('#')[0] === url ? null : res.url };
      } catch (e) { if (method === 'GET') return { url, status: null, method, error: String(e.cause?.code || e.message || e) }; }
    }
  };
  const results = [];
  let i = 0;
  await Promise.all(Array.from({ length: 6 }, async () => { while (i < requests.length) { const k = i++; results[k] = await probe(requests[k]); } }));
  const ok = r => r.status >= 200 && r.status < 300;
  for (const r of results) console.log(`${ok(r) ? 'ok      ' : 'FAILED  '} ${r.status ?? r.error} ${r.method} ${r.url}${r.final_url ? ` -> ${r.final_url}` : ''}`);
  const failed = results.filter(r => !ok(r));
  console.log(`${urls.length} distinct URLs (${requests.length} distinct requests once fragments are dropped), ${failed.length} without a 2xx status`);
  fs.writeFileSync(LINK_CHECK, JSON.stringify({
    about: 'Result of `node scripts/law-links/build.mjs --check-links`: one scripted request (HEAD, then GET if HEAD did not return 2xx) per distinct URL in LAW-LINKS.md, fragments dropped. Do not edit.',
    checked_at: new Date().toISOString().replace(/\.\d+Z$/, 'Z'), distinct_urls: urls.length, relative_links: local.length, relative_links_missing: missing, results,
  }, null, 1) + '\n');
  return failed.length + missing.length;
}

// The last recorded link check, as a section of the generated file. Only what the check file says is repeated.
function linkSection(body) {
  const o = ['## Link check', ''];
  const { urls, requests, local } = linkTargets(body);
  const lc = fs.existsSync(LINK_CHECK) ? readJson(LINK_CHECK) : null;
  if (!lc) { o.push(`The ${urls.length} distinct URLs in this file have not been checked. Run ${code(`node ${SELF} --check-links`)}.`); return o.join('\n'); }
  const byUrl = new Map(lc.results.map(r => [r.url, r]));
  const covered = requests.filter(u => byUrl.has(u));
  const ok = r => r.status >= 200 && r.status < 300;
  const failed = covered.map(u => byUrl.get(u)).filter(r => !ok(r));
  o.push(`This file has ${urls.length} distinct URLs, which are ${requests.length} distinct requests once URL fragments are dropped (a fragment, such as the law id in a law graph link, is not sent to a server). ${code(`node ${SELF} --check-links`)} requested ${covered.length === requests.length ? 'each of them' : `${covered.length} of them`} on ${lc.checked_at}: ${covered.length - failed.length} returned a 2xx status and ${failed.length} did not. The ${local.length} relative links and anchors above were checked on disk${lc.relative_links_missing?.length ? `; ${lc.relative_links_missing.length} were missing: ${lc.relative_links_missing.map(code).join(', ')}` : ', none missing'}. Full result: [${code(rel(LINK_CHECK))}](${rel(LINK_CHECK)}).`);
  if (covered.length !== requests.length) o.push('', `${requests.length - covered.length} URLs are newer than the last check and have no recorded status: ${requests.filter(u => !byUrl.has(u)).map(code).join(', ')}.`);
  if (failed.length) {
    o.push('', 'URLs that did not return a 2xx status to the scripted request. A status here is what a script received; some sites refuse scripts and still serve a browser, so each is listed without a judgement:', '');
    o.push('| URL | status | after redirects |', '|---|---|---|');
    for (const r of failed) o.push(`| ${code(r.url)} | ${esc(r.status ?? r.error)} | ${r.final_url ? code(r.final_url) : ''} |`);
  }
  return o.join('\n');
}

// ── main ────────────────────────────────────────────────────────────────────────────────────────────────────────
const laws = loadLaws();
if (args.has('--refresh')) await refresh(laws);
if (!fs.existsSync(SNAPSHOT)) { console.error(`${rel(SNAPSHOT)} is missing: run node ${SELF} --refresh`); process.exit(1); }
const { text: body, counts, differs } = render(laws, readJson(SNAPSHOT));
const failures = args.has('--check-links') ? await checkLinks(body) : 0;
const out = body.replace(/\n+$/, '') + '\n\n' + linkSection(body) + '\n';

if (args.has('--check')) {
  if (!fs.existsSync(OUT) || fs.readFileSync(OUT, 'utf8') !== out) { console.error(`${rel(OUT)} is stale: run node ${SELF}`); process.exit(1); }
  console.log(`${rel(OUT)} is current`);
  process.exit(0);
}
fs.writeFileSync(OUT, out);
console.log(`${rel(OUT)}: ${JSON.stringify({ ...counts, differs })}`);
if (failures) process.exit(1);
