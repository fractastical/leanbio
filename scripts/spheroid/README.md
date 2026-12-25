# PhysiCell 3D spheroid replay checker

Checks PhysiCell 3D tumor spheroid replay JSONs (`fixed-replay.json`, `growth-replay.json`, or the
bistable-extended `physicell-spheroid-replay.json` exported from `OPEN-BISTABLE.html` under
*Data and model provenance → Download replay records*) against the LeanBio bioelectric constraints:

- **`RC1`** (`Delphi.PassiveRC.PassiveRCNetwork.envelope_exit_rules_out`): passive RC voltage envelope invariance.
- **`RC2`** (`Delphi.PassiveRC.PassiveRCNetwork.mean_decay_mismatch_rules_out`): topology-invariant spatial mean decay at `tau = C_m / g_leak`.
- **`RC3`** (`Delphi.PassiveRC.PassiveRCNetwork.uncoupled_spread_rules_out`): uncoupled rest invariance (`G_ij = 0`).
- **`BM3`** (`Delphi.BioelectricMemory.GapJunctionNetwork.cut_basin_exit_rules_out`): one-basin cut invariance on `bistable.runs[]` requiring finite strictly ordered equilibria (`lowMv < thresholdMv < highMv`). Passive `--v-thresh` rows lack `V_hyper`/`V_depol` and report `cannot-evaluate` (`scope_in_range: false`).

## Usage

```bash
node scripts/spheroid/check-replay.mjs <replay.json> \
  --tolerance-mv 0.002 \
  --v-thresh -42 --v-thresh -35 \
  --out receipt.json
```

Run tests:

```bash
node --test scripts/spheroid/check-replay.test.mjs
```

## Example receipt

`examples/physicell-spheroid-replay-receipt.json` is generated from the verbatim
`physicell-spheroid-replay.json` exported by `OPEN-BISTABLE.html` (`sha256: 27f3d258cd95792b03b87f87583e261822217775dfcc4511dd838ee790cead4f`)
in `MesmerPrism/anatomical-compiler` (`review/handoffs/20261128-joel/artifacts/physicell-bistable-mode.zip`).
