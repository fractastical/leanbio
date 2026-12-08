#!/usr/bin/env bash
# The control must compile; each mutant must fail to compile.
# A mutant failing means the proof no longer goes through, not that its statement was shown false.
# Run from proof-of-render/ after `lake build ProofOfRender`.
set -u
cd "$(dirname "$0")/.."
status=0
if lake env lean mutants/Control.lean >/dev/null 2>&1; then
  echo "ok        Control compiles"
else
  echo "FAIL      Control does not compile"; status=1
fi
for m in FiveSquarings SinCosSwapped WhorlRatioTwo; do
  if lake env lean "mutants/$m.lean" >/dev/null 2>&1; then
    echo "FAIL      $m compiles"; status=1
  else
    echo "rejected  $m"
  fi
done
exit $status
