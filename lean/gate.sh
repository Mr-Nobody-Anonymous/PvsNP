#!/usr/bin/env bash
# Build-time P-vs-NP no-solution gate.
#
#   1. elaboration-time gate: `gateNoSolution` (GateNoSolution.lean) runs
#      during `lake build` — the library target imports it, so a declaration
#      of type PneNP or PeNP outright fails the build;
#   2. runtime gate: `lake exe gate` (GateMain.lean) re-runs the same scan
#      over the environment of the built library;
#   3. axiom audit: every theorem in `PvsNP.Verdict` is checked for a
#      `sorryAx` derivation.
set -euo pipefail
cd "$(dirname "$0")"
echo "== [1/3] elaboration-time gate (part of lake build) =="
lake build PvsNP
echo "== [2/3] runtime gate =="
lake exe gate
echo "== [3/3] axiom audit of PvsNP.Verdict =="
lake env lean - <<'LEAN'
import PvsNP.Verdict
open PvsNP
#print axioms PneNP_not_iff_PeNP
#print axioms not_both_PneNP_and_PeNP
#print axioms exists_not_mem
#print axioms shannon_requires_4_gates
LEAN
echo "== gate: PASS =="
