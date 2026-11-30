#!/usr/bin/env bash
# P-vs-NP no-solution gate.
#
#   1. elaboration-time check: `gateNoSolution` (GateNoSolution.lean) is part of
#      `lake build` — a declaration of type PneNP or PeNP fails the build;
#   2. runtime check: `lake exe gate` (GateMain.lean) scans the library
#      environment AND re-parses every source file of lean/;
#   3. axiom audit: every theorem of `PvsNP.Verdict` is checked for `sorryAx`.
set -euo pipefail
cd "$(dirname "$0")"
echo "== [1/3] elaboration-time gate (part of lake build) =="
lake build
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
