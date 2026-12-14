# The five-stage roadmap — executed, with results

This document walks the roadmap stage by stage.  For each stage: what the step
asks for, what was actually built and machine-checked here, and what the honest
outcome is.  It is the written form of the same content; the machine-checked
form lives in `lean/PvsNP/`.

---

## Stage 1 — Foundations: what is P, what is NP?

**Ask.** Fix a model of computation, define `P` and `NP` over *that* model, and
prove the containment `P ⊆ NP`.

**Built.**
- `lean/PvsNP/Classes.lean` — `InP`/`InNP` over sizes, with witnesses.
- `lean/PvsNP/TM.lean` — an explicit one-way-tape machine `TM.Machine`, a real
  step function `runFuel`, halting, a poly-time predicate `PolyTime`, and
  `InP_TM` quantifying over **machines** rather than arbitrary functions.
- `lean/PvsNP/Circuits.lean` — formulas and (new) DAG node counting.

**Proved.** `P_subset_NP` (class containment), `SAT_in_NP`.

**Honest outcome — the stage's most important result.** `Regression.everything_inP`
machine-checks that in the cost-only model **every** language is `InP`, because
`InP` quantifies over all `α → Bool` functions with no computability demand.
Hence `Regression.PeNP_of_costModel` — the model *proves* `P = NP` — and
`TM.costModel_is_strictly_wider` shows an explicit machine model does not (the
diagonal language escapes it).  Conclusion: Stage 1 is only complete once the
model is `TM.lean`'s, not `Classes.lean`'s.  This is now recorded in the gate's
`documentedDecisions` list, with the reason.

---

## Stage 2 — Formalization: Circuit SAT is NP-complete (Cook–Levin)

**Ask.** Define `SAT` (circuits/formulas), show it is in `NP`, and reduce every
`NP` language to it.

**Built.**
- `lean/PvsNP/SAT.lean` — circuit satisfiability over `FT`, decided by
  exhaustive search; `SAT_in_NP` proved.
- `lean/PvsNP/Basic.lean`, `Search.lean` — evaluation and the DP for minimum
  formula size.

**Proved.** `SAT_in_NP`; `SAT_separates_implies_PneNP` (a separation of SAT
from P is a P≠NP proof).

**Open (item #2).** The full reduction "for every `L ∈ NP`, `L ≤p SAT`" is not
formalized: it needs a general-purpose machine-to-circuit compiler, which is the
large engineering piece of Stage 2.  The roadmap step is therefore **half done**:
the easy direction is a theorem, the reduction is a documented hole.

---

## Stage 3 — Barriers: which proof strategies are dead on arrival?

**Ask.** Confront relativization, natural proofs, algebrization.

**Built.** `docs/p-vs-np-barriers.md` — each barrier stated with hypothesis,
what it kills, what a solution must evade, and what this repo contains.

**Honest outcome.** The machine model `TM.lean` is a relativizing model, and its
headline theorem `not_all_languages_decided` is a diagonalization — exactly the
technique relativization constrains.  That is *not* a contradiction (the theorem
is about decidability, not separation), but it shows precisely where the
development sits.  Stage 3's verdict: no current artifact here evades any of the
three barriers, so no current artifact can be a P-vs-NP proof.

---

## Stage 4 — Smaller open problems: build the muscles

**Ask.** Attack problems where a full result is achievable, to gain technique.

**Built.** Seven `[STATEMENT]`-grade mini-problems in `lean/PvsNP/Statements.lean`
(26 opaque predicates, all statements only, no claims of proof), and concrete,
*kernel-checked* results where the numbers are finite:
- `parity3 = 14` NAND gates and `majority3 = 6` gates, exhaustively optimal via
  DP over all 256 three-variable functions (`Search.lean`, `TestMain.lean`);
- the 256-function size histogram `[5,6,12,25,31,54,38,35,19,17,7,4,1,1,1]`,
  cross-validated against the Python sweep;
- `WireCluster`/`GapFamily` parametrized and open (`WireCluster.lean`), with a
  negative result documented in `FormulaShare.lean` (tree sharing alone does not
  give the intended bound);
- **scale-up (item 8)**: `experiments/expE_scaleup.py` re-derives the Lean
  histogram from scratch (exact agreement, 256/256 functions) and then enumerates
  the **four-variable** model exhaustively.  Certified: `majority4 = 7` formula
  gates, `parity4 = 15` formula gates (first appearance in layer 15, layers
  0–15 exhausting 65,520 of 65,536 functions), while an explicit shared wiring for
  parity4 uses only **12 DAG nodes**.  The tree/DAG gap is therefore measurable at
  n = 4, and `Circuits.tree_dag_gap_at_four` records it in Lean.

  Scale reading: the classical asymptotic result is that parity has formula size
  Θ(n²) (Khrapchenko 1971; exact values in Lee, *The formula size of PARITY*) but
  circuit size O(n).  Our n = 3 and n = 4 numbers (7→12 DAG nodes, 14→15 formula
  gates) are the first two data points of that divergence, not a proof of it —
  and a DAG *lower* bound is still exactly what nobody has.

**Honest outcome.** These are genuine finite theorems, not step-stones to an
asymptotic lower bound.  Stage 4 delivers technique and infrastructure, not
progress on the conjecture.

---

## Stage 5 — The long game: what a real solution would require

**Ask.** State precisely what is missing, and what a solution must do.

**Built.**
- `lean/PvsNP/Missing.lean` — `LastMile := ¬ InP SAT`, plus the reduction
  theorems showing what a proof must discharge.
- `docs/p-vs-np-solution-landscape.md` — ten public P-vs-NP claims audited, all
  failing on the same failure modes (assuming the conclusion, vacuous
  definitions, statement equivalence sold as proof).
- The gate (`lean/GateNoSolution.lean`, `lean/GateMain.lean`) — no silent
  decision of the conjecture survives CI; documented exceptions carry reasons.
- `lean/PvsNP/TM.lean` — the explicit machine model the statement needs.

**Honest outcome.** The repository now *states* the problem honestly and
*proves* that its own easiest formulation is vacuous.  It does not solve it, and
no audited public claim does either.  The remaining work is exactly the three
items the audit cannot fake: a machine-to-circuit compiler (item #2), a
complexity-faithful `InP`/`InNP` (item #3 — now scaffolded by `TM.lean`), and a
non-relativizing, non-natural, non-algebrizing lower-bound technique (Stage 3).

---

## Scoreboard

| Stage | Deliverable | Status |
|---|---|---|
| 1 Foundations | classes, machine model, `P ⊆ NP`, SAT ∈ NP | **done + model flaw proved** |
| 2 Formalization | SAT ∈ NP proved; full Cook–Levin reduction | **half — reduction open** |
| 3 Barriers | three barriers documented, placement of the model | **done (analysis)** |
| 4 Smaller problems | 7 statements, finite optimal sizes proved | **done at finite scale** |
| 5 Long game | `LastMile`, landscape audit, gate, machine model | **done as honest statement** |

No stage produces a proof of `P ≠ NP` or `P = NP`, and the gate enforces that no
such proof can be introduced silently.
