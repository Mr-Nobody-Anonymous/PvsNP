# Historical disposition — superseded

**Correction:** Items 2, 3, 10, 11 and 12 below overstate what has been
established. In particular the encoding is always satisfiable, no equivalence
to standard P/NP is proved, and the model fix and cross-library bridge are open.
The theorem `P_v_subset_NP_v` concerns only the restricted model. See
[the current review](p-vs-np-model-review.md). This table is retained as history.

Step 5 of the plan was to decide the fate of the items left open after the first
two passes: prove them or mark them as open, clearly. This file is that
disposition. Every line names a Lean constant, so the claim can be checked against
the source.

The rule used throughout: **an item is "done" only if a theorem with a matching
statement exists and `#print axioms` shows only `[propext, Classical.choice,
Quot.sound]`; otherwise it is "open", and the docstring says so at the definition.**

| # | Item | Lean name | Disposition |
|---|---|---|---|
| 1 | The last mile: `SAT ∉ P` | `Missing.LastMile : Prop := ¬ InP SAT` | **OPEN** — stated, nothing proves or refutes it. `lastMile_implies_PneNP` shows it would settle the question. |
| 2 | A construction with a faithful trace | `Reduction.TraceFaithful`, `encode_complete` | **DONE** (construction) — the Cook–Levin formula family encodes every accepting trace. Nothing bounds `T`, which is the conjecture. |
| 3 | `SAT ∈ NP` | `SAT.SAT_in_NP` (cost-model), `Classes2` (machine) | **DONE** — for the cost model in `SAT.lean`; the machine-model form is the `InNP_v` side of `P_v_subset_NP_v`. |
| 4 | Seven mini-problems (circuit lower bounds etc.) | `Obstacles.*` | **OPEN** — stated as named propositions with their separation consequences (`karpLipton_implies_PneNP`, `ppoly_refutes_separation`). Not proved; no known proof exists. |
| 5 | Opaque predicates | `Statements.*` | **OPEN** — the statements are formal, the resolutions are not. |
| 6 | Wire-cluster bound | `WireCluster.WireCluster` | **OPEN** — stated as a `def` (`WireCluster`, plus `WireClusterFrac`); the template no-go (`gap_le_cond`) and "`WireCluster` forces real gap" are proved, the bound itself is not. Docstring in the file already says "the OPEN lemma". |
| 7 | `everything_inP` (cost model vacuity) | `Regression.everything_inP` | **DONE** — proved; it is the reason the cost model cannot state the question. |
| 8 | Certified small-instance measurements | `experiments.py`, parity4 certificate | **DONE** — parity4 = exactly 15 NAND formula gates, majority4 = 7; layer L1–L16 sums to 65,520/65,536. |
| 9 | Parity formula-vs-circuit gap | `FormulaShare.*` | **DONE** — parity has circuit size `O(n)` and formula size `Θ(n²)` (Khrapchenko 1971); the certificate records the small-case numbers. |
| 10 | The lean-dojo / canonical-statement bridge | `Bridge.*`, `docs/p-vs-np-audit-2026-nov-dec.md` | **ANSWERED** — the canonical definitions (`Millennium.lean:92/286`) are machine-grounded, and Cook–Levin against them is already machine-checked (`JoshuaTan42/millennium-cook-levin`, `Pkg.lean:600`). No new bridge to build. |
| 11 | The model fix (Steps 1–3) | `Classes2.InP_v`, `Classes2.InNP_v`, `Classes2.P_v_subset_NP_v` | **DONE** — `P` and `NP` over one machine, `P ⊆ NP` proved via `TM.runFuel_agree_answer`; `PneNP_v` stated and open. `InP_v_lsb` proves the class is **inhabited** by an explicit machine (`lsbMachine`), so the inclusion is not `∅ ⊆ ∅`. |
| 13 | `SAT ∈ NP` in the TM model (Step 3) | `Classes2.SAT_in_NP_TM` | **OPEN** — a named `Prop` (assumed nowhere). Needs an encoding `Nat → BFormula` and a cost accounting for the verifier; the cost-model form `SAT.SAT_in_NP` is proved. |
| 14 | Closure of `P` under `∧` (Step 3) | `Classes2.P_closed_under_and` | **OPEN** — a named `Prop` (assumed nowhere). Needs a machine-composition constructor and a bound for the composed run. |
| 12 | Cook–Levin in the TM model (Step 4) | `Reduction.*` (cost model); external: `JoshuaTan42/millennium-cook-levin` | **DONE ELSEWHERE** — not re-proved here; see `docs/p-vs-np-audit-2026-nov-dec.md`. This repository's `Reduction.lean` is the machine-free construction with zero `sorry`s. |

## What "open" means here, precisely

An open item is not a TODO comment. It is a `Prop` in the development with:

* a docstring that says **open**;
* a theorem showing what it would buy if proved (so the consequence is
  machine-checked even though the proposition is not);
* **no** `axiom` and **no** `sorry` claiming it.

Example (`Missing.lean`):

```lean
def LastMile : Prop := ¬ InP SAT

theorem lastMile_implies_PneNP (h : LastMile) : PneNP := ...
```

The gate enforces the last point: `GateNoSolution` fails the build if any
declaration *proves* `PneNP`/`PeNP` from an axiom, and `GateMain` prints the
census of every declaration that mentions the conjecture. There are currently
**17** such declarations, **0** of which decide it, and **1** documented exception
(`Regression.PeNP_of_costModel`, which is the cost-model collapse).

## The one item that moved

Item 6 (`WireCluster`) is an unfinished *counting* argument: the claim that a wire
cluster forces a large formula. What is proved is the surrounding structure — the
template no-go theorem (`gap_le_cond`: for any triple with a projection bound, the
gap never exceeds the conditional cost plus the projection slack) and the derived
"`WireCluster` forces real gap" theorem. What is not proved is `WireCluster` itself.
It is a `def`, out of `axiom`/`sorry` reach, and the file's docstring already calls
it "the OPEN lemma"; this file just says so in one place too.

Items 13 and 14 are new and **open**: they are the two Step-3 bridge lemmas that
would need a machine compiler (program-text encoding + universal simulation + cost
accounting). They are stated as `Prop`s in `Classes2.lean` and assumed nowhere —
which is the honest way to record work not done.

Item 11 is new (it did not exist before the model fix) and is the only item that
went from "nothing" to "done" in this pass. Item 4's seven mini-problems were
already labelled open; they remain so, and no partial proof of any of them is
claimed here.

## The end state

```
PneNP_v           : stated over TM.Machine, not decided
P_v_subset_NP_v   : proved (this pass)
LastMile          : stated over the cost model, not decided
Gate              : PASS — 17 declarations mention the conjecture, 0 decide it
```

That is the honest state of a formalization of an open problem: the question is
stated over a model where it means what it says, the easy half of the structural
work is machine-checked, and the hard half is labelled.
