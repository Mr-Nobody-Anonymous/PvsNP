# P vs NP: Research Notes, Experiments, and Lean 4 Formalization

> **Scope note:** This repository does not claim a proof of P vs NP, which remains open. It organizes complexity-theory surveys, Python experiments, and a Lean 4.36.0 formalization of complexity classes, concrete NAND formula bounds, barrier statements, and formula-sharing subcomputation bounds.

## Repository layout

- `docs/` : Surveys, 17 mini-problem analyses, roadmaps, and research logs (`p-vs-np-*.md`).
- `experiments/` : Self-contained Python 3 (standard library) scripts for NAND formula search, K^t chain-rule tests, threshold-SAT pruning, and toy range-avoidance checks.
- `lean/` : Lean 4.36.0 (`lake`) formalization (`PvsNP`), test executable (`TestMain.lean`),
  and the build-time **no-solution gate** (`GateNoSolution.lean`, `GateMain.lean`).

## Did this solve P vs NP? No — and CI now proves the *absence* of a proof

`PvsNP/Verdict.lean` is the formal answer, and `.github/workflows/ci.yml` enforces it on
every run:

| Step | What it checks | Result (Lean 4.36.0 CI) |
|---|---|---|
| `lake build` | every proof checked by the kernel, no `sorry` | ✅ 43 jobs |
| `lake env lean GateNoSolution.lean` | no declaration in the development *decides* `PneNP`/`PeNP`; prints the census of every statement that mentions them | ✅ PASS, census = 3 honest implications |
| `lake exe gate` | re-scans the library **and** re-parses every source file of `lean/` | ✅ PASS, 0 offenders |
| `lake exe test` | 15 runtime assertions cross-validating `experiments.py` | ✅ 15/15 |
| `python experiments/*.py` | all 9 experiments, `MISMATCH`-checked | ✅ |

The gate's rule (`PvsNP.Gate.isDecisive`): a declaration decides the conjecture iff its
statement is a **closed proof** of `PneNP`/`PeNP` or of its negation. Statements *about*
the conjecture — `SAT_separates → PneNP`, `PneNP ↔ ¬ PeNP`, `PneNP ∨ ¬ PneNP` — are
allowed, and are exactly what the repository contains. If a real proof is ever added,
`lake build` fails until the gate is deleted, which is the honest way to make a claim
falsifiable.

### What, exactly, is missing?

`PvsNP/Missing.lean` names the single unproved proposition:

```lean
def LastMile : Prop := ¬ InP SAT                              -- no poly-time SAT decider

theorem lastMile_implies_PneNP (h : LastMile) : PneNP :=
  ⟨SAT, SAT_in_NP, h⟩
```

Since `SAT ∈ NP` is already proved, the whole distance to the Millennium
Prize is `LastMile`.  Two honest limits on that statement: Cook–Levin
(NP-hardness of SAT) is not formalized here, so the reduction is one-way; and
`InP`/`InNP` are the poly-cost abstraction, not an explicit TM model.

`Verdict.lean` also proves, without `sorry`:

* `PneNP_not_iff_PeNP`, `not_both_PneNP_and_PeNP` — the two worlds are exclusive;
* `exists_not_mem` — the **Shannon counting principle** in general form (fewer than `N`
  candidates miss some value), not just one numeric table;
* `shannon_requires_4_gates` — a concrete instance re-derived by logic from counting
  (some 4-variable function needs ≥ 4 NAND gates), with `#print axioms` showing only
  `propext`, `Classical.choice`, `Quot.sound` (and the documented `native_decide`
  axiom inherited from `Mini.count_allUpTo_3_lt`).

Axiom audit of the verdict theorems, as printed by CI:

```
'PvsNP.PneNP_not_iff_PeNP'      depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.not_both_PneNP_and_PeNP' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.exists_not_mem'          depends on axioms: [propext, Classical.choice, Quot.sound]
```

No axiom mentions `PneNP` or `PeNP`: nothing is assumed about the conjecture.

## Quick start

### Python experiments

All scripts use only the Python standard library:

```bash
python experiments/experiments.py
python experiments/expC_gapfamily.py
python experiments/expD_methods.py
```

Additional stress tests in `experiments/`: `expA_kt_chainrule.py`, `expA_prime_loopvm.py`, `expA_share.py`, `expB_thresh_sat.py`, `expB_prime_tight.py`, and `expB_boundary.py`.

### Lean 4 formalization

Inside `lean/` (requires Lean 4.36.0 per `lean/lean-toolchain`):

```bash
cd lean
lake build
lake exe test
```

See [lean/README.md](lean/README.md) for module-by-module details and trust notes. GitHub Actions CI (`.github/workflows/ci.yml`) runs `lake build` (43 jobs), the no-solution gate (`GateNoSolution.lean` + `lake exe gate`), `lake exe test` (15 assertions), and all 9 Python experiments on Lean 4.36.0. One command runs the Lean side end to end: `lean/gate.sh`.
