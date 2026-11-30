# P vs NP: Research Notes, Experiments, and Lean 4 Formalization

> **Scope note:** This repository does not claim a proof of P vs NP, which remains open. It organizes complexity-theory surveys, Python experiments, and a Lean 4.36.0 formalization of complexity classes, concrete NAND formula bounds, barrier statements, and formula-sharing subcomputation bounds.

## Repository layout

- `docs/` : Surveys, 17 mini-problem analyses, roadmaps, and research logs (`p-vs-np-*.md`).
- `experiments/` : Self-contained Python 3 (standard library) scripts for NAND formula search, K^t chain-rule tests, threshold-SAT pruning, and toy range-avoidance checks.
- `lean/` : Lean 4.36.0 (`lake`) formalization (`PvsNP`) and test executable (`TestMain.lean`).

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

See [lean/README.md](lean/README.md) for module-by-module details and build verification notes (`Basic.lean`, `Search.lean`, `Statements.lean`, `WireCluster.lean`, and `FormulaShare.lean` contain static updates awaiting a local `lake build` re-check).
