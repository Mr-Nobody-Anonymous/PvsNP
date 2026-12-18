# P vs NP: Research Notes, Experiments, and Lean 4 Formalization

> **Scope note:** This repository does not claim a proof of P vs NP, which remains open. It organizes complexity-theory surveys, Python experiments, and a Lean 4.36.0 formalization of complexity classes, concrete NAND formula bounds, barrier statements, and formula-sharing subcomputation bounds.

> **⚠ Central finding (machine-checked, Nov 2026).** The cost-model definitions
> `InP`/`InNP` in `lean/PvsNP/Classes.lean` do **not** express computational
> complexity: nothing requires the decider to be computable, so
> `PvsNP.Regression.everything_inP` proves that **every** language `L` is `InP`,
> and `PeNP_of_costModel` derives `P = NP` inside the model.  The implication is
> unavoidable and is now a theorem, not a warning label: `PneNP` cannot be stated
> over `InP` as currently written.  `lean/PvsNP/TM.lean` supplies the missing
> ingredient in miniature — an explicit step-counted machine, a diagonal language
> that escapes every machine (`not_decides_diagonal`), and
> `costModel_is_strictly_wider` proving the cost model is strictly wider than any
> machine model.  Grounding `InP` on `TM.InP_TM` is the blocking prerequisite for
> anything else in this repository.  See `docs/p-vs-np-roadmap-executed.md`.

## Repository layout

- `docs/` : Surveys, 17 mini-problem analyses, roadmaps, research logs (`p-vs-np-*.md`), and
  [`p-vs-np-solution-landscape.md`](docs/p-vs-np-solution-landscape.md) — every public
  solution claim audited (4 Dec 2026), with the failure mode of each.
- `experiments/` : Self-contained Python 3 (standard library) scripts for NAND formula search, K^t chain-rule tests, threshold-SAT pruning, and toy range-avoidance checks.
- `lean/` : Lean 4.36.0 (`lake`) formalization (`PvsNP`), test executable (`TestMain.lean`),
  and the build-time **no-solution gate** (`GateNoSolution.lean`, `GateMain.lean`).

## Status: P vs NP remains open

The existing Lean classes are **experimental**, not a formalization proved
 equivalent to standard P and NP. In particular, `TM.Machine` has an arbitrary
transition function and a right-only head; its answer is the first tape cell,
which cannot be revisited. Its bounds are in the numeric input value. The
`Machines` certificate encoding has collisions, and `Classes2` places the
certificate beyond the verifier's time bound. Thus `Classes2.P_v_subset_NP_v`
is a theorem about those experimental definitions, not a proof of standard
`P ⊆ NP`. The existing name `model_is_faithful` does **not** prove model
faithfulness: its conclusion only gives a conditional diagonal separation from
the cost model.

A separate prototype under `lean/PvsNP/` (`FiniteMachine`, `Simulator`,
`TapeEquivalence`, `VerifierCompiler`, `Preparation`, `CompilerBound`) now has
the following machine-checked results: an arbitrary-fuel simulator equivalence,
a finite-table verifier compiler whose nine-state prelude is proved correct for
**every** input and certificate (including both empty cases) in exactly
`2 * (input.length + certificate.length) + 3` transitions, a polynomial bound
`preparationFuel x c + (x.length + 2) ^ k ≤ (x.length + c.length + 2) ^ (k + 3)`,
and hence an unconditional `DeciderToVerifier` and `InP ⊆ InNP` **for those
prototype class definitions**. No theorem relates those classes to standard P and
NP, so this is a consistency check on the definitions, not a proof of the
standard inclusion and certainly not a resolution of P vs NP.

The repository's SAT encoding is not a Cook–Levin reduction. The no-solution
gate checks specified declaration shapes and source patterns; it does not certify
that definitions mean the intended mathematical concepts or prove the absence
of all possible proofs. See [the current model audit](docs/p-vs-np-model-review.md)
for concrete counterexamples, verification status and the outstanding work.
Earlier roadmap and audit documents are historical and superseded where they
conflict with that review.

### The five-stage roadmap, executed

`docs/p-vs-np-roadmap-executed.md` walks the roadmap's five stages and records,
per stage, the machine-checked deliverable and the honest outcome.  Headline:
Stage 1 is where the audit turned up the deepest finding — `Regression.everything_inP`
proves that the cost-only model makes **every** language polynomial-time, so
`Classes.lean`'s `InP`/`InNP` cannot state P vs NP; `TM.lean` supplies an explicit
machine model in which the diagonal language escapes (`costModel_is_strictly_wider`).

The three barriers are stated in `docs/p-vs-np-barriers.md`, each with what a
solution must evade.

The missing things, itemized — and tested

[`docs/p-vs-np-solution-landscape.md` §6](docs/p-vs-np-solution-landscape.md) is a full
execution sweep: 64 Lean targets, 3 gates, 24/24 assertions, all 10 experiments (timings
recorded), and a ten-row table of exactly what is missing. Condensed:

| # | Missing | Blocks a solution? |
|---|---|---|
| 1 | `¬ InP SAT` (`Missing.LastMile`) | **YES — this is the open problem** |
| 2 | Cook–Levin (SAT NP-complete) | **OPEN here** — `Reduction.encode` is always satisfiable, not a reduction |
| 3 | Standard machine model | **OPEN** — the experimental right-only model is not shown equivalent to a standard model |
| 4 | 7 of 17 mini-problems are `[STATEMENT]` only | No |
| 5 | 26 `opaque` predicates in `Statements.lean` | No |
| 6 | `WireCluster` / `GapFamily` open | No — a route, not the goal |
| 7 | Circuit model is formula trees only | **DONE** — DAG model in `Circuits.lean`, measured gap 15 vs 12 at n=4 |
| 8 | Experiments are toy-scale (n ≤ 24) | **Extended** — `expE_scaleup.py` certifies parity4 = exactly 15 gates over all 65,536 four-variable functions |
| 9 | Doc drift on job counts | No — fixed |
| 10 | No bridge to lean-dojo's `ClayPVersusNP` | Statement-level (`Bridge.lean`); machine equivalence still absent |

Rows 2–10 are finite work. Row 1 is the Millennium Prize, and no known technique
reaches it (relativization, natural proofs, algebrization).

### Every public claim, audited

[`docs/p-vs-np-solution-landscape.md`](docs/p-vs-np-solution-landscape.md) audits ten public
claims, including the AI-lab repositories. Summary: **none solves P vs NP.**

| Claim | Verdict |
|---|---|
| Anthropic `eth/` (2^o(n) 3-SAT) | refutes ETH, **not** P vs NP |
| Anthropic `vp-vnp/` | VP ≠ VNP, **not** P vs NP |
| lean-dojo `LeanMillenniumPrizeProblems` | the honest target statement; **open** |
| wbnns `monteverde` | statement-level bridge; **decides nothing** |
| `TiruArt/Pedigree-Polytopes-Lean4` (arXiv:2606.03194) | **vacuous**: proved `True`, then proved an `axiom`; `Aₙ := Unit`; no `P_class` exists |
| `AnderCMD/p-neq-np-formal-proof` | proves `n^k < 2^n`; never states the problem |
| `pequalnp.com` (387★) | honest: 106k checked micro-lemmas, P=NP program **0 checked / 3 refuted**, "still unsolved" |

Three defences were added here as a result: `PvsNP.Missing` (the exact last mile), an
**anti-vacuity gate** (`PneNP`/`PeNP` must really use `InP`/`InNP`, so a `:= True` gutting
fails the build), and the decisive-proof gate.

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
