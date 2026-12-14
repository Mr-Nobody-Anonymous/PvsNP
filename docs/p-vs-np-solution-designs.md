# Every design I think could be a solution — and what blocks each one

This is the honest attack surface.  Each entry states the design, the exact step
that would have to be new mathematics, what is machine-checked here, and the
barrier that stands in the way.  Nothing on this list is a solution; the point is
that the list is *complete enough to falsify* — any future claim can be located
on it, and most can be falsified by the barrier column alone.

---

## A. Karp–Lipton route: non-uniform circuits ⊄ NP

**Design.** Prove `NP ⊄ P/poly`. Then `P ≠ NP` follows (`P ⊆ P/poly`). The
standard tool is `NP ⊆ P/poly ⇒ PH = Σ₂`, so it suffices to refute
`PH = Σ₂` by a collapse.

**The missing step.** A circuit lower bound for an explicit `NP` function against
*unrestricted* circuits. Known best: `NEXP ⊄ ACC⁰` (Williams 2011), `PARITY ∉
AC⁰[2]` (Impagliazzo–Matthews–Paturi 2012). Both are far below `P/poly`.

**Checked here.** `Circuits.nodeCount_le_size` (DAG size ≤ formula size),
`sharing_gain` (the two measures differ), and the measured gap at four
variables: parity4 needs **exactly 15** formula gates (`expE_scaleup.py`,
exhaustive over 65,536 functions) but has a **12-node** DAG.

**Barrier.** Natural proofs (Razborov–Rudich): any "constructive + large"
property is unavailable if OWFs exist.

---

## B. Geometry / polytope route

**Design.** Encode the conjecture as a geometric statement (integrality gap of an
LP/SDP relaxation, or an Ehrhart/volume bound) where a mathematical theorem —
separation, duality, or positivity — settles it.

**The missing step.** A relaxation whose integrality gap is `1 + o(1)` on the
*satisfiable* side and `ω(1)` otherwise, with the gap provable in 2D/3D
geometry. Every known LP/SDP relaxation of SAT/circuit-SAT has a gap that is
either unbounded on both sides or collapses to the trivial bound.

**Checked here.** `Statements.lean` holds the polytope-shaped statements as
opaque predicates — deliberately *unproved*, so nothing can be mistaken for a
result. The TiruArt `Pedigree-Polytopes-Lean4` repository, which claims this
route, was audited and is vacuous (`Aₙ := Unit`, conclusion discharged from
6 axioms) — see `docs/p-vs-np-solution-landscape.md`.

**Barrier.** Relativization, unless the geometry uses a non-relativizing
property of computation.

---

## C. Descriptive / logic route

**Design.** Prove a model-theoretic dichotomy: definability in a fragment of
finite model theory coincides with a complexity class, and the class separation
follows from an inexpressibility theorem. Precedent: `Fagin's theorem` (NP =
∃SO) and `Immerman–Vardi` (P = FO[LFP]).

**The missing step.** An inexpressibility result for a fragment that captures
polynomial time exactly. `FO[LFP]` has no known inexpressibility theorem strong
enough, and Courcelle-type "bounded treewidth" tools die on expander graphs.

**Checked here.** `Statements.lean` opaque predicates; `Mini.lean`'s counting
instance gives one concrete finite case. No logic formalization yet.

**Barrier.** Natural proofs, in the "large + constructive" form, because
inexpressibility arguments tend to describe a property of the truth table.

---

## D. Descriptive-complexity-as-calculus ("$\mathsf{K}^t$ chain rule")

**Design.** Show the chain rule for time-bounded Kolmogorov complexity fails for
some family, i.e. the gap `G(x,y) = K(x) + K(y|x) − K(x,y)` is `ω(log)`.

**The missing step.** A family with `G = ω(log)`. This repository **proves the
no-go template**: `WireCluster.gap_le_cond` shows that for any cost triple with a
projection bound, `G ≤ Kc + c₁`, so masks, relabelings and shared cores cannot
manufacture the gap. `expA_kt_chainrule` tests the template empirically.

**Checked here.** `gap_le_cond`, `relabel_gap`, `cheap_cond_gap`,
`wireCluster_forces_gap` — all proved. `WireCluster` itself is a **named open
definition**, so no axiom is smuggled in.

**Barrier.** This route is *designed* to evade natural proofs; its obstacle is
whether the `ω(log)` gap can exist at all, which is what the no-go template
addresses. The open lemma is `WireCluster`.

---

## E. Algebraic / polynomial method

**Design.** Represent the function as a low-degree polynomial over a finite
field and derive a degree lower bound from an algebraic invariant (rank,
determinant, or the Alon–Boppana / Croot–Lev bound).

**The missing step.** A degree bound that implies a *circuit* bound, not merely a
formula or AC⁰ bound. The polynomial method's successes (`PARITY ∉ AC⁰`, the
Razborov–Smolensky bound, the Williams ACC⁰ result) are all against restricted
classes, and the "algebraic degree ↔ circuit size" bridge is exactly where the
argument stops.

**Checked here.** Nothing formalized; `Statements.lean` holds the shape.

**Barrier.** Algebrization (Aaronson–Wigderson): algebraic oracles defeat the
arithmetization trick, so the proof must be non-algebrizing.

---

## F. Diagonalization with a twist (the "last mile" route)

**Design.** Diagonalize against all polynomial-time machines, but use a property
of the diagonal that is not oracle-invariant.

**The missing step.** A diagonalization that survives relativization. This is
known to be impossible for *plain* diagonalization (`P^A = NP^A` for some `A`),
so the twist must change the access model itself.

**Checked here.** `TM.lean` builds the machine model and proves the *positive*
diagonalization: `not_decides_diagonal` — no machine decides the diagonal of a
complete enumeration. That theorem is the template, and it is exactly a
relativizing argument, which is why `Regressions.everything_inP` shows the
cost-model statement is not the same question.

**Barrier.** Relativization, definitively.

---

## G. Interactive-proof / algebraic-geometry (the `IP = PSPACE` route)

**Design.** Use a non-relativizing interactive proof that a given family has no
small circuits, checkable in probabilistic polynomial time — then derandomize.

**The missing step.** A protocol whose soundness error is below `2^{-n}` against
*all* polynomial-size circuit families, plus a derandomization strong enough to
remove the prover. `IP = PSPACE`, `MIP = NEXP`, `MIP* = RE` all relativize
*non*-relativizingly but say nothing about circuit size.

**Checked here.** Nothing formalized; recorded as an open direction.

**Barrier.** Algebrization + the fact that the interactive proof's power comes
from the prover, not from a uniform algorithm.

---

## H. Anti-checker / self-reference

**Design.** Assume `PeNP` and derive a contradiction by building a machine that
contradicts its own polynomial bound (a "Ladner-style" self-reference or a
fixed-point construction on the machine index).

**The missing step.** A self-reference that survives the `P ⊆ NP` asymmetry — the
contradiction usually needs the machine to be *both* the simulated and the
simulating object, which the enumeration's diagonal already rules out
(`TM.not_decides_diagonal` is exactly that impossibility, proved).

**Checked here.** `TM.not_decides_diagonal`, `run_of_satisfying` (the
reduction's decoding).

**Barrier.** Relativization; also Löb-style provability limits.

---

## I. Machine-free reductions (this repository's new contribution)

**Design.** Skip the machine model. Cook–Levin's real content is "a bounded run
is a polynomial-size formula", so build it from any finite-time algorithm.

**Checked here — this one is no longer just a design.** `Reduction.lean`:
- `size_encode_le`: the encoding is `≤ 12·|clauses| + 2` nodes;
- `encode_complete`: **satisfiable, constructively**, for every algorithm;
- `maxVar_encode_ge`: the encoding's variable index **grows with the time bound**;
- `run_of_satisfying`: if `TraceFaithful` holds, a satisfying assignment decodes
  to an actual run.

**The honest limit.** Every bound is in terms of `T`, the running time. Nothing
bounds `T`. This is why a machine-free reduction gets Cook–Levin without getting
anywhere near the conjecture — and stating that as a theorem
(`maxVar_encode_ge`) is a stronger result than claiming the route works.

---

## J. The vacuity fix itself (the one real prerequisite)

**Design.** Replace `InP`/`InNP` over arbitrary functions with classes over
`TM.Machine`. Then `PneNP` becomes a statement about finite objects and the
existing `LastMile` scaffolding starts to mean something.

**Checked here.** `Regression.everything_inP` proves the current model makes
**every** language `InP`; `TM.costModel_is_strictly_wider` proves an explicit
machine model does not. This is the only entry on the list that is *known to be
necessary* rather than merely plausible.

**Barrier.** None — it is an engineering and modelling task, and it is the
honest next step.

---

## Summary

| Design | Machine-checked here | Blocked by |
|---|---|---|
| A Karp–Lipton | DAG bounds, measured gap | natural proofs |
| B polytope | statements only | relativization |
| C descriptive | statements only | natural proofs |
| D K^t chain rule | **no-go template proved** | `WireCluster` open |
| E polynomial method | statements only | algebrization |
| F diagonalization | **diagonal proved** | relativization |
| G interactive proofs | nothing | algebrization |
| H anti-checker | **diagonal impossibility** | relativization |
| I machine-free reduction | **proved (4 theorems)** | no bound on `T` |
| J vacuity fix | **necessity proved** | none — do this next |

Every row either has a machine-checked result or an explicitly named open
obligation. No row claims to solve P vs NP, and the gate
(`GateNoSolution.lean`, `GateMain.lean`) fails the build if a silent claim
appears.
