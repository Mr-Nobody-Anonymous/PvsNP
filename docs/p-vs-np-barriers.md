# The three barriers, as statements — and why a proof must cross one

Stage 3 of the roadmap is *barriers*.  They are not folklore to be quoted; each
is a theorem with a precise hypothesis, and each rules out a whole family of
proof strategies.  This document states them, says exactly which strategy each
kills, and records what the Lean development does and does not contain.

## 1. Relativization (Baker–Gill–Solovay 1975)

**Statement.** There are oracles `A`, `B` with `P^A = NP^A` and `P^B ≠ NP^B`.

**What it kills.** Any proof of `P ≠ NP` that "uses only" simulation and
diagonalization — these arguments remain valid when every machine is given the
same oracle, so they would prove `P^B ≠ NP^B` *and* `P^A ≠ NP^A`.  Since
`P^A = NP^A`, such an argument cannot exist.  Likewise any proof of `P = NP`
that relativizes would contradict `P^B ≠ NP^B`.

**What must be true of a solution.** It must use a property of computation that
*changes* when an oracle is attached (non-relativizing).  Known examples:
`IP = PSPACE` (Shamir), `MIP* = RE` (Ji–Natarajan–Vidick–Wright), the
arithmetization of `NP ⊆ P/poly ⇒ PH = Σ₂` (Karp–Lipton).

**Lean status.** `PvsNP/TM.lean` fixes a machine model *without* oracles, so the
development currently lives entirely inside a relativizing world.  This is why
`not_all_languages_decided` (a diagonalization) can be proved: diagonalization
is exactly the technique the barrier constrains.  The file's header says so.

## 2. Natural proofs (Razborov–Rudich 1994)

**Statement.** A "natural" property is a property `Φ` of Boolean functions that is
(a) *constructive* — decidable in time polynomial in the truth table, and
(b) *large* — satisfied by a `2^{-O(n)}` fraction of all `n`-bit functions.
If one-way functions exist, no natural property can prove superpolynomial
circuit lower bounds for `NP`.

**What it kills.** The most common plan — "exhibit a statistic that all small
circuits fail but a random function passes" — because any efficiently checkable,
large statistic will also hold for some small circuit if OWFs exist.  Every
known circuit lower bound (parity, AC⁰, monotone, ACC⁰ via Ryan Williams) either
is not natural or is not against general circuits.

**What must be true of a solution.** Either avoid constructivity (non-natural
properties, e.g. the "easy witness" method of Williams), or assume `P = NP`
itself in the meta-argument (the "ironic" route, Williams 2013), or prove that
OWFs do not exist (which is itself a major result).

**Lean status.** Not formalized as an implication (that would need a formal OWF
theory).  What *is* machine-checked is the concrete lower-bound side: exhaustive
`MinSize` over all 256 three-variable functions, `parity3 = 14` gates,
`majority3 = 6` gates, and the histogram matching the Python sweep.  These are
proofs about fixed-size functions, not asymptotic natural properties — the
distinction the barrier is about.

## 3. Algebrization (Aaronson–Wigderson 2008)

**Statement.** There are algebraic oracles `Ã` with `P^A = NP^Ã` but `P^Ã ≠ NP^Ã`
in the algebraic setting; both relativizing and algebrizing proofs are blocked.

**What it kills.** The relativization escape hatch: arithmetization plus oracle
access ("algebrizing" proofs) still cannot separate `P` from `NP`.

**What must be true of a solution.** It must be **non-algebrizing**.  The known
non-algebrizing results are the algebraic-query lower bounds (Aaronson–Wigderson
themselves) and the `MIP* = RE` line; no such technique yet proves a Boolean
circuit lower bound sufficient for `P ≠ NP`.

**Lean status.** Not formalized.  Recorded here as an explicit hole, not a claim.

## Summary table

| Barrier | Blocks | Any known bypass? | Formalized here? |
|---|---|---|---|
| Relativization | simulation + diagonalization | yes: arithmetization, `IP=PSPACE` | partial — machine model *is* relativizing (`TM.lean`) |
| Natural proofs | constructive+large circuit statistics | yes: non-natural / ironic (Williams) | no — but fixed-size lower bounds are checked |
| Algebrization | arithmetization + oracle access | yes: algebraic query lower bounds only | no |

## What this means for the roadmap

The barriers are the reason the roadmap's Stage 3 is a *filter*, not a step.
Any candidate solution must name which of the three it evades and how.  In this
repository that test is applied in
`docs/p-vs-np-solution-landscape.md` (ten public claims, none passes) and,
machine-side, by the gate: no declaration in the development is allowed to
decide `PneNP`/`PeNP` silently, because every current attempt either assumes the
conclusion or relativizes.

The honest position after Stage 3 is exactly the one in `Missing.lean`: the
conjecture is untouched by everything in this repository, and the useful output
is the *precise* list of things a solution must do that this repository does
not do.
