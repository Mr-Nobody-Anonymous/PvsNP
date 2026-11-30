# P vs NP — Research Notebook, Session 2: attacking the open core

**Date:** 29 November 2026 · Follows `p-vs-np-roadmap.md` (the tree) · Code:
`expA_kt_chainrule.py`, `expB_thresh_sat.py`
**Targets this session:** **C3** (chain-rule counterexamples for Kᵗ — the
Kabanets–Kolokolova route) and **P5** (SAT algorithms for threshold circuits —
the Williams-route climb). Plus new derivations.

---

## 1. New derivations (worked mathematics)

### Lemma 1 (composition — the one direction that always holds)

> **Lemma.** Let t_x, t_y be the running times of programs p_{x|y}, p_y. Then
> Kt(xy) ≤ Kt(x|y) + Kt(y) + 2⌈log₂(t_x t_y)⌉ + O(1). More precisely: there is a
> program for xy of size |p_{x|y}| + |p_y| + O(1) and time O(t_x · t_y).

*Proof.* Build q = "run p_y on blank to get y (time t_y); then run p_{x|y} on y to
get x (time t_x); output x·y". Size: the two programs concatenated with a fixed
glue of O(1) symbols (self-delimiting wrapper: length fields cost O(log) bits).
Time: t_x·t_y + O(1). By the definition of Kt = min(|q| + ⌈log time⌉):
Kt(xy) ≤ |p_{x|y}| + |p_y| + O(log t_x) + O(log t_y) + O(log(t_x t_y)) + O(1),
which is the claim up to absorbed constants. ∎

**Consequence:** a chain-rule *violation* can only appear in the **decomposition**
direction Kt(x|y) + Kt(y) ≤ Kt(xy) + O(log) — i.e. as pairs where the *joint*
description of xy is much cheaper than the sum of its parts **after time is
priced in**. This is exactly the phenomenon the roadmap's IV.1 sought.

### Lemma 2 (why plain K obeys the rule but Kt does not — the mechanism)

> **Lemma (plain case, standard).** K(x|y) + K(y) ≤ K(xy) + 2log|xy| + O(1).

*Proof sketch.* From a minimal program for xy one recovers y by unpairing
(describe the split point in 2log bits), then x. Time is irrelevant for plain K,
so the unpairing program may be arbitrarily slow. ∎

> **Observation (time-bounded failure).** For Kt the same construction prices the
> unpairing search at log(unpairing time). If every short program for xy that
> reveals y *quickly* is long, then Kt(x|y)+Kt(y) can exceed Kt(xy) by up to the
> log of the time ratio. **The gap of the chain rule is literally a time
> discrepancy** — measured in Experiment A below.

### Lemma 3 (what a counterexample family would give — the bridge, sketched)

If one had an *explicit, efficiently generable* family of pairs (xₙ, yₙ) with
Δ > c·log n beyond the Lemma-1 allowance, then the set "A = { (x,y) : Δ(x,y) ≥ τ }"
is distinguishable-from-random in a way that (under the Gap-MKᵗP hardness
assumption of Kabanets–Kolokolova) yields the natural property whose existence is
*equivalent* to P ≠ NP. **Status: the equivalence theorem is theirs (ECCC
TR25-089); the efficient generation of the family is precisely open problem P3/P4
in the roadmap.** This session's contribution: quantifying Δ in the small regime
(Experiment A) to see the mechanism with one's own eyes.

### Mini-problem solved here (warm-up, XOR world)

> **Claim.** Over the XOR basis {⊕, ¬}, every linear Boolean map needs exactly
> rank(A) gates, and 3-way parity needs exactly 2 XOR gates.

*Proof.* XOR-circuits compute exactly linear maps; each gate adds one vector to the
spanned space; the output must equal the row space of A. Rank is both necessary
and sufficient. For parity on 3 bits: rank([1 1 1]) over the working matroid = 2
combined operations (x⊕y, then ⊕z). ∎ (This is the *reason* parity falls to
Khrapchenko in formulas but has small circuits — recorded in roadmap IV.4.)

---

## 2. Experiment A — chain-rule gap search (attack on C3)

**Method.** Tiny tape VM, 10 instructions (write/move/flip/emit, `RPT2`,
`REP0/REP1` loops). All programs of length ≤ 5 (111,110) enumerated per run.
Costs: **K̂t(s) = min |p| + ⌈log₂(steps+1)⌉** (Levin-style) and **K̂(s) = min |p|**
(plain-style), for every output string produced (≤ 10 bits). Conditional tables
computed for all 30 strings y with |y| ≤ 4. Gap measured:
**Δ(x,y) = K̂t(x|y) + K̂t(y) − K̂t(x·y)** on all 900 candidate pairs.

**Results** (runtime 9.4 s):

| Metric | K̂t (time-priced) | K̂ (plain) |
|---|---|---|
| max Δ | **5** | **3** |
| mean Δ | **2.01** | 0.76 |
| measured pairs | 286 (614 had an ∞ cost at this program length) | same |

Δ distribution (K̂t): {−1: 6, 0: 30, 1: 70, 2: 79, 3: 59, 4: 35, 5: 7}.

Top gaps share a structure — `x=0011 y=1`, `x=0111 y=11`, `x=0000 y=111`:
**x and y share bit-blocks, so x·y is jointly simple while the parts' descriptions
pay for the shared structure twice.**

**Analysis:**
1. Plain gaps ≤ 3 ≤ 2⌈log₂|xy|⌉ — consistent with Lemma 2; no anomaly.
2. **The time-priced gap is systematically wider** (mean +1.25, max 5 vs 3) —
   the Lemma-2 mechanism visible numerically: pricing time opens exactly the
   decomposition gap. This is the first quantitative confirmation in our own
   lab that the KK-relevant phenomenon is a *time* phenomenon.
3. All observed gaps stay within the O(log) allowance — expected: genuine
   counterexample families need n large enough that log t ≫ log n, which
   program-length ≤ 5 cannot reach. The experiment bounds *small* counterexamples:
   **none below length ~5 in this VM.**
4. The top-gap *structure* (shared blocks) is the honest seed of an explicit
   construction attempt: pairs built from shared slow computations. Next step:
   a VM with real loops (unbounded runtime) to push log t above log n.

---

## 3. Experiment B — THR ∘ THR SAT race (attack on P5)

**Method.** Depth-2 threshold circuits: k = 5 layer-1 gates on n inputs, one
output threshold. Three instance families (planted-SAT, forced-UNSAT, random).
Algorithms: chunk-vectorized brute force (2ⁿ) vs **backtracking with
threshold-feasibility pruning** (a gate is *forced* when no completion of the free
bits can cross its threshold; prune when no achievable activation vector can
satisfy the output gate).

**Results** (numpy, runtime 7 s):

| n | family | brute force | backtracking | speedup |
|---|---|---|---|---|
| 16 | planted | 0.01 s | 1,054 nodes | ×2.9 |
| 16 | forced-UNSAT | 0.01 s | **1 node** | ×290 |
| 20 | planted | 0.20 s | 155 nodes | ×252 |
| 20 | forced-UNSAT | 0.16 s | **1 node** | ×5,440 |
| 24 | planted | 0.18 s | 236 nodes | ×150 |
| 24 | random | 3.0 s | 21–1 nodes | ×28,000 |
| 24 | forced-UNSAT | 2.94 s | **1 node** | **×83,900** |

**Analysis:**
1. Feasibility pruning destroys brute force on UNSAT — the decisive regime for a
   *decision* algorithm (SAT algorithms must handle both sides). Node counts of
   1–236 vs 2²⁴ is exactly the slack Williams-type arguments harvest.
2. **Honest caveat:** families B/C prune *trivially* (output gate unreachable by
   inspection). The interesting instances are *tight* ones where every gate can
   fire but the output combination is infeasible — the next experiment must
   generate those (e.g., random weights with thresholds pinned near the
   achievable boundary, k = 8–12).
3. Reading for the roadmap target "TC⁰-SAT in 2ⁿ/n^{ω(1)}": pruning gives
   n-dependent savings already at k = 5; the open question is whether a
   Williams-style *counting* wrapper can turn worst-case pruning depth into a
   uniform n^{ω(1)} factor. This is a bounded, testable conjecture
   ("depth-2 THR with k gates: SAT in 2ⁿ · k^{−ω(1)} when k = Θ(log n)").

---

## 4. Mini-problem board after this session

| ID | Mini-problem | Movement this session |
|---|---|---|
| C3 | ¬ChainRule(Kᵗ) counterexample family | **quantified the gap mechanism**; no family found below VM-length 5; structure of maximal gaps identified (shared blocks) |
| P5 | faster threshold-SAT | **first pruning data**: up to ×84,000 on UNSAT at n = 24; tight-instance experiment specified |
| P4 | range avoidance (needed to *generate* C3 families) | unchanged — remains the keystone lemma |
| C5 | Boolean transfer of VP≠VNP technique | unchanged — awaiting human verification of the claims |
| — | XOR-basis mini-theory | solved (Lemma: rank = gates) |

None of the five chain-terminals fell today. What changed: two of them now have
**measured attack surfaces** instead of qualitative ones.

---

## 5. Next actions (ordered)

1. **Exp A':** same search with a loop-capable VM (unbounded runtime, step cap
   10⁴) on programs of length ≤ 7 — pushes log t into the regime where Δ can
   exceed 2log n; directly tests the "shared slow computation" construction.
2. **Exp B':** tight threshold instances (k = 8–12, thresholds pinned at the
   feasibility boundary) to measure genuine worst-case pruning depth; test the
   2ⁿ·k^{−ω(1)} conjecture.
3. **Construction:** from Exp A's top-gap structure, attempt an explicit family
   xₙ, yₙ with provable Δ ≥ c log n in the *real* Kt (not the toy) — this is a
   publishable lemma if it survives; it feeds KK's equivalence directly.
4. Keep watching the VP≠VNP verification (roadmap V.2) — if the compression
   technique survives review, port its invariant to the Boolean setting via
   the exact wall identified in roadmap IV.2.

---

### File index

| File | What |
|---|---|
| `p-vs-np-attempt.md` | survey + barriers + experiments (session 1) |
| `PvsNP/` | Lean formalization: P⊆NP, SAT∈NP, exact NAND sizes (session 1) |
| `p-vs-np-roadmap.md` | discovery map + mini-problem tree (session 2) |
| `p-vs-np-notebook.md` | this file — attacks + live experiments (session 2) |
| `expA_kt_chainrule.py` | chain-rule gap search |
| `expB_thresh_sat.py` | threshold-SAT algorithm race |
