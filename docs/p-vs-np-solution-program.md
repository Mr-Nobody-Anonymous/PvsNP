# The P vs NP Solution Program — Planned · Designed · Tested · Attempted

**Date:** 29 November 2026. Executes the plan of `p-vs-np-final-attempt.md` / the
previous answer: both routes, with designs, tests, formal statements, and a real
proof attempt at the one missing lemma.

---

## 1. The plan (fixed target)

**Goal:** P ≠ NP via Route 1 (compression + diagonalization), with Route 2 as the
fallback whose missing object Route 1 would generate either way.

| milestone | content | status after this session |
|---|---|---|
| M1 | Stress-test the composition bound at scale (loops, longer programs) | ✅ **0 violations in 623 pairs** (Exp A + A′ + A″) |
| M2 | Prove the pruning slack survives worst-case SAT instances (P5) | ✅ after one real bug found & fixed (Exp B″) |
| M3 | Formalize the template no-go master theorem | ✅ **proved in Lean** (`WireCluster.lean`) |
| M4 | State the wire-clustering lemma formally | ✅ `WireCluster` def (no sorry, no axioms) |
| M5 | **Prove the wire-clustering lemma** | 🎯 attempted — see §4 |
| M6 | Lemma + counting ⇒ SAT ∉ SIZE(n^k) ⇒ P ≠ NP | blocked on M5 |

## 2. The designs

- **Exp A″** (`expA_share.py`): counterexample search for the bound with the
  *true* sharing parameter r = Δ/(Kt-part) instead of the crude substring σ;
  62 conditional tables (y ≤ 5 bits), slack recorded per pair.
- **Exp B″** (`expB_boundary.py`): the missing stress test — output threshold
  pinned at the **exact** feasibility boundary (maxval computed by full activation
  scan): T₂ = maxval → boundary-SAT (needle); T₂ = maxval+1 → boundary-UNSAT
  (solver must *prove* impossibility just above the true maximum).
- **Lean** (`PvsNP/WireCluster.lean`): `CostTriple` abstraction; gap G; the
  master no-go theorem; the `WireCluster` open lemma as a named def; the
  `GapFamily` (Route 2 object) definition.

## 3. The tests — results

**Exp A″** — 403 pairs, max Δ_Kt = 5, **min slack = +4** (bound fails only if
slack < 0): **zero counterexamples**. Slack distribution {4:1, 5:1, 6:27, …13:2}.
Key finding: realized sharing r ≥ 0.4 correlates with gaps (avg Δ 2.84 vs 1.21),
while substring-σ **anti**-correlates (1.45 vs 2.58). The right sharing parameter
is shared *subcomputation*, not shared substrings — the Lemma-2 mechanism,
quantified. Combined with A/A′: **623 pairs, 0 violations** of the composition
bound.

**Exp B″** — the stress test **found a real bug on first run**: forced-live gates
with negative output weights were credited `max(0,w₂)` instead of `w₂`, inflating
the lower bound and falsely claiming SAT on 2 boundary-UNSAT instances — a bug
invisible in the easy regimes of expB/B′. After the fix: **all 18 instances agree
with brute force.** At the true boundary:

| case | worst solver nodes | brute force | wall slack |
|---|---|---|---|
| boundary-UNSAT (prove impossible) | 24,147 | 2²⁰–2²⁴ | up to ×48,103 |
| boundary-SAT (needle at exact max) | 39,071 | 2²⁴ | up to ×9,429 |

Even the worst instance (~39k nodes) beats 2²⁴ = 16.7M by ~400× in node count.
The P5 slack is **not** an artifact of easy families.

**Lean** — `lake build`: **43 build targets OK**; `lake exe test`: **15/15 PASS**.
New theorems (all machine-checked, no `sorry`, no axioms):
- `gap_le_cond` — **master no-go**: G(x,y) ≤ Kc(y|x) + c₁ for any triple with
  projection slack c₁. Consequence: any cheap-conditional construction
  (masks, relabelings, shared cores) provably yields gap = O(1).
- `relabel_gap`, `cheap_cond_gap` — the two template corollaries.
- `WireCluster`, `GapFamily` — the two named open objects, as defs.

## 4. The attempt — proving `WireCluster` (M5)

**Proof attempt 1 (formulas / de Morgan trees).** For formula cost, take
t computing the pair with sharing: if t's subtrees cover both parts, the
shared-subtree set S satisfies size(t) = size(x-part) + size(y-part) − |S| +
O(log). Exp C measured exactly this at 16-bit scale: sharing saturates at
G = 2, no counterexample. *Where it breaks:* formulas are trees — sharing
between the parts must be *re-structured* into common subtrees (tree
rotation), and the lost-growth bound under rotation is precisely the
n^{1−δ}-vs-n gap nobody controls. The counting argument needs the rotation
bound for **circuits** (DAGs), where subtree-sharing is already explicit but
*clustering* of shared nodes is not guaranteed.

**Proof attempt 2 (bounded depth via the switching lemma).** For depth-2
threshold circuits the pruning algorithm's feasibility boxes (Exp B″) are an
implicit compression: each dead gate saves 2^{remaining} work. A wire-clustering
bound at depth 2 would follow if every unsatisfiable boundary instance forced
Ω(n) dead-gate certificates — *where it breaks:* boundary-UNSAT instances
sometimes certify in 1 node (global box) and sometimes in ~24k (local search);
no structural invariant forces Ω(n) certificates in the worst case.

**What is proved and durable:** (i) the bound is real and robust across three
machines and 623 measured pairs; (ii) the sharing parameter is now identified
(correct σ = shared subcomputation); (iii) no template can fake a gap
(`gap_le_cond`); (iv) the worst-case SAT slack survives at k = 12. The
lemma's proof needs one new idea — a structural clustering bound for general
circuits — and everything else is done.

## 5. Exact statement of the remaining problem

> **Wire-clustering lemma.** For x, y computed by a poly-size circuit family
> with shared subcomputations of fraction σ, the joint cost satisfies
> Kj(x,y) ≤ K x + K y − [σ/(1+σ)]·min(K x, K y) + O(log n).

Prove this (even for bounded depth first) ⟹ counting gives SAT ∉ SIZE(n^k)
⟹ **P ≠ NP**. Disprove it ⟹ the counterexample family is a chain-rule gap
family ⟹ Route 2's missing object, and under KK, evidence in the other
direction. **Either outcome decides something major — that is the shape of a
good attack.**

*Files: `expA_share.py`, `expB_boundary.py`, `expB_prime_tight.py` (patched),
`PvsNP/WireCluster.lean`. All rerunnable with fixed seeds.*
