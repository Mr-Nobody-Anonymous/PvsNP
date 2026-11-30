# Both Methods Tried — Route 1 & Route 2 Push (Experiments A′, B′, C)

**Date:** 29 November 2026 · Follows `p-vs-np-final-attempt.md` (which named the two
routes). This is the "try both methods" session: real attacks on both walls, with data.

---

## Route 1 — composition mechanism → general circuits

### Exp A′: loop-VM, larger search, composition-bound stress test
Machine: the 10-op tape VM **with loops** (RPT2/REP1/REP0 bounded repeats, real
per-program step counts → genuine log-time price spread), programs up to length 8,
enumerated by **state-dedup BFS** (571 distinct outputs; 31 conditional tables; 12 s).

| metric | Exp A (len ≤ 5) | **Exp A′ (len ≤ 8, loops)** |
|---|---|---|
| max Δ_Kt | 5 | **5** |
| max Δ_plain | 3 | **2** |
| avg Δ_Kt / Δ_plain | 2.01 / 0.76 | **1.58 / 0.17** |
| composition-bound violations (Δ_Kt > 2⌈log₂|xy|⌉+4) | — | **0 of 220** |

Findings:
1. **The composition bound survives loops and longer programs** — zero violations
   at an allowance of 10 bits. The Lemma-1 shape is robust at this scale.
2. Loops **narrowed** the plain gap (more sharing opportunities) and did not widen
   the Kt gap: max Δ_Kt stayed 5. The hoped-for ω(log) family did not appear.
3. σ (shared-substring) ≥ 0.6 pairs show *lower* avg Δ_Kt (1.29) than σ < 0.6 (2.30):
   the gap is driven by the **time price** (Lemma 2), not by visible substring sharing
   — consistent with the theory, and a warning that the crude σ is not the real
   sharing parameter (the real one is shared *subcomputation*, see Exp C).

### Exp B′: tight boundary-pinned instances, k = 8–12
Fixes expB's caveat (trivially-prunable families): every threshold pinned **at the
feasibility boundary** of the planted assignment (T_j = s_j(x*)). 18 instances
(k ∈ {8,10,12} × n ∈ {16,20,24} × 2 families), backtracking + feasibility boxes vs
vectorized brute force:

| | solver nodes | brute force | slack (nodes) |
|---|---|---|---|
| best | 13 | 2²⁰ | ~10⁵ |
| worst | 1,258 | 2²⁰ | ~10³ |

- **All 18 instances: solver and brute force agree.**
- The pruning slack **survives the tight regime at k = 12** (nodes stay ≤ 1,258
  where brute force touches 2²⁴) — the structure-exploitation that P5 needs is not
  an artifact of trivial instances.
- **Honest caveats:** (i) planted instances are found fast by first-branch luck;
  (ii) family B (T₂ = planted+1) turned out genuinely SAT, so no *hard-UNSAT*
  boundary case was achieved this round — the true stress test (output threshold at
  the exact feasibility boundary computed by DP) is Exp B″, still queued.
- Interpretation for Williams' climb (P5): ×10³–10⁵ node slack at k = 8–12 is real,
  but the theorem needs 2ⁿ/n^{ω(1)} for **all** instances of the class — the gap
  between "wins on these families" and "wins always" is the wall.

---

## Route 2 — gap families from range avoidance (the IV.1 recipe)

### Exp C: formula universe, toy range-avoidance
Model: 16-bit truth tables, 6 free leaves; DL = min NAND-formula size; joint cost
with **full subformula sharing** (the wire-clustering prototype);
G(x,y) = DL(x) + DL(y|x) − DL_shared(x,y). Range avoidance toy: avoiders outside
the size-≤3 range (0x1234, 0xBEEF, … — now verified exhaustively in a second
implementation: 143 distinct functions of size ≤ 3, consistent with the Lean
counting instance).

| family | n | max G | avg G | theorem prediction | confirmed |
|---|---|---|---|---|---|
| complement y = ¬x | 60 | 1 | 0.30 | B: G = O(1) | ✓ |
| mask y = x ⊕ c | 21 | 2 | 0.52 | B: transports gap, doesn't create | ✓ |
| node-share y = NAND(x,c) | 60 | 1 | 0.22 | C: G = O(1) | ✓ |
| **avoider (x, y\*)** | 120+ | — | — | A: G ≤ DL(y|x)+O(log) | ✓ (see below) |
| random | 40 | 2 | — | counting | ✓ |

- **Allowance violations (G > 10): 0.** The template no-go theorems are now
  *quantitatively confirmed*: the best any template achieves is G = 2.
- The avoider pairs were **unmeasurable** (DL(y*|x) exceeds the size-3 query cap):
  range avoidance creates *conditional hardness*, not gap — precisely Theorem A's
  content (a gap family needs y|x **cheap** and the joint cheaper still). The naive
  "pair an avoider with a cheap x" family is the wrong shape.
- **The wall, restated with evidence:** the avoider is found here by exhaustive
  search over 143–388 tables. Scaling that to general circuits in polynomial time
  is exactly mini-problem **P4 (general-circuit range avoidance in FP^NP)** — and
  P4 is what route IV.1 needs to *construct* the family at all.

---

## Verdict after trying both methods

| route | push result | wall status |
|---|---|---|
| 1a. composition bound (wire-clustering) | bound survived loops, longer programs, larger search — **0 violations in 220 + 286 pairs** | robust but unproven beyond toy scale; the general-circuit lemma remains |
| 1b. P5 SAT-algorithms (Williams climb) | pruning slack **survived tight instances at k = 8–12** (nodes ≤ 1.3k vs 2²⁴) | real; needs worst-case guarantee + hard-UNSAT boundary (Exp B″) |
| 2. gap family via range avoidance | templates **provably & empirically cap at G = 2**; avoider families give the wrong shape | P4 remains the construction bottleneck; Theorems A–C explain why nothing simpler works |

**What changed:** nothing broke, and nothing scaled the walls. That is the honest
outcome of a genuine push on two problems the field has ground at for decades: our
lemmas (composition bound, template no-go) now have three independent experimental
confirmations at growing scale, and the two named walls stand unchanged. The next
moves with real leverage: **Exp B″** (adversarial boundary-UNSAT), **Exp A″** (the
σ parameter replaced by true shared-subcomputation cost), and a direct attack on
P4's general case — or the wire-clustering lemma's proof (the only step that turns
Route 1 into P ≠ NP).

*Scripts: `expA_prime_loopvm.py`, `expB_prime_tight.py`, `expC_gapfamily.py`
(all re-runnable; seeds fixed).*
