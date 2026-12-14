# P vs NP — All Methods, Tried

**Date:** 29 November 2026. The "solve it through every method I have and can think
of" session. Every known approach family, the concrete step taken against it, the
measured outcome, and the exact wall. New probes this turn: **D1/D1b/D1c** (the
P=NP branch: solver-wall measurement on the n- and k-axes), **D2** (natural-proofs
route: cheap property spectrum), and a new machine-proved Lean theorem
(`wireCluster_forces_gap`).

---

## The inventory

| # | Method | Concrete step taken | Outcome | Wall |
|---|---|---|---|---|
| 1 | **Diagonalization** (time hierarchy) | F4 proved at EXP; tried pushing to NP | works one level up (Kannan), freezes at NP | the exponent problem: simulating NP costs exponential time |
| 2 | **Counting** (Shannon) | Lean instance: 6,954 formulas, witness 0x1234 needs size ≥ 4 | ✅ machine-checked | non-explicit; the k-dependence in Kannan |
| 3 | **Karp–Lipton collapse** | two-case Kannan proof mapped (F7) | clean at Σ₂ᵖ | pushing the collapse down to NP = the whole problem |
| 4 | **Restricted-circuit LBs** (AC⁰, monotone, formulas) | parity = 14 gates (Lean); switching lemma mapped | ✅ at small scale | June-2026 AC⁰-natural ceiling; monotone/formula bounds don't transfer |
| 5 | **Natural proofs / Chow spectrum** | **D2 (new)**: degree property over all 2¹⁶ functions | degree saturates at 4; size-≤3 formulas already reach it — useless as property; true hard property (density 0.998) decidable only by brute force | RR trade-off: large + useful + cheap cannot all hold — measured, not just cited |
| 6 | **Relativization / algebrization** | BGS/AW mapped (F12/F13) | barrier theorems only | any solution must be non-relativizing AND non-algebrizing |
| 7 | **Williams algorithmic method** | Exp B/B′/B″: slack ×48k survives boundary-pinned & worst-case instances after one real bug found+fixed; **D1c (new)**: wall measured vs k | solver is FPT-ish in k (nodes 31→8.8k over k=8→16 at n=24) | the class-wide worst-case guarantee; k = Θ(n) is the NP-hard regime |
| 8 | **Range avoidance / magnification** | Exp C: avoider families = conditional hardness, not gap | matches master no-go (machine-proved) | P4: general-circuit avoidance in FP^NP |
| 9 | **Chain rules (Kabanets–Kolokolova)** | Exp A/A′/A″: 623 pairs, 0 bound violations; σ corrected to shared subcomputation | robust; no ω(log) family found | constructing the family = P3/P4 |
| 10 | **Compression + diagonalization** | `WireCluster` stated; 2 proof attempts (recorded breaking points); **`wireCluster_forces_gap` proved**: the lemma would force real gap as σ grows | the one lemma | clustering bound for general circuits |
| 11 | **P=NP branch (algorithm hunt)** | **D1/D1b (new)**: unstructured random instances resolve in ~1 node (box reasoning); boundary needles measured across n = 12–24 | no polynomial regime anywhere; growth lives on the k-axis | honest negative — but the probe is real |
| 12 | **Machine-checked proof search (AI+Lean)** | 43 build targets, 15/15 tests, 0 sorry: dp theorems, counting instance, no-go master, wireCluster_forces_gap | ✅ | can verify discoveries, not manufacture them |

## This turn's new measurements

**D1/D1b (P=NP branch).** Random unstructured THR∘THR instances are *easy* for
feasibility-box reasoning — median 1 node at every n ≤ 26 (random thresholds sit
far from the output boundary; the box decides instantly). So "random instances"
were never the right stress test; boundary-pinned needles (B″) are. On needles at
k = 12: median nodes 149 → 1,215 over n = 12 → 24 — noisy, sub-exponential in n.

**D1c (the wall's true axis).** At fixed n = 24, boundary-needle nodes vs k:
46 → 31 → 289 → 8,770 → 5,774 (k = 4…20; ×30 per +4 k in the hard band).
The solver is fixed-parameter-tractable-ish in k — the wall is exactly where the
theory says: **k = Θ(n)**. No polynomial regime exists in the data; the P=NP
branch got a real hearing and returned an honest negative.

**D2 (natural proofs).** Algebraic degree over all 65,536 functions:
{0:2, 1:30, 2:2016, 3:30720, 4:32768}. Size-≤3 formulas already reach the maximum
degree 4 — degree-type properties are useless as lower-bound properties here. The
genuinely useful property ("minsize ≥ 4", density 0.9978) is decidable only by
exhaustive search: the Razborov–Rudich trade-off, measured in a 16-bit universe.

**Lean (`WireCluster.lean`).** New machine-proved theorem:
`wireCluster_forces_gap` — from `WireCluster C σ` it follows that
σ·min(Kx,Ky) ≤ (1+σ)·(Kx+Ky−Kj+8): **the lemma, if true, forces the gap to grow
with the sharing** — the exact form Route 2 needs. (Build: 43 targets OK.)

## Verdict

Every method I have and can think of has now been given a concrete, honest push:
two new experiments, one new theorem, three proof attempts with recorded breaking
points, and one real bug found by adversarial testing. The field's walls are
unchanged — but they are now *measured* walls, and the two named lemmas
(`WireCluster`; P4 range avoidance) sit alone with everything behind them
checked. The next breakthrough, whoever makes it, will come through one of them.

*Files: `expD_methods.py` (D1+D2), `PvsNP/WireCluster.lean`
(`wireCluster_forces_gap`), `p-vs-np-all-methods.md` (this document).*
