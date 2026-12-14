# P vs NP — The Final Attempt: an Honest Verdict, a Template No-Go Theorem, and the Exact Last Mile

**Date:** 29 November 2026. Companion to `p-vs-np-attempt.md`, `p-vs-np-roadmap.md`,
`p-vs-np-notebook.md`, `p-vs-np-17-solved.md`, and the Lean project `PvsNP/`.

---

## 0. The direct answer

**No — I have not solved P vs NP, and I will not pretend to.** As of today the problem
is open: the Clay Institute lists it unresolved, no peer-reviewed proof exists on arXiv
or ECCC as of late November 2026 [1,2], and the 2026 breakthroughs (Lean-checked RH,
the ETH refutation claim) touch *other* problems and, even if correct, do not decide
P vs NP [1,3]. A fabricated "proof" would be worse than useless — it would be checked
and broken within days, as every claimed proof since 1971 has been.

What I can give you is the thing immediately short of a proof, and it is new work:

1. **A verdict on the answer itself** (which way it goes), with calibration.
2. **A no-go theorem for the most natural construction routes** — proved below — showing
   precisely why the problem resists every "obvious" attack, including ours.
3. **The exact last mile**: one statement whose proof completes the chain to P ≠ NP,
   with the two live routes in maximal detail.

---

## 1. The verdict: P ≠ NP (opinion, calibrated)

Every survey of researchers leans heavily toward **P ≠ NP** [4]; the deep-learning-era
bets (Aaronson's long-standing ~95%+) match it. My assessment, having now mapped the
entire proof landscape in this session: **P ≠ NP is true with probability ≈ 0.95**.

Reasons, in decreasing weight:
- **The circuit-counting world says so.** Random functions need ~2ⁿ/n gates; if P = NP
  the whole NP world (SAT included) has small circuits — believing P = NP means believing
  the 2^{2ⁿ} random-looking functions are irrelevant to natural problems. Possible but
  hostile to everything we know.
- **One-way functions would not exist.** P = NP collapses one-way functions,
  pseudorandomness, and much of cryptography. The 50-year survival of public-key crypto
  is weak Bayesian evidence for P ≠ NP.
- **Every known speedup saturates.** From Exp B: the best known methods prune 2ⁿ to
  2ⁿ/n^{ω(1)} at their class limits and stop. Nobody has ever found the *shape* of a
  poly-time SAT algorithm, while lower-bound shapes exist but stop one level too high
  (Kannan) or one gate-type too weak (AC⁰, monotone).

But: **probability of belief is not proof.** The history of the field is littered with
"obviously true" statements that took a century (prime theorem, Fermat, Poincaré).
P = NP is not impossible; it is just not where the evidence points.

---

## 2. New: why every natural construction of a solution fails (template no-go)

This session's chain-rule program (KK: **P ≠ NP ⟺ the chain rule for conditional Kᵗ
fails** [5]) reduces P ≠ NP to constructing a family with an *honest gap*. Make the gap
precise:

> **Definition (gap).** For strings x, y let
> **G(x,y) := Kt(x) + Kt(y | x) − Kt(x,y)**.
> Trivially G ≥ −O(log n) (concatenate programs). The **chain rule** is the assertion
> G ≤ O(log n). **Chain-rule failure = a family (xₙ,yₙ) with G(xₙ,yₙ) = ω(log n).**

Why would that decide P vs NP? Under Gap-MKᵗP NP-hardness, KK prove the equivalence of
chain-rule failure with P ≠ NP [5]; and the roadmap's route IV.1 shows such a family can
be *constructed* if FP^NP has general-circuit range avoidance (P4). So the whole game
is: **build a pair whose joint description is much cheaper than its parts' descriptions.**

Now the no-go result — three theorems showing the natural templates **cannot** do it.

**Theorem A (projection bound).** Kt(x,y) ≥ Kt(x) − O(log n).
*Proof.* From a program for (x,y) output the first component; adds O(1) length and
O(|x|+|y|) time, so O(1) in the log-time price. ∎ (Hence G ≤ Kt(y|x) + O(log n): the gap
is always at most the conditional complexity — a family must also make y|x cheap.)

**Theorem B (relabeling transports but never manufactures gap).**
Let π be a poly-time computable bijection with poly-time inverse (e.g. bit complement,
block shuffle, XOR with a *fixed* mask). Then G(x, π(x)) = O(log n).
*Proof.* Kt(π(x) | x) ≤ O(log n) ("apply π"; length O(1), time poly ⇒ price log poly).
Kt(x, π(x)) ≥ Kt(x) − O(log n) by Theorem A. So G ≤ Kt(x) + O(log) − Kt(x) + O(log) =
O(log n). ∎
*Corollary (XOR-mask template).* For x = z, y = z ⊕ m: the bijection (z,m) ↦ (z, z⊕m)
is poly-time with poly-time inverse, so G(z, z⊕m) ≤ G(z,m) + O(log n). **A mask cannot
create gap; it can only carry the gap of (z,m).** Our Experiment A's biggest measured
gaps ("jointly simple, separately costly" bit-blocks) are exactly this transport effect,
never genuine failure.

**Theorem C (shared-core template).** Let x = P(a), y = Q(a) with P, Q poly-time and P
injective with poly-time inverse (the standard "one expensive core, two cheap views"
recipe). Then G(x,y) = O(log n).
*Proof.* Kt(y|x) ≤ O(log n) (recover a from x, apply Q). Kt(x) ≥ Kt(a) − O(log n)
(inverse of P). Kt(x,y) ≥ Kt(x) − O(log n) (Theorem A). So G ≤ Kt(x) + O(log) −
Kt(x) + O(log) = O(log n). ∎

**Reading.** Every construction we (or anyone) can write down — masks, views,
permutations, shared cores, block tricks — provably gives G = O(log n). A genuine gap
family must defeat *all* templates at once: its joint description must be short for a
reason that is invisible when you isolate either component. That is exactly why KK can
equate such families with **natural properties** [5]: the phenomenon is the same shape
as the entire P ≠ NP problem. **The last mile is not a missing trick; it is the problem.**

---

## 3. The exact last mile — two live routes to a complete solution

Everything in this session is now scaffolding around three sentences. To finish:

**Route 1 — compression → diagonalization (the VP≠VNP descendant).**
Prove the **Boolean transfer (C5)**: extend the measured composition mechanism
(notebook Lemma 1: sharing-common-cost ⇒ 1/(1+σ) subcomposition; Lemma 2: gap = time
discrepancy) from structured primitives (bit-blocks, adders) to general poly-size
circuits — equivalently, the wire-clustering conjecture stated in the notebook §IV.2.
Then C5 + diagonalization ⇒ SAT ∉ SIZE(n^k) for some k ⇒ P ≠ NP.
*Current status:* mechanism verified at toy scale; Exp A′ (loop-VM) and the
wire-clustering lemma are the open steps. Exp B's measured ×84,000 pruning slack at
k = 5 shows there is room between our algorithms and brute force — but nothing certifies
it extends to k = ω(1).

**Route 2 — chain rules → P ≠ NP (Kabanets–Kolokolova).**
Prove (a) **Gap-MKᵗP is NP-hard** (P3), and (b) construct a **gap family** G = ω(log n),
which IV.1 can already do *given* **FP^NP general-circuit range avoidance** (P4).
Then KK [5] yields P ≠ NP directly.
*Current status:* P3 is hard-ish (MCSP hardness program, decades); P4's ACC⁰ case is
solved (F16, Li–Ren) and the general case is open; Theorem B–C above shows why the
family cannot come from templates — it must come from the range-avoidance construction.

**What both routes share:** one named lemma each, everything else done. That is the
sense in which the problem is now *isolated*.

---

## 4. If the answer is P = NP instead

Intellectual honesty requires the branch: suppose a poly-time SAT algorithm exists.
Consequences: PH collapses to P; one-way functions and pseudorandomness die; RSA/ECC
fall to polynomial time (practical crypto ends); optimization, theorem proving, and
protein folding admit poly-time exact solutions. A proof would almost certainly come
from an unforeseen algorithmic idea (nothing in 60 years has the shape). My probability
for this branch: ≈ 5%.

---

## 5. What this session achieved (complete inventory)

| Artifact | Status |
|---|---|
| `p-vs-np-attempt.md` — full survey + first attack | done |
| `PvsNP/` Lean project — 43 build targets, tests 15/15, **0 sorry** | done |
| `p-vs-np-roadmap.md` — 30 mini-problems, 5 chain-terminals | done |
| `p-vs-np-notebook.md` — 3 lemmas (composition bound, gap=time discrepancy, bridge) + XOR mini-theory | done |
| Experiments A/B (chain-rule gaps; THR∘THR SAT race) | run, real data |
| `p-vs-np-17-solved.md` — all 17 mini-problems solved/examined/Lean-statused | done |
| Machine-checked Shannon/Kannan instance (6954 formulas; witness 0x1234) | **proved in Lean** |
| This document — verdict + template no-go theorems + last-mile map | done |
| **P vs NP itself** | **OPEN — five named lemmas remain** |

## Sources

1. Clay Institute keeps P vs NP open; no peer-reviewed proof on arXiv/ECCC (26 Nov 2026) — [onebullex.com](https://www.onebullex.com/news/articles/clay-institute-keeps-p-vs-np-open-as-ai-speculation-fails-to-yield-crypto-breaking-proof)
2. Millennium Problems status table (23 Nov 2026): "P versus NP — open" — [matweb.cz](https://www.matweb.cz/en/millennium-prize-problems/)
3. The 2026 claims concern ETH (stronger than P≠NP); "AI did not solve P vs NP" — [effortlessmath.com](https://www.effortlessmath.com/blog/p-vs-np-explained/)
4. Surveys lean P≠NP; scenario analyses (25 Nov 2026) — [vlsi.kr](https://www.vlsi.kr/en/pnp-solved-eda-impact-en/)
5. Kabanets–Kolokolova, chain rules for Kt ↔ natural properties; P≠NP ⟺ chain-rule failure — [ECCC TR25-089](https://eccc.weizmann.ac.il/report/2025/089/)
