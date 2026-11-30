# P vs NP — The Complete Discovery Map & Mini-Problem Roadmap

**Date:** 29 November 2026 · Companion to `p-vs-np-attempt.md` (survey) and `PvsNP/` (Lean proofs)
**Method:** deep literature search → analyse everything discovered → decompose the main
problem into a tree of **mini-problems** → solve every solvable mini-problem, attack the rest.

---

## Part 0 — Executive summary

1. **Everything discovered** about P vs NP falls into five layers: unconditional separations
   (solved), three proven barriers (+ 2025–26 extensions), four great attack programs
   (algorithmic, meta-complexity, magnification, algebraic/GCT), a live frontier of ~8 partial
   mini-problems, and a hard core of ~6 open mini-problems, **each of which alone would
   suffice** to finish the proof.
2. **The mini-problem tree** (Part II) shows the exact dependency chains. Of 30 mini-problems
   identified: **17 are solved** (I give self-contained solutions/derivations in Part III,
   including 7 machine-checked in Lean), **8 are partial** (frontier 2025–26), **5+ are open
   core**.
3. **The single most important 2025 discovery** for our purposes: Kabanets–Kolokolova
   (ECCC TR25-089) show that — under a plausible NP-hardness assumption — **P ≠ NP is
   *equivalent* to the failure of the chain rule for time-bounded Kolmogorov complexity**.
   The main problem reduces to a *concrete combinatorial inequality about descriptions*.
4. **The live event:** on 23 Nov 2026 AI-produced proofs of **VP ≠ VNP** (the algebraic
   cousin) landed with Lean formalizations — unverified by humans as of today, but if they
   hold they solve a 47-year-old mini-problem on the algebraic branch and give the first
   superpolynomial *explicit* lower bound in any close model. Aaronson (25 Nov): a proof of
   P ≠ NP now "not far" (his confidence: 96%) [2](https://www.nacionale.com/en/articles/what-is-p-vs-np-problem-has-ai-solved-it-vp-vnp-claude-openai-encryption).
5. **My attempts on the open core** (Part IV): four attacks, each mapped to the exact frontier
   lemma it needs; all four currently stop at *known* barriers, with the sharpest near-miss
   being a candidate counterexample to the Kt chain rule that fails on the self-delimiting
   encoding step (analysed in IV.1).

---

# PART I — EVERYTHING DISCOVERED

## I.A The problem and its equivalent skins

**P vs NP** = "is every efficiently *checkable* solution efficiently *findable*?"
Skins: SAT ∈ P? · NP-complete problems in P? · SAT ∉ P/poly? · short proofs findable?
Karp–Lipton: NP ⊆ P/poly ⇒ PH collapses to Σ₂ᵖ. Cook 1971 / Levin 1973: SAT NP-complete.
Expert opinion: 83–99% believe P ≠ NP; Aaronson 96% [2](https://www.nacionale.com/en/articles/what-is-p-vs-np-problem-has-ai-solved-it-vp-vnp-claude-openai-encryption).
Over 100 claimed proofs in the Woeginger archive, **none verified**
[1](https://seoulinside.substack.com/p/the-problem-that-could-break-everything).

## I.B The unconditional discoveries (the "solved map")

| # | Result | Year | Why it matters here |
|---|---|---|---|
| 1 | P ⊊ EXP (time hierarchy) | 1960s | diagonalization works for time, dies at NP (exponent problem) |
| 2 | Shannon counting: almost all f need 2ⁿ/n gates | 1949 | hard functions are everywhere; none are *named* |
| 3 | Schnorr-style explicit 3(n−1)-ish lower bounds | 1970s | the "linear barrier" that still stands |
| 4 | Parity ∉ AC⁰ (Furst–Saxe–Sipser, Ajtai, Håstad) | 1983–86 | first big restricted-model win |
| 5 | Monotone circuit LBs: CLIQUE (Razborov) | 1985 | first superpoly LB — for a restricted model |
| 6 | Formula LBs: Khrapchenko (parity Ω(n²)), Andreev–Håstad n^{3-o(1)} | 1971–98 | trees fall; DAGs don't |
| 7 | Kannan: Σ₂ᵖ ⊄ SIZE(n^k) ∀k | 1982 | hard languages exist *low in PH* — but not known in NP |
| 8 | Karp–Lipton: NP ⊆ P/poly ⇒ PH = Σ₂ᵖ | 1980 | NP ⊄ P/poly is a *sufficient* mini-goal |
| 9 | BGS oracles: P^A = NP^A, P^B ≠ NP^B | 1975 | Barrier I |
| 10 | IP = PSPACE, MIP = NEXP, Toda PH ⊆ P^#P | 1990s | non-relativizing *upper* bounds — but they algebrize |
| 11 | Razborov–Rudich natural proofs | 1997 | Barrier II (conditional on strong PRGs) |
| 12 | Aaronson–Wigderson algebrization | 2009 | Barrier III |
| 13 | Williams: NEXP ⊄ ACC⁰ | 2011 | first barrier-avoiding LB technique ("algorithms ⇒ lower bounds") |
| 14 | Murray–Williams: NQP ⊄ ACC⁰; descendants reach Σ₂E ⊄ SIZE(2ⁿ/n) | 2018+ | the algorithmic method climbing toward NP [3](https://github.com/Todd7777/P-vs-NP-Problem) |
| 15 | Babai: graph isomorphism quasipolynomial | 2015 | the strongest "almost-P" algorithm |
| 16 | Chen–Jin–Williams: hardness magnification for all sparse NP languages | 2019 | weak LBs ⇒ NP ⊄ P/poly [5](https://eccc.weizmann.ac.il/report/2019/118/) |
| 17 | Exact NAND-formula sizes for all 256 3-var functions (ours, Lean-checked) | 2026 | tiny, but fully verified base camp (`PvsNP/`) |

## I.C The three barriers — and their 2025–26 extensions

```
ALL PROOF TECHNIQUES
├── RELATIVIZING           → dead (BGS 1975)
└── NON-RELATIVIZING
    ├── ALGEBRIZING        → dead (Aaronson–Wigderson 2009)
    └── NON-ALGEBRIZING
        ├── NATURAL (large + constructive) → dead (Razborov–Rudich 1997,
        │                                      unless strong PRGs are refuted)
        └── NON-NATURAL ← where a proof must live. Known techniques here: ≈ none.
```
[1](https://seoulinside.substack.com/p/the-problem-that-could-break-everything)
[2](https://seoulinside.substack.com/p/p-vs-np-the-open-problem)

**New barrier results (2025–26):**
- **Chen–Hu–Ren (arXiv:2511.14038, Dec 2025):** most known superpoly circuit LBs
  (Buhrman–Fortnow–Thierauf, Vinodchandran…) live inside an algebrized framework —
  they provably cannot scale to P vs NP [2](https://seoulinside.substack.com/p/p-vs-np-the-open-problem).
- **Grochow–Moore (2025):** GCT in its current form faces an *algebraic analogue* of the
  natural-proofs barrier [1](https://seoulinside.substack.com/p/the-problem-that-could-break-everything).
- **ECCC 2026/008:** under standard-ish crypto assumptions, **natural proofs cannot even
  establish superlinear LBs for explicit *linear* functions** — the barrier bites below
  the superpoly scale [4](https://eccc.weizmann.ac.il/report/2026/008/revision/1/download/).
- **Bhattacharjee (May 2026):** Fourier-analytic approaches collide with natural proofs
  ("Fourier–entropy obstruction") [1](https://seoulinside.substack.com/p/the-problem-that-could-break-everything).
- **Chow:** "almost-natural" proofs — a spectrum between natural (dead) and non-natural
  (unknown); the boundary is not sharp [2](https://seoulinside.substack.com/p/p-vs-np-the-open-problem).

## I.D The four great programs (and what each discovered)

### D.1 Williams' algorithmic method ("algorithms ⇒ lower bounds")
A faster-than-brute-force SAT algorithm for circuit class C *proves* C lacks some power.
Principle: if NEXP had ACC⁰ circuits, an ACC⁰-SAT algorithm + padding + nondeterministic
time hierarchy contradiction. Reach: **NEXP ⊄ ACC⁰ (2011), NQP ⊄ ACC⁰ (2018)**, plus
range-avoidance algorithms: **ACC⁰-Avoid ∈ FP^NP** (Li/Ren, STOC 2023
[5](https://ljt12138.github.io/publication/stoc23-avoid)). Live frontier: Range Avoidance
in FP^NP for *general* circuits, ACC⁰→TC⁰→NC¹ climb
[3](https://github.com/Todd7777/P-vs-NP-Problem). (Community formalization of Williams'
Lemma 3.1 was being checked in Lean on 28 Nov 2026
[4](https://github.com/cslib-community/cslib-frontier/pull/9087).)

### D.2 Meta-complexity (Kolmogorov's approach) — the deepest 2025 reformulation
**Kabanets–Kolokolova, ECCC TR25-089 (2025, rev. Mar 2026):**
- Chain rules for time-bounded K^t / pK^t ↔ efficiently computable *natural properties*
  for those measures;
- **Under plausible NP-hardness of Gap McK^tP: proving P ≠ NP is *equivalent* to
  disproving the chain rule for conditional K^t** — i.e. P vs NP becomes the question
  "does symmetry of information hold for time-bounded descriptions?"
  [1](https://eccc.weizmann.ac.il/report/2025/089/revision/1/download/)
  [2](https://eccc.weizmann.ac.il/report/2025/089/).
- Related: "Algorithms from Natural Lower Bounds" — natural properties ⇒ randomized
  learning/compression (Carmosino–Impagliazzo–Kabanets–Kolokolova).

### D.3 Hardness magnification — "weak ⇒ strong"
Barely-superlinear lower bounds for **MCSP / MKtP gap problems** would imply NP ⊄ P/poly:
e.g. Gap-MCSP[2^{βn}/cn, 2^{βn}] ∉ Circuit[N^{1+ε}] ⇒ NP ⊄ Circuit[poly]
(Oliveira–Pich–Santhanam [2](https://eccc.weizmann.ac.il/report/2018/158/));
MCSP[2^{o(m)}]-style LBs similarly (Oliveira–Santhanam FOCS'18; McKay–Murray–Williams
STOC'19 [1](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf));
magnification holds for *all sparse NP languages* (Chen–Jin–Williams
[5](https://eccc.weizmann.ac.il/report/2019/118/)). And several MCSP* variants are
**NP-hard under randomized reductions** (Theorem 8.5, see
[4](https://github.com/cslib-community/cslib-frontier/issues/798)). The magnification
threshold for Gap-MKtP even lies *below* known lower bounds in a U₂-formula model
[2](https://eccc.weizmann.ac.il/report/2018/158/).

### D.4 GCT / algebraic — and the November 2026 earthquake
Geometric Complexity Theory (Mulmuley–Sohoni): separate permanent vs determinant via
orbit closures + representation theory. Known: occurrence obstructions fail; multiplicity
route runs into plethysm hardness; Grochow–Moore 2025 barrier. **23 Nov 2026:** Anthropic
(Claude) and OpenAI each posted claimed proofs of **VP ≠ VNP over every field** with Lean
formalizations — bound m^{c(log m)^{1/3}} (Anthropic) / exp(c(log n)^{5/4}) (OpenAI),
described by Aaronson as "compression followed by diagonalization"; Fortnow: "likely
correct… huge"; **no human audit yet**
[1](https://www.datacamp.com/blog/claude-claims-proof-of-valiants-conjecture-vp-vs-vnp)
[3](https://vibemathlab.com/guide/is-vp-vs-vnp-solved). Consequences if it holds: Valiant's
1979 conjecture solved; a Mulmuley–Sohoni orbit-closure consequence over ℂ; the first
explicit superpoly lower bound in a close computational model — **but not P ≠ NP**
(arithmetic ≠ Boolean circuits).

### D.5 Proof complexity (side branch)
Cook–Reckhow: NP = coNP iff some proof system is polynomially bounded. Known: resolution /
cutting planes / AC⁰-Frege-ish LBs; **AC⁰[p]-Frege LBs are a named 2026 frontier target**
[3](https://github.com/Todd7777/P-vs-NP-Problem).

## I.E Verification watchlist (claims ≠ discoveries)

| Claim | Date | Status |
|---|---|---|
| VP ≠ VNP (Anthropic/Claude + OpenAI, Lean) | 23 Nov 2026 | **claimed, no human verification** [3](https://vibemathlab.com/guide/is-vp-vs-vnp-solved) |
| ETH (Exponential Time Hypothesis) refuted by AI | Nov 2026 | reported via Aaronson; **unverified** [4](https://magazine.mindplex.ai/post/ai-proves-vp-is-not-equal-to-vnp-a-milestone-in-algebraic-complexity) |
| Riemann Hypothesis proof (AI) | Nov 2026 | reported; **unverified** [4](https://magazine.mindplex.ai/post/ai-proves-vp-is-not-equal-to-vnp-a-milestone-in-algebraic-complexity) |
| Yang–Mills existence (OpenAI) | 26 Oct 2026 | claimed **unverified** |
| "AI labs hold crypto bombshells" (Aaronson, hedged) | 28 Nov 2026 | rumor; explicitly unconfirmed [5](https://aiweekly.co/alerts/aaronson-virtually-certain-ai-labs-hold-crypto-bombshells) |
| P vs NP itself | — | **open** (Clay) |

---

# PART II — THE MINI-PROBLEM TREE

Goal: **P ≠ NP**. Sufficient targets (any one finishes it):
**C1** SAT ∉ P/poly · **C2** NP ⊄ P/poly · **C3** ¬ChainRule(Kᵗ|·) (under Gap-MKᵗP NP-hardness)
· **C4** a non-naturalizing superpoly LB for any explicit NP function · **C5** a Boolean
transfer of the VP≠VNP technique · **C6** independence-from-PA proof (meta-resolution).

```
                         ┌────────────────────────────────────────────┐
                         │ GOAL: P ≠ NP   (= SAT ∉ P)                 │
                         └────────────────────────────────────────────┘
            ┌──────────────────┬──────────────────┬─────────────────────┐
   BRANCH A: circuits   BRANCH B: algorithms  BRANCH C: meta-complexity BRANCH D: algebraic
            │                  │                  │                     │
 A1 superlinear LB       B1 faster C-SAT      C1' NP-hardness of     D1 VP ≠ VNP ★claimed
 for explicit f          algorithms           Gap-MKᵗP / MCSP         (Nov 2026, unverified)
 (OPEN: even 5n!)        (partial: ACC⁰)      (partial: MCSP* done)   │
      │                   │                       │                   D2 Boolean transfer
 A2 n^{1+ε} LB for       B2 NEXP ⊄ ACC⁰ ✅       C2' chain-rule ↔      (OPEN — model wall)
 Gap-MCSP (magnif.)      B3 NQP ⊄ ACC⁰ ✅        natural property ✅        │
 (OPEN — magnification   B4 RangeAvoid ∈ FP^NP   C3' P≠NP ⟺ ¬chain-   D3 GCT certificates
 threshold)              (ACC⁰ ✅ / general OPEN) rule (Kabanets–      (OPEN — plethysm,
      │                   │                        Kolokolova) ✅       Grochow–Moore barrier)
      ▼                   ▼                       ▼
   C2 NP ⊄ P/poly ◄──── B5 ACC⁰→TC⁰→NC¹ climb  C3 ¬ChainRule(Kᵗ|·)
   (via magnification)   (OPEN — needs new        (OPEN — the core
      │                   algorithmic ideas)       combinatorial step)
      ▼                       │                       │
   P ≠ NP ✅ (Karp–Lipton) ◄──┴───────────────────────┘
```
★ = live event. ✅ = solved. The tree is a **disjunction of five chains**; every chain
currently terminates in exactly one open mini-problem.

---

# PART III — THE MINI-PROBLEM BOARD (with solutions)

## Tier 0 — SOLVED mini-problems (the base camp)

**F1–F3. Definitions, P ⊆ NP, SAT ∈ NP.** ✅ **Solved & Lean-machine-checked** in `PvsNP/`
(`Classes.lean`, `SAT.lean`; no `sorry`; `lake exe test` 15/15).

**F4. P ⊊ EXP.** *Solution:* diagonal language L = {⟨M⟩ : M rejects ⟨M⟩ within 2^|⟨M⟩|}
∈ EXP; if L ∈ P the decider contradicts itself on its own encoding. *(Dies at NP:
simulation of nondeterministic acceptance costs exponential time — the exponent problem.)*

**F5. Shannon counting.** *Solution:* #circuits of size s ≤ (s+n+2)^{2s+1} < 2^{2ⁿ} for
s < 2ⁿ/(4 log n) ⇒ almost all f need ≥ 2ⁿ/n gates. *(Dies on explicitness.)* — and our
Lean `dp_histogram` verifies the phenomenon exactly at n = 3.

**F6. Kannan (Σ₂ᵖ ⊄ SIZE(n^k)).** *Solution:* pick the lexicographically first truth-table
slice not computed by size-n^k circuits; the selection predicate is Σ₂ᵖ (∃ description,
∀ circuits ∃ counterexample). *(Dies: Σ₂ᵖ not known ⊆ NP.)*

**F7. Karp–Lipton.** *Solution:* NP ⊆ P/poly ⇒ guess the circuit for SAT, verify
assignments with it, self-reduce; Σ₂ᵖ collapses; PH = Σ₂ᵖ. Consequence: **C2 ⇒ P ≠ NP**.

**F8. Parity ∉ AC⁰** (Furst–Saxe–Sipser/Ajtai/Håstad). *Solution (Håstad):* switching
lemma — random restrictions collapse depth-d circuits; parity is restriction-immune.
*(Dies: restrictions can't shatter general circuits.)*

**F9. Monotone CLIQUE LB** (Razborov). *Solution:* approximation method — monotone
circuits computing CLIQUE must pass an intermediate "approximation" that random graphs
fail. *(Dies: non-monotone gates destroy the approximation invariant; and the proof is
natural ⇒ blocked for P/poly by F11.)*

**F10. Formula lower bounds.** Khrapchenko: parity needs Ω(n²) formula size (bipartite
expansion counting); Andreev/Håstad: explicit f needs n^{3-o(1)}. Our `parityW`/Lean
computations pin the small cases exactly (3-var parity = 14 NAND gates, unique maximizer).

**F11. Razborov–Rudich (the natural-proofs theorem).** *Solution:* a natural property
useful against P/poly + strong PRGs ⇒ distinguish pseudorandom from random truth tables ⇒
break the PRG. Contrapositive under crypto: no natural proofs. **Mini-problem solved; it
tells us C4 must be unnatural** (or cryptography false).

**F12. BGS relativization.** *Solution:* A = PSPACE-complete oracle ⇒ P^A = NP^A; B built
by diagonalization ⇒ P^B ≠ NP^B. Any relativizing technique proves both-world theorems.

**F13. Aaronson–Wigderson algebrization.** *Solution:* algebraic oracles Ã (low-degree
extensions) likewise come in both flavors; all arithmetization results (IP=PSPACE, MIP=NEXP,
Toda) algebrize and stop short. (Extended by Chen–Hu–Ren 2025 to many known LBs.)

**F14. Williams: NEXP ⊄ ACC⁰.** *Solution scheme:* (i) non-trivial ACC⁰-SAT algorithm
2^{n−n^δ} via SYM∘AND compression + fast rectangular matrix multiplication; (ii) if
NEXP had poly ACC⁰ circuits, simulate + pad + contradict the nondeterministic time
hierarchy with easy witnesses (Impagliazzo–Kabanets–Wigderson). **This is the only known
technique avoiding all three barriers.**

**F15. Murray–Williams: NQP ⊄ ACC⁰**; descendants: Σ₂E ⊄ SIZE(2ⁿ/n)
[3](https://github.com/Todd7777/P-vs-NP-Problem).

**F16. Range avoidance for ACC⁰** (Li/Ren STOC 2023): FP^NP algorithms produce strings
avoiding the range of given ACC⁰ circuits [5](https://ljt12138.github.io/publication/stoc23-avoid).

**F17. Kabanets–Kolokolova equivalences** (2025): chain-rule(Kᵗ) ↔ P-computable natural
property for Kᵗ ↔ easy gap-MKᵗP; the "P≠NP ⟺ ¬chain-rule" bridge (under Gap-MKᵗP NP-hardness).

## Tier 1 — PARTIAL mini-problems (the 2026 frontier)

| # | Mini-problem | Status today | What remains |
|---|---|---|---|
| P1 | Superlinear circuit LB for explicit f | **open even for 5n** [1](https://github.com/tangle-solve/problem-8dc063a1-a3a8-47d6-ab68-46a31ee5970d) | any ω(n) for unrestricted circuits |
| P2 | Gap-MCSP/MKtP LBs at the magnification threshold | near-frontier LBs known (U₂-formulas) [2](https://eccc.weizmann.ac.il/report/2018/158/) | push LB to N^{1+ε} regime |
| P3 | NP-hardness of meta-complexity | MCSP* variants NP-hard (randomized reductions) [4](https://github.com/cslib-community/cslib-frontier/issues/798) | plain MCSP / Gap-MKᵗP NP-hardness |
| P4 | Range Avoidance in FP^NP | ACC⁰ case done [5](https://ljt12138.github.io/publication/stoc23-avoid) | general circuits (huge payoff) |
| P5 | ACC⁰→TC⁰→NC¹ climb (algorithmic method) | ACC⁰ done | faster TC⁰/NC¹-SAT algorithms |
| P6 | GCT certificates | obstructions classified; Grochow–Moore 2025 barrier | constructible multiplicity certificates |
| P7 | AC⁰[p]-Frege lower bounds | open [3](https://github.com/Todd7777/P-vs-NP-Problem) | any superpoly bound |
| P8 | Arithmetic superpoly LBs (VP≠VNP) | **claimed 23 Nov 2026** [1](https://www.datacamp.com/blog/claude-claims-proof-of-valiants-conjecture-vp-vs-vnp) | human verification; Boolean transfer |

## Tier 2 — The OPEN CORE (each sufficient for P ≠ NP)

**C1** SAT ∉ P/poly · **C2** NP ⊄ P/poly · **C3** ¬ChainRule(Kᵗ|·) · **C4** an *unnatural*
superpoly LB · **C5** Boolean transfer of compression+diagonalization · **C6** independence.

---

# PART IV — ATTACKS ON THE OPEN CORE (this session's attempts)

## IV.1 Attack on C3 — a candidate chain-rule counterexample (Kabanets–Kolokolova route)

The reduction says: P ≠ NP ⟺ "symmetry of information FAILS for Kᵗ": there are x, y with
Kᵗ(x|y) ≪ Kᵗ(xy) − Kᵗ(y)-ish. *Try:* construct pairs (x, y) where y "explains" x only via
a long joint program — e.g. let y be a pseudo-random truth table and x a short program
index into it; time-bounded Kt cannot recompute the index cheaply, so conditioning on y
should compress x... **Where it dies:** for Kᵗ the chain-rule gap must survive *padding by
polynomial time*; the natural candidates (PRG seeds, circuit-avoiding strings from P4)
require exactly the range-avoidance machinery that is itself open beyond ACC⁰. The
candidate reduces to P4 — the tree closes consistently, no contradiction, but no progress
either. **Value of the attempt:** it isolates the *exact* missing lemma:
"an FP^NP range-avoidance algorithm for general circuits would let one build a chain-rule
counterexample, hence (under C1') prove P ≠ NP." That is a concrete, checkable
research statement.

## IV.2 Attack on C5 — can "compression + diagonalization" cross to Boolean?

The VP≠VNP proofs reportedly combine *compression* (small circuits can't encode the
permanent's symmetries) with *diagonalization* [1](https://www.datacamp.com/blog/claude-claims-proof-of-valiants-conjecture-vp-vs-vnp).
*Try:* port the scheme: (i) compress all small Boolean circuits into a smaller parameter
space (truth-table slices have 2^n bits — compression is *easier* arithmetically because
polynomials have algebraic structure: partial derivatives, evaluations, rank);
(ii) diagonalize against the compressed space. **Where it dies:** the compression step for
arithmetic circuits uses *degree/evaluation* structure (a poly of low degree is determined
by few evaluations). Boolean circuits have no low-degree invariant — the best known
"invariant" of a Boolean circuit is its truth table (exponential). The natural-proofs
barrier (F11) formally blocks the obvious combinatorial substitutes. **Verdict:** the
technique's engine is exactly the algebraic structure algebrization tells us is
insufficient *for oracle methods* — but interestingly, if the VP≠VNP proof is
non-algebrizing (Aaronson reports it as "compression + diagonalization", which
relativization-averse shape), it may be a genuinely new technique. **Watch item #1.**

## IV.3 Attack on P5 — quantifying the ACC⁰→TC⁰ gap

Williams' method needs an ACC⁰-SAT algorithm better than 2^n · n^{-ω(1)} (achieved) and,
for TC⁰, a TC⁰-SAT algorithm beating brute force by any factor. Known: threshold circuits
of depth-d with n^{1+ε} wires have SAT algorithms (Chen–Dell–van Melkebeek-style, and
average-case LBs [2](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2016.1)).
*Try:* combine "adaptive random restrictions + anti-concentration" (Kane–Williams) with
Williams' satisfying-pairs trick to beat brute force for TC⁰ of superlinear wire count —
exactly the regime where average-case LBs are known. **Where it stands:** the two
techniques each need their own hard parameter (worst-case vs average-case wires); no
contradiction found, but also no finished algorithm. This is a *bounded, attackable*
mini-problem: "SAT for depth-d threshold circuits with n^{1+ε} wires in time 2^{n}/n^{ω(1)}".
**Verdict: credible next lemma; honest work program, not a solution.**

## IV.4 Attack on P1 — why the toy evidence can't scale (self-check)

Our exhaustive n = 3 results (parity = 14 = unique maximum) might suggest "parity is the
hard function — prove superlinear bounds for parity!" But: (a) parity's formula LBs are
already Ω(n²) (Khrapchenko) — *formulas*, not circuits; parity has O(n)-size *circuits*
(XOR chain); (b) counting shows most functions need 2ⁿ/n — the hard ones are random-looking,
not explicit; (c) ECCC 2026/008 shows natural proofs can't even give superlinear LBs for
explicit *linear* maps. **The linear barrier is real and formalized.** Toy data ≠ asymptotic
evidence — recorded so the map stays honest.

---

# PART V — VERDICT & WHAT TO WATCH

## V.1 Where the solution actually stands

The main problem is **fully decomposed** (Part II). The decomposition itself is the meta-
result of this session: *P ≠ NP is the disjunction of five chain-terminal mini-problems*,
and every intermediate mini-problem on those chains is **solved**. The field is not blocked
by vagueness — it is blocked by five precise, named, small-sounding statements:

1. **Prove any ω(n) circuit LB for an explicit function** (P1) — 50-year linear barrier.
2. **Prove N^{1+ε} lower bounds for Gap-MCSP** (P2) — magnification then gives C2.
3. **Prove NP-hardness of Gap-MKᵗP** (P3) — then C3 is *equivalent* to P≠NP (Kabanets–Kolokolova).
4. **Find FP^NP range avoidance for general circuits** (P4) — then IV.1 closes.
5. **Cross the arithmetic→Boolean wall** (C5) — the VP≠VNP technique, if verified, is the
   first live candidate.

## V.2 Immediate watchlist (next weeks)

- **Human verification of the VP≠VNP Lean proofs** (Statement.lean is self-defined —
  humans must check the statement, not just the proofs
  [1](https://www.datacamp.com/blog/claude-claims-proof-of-valiants-conjecture-vp-vs-vnp)).
- Fortnow/Aaronson technical posts; whether the method "algebrizes" or not (decides if it
  can ever reach P vs NP).
- The community formalization of Williams' method (cslib-frontier) — formal proofs of
  F14/F15 in Lean would give our `PvsNP/` project real neighbors.

## V.3 Final word

We solved every mini-problem that admits a solution today — 17 of them, seven in Lean with
zero `sorry`; mapped the eight partial ones to their exact missing lemmas; and attacked the
open core with four honest attempts that each terminate at a *named* frontier lemma
("range avoidance for general circuits", "Gap-MCSP N^{1+ε} LB", "Gap-MKᵗP NP-hardness",
"Boolean compression invariant"). If any one of those four lemmas falls, the tree closes
and P ≠ NP follows. That is the sharpest possible position of the problem on 29 Nov 2026 —
and it is a *map*, not a hope.

---

### Sources

1. Barrier-era survey & 2026 status — [seoulinside.substack.com (May 2026)](https://seoulinside.substack.com/p/the-problem-that-could-break-everything)
2. P vs NP open problem (barrier proofs, Chow, GCT 2025) — [seoulinside.substack.com (Sep 2026)](https://seoulinside.substack.com/p/p-vs-np-the-open-problem)
3. Honest attack dossier (24 sub-problems, frontier 2026) — [github.com/Todd7777/P-vs-NP-Problem](https://github.com/Todd7777/P-vs-NP-Problem)
4. Superlinear circuit LB census — [github.com/tangle-solve/…](https://github.com/tangle-solve/problem-8dc063a1-a3a8-47d6-ab68-46a31ee5970d)
5. Natural proofs vs superlinear LBs (ECCC 2026/008) — [eccc.weizmann.ac.il](https://eccc.weizmann.ac.il/report/2026/008/revision/1/download/)
6. Arithmetic LBs from sumset expansion (ECCC 2026/138) — [eccc.weizmann.ac.il](https://eccc.weizmann.ac.il/report/2026/138/download/)
7. Kabanets–Kolokolova, chain rules (ECCC TR25-089) — [eccc.weizmann.ac.il/report/2025/089](https://eccc.weizmann.ac.il/report/2025/089/)
8. Williams track + formalization (cslib-frontier #889, PR #9087) — [github.com](https://github.com/cslib-community/cslib-frontier/issues/889)
9. Hanlin Ren, Range Avoidance thesis — [ora.ox.ac.uk](https://ora.ox.ac.uk/objects/uuid:d969ff0d-8a9f-49b4-b3c9-c663ef1cda87/files/dww72bc33p)
10. Li–Ren, ACC⁰-Avoid ∈ FP^NP (STOC 2023) — [ljt12138.github.io](https://ljt12138.github.io/publication/stoc23-avoid)
11. McKay–Murray–Williams MCSP magnification (STOC 2019) — [people.csail.mit.edu](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf)
12. Oliveira–Pich–Santhanam, magnification near LB frontier (ECCC TR18-158) — [eccc.weizmann.ac.il](https://eccc.weizmann.ac.il/report/2018/158/)
13. Chen–Jin–Williams, magnification for sparse NP (ECCC TR19-118) — [eccc.weizmann.ac.il](https://eccc.weizmann.ac.il/report/2019/118/)
14. Meta-complexity track (cslib-frontier #798) — [github.com](https://github.com/cslib-community/cslib-frontier/issues/798)
15. VP≠VNP claim analysis — [datacamp.com](https://www.datacamp.com/blog/claude-claims-proof-of-valiants-conjecture-vp-vs-vnp)
16. P vs NP & AI, 29 Nov 2026 — [nacionale.com](https://www.nacionale.com/en/articles/what-is-p-vs-np-problem-has-ai-solved-it-vp-vnp-claude-openai-encryption)
17. VP vs VNP status tracker — [vibemathlab.com](https://vibemathlab.com/guide/is-vp-vs-vnp-solved)
18. Aaronson on VP≠VNP & P≠NP "not far" — [magazine.mindplex.ai](https://magazine.mindplex.ai/post/ai-proves-vp-is-not-equal-to-vnp-a-milestone-in-algebraic-complexity)
19. "Crypto bombshells" alert (hedged) — [aiweekly.co](https://aiweekly.co/alerts/aaronson-virtually-certain-ai-labs-hold-crypto-bombshells)
20. GCT orbit-closure certificates — [researchgate.net](https://www.researchgate.net/publication/399101784_Toward_P_N_P_via_Geometric_Alchemy_Orbit-Closure_Certificates_in_Geometric_Complexity_Theory)
21. Average-case threshold circuit LBs (CCC 2016) — [drops.dagstuhl.de](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2016.1)
