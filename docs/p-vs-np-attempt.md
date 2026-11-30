# P versus NP — a serious attempt "through all means"

**Date:** 29 November 2026 (Addis Ababa)
**Your request:** *"Pn cojecter try to solde it through all means try it"*
**Reading:** "Pn cojecter" = the **P versus NP conjecture** ("P/N conjecture"). If you meant
a different conjecture (Goldbach, Collatz, Riemann, twin primes, Poincaré, …), say so and I
will give it exactly this treatment.

---

## 0. TL;DR (the honest verdict first)

I mounted every major line of attack known to complexity theory against P vs NP, proved the
partial results that *can* be proved cleanly, ran computational experiments, and documented
the **exact point where each attack fails**. The verdict:

> **P vs NP is not solved — by me or anyone else — as of today.** It has been open since
> 1971 and carries a $1,000,000 Clay Millennium Prize [1](https://www.onebullex.com/news/articles/clay-institute-keeps-p-vs-np-open-as-ai-speculation-fails-to-yield-crypto-breaking-proof)
> [2](https://pequalsnp.app/). Three *proven barriers* (relativization, natural proofs,
> algebrization) show that entire families of proof techniques **cannot** work — including
> the tempting argument I dissect in §6. A real solution must be a fundamentally new kind of
> argument. What this document *does* deliver: the precise problem, rigorous partial results,
> a live status check (including the wild VP≠VNP news of last week), a map of every attack
> route with its failure mode, and working code for small-scale experiments.

---

## 1. The problem, precisely

**P** — decision problems solvable by a deterministic Turing machine in polynomial time.

**NP** — decision problems where "yes" instances have a *certificate* verifiable in
polynomial time. Equivalently: solvable by a nondeterministic machine in polynomial time.

**SAT** — given a Boolean formula φ(x₁,…,xₙ), does it have a satisfying assignment?

**Cook (1971) / Levin (1973):** SAT is **NP-complete** — every problem in NP reduces to it in
polynomial time. So everything collapses to one question:

> **Is SAT solvable in polynomial time?**
> P = NP  ⟺  SAT ∈ P  ⟺  every NP-complete problem (clique, TSP-decision, subset-sum,
> 3-coloring, factoring decision, …) has a poly-time algorithm.

**The conjecture ("Pn cojecter"):** P ≠ NP — there are problems whose solutions are easy to
*check* but hard to *find*.

### 1.1 Why anyone cares

- **If P = NP:** the polynomial hierarchy collapses (PH = P); one-way functions don't exist;
  essentially all of modern cryptography is void; optimization, theorem finding, protein
  design, scheduling all become easy; and — the famous quip — if a proof of the Riemann
  Hypothesis exists in ≤ 1,000,000 symbols, a machine could *find* it in polynomial time.
- **If P ≠ NP:** we must prove a **superpolynomial lower bound for an explicit, natural
  problem** (SAT). The entire history of complexity theory shows this is staggeringly hard:
  the best unconditional circuit lower bound for any explicit function against *unrestricted*
  circuits is only **linear** in n (the classic ~3n bound). Superpolynomial bounds are known
  only for *restricted* models (see §3.4).

### 1.2 Equivalent formulations of "P ≠ NP"

1. Some language in NP requires superpolynomial circuit size (equivalently: SAT ∉ P/poly —
   in fact SAT ∉ SIZE(n^k) for every k).
2. NP-complete problems have no poly-time algorithms.
3. There is no poly-bounded "proof system finding" procedure for proofs of bounded length.
4. (Karp–Lipton) If NP ⊆ P/poly, then PH collapses to Σ₂ᵖ. So proving SAT ∉ P/poly would
   also separate levels of the polynomial hierarchy.

---

## 2. Status check — 29 November 2026

- **P vs NP: still open.** The Clay Mathematics Institute lists it among the open Millennium
  Prize problems; no peer-reviewed proof on arXiv or ECCC; the $1M prize is unclaimed
  [1](https://www.onebullex.com/news/articles/clay-institute-keeps-p-vs-np-open-as-ai-speculation-fails-to-yield-crypto-breaking-proof)
  [2](https://pequalsnp.app/). Viral claims that "AI labs secretly solved it" in late 2026
  are unsubstantiated [2](https://pequalsnp.app/).
- **The VP ≠ VNP fireworks (23 Nov 2026).** Anthropic (a Claude model) and OpenAI each
  posted, hours apart, a claimed proof with a Lean 4 formalization that **VP ≠ VNP** —
  Valiant's 1979 *algebraic* conjecture that the permanent needs superpolynomial-size
  *arithmetic* circuits. Claimed bounds: every arithmetic circuit for the m×m permanent
  needs > m^{c(log m)^{1/3}} gates (Anthropic) and exp(c(log n)^{5/4}) for an explicit VNP
  family (OpenAI), over every field (permanent outside characteristic 2)
  [1](https://vibemathlab.com/news/anthropic-vp-vnp-claim-2026-11)
  [3](https://insertfuture.com/en/article/anthropic-openai-vp-vnp-proof-ai).
  **Status: claimed, NOT yet independently verified by human mathematicians**
  [5](https://vibemathlab.com/guide/is-vp-vs-vnp-solved). Crucially:
  **even if correct, this does not settle P vs NP** — arithmetic circuit lower bounds do not
  transfer to Boolean circuits. But if it survives review, it is the deepest progress on the
  *algebraic cousin* of our problem in 47 years, and would validate the GCT-adjacent picture
  (it reportedly implies a Mulmuley–Sohoni-type orbit-closure statement over ℂ
  [2](https://cellcog.ai/blog/claude-vp-vnp-proof/)).

---

## 3. What we CAN prove (rigorous partial results)

### 3.1 P ⊊ EXP (time hierarchy — and why the same trick dies at NP)

**Theorem (deterministic time hierarchy).** P ⊊ EXP.

*Proof.* Let L = { ⟨M⟩ : M does not accept ⟨M⟩ within 2^{|⟨M⟩|} steps }. Deciding L requires
simulating M for 2^n steps with linear overhead, so L ∈ TIME(2^{O(n)}) ⊆ EXP. If L ∈ P, some
machine M_L decides L in n^c steps. On input ⟨M_L⟩ of length n with n large enough that
n^c < 2^n, M_L's answer is the same whether we bound it by n^c or by 2^n steps, i.e.
M_L accepts ⟨M_L⟩ ⟺ M_L does not accept ⟨M_L⟩ within 2^n steps ⟺ M_L does not accept ⟨M_L⟩ —
contradiction. ∎

**Why this fails for P vs NP:** diagonalization flips the answer of a machine we can *simulate
in comparable time*. An NP machine's acceptance is existential over branches; simulating it
costs exponential time, so the diagonal language lands in EXP, not NP. And §5.1 shows even
cleverer diagonalizations hit a *proven* wall.

### 3.2 Shannon counting: almost all functions are hard

**Theorem (Shannon 1949).** Almost every Boolean function on n variables requires circuit
size ≥ 2ⁿ/n. In particular *some* function requires it.

*Proof.* #functions = 2^(2ⁿ). A circuit with s NAND gates has ≤ (s+n+2)^{2s+1} descriptions
(gate j picks 2 wires among n inputs + 2 constants + j−1 earlier gates; output wire free).
If (s+n+2)^{2s+1} < 2^(2ⁿ), some function is not computed by any such circuit. Taking
s = ⌊2ⁿ/(4 log₂(n+2))⌋ satisfies the inequality for all n ≥ 4 (verified concretely in §5.2).
∎

**Why this fails for P vs NP:** counting is non-constructive. The hard functions it produces
are *random-looking*, not in NP (nothing identifies them with SAT), and P = NP would not
contradict it — the easy problems of complexity theory are a vanishingly sparse, highly
structured family inside the 2^(2ⁿ) Boolean functions. The whole game is to prove a lower
bound for one *explicit* structured function.

### 3.3 Kannan: hard languages exist low in the polynomial hierarchy

**Theorem (Kannan 1982).** For every constant k, Σ₂ᵖ ⊄ SIZE(n^k): there is a language at the
*second* level of PH requiring circuits > n^k (on almost all lengths).

*Proof sketch.* Among all strings f describing truth tables of n-bit slices, pick the
lexicographically first f not computed by any circuit of size n^k. "C computes f" is a ∀x
check; "no size-n^k circuit computes f" is a ∀C∃x check; the selection is a Σ₂ᵖ predicate.
The diagonal language built this way is in Σ₂ᵖ and, by construction, evades every size-n^k
circuit. ∎

**Why this fails for P vs NP:** the language constructed is in Σ₂ᵖ, not known to be in NP.
Dropping the construction to NP is precisely the open problem.

### 3.4 Real lower bounds against restricted models (the victories so far)

| Model | Result | Authors |
|---|---|---|
| AC⁰ (constant-depth, unbounded fan-in) | PARITY ∉ AC⁰; Håstad's tight depth-d bounds n^{Ω(1/d)} | Furst–Saxe–Sipser, Ajtai, Håstad |
| Monotone circuits | CLIQUE and MATCHING need exponential monotone circuits | Razborov, Alon–Boppana, Tardos |
| General formulas (trees) | explicit f needs ~n³ formula size (Andreev/Håstad) | Krichevskii → Håstad |
| Bounded-depth threshold (ACC⁰) | NEXP ⊄ ACC⁰ — via a *faster algorithm* for ACC⁰-SAT | R. Williams 2011 |
| Resolution / proof systems | exponential size/width lower bounds for pigeonhole | Ben-Sasson–Wigderson et al. |

These are genuine theorems — but every one of them works because the restricted model has
extra structure to exploit. The barriers in §5 explain why the same moves freeze when the
model is *general* Boolean circuits.

---

## 4. Consequences if P = NP (sanity anchors)

1. **PH = P** (by induction on the hierarchy: NP^P = P^P = P, etc.).
2. **No one-way functions:** given y = f(x), guess x and verify f(x)=y — nondeterministic
   poly time; so in P=NP world inversion is deterministic poly-time. Cryptography in the
   OWF sense collapses; block ciphers may survive only as engineering obscurity.
3. **Optimization becomes poly-time** (binary-search style self-reduction on decision
   versions of TSP, knapsack, MAX-CUT …).
4. **Nothing contradicts counting** (§3.2) — uniform ≠ non-uniform.

Symmetrically, P ≠ NP means a superpoly lower bound for SAT must exist; the frontier is
*proving* it.

---

## 5. The attacks, and the exact point where each jams

### 5.1 Attack A — direct diagonalization (relativization barrier)

**The plan:** enumerate all poly-time machines M₁, M₂, …; diagonalize against them; land in NP.

**Where it jams — two places:**

1. **The exponent problem.** To flip Mᵢ's answer on input (i,x) you must simulate Mᵢ(x),
   which runs in |x|^{kᵢ} with kᵢ unbounded as i varies. Total simulation time is not
   polynomial in |⟨i,x⟩|. The diagonal language lands in EXP, not NP. (See §6 for a full
   dissection of the polished version of this argument.)
2. **The relativization barrier (Baker–Gill–Solovay 1975).** There exist oracles A and B with
   **P^A = NP^A** (e.g. A PSPACE-complete) and **P^B ≠ NP^B** (B built by diagonalization).
   Any proof technique that works relative to every oracle — and diagonalization/simulation
   techniques do — proves theorems true in *both* oracle worlds, hence cannot prove either
   P=NP or P≠NP. **This is a theorem about methods, not about P vs NP.**

### 5.2 Attack B — counting (see §3.2)

Jams on *explicitness*. Partial rescue: Kannan (§3.3) gets explicit hard languages in Σ₂ᵖ.
Route to watch: push Kannan-style diagonalization down to NP (open for 40+ years).

### 5.3 Attack C — combinatorial circuit lower bounds (natural-proofs barrier)

**The plan (Razborov's great successes):** find a *property* 𝒜 of Boolean functions such that
(i) every f computable by small circuits fails 𝒜, and (ii) some explicit f (SAT's slice)
satisfies 𝒜 — a "useful" property. Monotone circuit lower bounds work exactly this way.

**Where it jams — Razborov–Rudich (1997):** call a property **natural** if it is
(i) *large* (most functions satisfy it — needed for counting-style arguments to see the
explicit function) and (ii) *useful* against P/poly. **If strong pseudorandom function
generators exist** (widely believed — they are the basis of modern cryptography), **no
natural property proves superpolynomial lower bounds against P/poly.** Because a natural
property that is efficiently checkable would distinguish random functions from
pseudorandom ones, breaking the generator. So essentially all combinatorial lower-bound
strategies for unrestricted circuits are blocked *unless they refute strong PRFs first*.

**Escape routes:** (a) use *unnatural* proofs (Williams' ACC⁰ result is the template —
see §5.7); (b) prove lower bounds for *explicit* functions without the largeness condition
(then counting-style arguments can't help you see them — a vicious circle).

### 5.4 Attack D — algebraic / geometric (GCT) and the 2026 VP≠VNP claims

**The plan (Mulmuley–Sohoni, Geometric Complexity Theory):** embed Boolean/alithmetic
complexity into algebraic geometry + representation theory; separate permanent vs
determinant via orbit closures and plethysm coefficients; then transfer.

**Where it jams:**
- **Algebrization barrier (Aaronson–Wigderson 2009):** there are oracles relative to which
  P=NP and others with P≠NP *even allowing algebraic extensions*; so arithmetization-style
  techniques (the engine behind IP=PSPACE, PCP, …) plus oracle reasoning cannot finish the
  job either.
- **GCT's own obstacles:** required plethysm/non-vanishing statements are themselves hard
  conjectures; "explicit occurrence" vs "nonvanishing" obstructions (Bürgisser–Ikenmeyer).
- **Status right now:** the claimed VP≠VNP proofs (§2) report a determinant-orbit-closure
  consequence — exactly GCT's native terrain — but unreviewed, and in any case arithmetic
  circuits only. **VP ≠ VNP would not imply P ≠ NP** (different computational model).

### 5.5 Attack E — proof complexity and logic (maybe it's unprovable?)

Cook–Reckhow: NP vs coNP corresponds to whether some proof system is polynomially bounded.
Superpoly lower bounds for strong proof systems (Frege, cutting planes) remain open; known
for weak systems (resolution, OBDD, …).

Independence is a live philosophical possibility: P vs NP is expressible as a Π₂-style
arithmetic sentence; Hartmanis–Hopcroft (1976) suggested it could be independent of the
axioms of set theory; there are oracle/relativized independence results and bounded-
arithmetic independence theorems (Razborov) for certain lower-bound statements. If P vs NP
were independent of PA, then a proof in the style of this document could never settle it —
but note independence would itself be a (meta-)resolution. Chaitin-style incompleteness
(Kolmogorov complexity > theory strength ⇒ unprovable) is suggestive but does not directly
apply to P vs NP.

### 5.6 Attack F — cryptographic dichotomy arguments

If P = NP, OWFs vanish (§4). So *one-way functions exist* ⟹ P ≠ NP. Thus a proof of
existence of OWFs would settle it — but OWF existence is itself a circuit lower bound
(disguised). Beautiful circle, no progress.

### 5.7 Attack G — algorithms ⇒ lower bounds (Williams' template; the most promising modern route)

Ryan Williams (2011): a *slightly* faster-than-brute-force algorithm for ACC⁰-SAT implies
NEXP ⊄ ACC⁰. This inverts the usual logic: design algorithms for the *complement* class's
satisfiability problem, and lower bounds pop out. It is explicitly non-relativizing and
non-naturalizing in flavor. Extending the template from ACC⁰ to general circuits (would give
NEXP ⊄ P/poly, and beyond) is a wide-open frontier — the algorithmic speedups currently
needed are of a size nobody knows how to achieve.

---

## 6. The near-miss: a tempting argument, dissected

> **Tempting "proof" of P ≠ NP.** Let M₁, M₂, … enumerate all machines. Define
> L = { ⟨i, x⟩ : Mᵢ does **not** accept x within |x|^{|i|} steps }.
> Membership is "checkable": just run Mᵢ on x for |x|^{|i|} steps and see it reject — so
> L ∈ NP! Yet L is not in P: if some Mⱼ decided L in poly time, feed it ⟨j, x⟩ and flip.

**Failure 1 (uniformity of the exponent).** Verification of ⟨i,x⟩ takes |x|^{|i|} steps —
polynomial *in x* but **not** polynomial in the actual input length |⟨i,x⟩| (the exponent
|i| grows with the input!). NP verification must be polynomial in the *total* input length
with one fixed exponent. So L ∈ EXP, not known to be in NP. This is exactly the "exponent
problem" of §5.1 in its cleanest form: **diagonalization needs unbounded exponents; NP
forbids them.**

**Failure 2 (even patched, it can't work).** Any repair that keeps the argument working
relative to every oracle is killed by Baker–Gill–Solovay (§5.1): the patched argument would
also "prove" P ≠ NP in oracle worlds where P^A = NP^A is a theorem.

**Lesson:** the hardness of P vs NP is not a lack of clever diagonalizations. It is that the
problem sits exactly between three proven walls, and the verifier-vs-solver asymmetry of NP
is precisely what every classical weapon fails to capture.

---

## 7. Computational experiments (code: `experiments.py`)

### 7.1 Exact minimal NAND-formula size of every Boolean function (n = 2, 3)

Leaves (variables, constants 0/1) are free; size = number of NAND gates in the smallest
*formula* (tree — shared subexpressions would make circuits smaller).

```
--- n = 2: all 16 Boolean functions ---
  size  0:      4 functions
  size  1:      3 functions
  size  2:      3 functions
  size  3:      3 functions
  size  4:      1 functions
  size  5:      2 functions
hardest functions need 5 NAND gates (2 of them)        <- XOR and XNOR

--- n = 3: all 256 Boolean functions ---
  size  0:      5 functions
  size  1:      6 functions
  size  2:     12 functions
  size  3:     25 functions
  size  4:     31 functions
  size  5:     54 functions
  size  6:     38 functions
  size  7:     35 functions
  size  8:     19 functions
  size  9:     17 functions
  size 10:      7 functions
  size 11:      4 functions
  size 12:      1 functions
  size 13:      1 functions
  size 14:      1 functions
hardest functions need 14 NAND gates (1 of them)       <- PARITY(x,y,z)
```

Observations that matter:

- **PARITY is the unique hardest 3-variable function** (14 gates), while MAJORITY needs
  only 6. Parity's formula difficulty is the 2-variable shadow of why AC⁰ lower bounds
  (§3.4) are all about parity.
- **Formula ≠ circuit:** XOR needs 5 gates as a tree but 4 as a circuit (share the
  subformula x NAND y). Tiny illustration of why circuit lower bounds are harder than
  formula lower bounds — and we only know how to prove *formula* bounds near n³.
- The distribution is already bell-ish at n = 3: most functions sit mid-range; the extremes
  are rare — the same phenomenon counting (§3.2) quantifies asymptotically.

### 7.2 Counting made concrete: how big must circuits be before some function escapes?

"If #(circuits of size ≤ s) < #(functions), then some n-variable function needs > s gates."

| n | log₂ #functions = 2ⁿ | forced circuit lower bound |
|---|---|---|
| 3 | 8 | some f needs ≥ 2 gates |
| 4 | 16 | some f needs ≥ 3 gates |
| 6 | 64 | some f needs ≥ 9 gates |
| 8 | 256 | some f needs ≥ 29 gates |
| 10 | 1,024 | some f needs ≥ 91 gates |
| 16 | 65,536 | some f needs ≥ 3,197 gates |
| 20 | 1,048,576 | some f needs ≥ 38,048 gates |
| 30 | 1,073,741,824 | some f needs ≥ 23,310,006 gates |

At n = 3 counting only forces ≥ 2 while truth is 14 — counting is nearly useless at small n.
At n = 30 it forces > 23 million gates. The asymptotic lesson: **the hard functions exist
everywhere but are unreachable by name** — exactly Attack B's dead end (§5.2).

---

## 8. Attack scorecard

| Route | What it gives | Blocker | Status |
|---|---|---|---|
| Diagonalization | P ⊊ EXP (rigorous) | exponent problem + relativization | dead end for P vs NP |
| Counting | almost all f hard (rigorous) | non-explicit | dead end alone |
| Kannan diagonalization | hard languages in Σ₂ᵖ | not known to be in NP | 40-year-old frontier |
| Combinatorial circuit LBs | AC⁰, monotone, formulas | natural proofs barrier (conditional) | blocked for P/poly |
| Algebraic / GCT | arithmetic LBs; VP≠VNP claimed 23 Nov 2026 | algebrization; model mismatch | hottest live front (unreviewed) |
| Proof complexity | LBs for weak proof systems | Frege+ systems wide open | slow progress |
| Logic / independence | possible non-provability | no method to prove independence | philosophical |
| Crypto dichotomy | OWFs ⟹ P≠NP | OWFs are circuit LBs in disguise | circular |
| Williams algorithms⇒LBs | NEXP ⊄ ACC⁰ | speedups needed for general circuits unknown | most promising modern template |

---

## 9. What a real solution must look like

A proof of **P ≠ NP** needs, simultaneously:

1. **Explicitness** — a lower bound for SAT (or any NP-complete problem), not random
   functions (beat Attack B's dead end).
2. **Superpolynomial magnitude** — linear bounds are folklore-level; even n^{1.01} is open
   for unrestricted circuits.
3. **Non-relativization** — must use something special about NP-complete problems
   (self-reducibility? completeness? the verifier/solver asymmetry?) that oracles destroy
   (beat §5.1).
4. **Non-naturalization** — or else first break strong PRFs (beat §5.3).
5. **Non-algebrization** — or find a transfer from arithmetic to Boolean circuits (beat §5.4).

A proof of **P = NP** needs a poly-time algorithm for SAT — nobody has a credible candidate;
heuristic success of modern SAT solvers on industrial instances says nothing about worst case.

Alternatively, a proof that P vs NP is **independent** of standard axioms would settle the
meta-question — and itself requires new logic.

---

## 10. Final verdict

**I tried it through all means, and the honest answer is: it cannot (yet) be solved this way
— and neither can it by any known means.** That is not a defeat of effort; it is the
documented state of a 55-year-old problem whose difficulty is *itself* now mapped by
theorems (the barriers). What I can give you, concretely:

- this map of the problem and every attack route (§§1–9),
- rigorous proofs of the partial results that stand (§3),
- a working experiment harness (`experiments.py`) for small-scale circuit analysis,
- the current status including the unverified-but-historic VP≠VNP claims of 23 Nov 2026.

**If you meant a different "Pn cojecter"** — e.g. Goldbach, Collatz, Riemann hypothesis,
twin primes, Legendre's conjecture, or a puzzle from a specific book/course — name it and
I will produce the same treatment for that problem. And if this was a specific *puzzle or
homework problem* you want solved, paste it and I'll solve that.

---

## 11. Lean 4 formalization & test results (added 29 Nov 2026)

The experiment (§7) and the provable parts of §§1–4 are now **machine-checked** in
Lean 4.36 — project `PvsNP/` (see its `README.md`), zero `sorry`:

- `dp_parity : minSizeDp parity3 = 14`, `dp_majority = 6`, `dp_unique_hard` —
  parity (0x96) is the *unique* hardest 3-variable NAND function, at exactly 14 gates;
- `dp_histogram` — the full size distribution matches `experiments.py` **exactly**;
- explicit formula witnesses `parityW`/`majW` with proved semantics and sizes;
- `P_subset_NP : InP L → InNP L` (P ⊆ NP) and `SAT_in_NP : InNP SAT` — fully proved;
- `PneNP` — the conjecture itself, stated as a `Prop` (unproved, of course).
- `lake build` + `lake exe test`: **Build successful, 15/15 tests passed.**

---

### Sources (status check, 29 Nov 2026)

1. Clay Institute keeps P vs NP open — [onebullex.com, 26 Nov 2026](https://www.onebullex.com/news/articles/clay-institute-keeps-p-vs-np-open-as-ai-speculation-fails-to-yield-crypto-breaking-proof)
2. P vs NP status tracker (unsolved; $1M unclaimed) — [pequalsnp.app](https://pequalsnp.app/)
3. Anthropic's claimed VP ≠ VNP proof — [vibemathlab.com, 25 Nov 2026](https://vibemathlab.com/news/anthropic-vp-vnp-claim-2026-11)
4. Claude's VP ≠ VNP proof explained — [cellcog.ai, 24 Nov 2026](https://cellcog.ai/blog/claude-vp-vnp-proof/)
5. VP vs VNP 2026 claims, status — [vibemathlab.com guide](https://vibemathlab.com/guide/is-vp-vs-vnp-solved)
6. Anthropic & OpenAI rival VP≠VNP proofs — [datastudios.org, 24 Nov 2026](https://www.datastudios.org/post/claude-openai-rival-vp-vnp-proofs-lean-hours-apart)
7. VP vs VNP explained for general readers — [insertfuture.com, 28 Nov 2026](https://insertfuture.com/en/article/anthropic-openai-vp-vnp-proof-ai)
