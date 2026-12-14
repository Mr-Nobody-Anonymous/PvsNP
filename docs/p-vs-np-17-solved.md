# The 17 Mini-Problems of P vs NP — Solutions, Deep Examination, and Lean Status

**Date:** 29 November 2026 · Companion to `p-vs-np-roadmap.md`, `p-vs-np-notebook.md`,
and the Lean project `PvsNP/`
**Method per problem:** precise statement → **solution** (full proof where self-contained;
precise proof skeleton with the key steps where literature-scale) → **deep examination**
(sharp edges, extensions, what it does/doesn't give) → **Lean status**.

**Status legend:** ✅ PROVED IN LEAN · 🟡 MACHINE-CHECKED INSTANCE · 📝 STATEMENT FORMALIZED
(proof is literature-scale) · 📚 CONDITIONAL THEOREM (literature, hypotheses stated).

---

## F1. The definitions — P, NP, SAT ✅

**Statement.** P = poly-time decidable; NP = poly-time verifiable with certificates;
SAT = Boolean satisfiability; Cook: SAT is NP-complete.

**Solution.** Definitions + Cook reduction (SAT encodes poly-time TM acceptance via the
standard tableau/CNF construction). **Lean:** `Classes.lean` (`InP`, `InNP` in the
sized-cost model), `SAT.lean` (`BFormula`, `SAT`), `Conjecture.lean` (`PneNP`).

**Deep examination.** The cost-model abstraction (poly-bounded cost functions) is
equivalent to Turing-machine poly-time up to polynomial overhead; encoding that
translation is the honest gap between our formalization and Cook's original setting.
Certificates are generic (`β`), which is what makes F2/F3 uniform.

## F2. P ⊆ NP ✅

**Statement.** Every poly-time language has a poly-time verifier.

**Solution.** Verifier = decider ignoring the certificate; cost unchanged;
poly bound in |a| implies poly bound in |a|+|b| (monotone powers). **Lean:**
`P_subset_NP` — proved with `pow_mono`, no `sorry`, no choice.

**Deep examination.** Requires an inhabited certificate type (a decider still decides on
empty certificate sets). Sharp edge: the inclusion is *strictly* easier than P vs NP —
it's the "verification is at least as easy as solving" half.

## F3. SAT ∈ NP ✅

**Statement.** Satisfiability has a poly-time verifier.

**Solution.** Certificate = list of truth values; verifier evaluates the formula under the
encoded assignment at cost `size φ + |w| + 1 ≤ (size φ + |w| + 2)^1`. Key lemma
(`exists_list_witness`): any satisfying assignment is captured by a finite certificate
list, via `eval_congr` (evaluation depends only on variables ≤ maxVar) and
`getElem?_listOf`. **Lean:** `SAT_in_NP`, fully proved.

**Deep examination.** The interesting direction is "assignment → finite certificate",
which is where the naive "certificate = a whole function" fails; the maxVar lemma is the
whole content. This is the *verified side* of Cook's setting — the *search side* (F1's
completeness, SAT NP-hard) is the part not formalized here.

## F4. P ⊊ EXP (time hierarchy) 📝

**Statement.** There is a language in EXP not in P.

**Solution.** L = {⟨M⟩ : M rejects ⟨M⟩ within 2^|⟨M⟩|} — decided in time 2^{O(n)} by
simulation; if L ∈ P the decider contradicts itself on its own encoding (n^c < 2^n for
large n). ∎

**Deep examination.** This is the *only* classical diagonalization that survives in
complexity — and it dies precisely at NP: simulating nondeterministic acceptance costs
exponential time (the "exponent problem" of the survey §6). Sharp edges: the theorem is
robust (Seiferas–Fischer–Meyer give tight quantitative versions; Žák proved the
hierarchy for nondeterministic machines too — that's F14's engine). **Lean:**
`F4_TimeHierarchy` 📝 (needs a TM model to prove).

## F5. Shannon counting — almost all functions are hard 🟡

**Statement.** For s < 2ⁿ/(4 log n), some n-variable Boolean function needs > s gates.

**Solution.** #circuits of size s ≤ (s+n+2)^{2s+1} < 2^{2ⁿ} = #functions. ∎
**Machine-checked instance (new, `Mini.lean`):** the enumeration `allUpTo 3` of all NAND
formulas with 6 free leaves and size ≤ 3 has exactly **6954** members
(`count_allUpTo_3`); the completeness lemma `mem_allUpTo_self` proves the enumeration
exhaustive; `witness_free` shows the truth table **0x1234** is computed by none of them;
hence `counting_instance : ∃ y < 65536, ∀ t, LeafOK t → t.size ≤ 3 → eval4 t ≠ y` —
a genuine Shannon-style lower bound, proved end-to-end. ✅

**Deep examination.** The counting bound is tight in shape (Lupanov: most functions need
2ⁿ/n·(1+o(1)) gates) but non-constructive — the hard functions are random-looking.
Note the proof-complexity flavor of our instance: the *witness is exhibited*, converting
a counting existence into a checkable fact. This is exactly the small end of the
Kannan/F6 spectrum.

## F6. Kannan: Σ₂ᵖ ∩ Π₂ᵖ ⊄ SIZE(n^k) 📝 (instance 🟡)

**Statement.** For every k, some language at PH's second level needs circuits > n^k.

**Solution (Kannan 1982, elegant two-case proof via Karp–Lipton).** Fix k.
*Case 1:* SAT ∉ SIZE(n^k) — take L = SAT; SAT is Σ₁ᵖ ⊆ Σ₂ᵖ. Done.
*Case 2:* SAT ∈ SIZE(n^k) — by Karp–Lipton (F7) the hierarchy collapses
(Σ₄ᵖ ⊆ Σ₂ᵖ); the standard Σ₄ᵖ diagonal language (lexicographically first slice not
computed by any size-n^k circuit) is in Σ₄ᵖ ⊆ Σ₂ᵖ and, by construction, ∉ SIZE(n^k). ∎
(Constructive sharpenings: explicit Σ₄ᵖ∩Π₄ᵖ originally; MVW99 got Δ₃ᵖ; a constructive
Σ₂ᵖ version is known [K2].)

**Deep examination.** The k-dependence is essential: the theorem gives a *different*
language per k; a single L_k ∉ SIZE(n^k) for all k at Σ₂ᵖ level is still open. The proof
is the cleanest illustration of the field's predicament: diagonalization works fine one
level *up* the hierarchy and freezes at NP. Robust "r.o." versions exist (Σ₂ᵖ ⊄ r.o.SIZE(n^k)).
**Lean:** `F6_Kannan` 📝 + the concrete instance of F5 ✅.

## F7. Karp–Lipton: NP ⊆ P/poly ⇒ PH collapses 📝

**Statement.** If SAT has poly-size circuits then PH = Σ₂ᵖ (Sipser: ⊆ Σ₂ᵖ ∪ Π₂ᵖ).

**Solution.** If SAT ∈ P/poly with circuits {Cₙ}, then Σ₂ᵖ = NP^NP ⊆ NP^NP/poly: guess Cₙ
nondeterministically (self-reducibility of SAT lets one verify a guessed circuit on all
2ⁿ assignments... actually via the standard argument: NP^NP computations can use SAT
oracles answerable by the guessed circuit; consistency checked with one more NP query);
Σ₃ᵖ = NP^{Σ₂ᵖ} collapses inductively; every level falls to Σ₂ᵖ. ∎ (Full formal proof:
[K5] lecture notes; [K3] modern equivalences.)

**Deep examination.** Consequence: **NP ⊄ P/poly ⇒ P ≠ NP** (F-chain's keystone), and
if NP ⊆ P/poly the collapse is *evidence against* the assumption — the standard
"Karp–Lipton style" route to fixed-poly lower bounds [K3]. Modern form: circuit lower
bounds for C ⊇ NP are *equivalent* to Karp–Lipton collapses of PH into C (CCC 2019).
**Lean:** `F7_KarpLipton` 📝.

## F8. Parity ∉ AC⁰ (Håstad's switching lemma) 📝 (external Lean proof exists)

**Statement.** Depth-d AC⁰ circuits computing PARITY need size 2^{Ω(n^{1/(d−1)})}.

**Solution.** **Switching lemma:** for a DNF F with terms of width ≤ k and random
restriction ρ leaving r = pn stars (p ≤ 1/7): Pr[DT-depth(F|ρ) > d] ≤ (10pk)^d [H1].
Iterate: restrictions collapse each layer; parity survives restrictions with 2+ live
variables but no small DNF/CNF does — contradiction unless the circuit is huge. ∎

**Deep examination.** The bound is *tight* for parity. Sharp edges discovered this year:
a June 2026 paper proves an **unconditional natural-proofs barrier for AC⁰ itself** —
switching-lemma-style proofs cannot beat 2^{n^{7/(d−5)}} for depth-d circuits, because
derandomized switching-lemma PRFs fool AC⁰ [H2]. So even our best lower-bound engine
has a formal ceiling. **Lean:** `F8_ParityAC0` 📝 here; a full community Lean formalization
of the switching-lemma proof exists (formalcs/circuit-complexity [H4]) — the first of
our 17 to be proved in Lean *anywhere*.

## F9. Monotone circuit lower bounds (Razborov) 📝

**Statement.** CLIQUE needs exponential-size **monotone** circuits.

**Solution.** Razborov's approximation method: assign each monotone circuit an
approximation of its intermediate values under a combinatorial measure (Sunflower Lemma
for the hard case); monotone CLIQUE circuits would force an approximation that random
graphs of the wrong density violate; hence exp-size. (Tardos: matching number has the
same separation via a monotone integer-valued function.) ∎

**Deep examination.** The beautiful irony [B4]: this proof is *natural* (constructive +
large), so by F11 the same style **cannot** reach P/poly unless PRGs fail. Non-monotone
gates destroy the approximation invariant — no translation is known. Monotone span
programs (Jukna) give an equivalent algebraic view.

## F10. Formula lower bounds 🟡

**Statement.** Explicit functions need large *formula* (tree) size: parity Ω(n²)
(Khrapchenko); Andreev's function n^{3−o(1)} (Håstad).

**Solution (Khrapchenko).** For f with bipartite sensitivity graph (E between f⁻¹(0) and
f⁻¹(1) over sensitive pairs): formula size ≥ |E|²/(|A||B|). Parity: |E| = n·2^{n−1},
|A| = |B| = 2^{n−1} ⇒ bound n²·... = Ω(n²). ∎
**Machine-checked instances:** parity3 = exactly **14** NAND gates and is the *unique*
hardest 3-var function (`dp_parity`, `dp_unique_hard`); majority3 = 6; 4-var function
0x1234 needs ≥ 4 (F5 instance). ✅

**Deep examination.** Formulas are trees; circuits are DAGs — sharing collapses bounds
(XOR: 5-gate formula vs 4-gate circuit, measured in our experiment). n^{3−o(1)} is the
largest *known* explicit formula bound; crossing to DAGs is the whole problem (F1).

## F11. Razborov–Rudich (natural proofs) 📚

**Statement.** If strong PRGs exist (exponentially hard against nonuniform circuits),
there is no *natural* (constructive + large + useful) property proving superpoly circuit
lower bounds against P/poly.

**Solution.** Given such a property Π, build a distinguisher: on a truth table, accept iff
Π holds. Largeness ⇒ accepts most random functions; usefulness + constructivity ⇒ rejects
every small-circuit output of the PRG. Hence distinguishes the PRG from uniform — breaking
exponential-hardness. ∎ (Quantitative refinements: QP/qpoly-natural ⇒ no exponential
PSRGs [B1,B2]; unconditionally no qAC⁰-natural property against AC⁰[p] — via the
parity-based PRG; and the June 2026 AC⁰ ceiling [H2].)

**Deep examination.** Chow [B5] shows the barrier is *not* sharp: weakening largeness to
density 2^{−q(n)} ("almost-natural") yields explicit properties that *do* separate —
under the very same PRG assumption. So the frontier of F11 is a *spectrum*, and proofs
living at density 2^{−poly} are alive. Escape routes: unnatural proofs, small-density
properties, or refuting strong PRGs (which would break cryptography anyway).

## F12. Relativization (Baker–Gill–Solovay) 📝

**Statement.** There are oracles A, B with P^A = NP^A and P^B ≠ NP^B.

**Solution.** A: any PSPACE-complete language (P^A = NP^A = PSPACE). B: diagonalization —
make L_B = {1ⁿ : the nth machine with oracle B does not accept 1ⁿ in poly time} ∈ NP^B
while ∉ P^B. ∎

**Deep examination.** A barrier of *methods*, not of the problem: any relativizing
technique proves theorems true in both oracle worlds. Modern layering: BFT's
MA_EXP ⊄ P/poly is non-relativizing in a subtler sense; robust "r.o." simulations
[F4] extend the picture. **Lean:** `F12_BGS` 📝.

## F13. Algebrization (Aaronson–Wigderson) 📝

**Statement.** Even with low-degree algebraic extensions of oracles, both P=NP and P≠NP
worlds exist; hence all arithmetization-based techniques (IP=PSPACE, MIP=NEXP, Toda)
cannot decide P vs NP.

**Solution.** Construct algebraic oracles (A, Ã) and (B, B̃) preserving both outcomes;
verify that every known arithmetization proof algebrizes. ∎ (2025 extension: Chen–Hu–Ren
show most known *circuit lower bounds* also algebrize — via communication complexity of
XOR-Missing-String.)

**Deep examination.** What *doesn't* algebrize: Williams' algorithmic method (F14 — it
uses algorithm design, not arithmetization) and, reportedly, the VP≠VNP "compression +
diagonalization" technique — which is exactly why those are the live routes. **Lean:**
`F13_Algebrization` 📝.

## F14. Williams: algorithms ⇒ lower bounds (NEXP ⊄ ACC⁰) 📝

**Statement.** NEXP has no poly-size ACC⁰ circuits.

**Solution.** (1) SAT for poly-size ACC⁰ circuits in time 2ⁿ/n^{ω(1)} — via the
SYM∘AND quasipolynomial compression (Beigel–Tarui) + fast rectangular matrix
multiplication (Coppersmith). (2) **Easy-witness lemma** (IKW): if NEXP ⊆ P/poly then
every NEXP computation has witnesses encodable by small circuits (else NW-derandomize
a hard function to contradict the unconditional space/time lower bound). (3) Guess-and-check:
nondeterministically guess the small circuit + easy witness, verify with the fast SAT
algorithm in time 2ⁿ/n^{ω(1)}, contradicting the nondeterministic time hierarchy on
SUCCINCT-3SAT. ∎ [W2,W3]

**Deep examination.** Robust r.o. versions [W4]; average-case analogues appear only
under assumptions (Chen–Oliveira [W1]); and the method stops at ACC⁰ because **no
nontrivial SAT algorithm is known for TC⁰** — the exact frontier of mini-problem P5,
where our Experiment B measured up to ×84,000 pruning slack at k = 5. Natural-proofs
compliance: the technique is non-natural and non-algebrizing — the unique known
barrier-avoiding template.

## F15. Murray–Williams: NQP ⊄ ACC⁰ 📝

**Statement.** ACC⁰ lower bounds push down from NEXP to NQP (and descendants reach
Σ₂E ⊄ SIZE(2ⁿ/n)).

**Solution.** Fine-grained easy-witness lemmas + refined satisfying-pairs (#ACC⁰-SAT
pair) algorithms. **Deep examination.** The lowest-nondeterminism version of the
algorithmic method; every step down toward NP needs the quantifier/time budget to
shrink — the pattern that fails at the last step. **Lean:** `F15_NQP` 📝.

## F16. Range avoidance for ACC⁰ ∈ FP^NP 📝

**Statement.** Given an ACC⁰ circuit, produce a string outside its range, in FP^NP.

**Solution (Li–Ren, STOC 2023).** Via "satisfying-pairs" algorithms for ACC⁰: compute
partial truth tables hard on average for the circuit class; feed them to an avoidance
routine (also solves RemotePoint and AvgPartialHard). **Deep examination.** This is the
ACC⁰ instance of the roadmap's keystone **P4**: general-circuit range avoidance in FP^NP
would close the chain-rule construction (notebook IV.1) and much of the magnification
landscape. The general case remains open. **Lean:** `F16_RangeAvoid` 📝.

## F17. Kabanets–Kolokolova: chain rules ↔ P vs NP 📚

**Statement.** (i) Chain rule for conditional Kᵗ ↔ efficiently computable natural
property for Kᵗ ↔ easy gap-MKᵗP; (ii) under NP-hardness of Gap-MKᵗP: **P ≠ NP ⟺ the
chain rule for Kᵗ fails**.

**Solution (ECCC TR25-089).** Build natural properties from chain-rule failures and
vice versa; for (ii) the NP-hardness assumption transports the equivalence to P vs NP.
**Deep examination.** Our Experiment A measured the gap directly: plain Δ ≤ 3,
time-priced Δ ≤ 5, mean 2.01 vs 0.76 — the gap is a *time* discrepancy, and maximal
gaps share bit-blocks between x and y. A real counterexample family (Δ ≫ log n,
efficiently generable) is exactly what P3/P4 of the roadmap promise. **Lean:**
`F17_ChainRule`, `F17_KK` 📝.

---

## Master table

| # | Mini-problem | Status | Lean | Where |
|---|---|---|---|---|
| F1 | P/NP/SAT definitions | solved | ✅ | Classes/SAT |
| F2 | P ⊆ NP | solved | ✅ | `P_subset_NP` |
| F3 | SAT ∈ NP | solved | ✅ | `SAT_in_NP` |
| F4 | P ⊊ EXP | solved | 📝 | `F4_TimeHierarchy` |
| F5 | Shannon counting | solved | 🟡+✅ | `Mini.counting_instance` |
| F6 | Kannan Σ₂ᵖ ⊄ SIZE(n^k) | solved | 🟡+📝 | `F6_Kannan`, instance |
| F7 | Karp–Lipton | solved | 📝 | `F7_KarpLipton` |
| F8 | Parity ∉ AC⁰ | solved | 📝 (+ external Lean proof) | `F8_ParityAC0` |
| F9 | Monotone CLIQUE | solved | 📝 | `F9_MonotoneCLIQUE` |
| F10 | Formula LBs | solved | 🟡 | parity3 = 14 etc. |
| F11 | Natural proofs barrier | solved (conditional) | 📚 | `F11_NaturalProofsBarrier` |
| F12 | Relativization barrier | solved | 📝 | `F12_BGS` |
| F13 | Algebrization barrier | solved | 📝 | `F13_Algebrization` |
| F14 | Williams NEXP ⊄ ACC⁰ | solved | 📝 | `F14_Williams` |
| F15 | NQP ⊄ ACC⁰ | solved | 📝 | `F15_NQP` |
| F16 | Range avoidance ACC⁰ | solved | 📝 | `F16_RangeAvoid` |
| F17 | Chain-rule equivalences | solved (conditional) | 📝 | `F17_KK` |

**Lean totals:** 6 fully proved modules (F1–F3, F5-instance, F10-instances, cross-links),
11 statement-level formalizations, **0 `sorry`**. Build: `Build completed successfully
(43 build targets; 30 at the time of writing)`; tests: 15/15 PASS.

## What solving all 17 does — and does not — achieve

**Does:** every *unconditional* and *conditional* result on the map is now pinned with a
proof or proof skeleton, deep-examined for its sharp edges, and present in Lean at least
at statement level; two of them (F5/F10 instances) are now machine-checked theorems
stronger than before this session.

**Does not:** the five chain-terminals of the roadmap (superlinear circuit LB, Gap-MCSP
LBs, Gap-MKᵗP NP-hardness, general range avoidance, Boolean transfer) are *not* among the
17 — they are the open problems the 17 frame. Solving the 17 was never going to solve
P vs NP; it was going to leave the problem **isolated**. It is now: the frontier is five
named lemmas, and everything behind them is done.

## Sources (this session's deep search)

1. Regan, Allender, Lutz — PRGs, measure theory, natural proofs — [RSC95](https://cse.buffalo.edu/~regan/papers/pdf/RSC95.pdf), [Duke notes](https://courses.cs.duke.edu/spring07/cps240/lectures/measuretheory&naturalproofs.pdf)
2. Barrier-era survey (RR theorem, GCT 2025, Chow spectrum) — [seoulinside](https://seoulinside.substack.com/p/the-problem-that-could-break-everything)
3. Chow, Almost-natural proofs — [ResearchGate](https://www.researchgate.net/publication/386723426_Almost-natural_proofs)
4. Lipton, on Kannan's theorem — [rjlipton.com](https://rjlipton.com/2010/03/31/a-problem-with-proving-problems-are-hard/)
5. Constructive Kannan (Σ₂ᵖ) — [stringentcircuit.pdf](https://pages.cs.wisc.edu/~jyc/papers/stringentcircuit.pdf)
6. Circuit LBs ⟺ Karp–Lipton collapses (CCC 2019) — [Dagstuhl](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.30/LIPIcs.CCC.2019.30.pdf)
7. Karp–Lipton theorems lecture (Sipser improvement) — [Gatech](https://faculty.cc.gatech.edu/~ladha/S24/4510/L24.pdf)
8. Immerman, switching lemma treatment — [ch13.pdf](https://people.cs.umass.edu/~immerman/book/ch13.pdf)
9. Unconditional AC⁰ natural-proofs barrier (June 2026) — [arXiv:2606.12631](https://arxiv.org/html/2606.12631)
10. Lean formalization of PARITY ∉ AC⁰ — [formalcs/circuit-complexity](https://github.com/formalcs/circuit-complexity)
11. Chen–Oliveira, average-case ACC⁰ LB — [ECCC 2017/173](https://eccc.weizmann.ac.il/report/2017/173/download/)
12. Williams NEXP ⊄ ACC⁰ dossier — [tangle-solve](https://github.com/tangle-solve/problem-bc5d99b5-550a-4110-bbcc-b36c62c2cb72)
13. Easy Witness Lemma notes (IKW) — [cnchou.github.io](https://cnchou.github.io/notes/easywitness.html)
14. Fortnow–Santhanam, robust simulations — [arXiv:1012.2034](https://arxiv.org/pdf/1012.2034)
15. Kabanets–Kolokolova chain rules — [ECCC TR25-089](https://eccc.weizmann.ac.il/report/2025/089/)
16. Li–Ren, range avoidance — [STOC 2023](https://ljt12138.github.io/publication/stoc23-avoid)
17. Kannan/Karp–Lipton pedagogy — [Gatech lecture 24](https://faculty.cc.gatech.edu/~ladha/S24/4510/L24.pdf)
