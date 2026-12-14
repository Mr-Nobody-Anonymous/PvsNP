# The P vs NP solution landscape — every public claim, audited (4 Dec 2026)

**Question.** Someone asked: search GitHub (AI labs and other researchers) for papers/repos
claiming a solution, and find the solution.

**Answer.** Ten public claims were located and audited. **None solves P vs NP.** Every one
falls into a small number of failure modes, and two of them are instructive — one is a large,
honest, still-open effort; one is a hollow formalization that proves nothing about P vs NP.
The audit criteria used here are the criteria this repository now enforces on itself
(`lean/GateNoSolution.lean`, `lake exe gate`).

---

## 1. Verified by real Lean 4 CI (independently re-run where possible)

| # | Source | Claim | Verdict | Evidence |
|---|---|---|---|---|
| 1 | **anthropics/formal-math — `eth/`** | 3-SAT in 2^o(n): **ETH is false** | **Does not touch P vs NP.** Subexponential ≠ polynomial; the paper and README say so. Lean 4.33.1, Mathlib-pinned, ~8 min build; axioms `[propext, Classical.choice, Quot.sound]`; Comparator + nanoda second kernel. | README of `eth/`; CI in repo |
| 2 | **anthropics/formal-math — `vp-vnp/`** | **VP ≠ VNP** over every field (Valiant 1979) | **Does not touch P vs NP.** Algebraic circuits, not Boolean/Turing. 70 pages, 324 Lean files, second-kernel check. | README of `vp-vnp/` |
| 3 | **lean-dojo/LeanMillenniumPrizeProblems** (73★) | P vs NP formalized against **Cook's actual Clay statement** | **The right target — still open.** `ClayPVersusNP` (ClassEquality over Mathlib Turing machines) and `NegativeBranch := ¬ ClayPVersusNP`, both listed Open. No proof of either. | `Problems/PVersusNP/Millennium.lean` |
| 4 | **cslib-community/cslib-frontier** (79★) | "Frontier formalization of all of TCS" | **Infrastructure, no claim.** Where the honest theorems (`NPComplete.mem_P_iff`, …) actually live. | repo README |
| 5 | **wbnns/monteverde** | `ClayPVersusNP ↔ CslibPEqNP` (two libraries agree) | **Statement-level bridge only.** README: "The equivalence is at the level of statements; it does not decide either side." Axioms standard. | README, DOI 10.5281/zenodo.24462067 |

## 2. Claims that fail the gate

| # | Source | Claim | Why it fails |
|---|---|---|---|
| 6 | **TiruArt/Pedigree-Polytopes-Lean4** (arXiv:2606.03194, T.S. Arthanari) | "Machine-verified P = NP, 2968/2968 targets, zero sorries" | **VACUOUS.** Originally `def P_equals_NP : Prop := True` (the theorem proved `True`); now `axiom P_equals_NP : Prop` — the theorem concludes an *assumption*. The "polytope" `Aₙ` is literally `Unit`. No `P_class`/`NP_class` exists anywhere in the repo. `p_equals_np` depends on six project axioms plus the assumption itself. Zero sorries is technically true and beside the point. |
| 7 | **AnderCMD/p-neq-np-formal-proof** | "Formal P ≠ NP, sorry-free" | Proves `∀ k ∃ N ∀ n ≥ N, n^k < 2^n` — true, and **irrelevant**: it never relates a language, a machine or a class to circuit lower bounds. |
| 8 | **open-goat/pequalnp-proofs** (387★, pequalnp.com) | "P = NP attack, 106k Lean-checked micro-lemmas" | **Not a claim** — the site says "Still unsolved". Real Lean checks on micro-lemmas (exact circuit sizes for tiny functions, pigeonhole resolution bounds, …). Their own status board: P=NP search program **0 checked / 3 refuted**; fleet gut feeling 10.5%. |
| 9 | **khanukov/p-np2** (17★) | Lean infra + proof-route audits | README: "no unconditional P vs NP proof". STATUS.md is process bookkeeping. |
| 10 | **dentaljosh/p-eq-np**, **bobsunderpants/PvsNP**, **Piratach/p_np_solver**, … | "P = NP (n = 1)", jokes, stubs | Trivial/vacuous. |

## 3. The failure modes, in one table

| Failure mode | What it looks like | Who does it |
|---|---|---|
| **Vacuous statement** | `def P_equals_NP : Prop := True`; `def NP := P` | #6 (2026-06), fixed after issue #1 |
| **Assumed conclusion** | the headline theorem concludes an `axiom` | #6 (current) |
| **Sorry in the "main chain"** | `sorry` outside a hedge; 13 sorries reported in the audit package | #6 |
| **Irrelevant theorem** | proves a true arithmetic fact, never states the problem | #7 |
| **Different problem** | ETH, VP vs VNP, STSP-flavoured arguments | #1, #2 |
| **Statement-level only** | equivalence of two formalizations, neither decided | #5 |
| **Honest open work** | states the problem, proves only lemmas, says "open" | #3, #4, #8, #9 |

Independent audits of #6 that reached the same verdict:
`Cat-Meow-Kitty/Pedigree-Polytopes-Lean4-Audit` (forensic, reproduces the 2968-build and
shows the vacuity) and `LionSR/is-my-lean-proof-vacuous` (a tool + brief that classifies it
**VACUOUS** by kernel axiom audit).

## 4. What this changes in this repository

Three defences were added as a direct result, all enforced in CI:

1. **`PvsNP.Missing`** — the exact last mile, named: `LastMile := ¬ InP SAT`, with
   `lastMile_implies_PneNP` proved. Nothing here proves `LastMile`.
2. **Anti-vacuity gate** (`GateNoSolution.lean`) — `PneNP`/`PeNP` must be real definitions
   whose bodies use `InP`/`InNP`, and `InP`/`InNP` must use `Sized.size`. Gutting a statement
   to `True` fails the build, which is precisely what happened at #6.
3. **Decisive-proof gate** — a declaration that is a *closed* proof of `PneNP`/`PeNP` or of
   its negation fails the build (`lake exe gate` re-checks library + every source file).

CI output on the current tree:

```
conjecture census: 3 declaration(s) mention PneNP/PeNP
  • PvsNP.SAT_separates_implies_PneNP : PvsNP.SAT_separates -> PvsNP.PneNP
  • PvsNP.PneNP_or_not : Or PvsNP.PneNP (Not PvsNP.PneNP)
  • PvsNP.PneNP_iff_not_PeNP : Iff PvsNP.PneNP (Not PvsNP.PeNP)
gateNoSolution: PASS — no declaration decides PneNP or PeNP; definitions intact
```

## 5. What "finding the solution" would look like

Given the above, the honest target is **#3's** `Millennium.ClayPVersusNP` or its
`NegativeBranch`, proved sorry-free with only `propext`, `Classical.choice`, `Quot.sound`,
and the statement *unweakened* against Cook's text. Nothing in the public record of 4 Dec 2026
comes close. The closest real artefacts are:

* `lean-dojo/LeanMillenniumPrizeProblems` — the statement to aim at;
* `cslib-community/cslib-frontier` — machinery to build on;
* `pequalnp.com` — the largest public live search, with an honest scoreboard
  (0 checked lemmas for the P = NP program).

Anything else claiming a solution today should be assumed vacuous until its
`#print axioms` line reads `[propext, Classical.choice, Quot.sound]` **and** its statement
unfolds to a real complexity-theory proposition.

---

## 6. Full test sweep of this repository (4 Dec 2026)

Every component was executed and counted. Machine-read, not quoted from the README.

### 6.1 Lean 4.36.0 (GitHub CI, run 47420859028 — green)

| Step | Result |
|---|---|
| `lake build` | ✅ 43 build targets, no `sorry`, no `axiom` |
| `lake env lean GateNoSolution.lean` | ✅ PASS — census 3, 0 decisive, definitions intact |
| `lake exe gate` | ✅ PASS — library 0 offenders, sources 0 offenders |
| `lake exe test` | ✅ 15/15 assertions (counted: 15) |
| `./gate.sh` | shell syntax valid; runs build + gate + axiom audit |

Module census (machine-counted): 12 modules, **93 `theorem`s**, 8 of them in
`Verdict`/`Missing`; **26 `opaque`** declarations, all in `Statements.lean`; **26
`native_decide`** uses.

### 6.2 Python experiments (all 9, executed here)

| Script | rc | Time | MISMATCH |
|---|---|---|---|
| `experiments.py` | 0 | 0.0 s | 0 |
| `expA_kt_chainrule.py` | 0 | 9.5 s | 0 |
| `expA_prime_loopvm.py` | 0 | 11.7 s | 0 |
| `expA_share.py` | 0 | 25.5 s | 0 |
| `expB_prime_tight.py` | 0 | 0.4 s | 0 |
| `expB_thresh_sat.py` | 0 | **413 s** | 0 |
| `expB_boundary.py` | 0 | 162 s | 0 |
| `expC_gapfamily.py` | 0 | 0.1 s | 0 |
| `expD_methods.py` | 0 | 0.5 s | 0 |

Two findings from the sweep itself: (a) `expB_thresh_sat.py` takes ~7 min without
NumPy (first run here hit a 300 s timeout; it completes at 413 s); (b) the two
slowest scripts are the ones whose timing is the measurement, so their cost is
inherent, not sloppy.

### 6.3 The missing things, itemized

| # | Missing | Status | Size | Blocks a solution? |
|---|---|---|---|---|
| 1 | **`¬ InP SAT`** (`Missing.LastMile`) | unproved — the actual open problem | — | **YES, it is the problem** |
| 2 | **Cook–Levin** (SAT NP-complete) | absent | large | No — only makes the equivalence exact |
| 3 | **Explicit TM model** (`InP`/`InNP` are poly-cost abstractions) | absent | large | No — provably inter-translatable |
| 4 | **7 of 17 mini-problems** still `[STATEMENT]` (F4, F7, F8, F9, F12–F16) | shapes only | huge (literature-scale) | No |
| 5 | **26 `opaque` predicates** in `Statements.lean` | placeholders | huge | No |
| 6 | **`WireCluster` / `GapFamily`** | named `def`s, open | open | Would be a route, not the goal |
| 7 | **Circuit model** (DAG/formula, not only trees) | formula trees only | medium | No |
| 8 | Experiments: **toy scale only** (n ≤ 24, 3–4 vars) | by design | — | No — but `expE_scaleup.py` now certifies **parity4 = exactly 15 NAND formula gates**, with a 12-node DAG witness, and reproduces the Lean histogram from scratch |
| 9 | **Doc drift** (was: `docs/*.md` quoted 30/33/36 jobs vs 43 today) | **fixed in this sweep** | — | No |
| 10 | **No NP-hardness bridge** from this repo's `PneNP` to lean-dojo's `ClayPVersusNP` | statement-level only: `Bridge.toCanonical` / `Bridge.ofCanonical_refutes` (`Bridge.lean`) | small–medium | No — the machine-equivalence step is still absent |

**Reading of the table.** Rows 2–10 are work: real, checkable, finite. Row 1 is the
Millennium Prize and is not known to be reachable by any technique (the three barriers).
A repository can close every row except the first and still be exactly where it started.

### 6.4 What "test everything" proves, and what it cannot

Everything that *can* pass, passes: 43 Lean targets, 3 gates, 15 assertions, 9 experiments.
None of that is evidence for or against `P ≠ NP` — it is evidence that the scaffolding is
sound. The only test that would matter is a closed proof of `PneNP`, `PeNP`, or `LastMile`,
and the gate exists to make its absence checkable.
