> **Model correction:** These definitions are experimental and are not proved equivalent to standard P/NP. The certificate is unreachable in `Classes2` and the right-only machine is too weak. See [the model review](../docs/p-vs-np-model-review.md). Earlier claims below are historical.

# PvsNP — a Lean 4 formalization of the P vs NP attempt

Companion to **`../docs/p-vs-np-attempt.md`** (the "solve it through all means" survey).
Built and tested with **Lean 4.36.0**, zero `sorry`, on 30 November 2026.

> **What this is NOT:** a proof of P vs NP. That remains open (Clay Millennium
> Prize, $1,000,000). What this *is*: a machine-checked formalization of the
> problem's precise statement, proofs of everything the survey claims is provable,
> and machine-verified confirmation of the computational experiments.

## Layout

| File | Contents | Status |
|---|---|---|
| `PvsNP/Basic.lean` | NAND truth tables (`TT`), formula trees (`FT`), `LeafOK`, semantic `MinSize f c`, explicit formula **witnesses** | ✅ proved |
| `PvsNP/Search.lean` | Exhaustive DP over all 256 functions × all NAND decompositions; `minSizeDp <-> MinSize` soundness & completeness bridge | ✅ proved |
| `PvsNP/Classes.lean` | `Sized` cost model, `InP`, `InNP`, **P ⊆ NP** | ✅ proved |
| `PvsNP/SAT.lean` | Boolean formulas, certificates, **SAT ∈ NP** | ✅ proved |
| `PvsNP/Conjecture.lean` | `PneNP` / `PeNP` statements, classical equivalences, `SAT_separates` | statements (+ conjecture left as a `Prop`, unproved) |
| `PvsNP/Mini.lean` | Exhaustive 4-variable enumeration `allUpTo`, concrete counting lower bound (`0x1234` needs `>= 4` gates) | ✅ proved |
| `PvsNP/Statements.lean` | Formal shapes of all 17 mini-problems (`F12_BGS`, `F13_Algebrization`, `F14_Williams`, `F17_ChainRule` updated) | ✅ statements compiled |
| `PvsNP/WireCluster.lean` | `CostTriple`, template no-go theorems, `WireClusterFrac`, open `WireCluster` / `GapFamily` defs | ✅ proved (no-go + `WireClusterFrac`) |
| `PvsNP/FormulaShare.lean` | Pure `Init` DAG-sharing & inclusion-exclusion proof for `FT`, instantiating `WireClusterFrac` | ✅ proved |
| `PvsNP/Missing.lean` | **the exact last mile**: `LastMile := ¬ InP SAT`, `lastMile_implies_PneNP` (with `SAT_in_NP`, the missing theorem *is* the conjecture), `PeNP_implies_SAT_inP`, `sat_dichotomy` | ✅ proved (the unproved `LastMile` is a `def`, not an axiom) |
| `PvsNP/Verdict.lean` | formal answer "did this solve P vs NP?": `PneNP_not_iff_PeNP`, `not_both_PneNP_and_PeNP`, general Shannon counting (`exists_not_mem`) and the re-derived 4-variable instance `shannon_requires_4_gates` | ✅ proved |
| `GateNoSolution.lean` | elaboration-time gate: fails the build if any declaration *decides* `PneNP`/`PeNP`; prints the census of statements that mention them | ✅ PASS (0 offenders) |
| `GateMain.lean` | `lake exe gate`: same rule, re-run over the library **and** over every re-parsed source file of `lean/` | ✅ PASS (0 offenders) |
| `PvsNP/TM.lean` | explicit 1-way tape machine: `Machine`, `runFuel`, `bitsOf`, `accepts`, `PolyTime`, `InP_TM`; Cantor diagonal (`diagonal_not_inP_TM`), `costModel_is_strictly_wider` | ✅ proved |
| `PvsNP/Fuel.lean` | machine semantics: `runFuel_succ_eq`, `AgreeUpTo`, **simulation lemma `runFuel_agree_answer`**, `runFuel_halting_mono`, `runFuel_unique`, core-only `powPos`/`zeroAddLe` | ✅ proved |
| `PvsNP/Classes2.lean` | **second-generation model**: `InP_v` / `InNP_v` over one tape semantics with a certificate tape above the verifier's bound; **`P_v_subset_NP_v : InP_v L → InNP_v L`**; `PneNP_v`, `PeNP_v`, `LastMile_v`; diagonal strictness; bridge lemmas to the cost model | ✅ proved (question open) |
| `PvsNP/Machines.lean` | first-generation machine model: `InP_m` / `InNP_m`, `model_is_faithful`, `P_subset_NP_obligation` (the obligation `Classes2` discharges) | ✅ proved (obligation superseded) |
| `PvsNP/FiniteMachine.lean` | prototype finite-table machine: four-symbol two-way zipper tape, halting/timeout, canonical pair encoding, prototype `InP`/`InNP`, `DeciderToVerifier` | ✅ proved (classes experimental) |
| `PvsNP/Simulator.lean` | semantic step iterator agrees with `run` for arbitrary fuel; reference verifier correctness | ✅ proved |
| `PvsNP/TapeEquivalence.lean` | extensional tape equivalence up to stored blanks, preserved by writes/shifts/runs | ✅ proved |
| `PvsNP/VerifierCompiler.lean` | nine-state prelude plus relocated source table; relocated execution equals the source for arbitrary fuel | ✅ proved |
| `PvsNP/Preparation.lean` | **whole prelude proved for every input and certificate**, including empty cases, in exactly `2 * (x.length + c.length) + 3` transitions; `compile_correct` | ✅ proved |
| `PvsNP/CompilerBound.lean` | fuel bound `preparationFuel + (n + 2) ^ k ≤ (n + m + 2) ^ (k + 3)`; unconditional `DeciderToVerifier`; prototype `InP ⊆ InNP` | ✅ proved (prototype classes only) |
| `TestMain.lean` | 32 runtime assertions cross-validating `experiments.py`, including the compiled prelude | ✅ 32/32 PASS |

## Machine-checked results

**The experiment of §7 of the survey, now theorems:**

* `dp_parity : minSizeDp parity3 = 14` — 3-way parity (0x96) is the *unique*
  hardest Boolean function of 3 variables over NAND formulas; it needs **exactly
  14 gates**.
* `dp_majority : minSizeDp majority3 = 6`
* `dp_unique_hard : … filter (… == 14) = [150]` — uniqueness of the maximizer.
* `dp_histogram` — the full size distribution
  `[5, 6, 12, 25, 31, 54, 38, 35, 19, 17, 7, 4, 1, 1, 1]`, matching the
  independent Python implementation (`../experiments/experiments.py`) **exactly**.
* `parityW` / `majW` — explicit formula trees of size 14 / 6, with
  `parityW_eval`, `parityW_size`, `majW_eval`, `majW_size` proved
  (semantic upper bounds, fully constructive).

**Complexity theory, formalized:**

* `P_subset_NP : InP L → InNP (β := β) L` — the inclusion P ⊆ NP in the
  sized-input cost model (standard textbook abstraction of poly-time TMs).
* `SAT_in_NP : InNP SAT` — Cook's setting's easy direction, fully proved:
  the verifier evaluates the formula under the certificate's assignment at cost
  `size p + |w| + 1 ≤ (size p + |w| + 2)^1`. Key lemma `exists_list_witness`
  (a satisfying assignment is captured by a finite certificate list) is proved
  via `eval_congr` + `getElem?_listOf`.
* `PneNP_iff_not_PeNP`, `PneNP_or_not`, `SAT_separates_implies_PneNP` —
  the statement-level scaffolding around the conjecture.

## Anti-vacuity check

The failure mode of most published "machine-checked P = NP" repositories is a gutted
statement, so the gate checks the definitions too: `PneNP`/`PeNP` must be real `def`s whose
bodies mention `InP`/`InNP`, and `InP`/`InNP` must mention `Sized.size`. Replacing any of them
by `True` fails `lake env lean GateNoSolution.lean` even though every statement would still
type-check. See `../docs/p-vs-np-solution-landscape.md`.

## What is missing (formally)

`PvsNP/Missing.lean` names the single unproved proposition:

```lean
def LastMile : Prop := ¬ InP SAT

theorem lastMile_implies_PneNP (h : LastMile) : PneNP :=
  ⟨SAT, SAT_in_NP, h⟩
```

`SAT_in_NP` is a theorem in this repository, so `LastMile` **is** `PneNP`
verbatim.  Nothing here proves `LastMile`, and no one else has either.

Two gaps keep the reduction one-directional (documented in the module):
Cook–Levin (**SAT is NP-complete**) is not formalized, so we cannot say that
*every* route to `PneNP` must separate SAT; and `InP`/`InNP` use the
poly-bounded cost model rather than an explicit Turing machine.  Beyond the
formalization, the mathematics that is missing is a superpolynomial lower
bound for an explicit function against unrestricted circuits, by a technique
that is simultaneously non-relativizing, non-naturalizing and
non-algebrizing — none exists.

## The no-solution gate

The honest answer to "did this solve P vs NP?" is part of the build, not a remark:

* **Rule** (`PvsNP.Gate.isDecisive`).  A declaration *decides* the conjecture iff its
  statement is a closed proof of `PneNP` or `PeNP`, or a closed proof of the negation
  (`False` from a single hypothesis that is the conjecture or its negation).
* **Allowed** (and present): `SAT_separates_implies_PneNP : SAT_separates → PneNP`,
  `PneNP_iff_not_PeNP`, `PneNP_or_not`, `¬ (PneNP ∧ PeNP)`, the `F17_KK` conjunction —
  statements *about* the conjecture that decide nothing.
* **Two layers.**  `lake env lean GateNoSolution.lean` scans the whole library
  environment; `lake exe gate` additionally re-parses each file of `lean/` and applies
  the rule in its import environment.  Both fail CI on an offender.
* **Known limit.**  A bare `theorem bad : False` that never mentions `PneNP`/`PeNP` is
  invisible to any type-based gate (in Lean, a closed proof of `False` would poison
  every later proof); only the kernel's own soundness guards that case.

CI output on the current tree:

```
conjecture census: 3 declaration(s) mention PneNP/PeNP
  • PvsNP.SAT_separates_implies_PneNP : PvsNP.SAT_separates -> PvsNP.PneNP
  • PvsNP.PneNP_or_not : Or PvsNP.PneNP (Not PvsNP.PneNP)
  • PvsNP.PneNP_iff_not_PeNP : Iff PvsNP.PneNP (Not PvsNP.PeNP)
gateNoSolution: PASS — no declaration decides PneNP or PeNP.
gate[library]: PASS — 0 offending declaration(s)
gate[sources]: PASS — 0 offending declaration(s)
```

## How to build and test

```bash
lake build                        # checks every proof, incl. native_decide computations
lake env lean GateNoSolution.lean # no-solution gate (census in the output)
lake exe gate                     # no-solution gate, library + every source file
lake exe test                     # runs the 15 runtime assertions
```

or all of it at once: `./gate.sh`.

Last CI run on Lean 4.36.0 (`lake build` + gates + `lake exe test`): `Build completed successfully (43 jobs)`, `gateNoSolution: PASS`, `gate: PASS`, and `ALL TESTS PASSED` (15/15).

## Trust notes (axiom audit via `#print axioms`)

* `dp_parity`, `dp_histogram`, `parityW_eval` — `propext`, `Quot.sound`, and the
  standard `native_decide` trust axiom (the compiled search was executed by the
  CPU; this is `native_decide`'s documented mechanism).
* `P_subset_NP`, `SAT_in_NP` — `propext`, `Quot.sound` only (no choice).
* `PneNP_iff_not_PeNP` — adds `Classical.choice` (the statement is classical).
* **No `sorry`, no axioms about the conjecture itself.**

## Honest scope notes

1. `minSizeDp_spec` in `PvsNP/Search.lean` formalizes and proves the bridge between
   `minSizeDp` and semantic `MinSize` (via `dp_sound` and `dp_complete` against `FT.LeafOK`).
2. `PvsNP/FormulaShare.lean` proves DAG inclusion-exclusion for `FT` pairs and
   instantiates `WireClusterFrac`, stopping at the tree/DAG vs minimal-circuit and
   explicit-`SAT` gaps documented in that module.
3. `InP`/`InNP` use the cost-model abstraction (poly-bounded cost functions),
   not an explicit Turing-machine model. The two are classically equivalent up to
   polynomial overhead; encoding that translation is out of scope here.
4. The conjecture `PneNP` is stated, never proved: as of today nobody has proved
   it; see the survey for the proven barriers that explain why.

## The cost model is vacuous — machine-checked

`Classes.lean` defines `InP` as "there is a decider `α → Bool` and a polynomial
cost bound".  It never asks the decider to be *computable*, so the definition is
satisfied by any predicate: `PvsNP.Regression.everything_inP` proves `InP L` for
**every** `L`, and `PeNP_of_costModel` derives `PeNP`.

What is now in the development:

| Module | Content |
|---|---|
| `PvsNP/Regression.lean` | `everything_inP`, `PeNP_of_costModel`, `PeNP_true_PneNP_false` |
| `PvsNP/TM.lean` | explicit one-way machine, `runFuel` step function, `PolyTime`, `InP_TM`; `not_decides_diagonal` (no machine decides the diagonal of a complete enumeration); `costModel_is_strictly_wider` |
| `PvsNP/Circuits.lean` | DAG node counting (`nodeSet`/`nodeCount`), `nodeCount_le_size`, `sharing_gain` (a shared gate saves one node) |
| `PvsNP/Bridge.lean` | the canonical Clay statement's *shape*, with `toCanonical : PeNP → Canonical` and `ofCanonical_refutes : Canonical → ¬ PneNP` |

The gate prints this on every build and refuses to claim more than "intact in
shape".  Any future proof of `PneNP` must be posed over `TM.InP_TM`, not `InP`.
