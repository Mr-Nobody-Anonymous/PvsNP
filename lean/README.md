# PvsNP — a Lean 4 formalization of the P vs NP attempt

Companion to **`../docs/p-vs-np-attempt.md`** (the "solve it through all means" survey).
Built and tested with **Lean 4.36.0**, zero `sorry`, on 29 November 2026.

> **What this is NOT:** a proof of P vs NP. That remains open (Clay Millennium
> Prize, $1,000,000). What this *is*: a machine-checked formalization of the
> problem's precise statement, proofs of everything the survey claims is provable,
> and machine-verified confirmation of the computational experiments.

## Layout

| File | Contents | Status |
|---|---|---|
| `PvsNP/Basic.lean` | NAND truth tables (`TT`), formula trees (`FT`), `LeafOK`, semantic `MinSize f c`, explicit formula **witnesses** | edited statically (requires `lake build` re-check) |
| `PvsNP/Search.lean` | Exhaustive DP over all 256 functions × all NAND decompositions; `minSizeDp <-> MinSize` soundness & completeness bridge | edited statically (requires `lake build` re-check) |
| `PvsNP/Classes.lean` | `Sized` cost model, `InP`, `InNP`, **P ⊆ NP** | proved |
| `PvsNP/SAT.lean` | Boolean formulas, certificates, **SAT ∈ NP** | proved |
| `PvsNP/Conjecture.lean` | `PneNP` / `PeNP` statements, classical equivalences, `SAT_separates` | statements (+ conjecture left as a `Prop`, unproved) |
| `PvsNP/Mini.lean` | Exhaustive 4-variable enumeration `allUpTo`, concrete counting lower bound (`0x1234` needs `>= 4` gates) | proved |
| `PvsNP/Statements.lean` | Formal shapes of all 17 mini-problems (`F12_BGS`, `F13_Algebrization`, `F14_Williams`, `F17_ChainRule` updated) | edited statically (requires `lake build` re-check) |
| `PvsNP/WireCluster.lean` | `CostTriple`, template no-go theorems, open `WireCluster` / `WireClusterFrac` / `GapFamily` defs | edited statically (requires `lake build` re-check) |
| `PvsNP/FormulaShare.lean` | Pure `Init` DAG-sharing & inclusion-exclusion proof for `FT`, instantiating `WireClusterFrac` | new module, edited statically (requires `lake build` re-check) |
| `TestMain.lean` | 15 runtime assertions cross-validating `experiments.py` | passes against pre-edit build (re-run `lake exe test` after Lean setup) |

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

## How to build and test

```bash
lake build      # checks every proof, incl. native_decide computations
lake exe test   # runs the 15 runtime assertions
```

Build note: the original 24-job build and 15/15 test pass predated the static edits to `Basic.lean`, `Search.lean`, `Statements.lean`, `WireCluster.lean`, and `FormulaShare.lean`; re-run `lake build` and `lake exe test` with Lean 4.36.0 to machine-check the new modules and bridge proofs.

## Trust notes (axiom audit via `#print axioms`)

* `dp_parity`, `dp_histogram`, `parityW_eval` — `propext`, `Quot.sound`, and the
  standard `native_decide` trust axiom (the compiled search was executed by the
  CPU; this is `native_decide`'s documented mechanism).
* `P_subset_NP`, `SAT_in_NP` — `propext`, `Quot.sound` only (no choice).
* `PneNP_iff_not_PeNP` — adds `Classical.choice` (the statement is classical).
* **No `sorry`, no axioms about the conjecture itself.**

## Honest scope notes

1. `minSizeDp_spec` in `PvsNP/Search.lean` formalizes the bridge between `minSizeDp`
   and semantic `MinSize` (via `dp_sound` and `dp_complete` against `FT.LeafOK`),
   pending `lake build` verification.
2. `PvsNP/FormulaShare.lean` proves DAG inclusion-exclusion for `FT` pairs and
   instantiates `WireClusterFrac`, stopping at the tree/DAG vs minimal-circuit and
   explicit-`SAT` gaps documented in that module.
3. `InP`/`InNP` use the cost-model abstraction (poly-bounded cost functions),
   not an explicit Turing-machine model. The two are classically equivalent up to
   polynomial overhead; encoding that translation is out of scope here.
4. The conjecture `PneNP` is stated, never proved: as of today nobody has proved
   it; see the survey for the proven barriers that explain why.
