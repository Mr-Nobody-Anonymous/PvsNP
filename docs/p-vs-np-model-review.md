# Model review and remaining work

P vs NP remains open. The present repository does **not** establish an
implementation of the standard P and NP classes, or a bridge to one. A theorem
about a different model can be correct without being a theorem about those
classes. Earlier claims of a faithful or completed model fix are withdrawn.

## Findings

1. `TM.Machine.next` is an arbitrary Lean function. The type provides neither a
   finite transition table nor an effective code. A mere name or a diagonal
   argument cannot establish effectiveness. Replacing it with a finite-support
   proposition alone would also not supply executable machine code in the
   structure. The theorem named `Machines.model_is_faithful` assumes a surjective
   enumeration and concludes only that the old cost class contains a language
   outside `InP_m`. It proves no equivalence to standard complexity classes.
2. In `TM.runFuel` the head always moves right and the result is cell 0. A
   non-halting transition at the first step is the only transition that can
   change cell 0; if the first step halts it remains the original bit. Thus,
   among inputs on which a fixed machine halts, its answer depends only on the
   initial first bit. A decider in this model cannot even distinguish binary 0
   from binary 2. Length-based bounds alone cannot fix this model.
3. `TM.PolyTime`, `Machines`, and `Classes2` bound time using the numeric value,
   not the number of input bits. `Machines.InNP_m` has unbounded certificates
   and `(x,c) ↦ 4096*x+c` is not injective: `(0,4096)` and `(1,0)` collide.
4. `Classes2.certTape B n c` overwrites all subject bits at and beyond `B`;
   the pair encoding is not generally injective (at `B = 1`, subjects 0 and 2
   with certificate 0 yield identical tapes). In `InNP_v`, the offset equals
   the verifier fuel, so no run reads certificate bits. Its inclusion theorem
   is about this particular class, not standard NP. The backward direction
   uses `certTape_below` for an arbitrary certificate, not only zero: whether
   Lean accepts that theorem and whether it defines standard NP are separate
   questions.
5. `Reduction.encode_complete` proves that every resulting formula is
   satisfiable. There is no acceptance iff satisfiability result and hence no
   Cook–Levin reduction here. SAT work should follow, not precede, the model
   repair and the bridge.

`tests/test_model_review.py` checks concrete examples from points 2–4. Those
Python tests are illustrations, not kernel-checked proofs of these findings.

## Established formalization examined

At commit `603053dc267cf3efe422f438eb78098c0ececd6f` of
[lean-dojo/LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/603053dc267cf3efe422f438eb78098c0ececd6f/Problems/PVersusNP/Millennium.lean),
`Millennium.InPolynomialTime` uses mathlib's `TM2ComputableInPolyTime`;
`InNondeterministicPolynomialTime` uses finite certificate strings, a length
bound, and a polynomial-time checking relation. `pair_encoding` uses a tagged
separator and provides parsing results. This is a concrete candidate for reuse,
not an equivalence proof for our definitions. Its checked-in toolchain is Lean
4.31.0, versus 4.36.0 here; the dependencies and compatibility must be resolved
and the exact version pinned before integration. We have not built that project
or verified its dependencies in this workspace.

## Required next steps, in order

- Adopt a pinned, successfully built established model, or implement a finite
  transition table and a two-way or multi-tape machine with effective execution.
- Work with finite strings and their lengths; give a uniquely decodable input and
  certificate encoding with a decoder and round-trip proofs. Bound witness length
  by a polynomial in input length and require the verifier to halt on *all*
  inputs and certificates in polynomial time. Preserve both completeness and
  soundness of acceptance.
- Prove basic examples and `P ⊆ NP` for those definitions. Prove both directions
  of any claimed correspondence with the pinned established formalization,
  including encoding and polynomial-time simulation costs. Merely importing a
  definition or checking a name is not a correspondence proof.
- Only after that, implement and prove an acceptance-preserving polynomial-time
  reduction to SAT, with both soundness and completeness. Cook–Levin is not
  required to state P vs NP.

## Verification in this workspace

The Python regression examples pass. A source-built bootstrap Lean compiler was
subsequently used to check the separate prototype as described below; no full
project build or gate run is claimed. GitHub Actions
run [49276853908](https://github.com/Mr-Nobody-Anonymous/PvsNP/actions/runs/49276853908)
reports success on commit `84e63e6bc83029816f1f45278473ce7ebcb33f18`; that is
historical evidence for that commit, not a build of the current workspace, and
it does not prove semantic adequacy. The previously reported census was 17; it
has not been remeasured here. No new axioms or `sorry`s have been added.

## Prototype added: finite table and two-way tape

`lean/PvsNP/FiniteMachine.lean` introduces a separate prototype: finite lists of
transition rows, a two-way zipper tape, explicit halting answers, and fuel-limited
execution. An invalid state rejects; fuel exhaustion is not rejection. Inputs and
certificates are bit lists separated by a distinct symbol; `decodePair` rejects
blanks, missing separators, and extra separators. The prototype class definitions
bound time and witness length by powers of string lengths and require the
verifier to halt for every input and certificate. These definitions do not replace
the legacy classes and are **not yet proved equivalent to standard P or NP**.

The Lean file now includes general proofs of decoding round-trip and injectivity,
halting monotonicity for one extra fuel step, simple P/NP membership examples,
and a conditional inclusion theorem. These were checked with a source-built
Lean 4.36.0-pre bootstrap compiler and its freshly built `Init` library. The
compiler construction assumed by that inclusion theorem has **not** been proved;
the theorem is not an unconditional `P ⊆ NP`. A full project build and gate run
with the pinned release toolchain have not yet been performed.
In particular the finite-table program must be shown to simulate and be simulated
by the established TM2 model with polynomial overhead; neither direction has
been proved. The Python reference interpreter is independent code rather than a
verified extraction. Its finite exhaustive encoding checks and machine examples
pass, but do not establish those general theorems or Lean/Python equivalence.


### Latest verification and remaining obligations

The official v4.36.0 source bootstrap (compiler reports 4.36.0-pre) was built
locally with the built-in bignum implementation, and its source-built `Init`
library was used to type-check `PvsNP/FiniteMachine.lean`. This is not a fresh
`lake build` of the whole project or a check using an official release binary.
`DeciderToVerifier` is an explicit *unproved proposition*, not an axiom: it
requires a finite-table compiler that ignores a certificate and preserves
answers with the specified bounds for every input and certificate.
`P_subset_NP_of_compiler` depends on that assumption. Unconditional inclusion,
polynomial overhead for simulation in both directions to the reference model,
and a sound and complete SAT reduction remain open. The proof examples establish
only the specific prototype claims that they state.

### Pinned release build and restricted compiler

GitHub Actions run [49555162908](https://github.com/Mr-Nobody-Anonymous/PvsNP/actions/runs/49555162908)
passed the **full project build**, gate, Lean test executable, and Python
experiments with the repository-pinned Lean 4.36.0 on commit `3762236`. The
gate census for that run was 17 declarations. This result checks the development
as written; it does not certify that the experimental definitions are standard
P and NP. The source and this audit are now published on the session branch.

`compileInitialHalt` implements an actual decider-to-verifier compiler only for
machines whose initial transition halts on every symbol. The checked theorem
`compileInitialHalt_correct` proves that its output agrees with the original
on every input and certificate with positive fuel. `initialHalt_inNP` proves the
restricted-family inclusion with a one-step verifier and empty certificate.
This is **not** the general compiler: in particular it does not simulate even
one head movement. The Python reference implementation tests all 16 initial
halting rows and all pairs of bit strings of length at most three, but remains
independent of the Lean implementation.

Still required: construct and verify the compiler for arbitrary polynomial-time
finite-table deciders; prove the unconditional prototype `P ⊆ NP`; establish
polynomial-overhead simulations in both directions against a pinned established
model; and only then handle SAT membership and a sound, complete Cook–Levin
reduction. None of those items is asserted by the restricted theorem above.

### One-move compiler

`oneRightDecider` is a larger but still restricted family: its first transition
copies the scanned symbol and moves the head one cell to the right, then its
second transition halts with an answer determined by the scanned symbol.
`compileOneRight` constructs a verifier that ignores the certificate. For an
empty input, the verifier halts immediately with the answer the decider obtains
from the blank second cell; for a nonempty input it moves right and interprets
the separator as the blank after the input. `compileOneRight_correct` proves
answer preservation for every input, certificate, and sufficient fuel.
`oneRightDecider_halts` proves the two-transition bound and
`oneRightDecider_inNP` proves the resulting language belongs to the prototype
NP with linear verifier fuel and the empty certificate. These theorems do not
cover arbitrary transitions, arbitrary running times, or standard-model
equivalence.

The Python tests exhaustively cover all 16 choices of second-state answers,
all input/certificate strings of length at most four, and both two and five
units of verifier fuel. They are independent examples, not a Python/Lean
correctness proof. The full pinned Lean 4.36.0 build, gate, and tests passed in
[CI run 49611584439](https://github.com/Mr-Nobody-Anonymous/PvsNP/actions/runs/49611584439)
on commit `901007d`; the new proof was not checked against an established
complexity model. The gate's census remains 17.

### Arbitrary-step semantic reference

`PvsNP/Simulator.lean` factors the prototype's transition operation into
`step` and an iterative `simulate`. The theorem `simulate_eq_run` uses induction
on fuel to prove equality with the existing `run` for *every* machine, state,
tape, and fuel, including timeout. `referenceVerifier_correct` composes this
with the pair-decoding theorem: on a canonical pair its answer, rejection, or
timeout equals the original machine's for every certificate and every fuel.
`certificate_irrelevant` states the same certificate independence directly.

This is a **semantic reference specification**, not the requested finite-table
compiler. The simulator executes the original transition function via Lean's
`step`; the wrapper uses Lean's `decodePair` and constructs a new tape. Neither
has been compiled to a finite-table machine or assigned a verified preprocessing
cost. Equality in the semantic fuel parameter is not a polynomial-overhead
proof for a physical verifier. Constructing that compiler, proving its initial
configuration and per-step simulation invariant, and accounting for decoding,
tape access, and program-size constants remain open. Hence the conditional
`P_subset_NP_of_compiler` remains conditional and there is still no bridge to
standard complexity classes or valid SAT reduction.

Python tests compare two independently structured interpreters on 400 seeded
random finite tables, fuels 0–15, and varying subjects and certificates. Such
examples are regression tests, not proofs about Lean or about all machines.
The pinned Lean 4.36.0 full build and gate passed for the simulator in
[CI run 49614090669](https://github.com/Mr-Nobody-Anonymous/PvsNP/actions/runs/49614090669)
on commit `51146e9`; the gate census was 17.

### Finite-table compiler candidate and relocated execution

`PvsNP/VerifierCompiler.lean` now contains a **finite-table construction** for
an arbitrary source table: a nine-state prelude marks the first input cell,
scans to the separator, erases the certificate, rewinds, restores the first
symbol, and enters a relocated copy of the source program. Relocating state
numbers preserves default rejection for source states outside the finite table.
This is code for the general construction, not a completed correctness proof.

Lean checks `compile_lookup`: every transition of the relocated table matches
the source, including invalid-state rejection. It also checks
`compile_run_relocated`: by induction on fuel, starting the compiled machine in
the relocated state **on the same tape** gives the same result as the source for
any number of steps. This is a theorem about the actual finite tables, not just
the earlier Lean-level reference function.

The critical missing bridge is the **prelude invariant**: show for every
canonical subject/certificate pair that preparation terminates at the relocated
initial state with a tape equivalent to the subject tape. The zipper can contain
extra explicitly represented blanks, so literal tape equality is not generally
available; a pointwise equivalence and its preservation under writes and head
movements are needed. The candidate preparation count is
`2 * (x.length + c.length) + 3` transitions, but it is **not proved** for all
inputs. Consequently total polynomial overhead, `DeciderToVerifier`, and the
prototype's unconditional `P ⊆ NP` remain open. A bridge to a standard model and
SAT/Cook–Levin also remain open.

The independent Python mirror is tested on 160 seeded random source tables,
five subjects, four certificates, and 15 fuel values (48,000 comparisons),
including invalid states and all head directions. These tests found an incorrect
scan-state offset during development; it was corrected before the current
checks. Such testing does not prove the Lean construction correct, and Lean has
not checked a correspondence between the two implementations. The full pinned
Lean 4.36.0 build and gate passed in
[CI run 49616978661](https://github.com/Mr-Nobody-Anonymous/PvsNP/actions/runs/49616978661)
on commit `b980a56`; the gate census was 17.

### Preparation proof stages and tape equivalence

The following are now checked Lean theorems, not merely Python examples:

- `TapeEquivalence.TapeEq` identifies tapes that differ only by extra stored
  blank cells. Writes and shifts preserve it; `run_eq_of_tapeEq` proves equal
  results for every fuel. `compile_run_equivalent` extends the earlier relocated
  execution theorem to equivalent, not just identical, tapes.
- `Preparation.scan_reaches_separator` proves that the input-scan phase copies
  an arbitrary bit suffix unchanged and reaches the separator in exactly its
  length in moves. `erase_reaches_blank` proves that the eraser blanks an
  arbitrary certificate in exactly its length in moves.
- `rewind_reaches_marker` proves that the rewind phase crosses any finite run of
  non-marker symbols unchanged and reaches the marker in exactly that run's
  length in moves. Separate checked lemmas cover the initial marker, transition
  at the delimiter, turning at the blank, and restoration of each initial bit.
- `run_after_advance` connects a completed sequence of move transitions to a
  subsequent run. `compiler_correct_of_preparation` combines it with relocated
  execution **assuming** the complete prelude reaches an equivalent tape in
  `preparationFuel`; it does not discharge that assumption.

### Whole-prelude composition, cost, and the class-level bound

The composition that was open above is now machine-checked for **every** input
and certificate, including both empty cases:

- `Preparation.prepare_empty`, `prepare_zero`, `prepare_one` compose the initial
  marker, the scan, delimiter removal, certificate erasure, the turn, the rewind
  and the first-symbol restoration, each with the exact combined transition
  count. `prepare_general` covers an arbitrary pair by case analysis on the
  subject, so no fixed-size input is special-cased.
- `Preparation.preparedTape_equiv` shows the resulting tape is extensionally
  equivalent to `Tape.ofInput (x.map bitSymbol)`: the stored cells are the
  subject bits followed only by blanks.
- `Preparation.compile_correct` therefore states, with no hypothesis left over,
  that for all `x`, `c` and `fuel`:
  `runInput (compile m) (preparationFuel x c + fuel) (pairInput x c) =
   runInput m fuel (x.map bitSymbol)`, with
  `preparationFuel x c = 2 * (x.length + c.length) + 3`.
- `CompilerBound.preparation_bound` proves
  `preparationFuel x c + (x.length + 2) ^ k ≤ (x.length + c.length + 2) ^ (k + 3)`,
  so the prelude plus a `(n + 2) ^ k` decider clock is itself polynomial in the
  encoded pair length. `CompilerBound.deciderToVerifier` discharges the explicit
  obligation `DeciderToVerifier` with exponent `k + 3`, and
  `CompilerBound.P_subset_NP_prototype` is unconditional **for the prototype
  class definitions** `InP` and `InNP`.

That last point is the important scope limit: `InP`/`InNP` here are defined by
`(length + 2) ^ k` fuel over the finite-table machine. Nothing in this repository
proves those classes coincide with standard P and NP, so
`P_subset_NP_prototype` is a sanity check on the definitions, **not** a proof of
the standard inclusion, and no statement about P versus NP follows.

CI now also fails if a `sorry` appears among the audited declarations
(`sorryAx` in the build log) or if a `sorry`/`axiom` declaration is added to the
finite-machine sources; the audited results are `deciderToVerifier`,
`P_subset_NP_prototype`, `preparation_bound`, `compile_correct` and
`prepare_general`.

### What remains open

- **Standard-model equivalence**: no theorem relates this finite-table machine
  (fuel = transition lookups, four-symbol tape, halting on invalid states) to a
  published formalization such as the lean-dojo `TM2` development, and no
  polynomial-overhead simulation to a binary or random-access model is proved.
  Even an internal restatement of the zipper as a total cell map on `Int` is not
  currently checked: an attempt at that bridge in this branch did not close its
  shift lemmas and was withdrawn rather than left unproved.
- **Cook–Levin against these definitions**: this repository's `Reduction.lean`
  is the earlier machine-free construction; no reduction from SAT to `InP` over
  the finite-table classes is proved here.
- **The conjecture itself**: `PneNP` remains open; the gate census of 17 counts
  conjecture-mentioning declarations, not solved problems or progress.

P vs NP remains unsolved. The full pinned build, gate, axiom audit and tests are
recorded in the CI run linked from `README.md`.
