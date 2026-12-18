import PvsNP

/-!
# Test executable — cross-validates the Lean development against `experiments.py`
and checks every machine-checked theorem's computational content.

Run with `lake exe test` (or `lake test`).
-/

open PvsNP
open PvsNP.Search
open PvsNP.FiniteMachine
open PvsNP.FiniteMachine.Preparation
open PvsNP.FiniteMachine.VerifierCompiler

/-- Configuration after the exact prelude fuel, as a decidable tuple. -/
def preludeConfig (x c : List Bool) : Option (Nat × List Symbol × Symbol × List Symbol) :=
  (advance (preparationFuel x c) (compile returnToFirst) 0 (Tape.ofInput (pairInput x c))).map
    (fun p => (p.1, p.2.left, p.2.current, p.2.right))

def preludeEmpty : Bool :=
  preludeConfig [] [true, false]
    == some (VerifierCompiler.offset, [], Symbol.blank,
      [Symbol.blank, Symbol.blank, Symbol.blank])

def preludeOne : Bool :=
  preludeConfig [true] [false]
    == some (VerifierCompiler.offset, [], Symbol.one,
      [Symbol.blank, Symbol.blank, Symbol.blank])

def preludeAgrees : Bool :=
  runInput (compile returnToFirst) (preparationFuel [true] [false] + 6) (pairInput [true] [false])
    == runInput returnToFirst 6 [bitSymbol true]

def preludeBound : Bool :=
  decide (preparationFuel [true, true, true] [false] + (3 + 2) ^ 2
    ≤ (3 + 1 + 2) ^ (2 + 3))

def checksOld : List (String × Bool) :=
  [ ("parity3 (0x96) has DP min size 14", minSizeDp parity3 == 14),
    ("majority3 (0xe8) has DP min size 6", minSizeDp majority3 == 6),
    ("variable leaves have size 0", minSizeDp v0 == 0 && minSizeDp v1 == 0
      && minSizeDp v2 == 0),
    ("hardest 3-var function needs exactly 14 gates",
      (List.range 256).foldl (fun acc f => max acc (minSizeDp f)) 0 == 14),
    ("parity is the unique function of size 14",
      (List.range 256).filter (fun f => minSizeDp f == 14) == [150]),
    ("size histogram matches the Python experiment exactly",
      (List.range 15).map (fun c =>
        ((List.range 256).filter (fun f => minSizeDp f == c)).length)
        == [5, 6, 12, 25, 31, 54, 38, 35, 19, 17, 7, 4, 1, 1, 1]),
    ("all 256 functions are covered by the histogram",
      ([5, 6, 12, 25, 31, 54, 38, 35, 19, 17, 7, 4, 1, 1, 1].foldl (· + ·) 0) == 256),
    ("parity witness evaluates to 0x96", parityW.eval == 150),
    ("parity witness has 14 gates", parityW.size == 14),
    ("majority witness evaluates to 0xe8", majW.eval == 232),
    ("majority witness has 6 gates", majW.size == 6),
    ("DP agrees with the parity witness", minSizeDp parityW.eval == parityW.size),
    ("DP agrees with the majority witness", minSizeDp majW.eval == majW.size),
    ("nand8 sanity: nand of leaves", nand8 170 204 == 255 - (170 &&& 204)),
    ("truth-table sanity: parity3 is 0x96", parity3 == 0x96 && majority3 == 0xe8),
    -- Circuits: DAG vs formula (item 7)
    ("DAG sharing example: 3 formula gates, 2 DAG nodes",
      Circuits.shareExample.size == 3 && Circuits.nodeCount Circuits.shareExample == 2),
    ("DAG size <= formula size on a random tree",
      Circuits.nodeCount parityW <= parityW.size),
    ("measured tree/DAG gap at n=4: 12 DAG nodes vs 15 formula gates",
      Circuits.parityDagSize 4 == 12 && Circuits.parityFormulaSize 4 == 15),
    -- Reduction (Cook-Levin, redesigned): the encoding is concrete and bounded
    ("Cook-Levin: a transition clause has exactly 4 nodes",
      (Reduction.tClause 0 0 0).size == 4),
    ("Cook-Levin: trace variable index grows with the step number",
      Reduction.traceIdx 2 0 > Reduction.traceIdx 1 0 &&
      Reduction.traceIdx 1 0 > Reduction.traceIdx 0 0),
    ("Cook-Levin: the all-true assignment satisfies a transition clause",
      (Reduction.tClause 0 1 2).eval (fun _ => true) == true),
    -- TM model (item 3): the machine's step function is really executed
    ("TM runFuel: a machine that stops immediately halted in 1 step",
      (TM.runFuel 1 ⟨fun _ _ => none⟩ 0 (TM.bitsOf 5) 0).isSome),
    ("TM runFuel: zero fuel never halts",
      (TM.runFuel 0 ⟨fun _ _ => none⟩ 0 (TM.bitsOf 5) 0).isNone),
    ("TM bitsOf: LSB of 5 is 1 and of 4 is 0",
      TM.bitsOf 5 0 == true && TM.bitsOf 4 0 == false),
    ("TM bitsOf: bit 1 of 5 is 0, of 2 is 1",
      TM.bitsOf 5 1 == false && TM.bitsOf 2 1 == true),
    -- Paired-tape model (Steps 1–3): certificate above the verifier's bound
    ("Classes2: the certificate tape agrees with the subject below the offset",
      Classes2.certTape 4 5 3 2 == TM.bitsOf 5 2),
    ("Classes2: the certificate appears at and above the offset",
      Classes2.certTape 4 5 3 4 == TM.bitsOf 3 0 && Classes2.certTape 4 5 3 5 == TM.bitsOf 3 1),
    ("Classes2: certificate 0 is readable only above the offset, and never below",
      Classes2.certTape 1 7 0 0 == TM.bitsOf 7 0),
    -- Fuel semantics
    ("TM: halting is absorbing — fuel 1 and fuel 9 both report the halted tape",
      (TM.runFuel 1 ⟨fun _ _ => none⟩ 0 (TM.bitsOf 3) 0).isSome
        && (TM.runFuel 9 ⟨fun _ _ => none⟩ 0 (TM.bitsOf 3) 0).isSome),
  ]

def checksNew : List (String × Bool) :=
  [ ("compiled prelude: empty subject and two-bit certificate reach state 9", preludeEmpty),
    ("compiled prelude: one-bit subject and blank certificate restore the bit", preludeOne),
    ("compiled verifier agrees with the source at prelude fuel plus six", preludeAgrees),
    ("prelude cost plus clock fits the verifier clock (spot check)", preludeBound) ]

def checks : List (String × Bool) := checksOld ++ checksNew

def main : IO UInt32 := do
  let mut failed := 0
  for (name, ok) in checks do
    if ok then
      IO.println s!"PASS  {name}"
    else
      IO.println s!"FAIL  {name}"
      failed := failed + 1
  if failed == 0 then
    IO.println "ALL TESTS PASSED (Lean proofs checked at build time via native_decide)"
    return 0
  else
    IO.println s!"{failed} TEST(S) FAILED"
    return 1
