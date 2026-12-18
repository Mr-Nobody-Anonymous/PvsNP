import PvsNP.FiniteMachine
import PvsNP.TapeEquivalence

/-!
# Experimental finite-table verifier compiler

This is an actual finite transition-table construction, not the semantic
reference wrapper. The prefix marks the first subject cell, scans to the
separator, erases the certificate, rewinds, restores the first subject symbol,
and enters a relocated copy of the original machine. Its correctness and time
bounds for arbitrary inputs/machines are OPEN: executable examples are not
proofs, and this module does not establish the compiler obligation or P ⊆ NP.
The tape zipper can retain explicit trailing blanks, so a general proof must
relate tapes extensionally rather than assume their lists are identical.
-/
namespace PvsNP.FiniteMachine.VerifierCompiler

open PvsNP.FiniteMachine

/-- Number of prelude states. Original state `s` is relocated to `9 + s`. -/
def offset : Nat := 9

def relocateAction : Action → Action
  | .halt b => .halt b
  | .move state symbol direction => .move (offset + state) symbol direction

def relocateRow (r : Row) : Row :=
  ⟨relocateAction r.blank, relocateAction r.zero,
   relocateAction r.one, relocateAction r.separator⟩

/-- Skip the remaining subject symbols until the separator. -/
def scanRow (eraseState : Nat) : Row :=
  ⟨.halt false, .move (eraseState - 3) .zero .right,
    .move (eraseState - 3) .one .right, .move eraseState .blank .right⟩

/-- Erase certificate symbols, then turn left at the first blank. -/
def eraseRow (self rewind : Nat) : Row :=
  ⟨.move rewind .blank .left, .move self .blank .right,
    .move self .blank .right, .move self .blank .right⟩

/-- Find the marker, restore the original first symbol and enter the relocated
program. Explicit blank cells left by erasure remain semantically blank. -/
def rewindRow (self : Nat) (first : Symbol) : Row :=
  ⟨.move self .blank .left, .move self .zero .left,
    .move self .one .left, .move offset first .stay⟩

/-- A fixed finite prelude followed by a relocated copy of the source table.
For canonical pairs, no blank appears in the subject or certificate. -/
def compile (m : Machine) : Machine :=
  ⟨[⟨.halt false, .move 1 .separator .right,
       .move 2 .separator .right, .move 3 .separator .right⟩,
    scanRow 4, scanRow 5,
    eraseRow 3 6, eraseRow 4 7, eraseRow 5 8,
    rewindRow 6 .blank, rewindRow 7 .zero, rewindRow 8 .one] ++
      m.rows.map relocateRow⟩

/-- If the relocated table implements every source transition, the two runs
agree for arbitrary fuel and the same tape. This is only the execution part of
the argument: the required lookup premise and prepared-tape relation are not
proved here. -/
theorem run_relocated_of_lookup (source target : Machine)
    (hlookup : ∀ (state : Nat) (symbol : Symbol),
      target.lookup (offset + state) symbol = relocateAction (source.lookup state symbol)) :
    ∀ (fuel state : Nat) (tape : Tape),
      run fuel target (offset + state) tape = run fuel source state tape := by
  intro fuel
  induction fuel with
  | zero => intro state tape; rfl
  | succ fuel ih =>
    intro state tape
    cases h : source.lookup state tape.current with
    | halt answer => simp [run, hlookup, h, relocateAction]
    | move next written direction =>
      simp [run, hlookup, h, relocateAction, ih]

/-- The copied suffix contains the relocated transition for every source
state, including the default rejection behavior for out-of-range states. -/
theorem compile_lookup (m : Machine) (state : Nat) (symbol : Symbol) :
    (compile m).lookup (offset + state) symbol = relocateAction (m.lookup state symbol) := by
  simp only [Machine.lookup, compile]
  rw [List.getElem?_append_right (by simp [offset])]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, offset,
    Nat.add_sub_cancel_left, List.getElem?_map]
  cases h : m.rows[state]? with
  | none => rfl
  | some row => cases symbol <;> rfl

/-- Once execution has entered the copied table on the same tape, the compiled
machine agrees with the source for any fuel, including rejecting and timing
out. This does not prove the prelude produces the required tape. -/
theorem compile_run_relocated (m : Machine) (fuel state : Nat) (tape : Tape) :
    run fuel (compile m) (offset + state) tape = run fuel m state tape :=
  run_relocated_of_lookup m (compile m) (compile_lookup m) fuel state tape

/-- The relocated execution also works on extensionally equivalent tapes. The
preparation invariant establishing such equivalence remains open. -/
theorem compile_run_equivalent (m : Machine) (fuel state : Nat) (prepared original : Tape)
    (h : TapeEquivalence.TapeEq prepared original) :
    run fuel (compile m) (offset + state) prepared = run fuel m state original := by
  rw [compile_run_relocated]
  exact TapeEquivalence.run_eq_of_tapeEq m fuel state prepared original h

/-- Empirical transition-count candidate, not yet proved for all inputs. -/
def preparationFuel (x c : List Bool) : Nat := 2 * (x.length + c.length) + 3

example : runInput (compile returnToFirst) 32 (pairInput [true, false] [true, true]) =
    some true := by decide
example : runInput (compile returnToFirst) 32 (pairInput [false, true] [true, false]) =
    some false := by decide
example : runInput (compile returnToFirst) 32 (pairInput [] [true, true]) =
    some false := by decide
example : runInput (compile returnToFirst) 2 (pairInput [true] [true]) = none := by decide

end PvsNP.FiniteMachine.VerifierCompiler
