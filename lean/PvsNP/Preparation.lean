import PvsNP.VerifierCompiler

/-!
# Preparation routine: scanning phase

The lemmas here concern the finite-table compiler's actual prelude. They do not
by themselves prove erasure, rewinding, whole-prelude correctness or cost.
-/
namespace PvsNP.FiniteMachine.Preparation

open PvsNP.FiniteMachine
open PvsNP.FiniteMachine.VerifierCompiler
open PvsNP.FiniteMachine.TapeEquivalence

/-- Execute exactly `fuel` move transitions and return the resulting state and
tape. Encountering a halt early returns `none`. -/
def advance : Nat → Machine → Nat → Tape → Option (Nat × Tape)
  | 0, _, state, tape => some (state, tape)
  | fuel + 1, m, state, tape =>
    match m.lookup state tape.current with
    | .halt _ => none
    | .move next written direction =>
      advance fuel m next ((tape.write written).shift direction)

/-- Put the first symbol of a finite rightward sequence under the head. -/
def tapeFrom (left cells : List Symbol) : Tape :=
  ⟨left, headSide cells, tailSide cells⟩

theorem tapeFrom_cons (left : List Symbol) (a : Symbol) (rest : List Symbol) :
    tapeFrom left (a :: rest) = ⟨left, a, rest⟩ := rfl

theorem shift_right_from (left rest : List Symbol) (a : Symbol) :
    (Tape.shift ⟨left, a, rest⟩ .right) = tapeFrom (a :: left) rest := by
  cases rest <;> rfl

/-- In either input-scan state, every input bit is copied unchanged and the
head moves one cell to the right. -/
theorem scan_bit (m : Machine) (scan : Nat) (h : scan = 1 ∨ scan = 2) (bit : Bool) :
    (compile m).lookup scan (bitSymbol bit) = .move scan (bitSymbol bit) .right := by
  rcases h with rfl | rfl <;> cases bit <;> rfl

/-- For any input suffix, the scan phase preserves each bit, moves across all
of them, and stops with the separator under the head. The reversed traversed
suffix sits to the left, as required by the zipper representation. -/
theorem scan_reaches_separator (m : Machine) (scan : Nat) (h : scan = 1 ∨ scan = 2)
    (xs : List Bool) : ∀ (left suffix : List Symbol),
    advance xs.length (compile m) scan
      (tapeFrom left (xs.map bitSymbol ++ .separator :: suffix)) =
    some (scan, ⟨(xs.map bitSymbol).reverse ++ left, .separator, suffix⟩) := by
  induction xs with
  | nil =>
    intro left suffix
    simp [advance, tapeFrom, headSide, tailSide]
  | cons bit xs ih =>
    intro left suffix
    simp only [List.length_cons, List.map_cons, List.cons_append, advance, tapeFrom_cons]
    rw [scan_bit m scan h bit]
    simp only [Tape.write]
    rw [shift_right_from]
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (bitSymbol bit :: left) suffix

/-- In each erasure state, a certificate bit is replaced by a blank and the
head moves right, keeping the same state. -/
theorem erase_bit (m : Machine) (erase : Nat)
    (h : erase = 3 ∨ erase = 4 ∨ erase = 5) (bit : Bool) :
    (compile m).lookup erase (bitSymbol bit) = .move erase .blank .right := by
  rcases h with rfl | rfl | rfl <;> cases bit <;> rfl

/-- Given the head at the beginning of a certificate, the erasure phase
replaces every certificate bit by a blank, leaves the pre-existing left side
unchanged behind those blanks, and reaches the blank immediately after the
certificate. This covers exactly `xs.length` move transitions; the subsequent
turn and rewind are separate obligations. -/
theorem erase_reaches_blank (m : Machine) (erase : Nat)
    (h : erase = 3 ∨ erase = 4 ∨ erase = 5) (xs : List Bool) : ∀ left : List Symbol,
    advance xs.length (compile m) erase (tapeFrom left (xs.map bitSymbol)) =
      some (erase, tapeFrom ((List.replicate xs.length Symbol.blank).reverse ++ left) []) := by
  induction xs with
  | nil =>
    intro left
    simp [advance]
  | cons bit xs ih =>
    intro left
    simp only [List.length_cons, List.map_cons, advance, tapeFrom_cons]
    rw [erase_bit m erase h bit]
    simp only [Tape.write]
    rw [shift_right_from]
    simpa only [List.length_cons, List.replicate_succ, List.reverse_cons,
      List.append_assoc, List.singleton_append] using ih (Symbol.blank :: left)

end PvsNP.FiniteMachine.Preparation
