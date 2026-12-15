import PvsNP.FiniteMachine

/-!
# Tape equivalence up to trailing blanks

The zipper representation may store extra blank cells after preparation. This
module relates tapes by the symbol at every position, rather than by literal
list equality. It does not prove that the compiler's prelude establishes the
relation or bound its running time.
-/
namespace PvsNP.FiniteMachine.TapeEquivalence

open PvsNP.FiniteMachine

/-- Read a position in one side of the tape, treating missing cells as blank. -/
def readSide : List Symbol → Nat → Symbol
  | [], _ => .blank
  | a :: _, 0 => a
  | _ :: rest, i + 1 => readSide rest i

def headSide : List Symbol → Symbol
  | [] => .blank
  | a :: _ => a

def tailSide : List Symbol → List Symbol
  | [] => []
  | _ :: rest => rest

def SideEq (a b : List Symbol) : Prop := ∀ i, readSide a i = readSide b i

def TapeEq (a b : Tape) : Prop :=
  a.current = b.current ∧ SideEq a.left b.left ∧ SideEq a.right b.right

/-- Any position in a finite list of blanks reads as blank, including positions
beyond the stored list. -/
theorem readSide_replicate_blank (count index : Nat) :
    readSide (List.replicate count Symbol.blank) index = .blank := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih =>
    cases index with
    | zero => rfl
    | succ index => simpa [List.replicate_succ, readSide] using ih index

/-- Appending any number of explicit blank cells changes no observable symbol. -/
theorem side_append_blanks (xs : List Symbol) (count : Nat) :
    SideEq (xs ++ List.replicate count Symbol.blank) xs := by
  intro index
  induction xs generalizing index with
  | nil => simpa [readSide] using readSide_replicate_blank count index
  | cons a xs ih =>
    cases index with
    | zero => rfl
    | succ index => simpa [readSide] using ih index

theorem sideHead_eq {a b : List Symbol} (h : SideEq a b) : headSide a = headSide b := by
  have h0 := h 0
  cases a <;> cases b <;> simpa [readSide, headSide] using h0

theorem sideTail_eq {a b : List Symbol} (h : SideEq a b) : SideEq (tailSide a) (tailSide b) := by
  intro i
  have hi := h (i + 1)
  cases a <;> cases b <;> simpa [readSide, tailSide] using hi

theorem sideCons_eq {a b : Symbol} {xs ys : List Symbol}
    (h : a = b) (hs : SideEq xs ys) : SideEq (a :: xs) (b :: ys) := by
  intro i
  cases i with
  | zero => simpa [readSide] using h
  | succ i => simpa [readSide] using hs i

theorem write_preserves {a b : Tape} (h : TapeEq a b) (s : Symbol) :
    TapeEq (a.write s) (b.write s) := by
  exact ⟨rfl, h.2.1, h.2.2⟩

theorem shift_left_eq (t : Tape) : t.shift .left =
    ⟨tailSide t.left, headSide t.left, t.current :: t.right⟩ := by
  cases t with
  | mk left current right => cases left <;> rfl

theorem shift_right_eq (t : Tape) : t.shift .right =
    ⟨t.current :: t.left, headSide t.right, tailSide t.right⟩ := by
  cases t with
  | mk left current right => cases right <;> rfl

theorem shift_preserves {a b : Tape} (h : TapeEq a b) (d : Direction) :
    TapeEq (a.shift d) (b.shift d) := by
  obtain ⟨hc, hl, hr⟩ := h
  cases d with
  | stay => exact ⟨hc, hl, hr⟩
  | left =>
    rw [shift_left_eq, shift_left_eq]
    exact ⟨sideHead_eq hl, sideTail_eq hl, sideCons_eq hc hr⟩
  | right =>
    rw [shift_right_eq, shift_right_eq]
    exact ⟨sideHead_eq hr, sideCons_eq hc hl, sideTail_eq hr⟩

/-- Extensionally equivalent tapes produce the same result for every machine,
state, and fuel, including timeout. -/
theorem run_eq_of_tapeEq (m : Machine) :
    ∀ (fuel state : Nat) (a b : Tape), TapeEq a b →
      run fuel m state a = run fuel m state b := by
  intro fuel
  induction fuel with
  | zero => intro state a b h; rfl
  | succ fuel ih =>
    intro state a b h
    have hread : m.lookup state a.current = m.lookup state b.current := by rw [h.1]
    simp only [run, ← hread]
    cases hs : m.lookup state a.current with
    | halt answer => rfl
    | move next written direction =>
      exact ih next _ _ (shift_preserves (write_preserves h written) direction)

end PvsNP.FiniteMachine.TapeEquivalence
