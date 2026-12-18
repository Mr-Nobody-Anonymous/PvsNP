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

/-- Concatenating two sequences of move transitions agrees with executing them
one after the other. A halt in either sequence is preserved as `none`. -/
theorem advance_add (m : Machine) : ∀ (first second state : Nat) (tape : Tape),
    advance (first + second) m state tape =
      (advance first m state tape).bind (fun p => advance second m p.1 p.2) := by
  intro first
  induction first with
  | zero =>
    intro second state tape
    simp [advance]
  | succ first ih =>
    intro second state tape
    cases hs : m.lookup state tape.current with
    | halt answer => simp [Nat.succ_add, advance, hs]
    | move next written direction => simp [Nat.succ_add, advance, hs, ih]

/-- A completed sequence of preparation moves can be followed by an arbitrary
run; no answer is lost or invented by splitting the available fuel. -/
theorem run_after_advance (m : Machine) :
    ∀ (steps fuel state next : Nat) (tape prepared : Tape),
      advance steps m state tape = some (next, prepared) →
      run (steps + fuel) m state tape = run fuel m next prepared := by
  intro steps
  induction steps with
  | zero =>
    intro fuel state next tape prepared h
    simp only [advance, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Nat.zero_add]
  | succ steps ih =>
    intro fuel state next tape prepared h
    cases hs : m.lookup state tape.current with
    | halt answer => simp [advance, hs] at h
    | move state' written direction =>
      simp only [advance, hs] at h
      simpa only [Nat.succ_add, run, hs] using
        ih fuel state' next ((tape.write written).shift direction) prepared h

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

/-- Put the first symbol of a leftward sequence under the head. -/
def tapeFromLeft (cells right : List Symbol) : Tape :=
  ⟨tailSide cells, headSide cells, right⟩

theorem tapeFromLeft_cons (a : Symbol) (rest right : List Symbol) :
    tapeFromLeft (a :: rest) right = ⟨rest, a, right⟩ := rfl

theorem shift_left_from (rest right : List Symbol) (a : Symbol) :
    (Tape.shift ⟨rest, a, right⟩ .left) = tapeFromLeft rest (a :: right) := by
  cases rest <;> rfl

/-- The rewind states move left over non-marker cells without changing them. -/
theorem rewind_symbol (m : Machine) (rewind : Nat)
    (h : rewind = 6 ∨ rewind = 7 ∨ rewind = 8) (symbol : Symbol)
    (hSymbol : symbol ≠ .separator) :
    (compile m).lookup rewind symbol = .move rewind symbol .left := by
  rcases h with rfl | rfl | rfl <;> cases symbol <;>
    simp_all [compile, Machine.lookup, rewindRow, Row.lookup]

/-- Starting at a finite run of non-marker symbols followed by the start
marker, the rewind phase returns the head to that marker without changing
those symbols. Its cost is exactly the length of the run. Restoring the first
symbol and the complete prelude are separate obligations. -/
theorem rewind_reaches_marker (m : Machine) (rewind : Nat)
    (h : rewind = 6 ∨ rewind = 7 ∨ rewind = 8) (xs : List Symbol)
    (hxs : ∀ symbol ∈ xs, symbol ≠ .separator) :
    ∀ (left right : List Symbol),
      advance xs.length (compile m) rewind
        (tapeFromLeft (xs ++ .separator :: left) right) =
      some (rewind, ⟨left, .separator, xs.reverse ++ right⟩) := by
  induction xs with
  | nil =>
    intro left right
    simp [advance, tapeFromLeft, headSide, tailSide]
  | cons symbol xs ih =>
    intro left right
    have ha : symbol ≠ .separator := hxs symbol (by simp)
    have ht : ∀ a ∈ xs, a ≠ .separator := by
      intro a ha'
      exact hxs a (by simp [ha'])
    simp only [List.length_cons, List.cons_append, advance, tapeFromLeft_cons]
    rw [rewind_symbol m rewind h symbol ha]
    simp only [Tape.write]
    rw [shift_left_from]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih ht left (symbol :: right)

/-- On the start marker, each rewind state restores the remembered first
symbol and enters the relocated initial state in one move. -/
theorem restore_empty (m : Machine) (left right : List Symbol) :
    advance 1 (compile m) 6 ⟨left, .separator, right⟩ =
      some (offset, ⟨left, .blank, right⟩) := rfl

theorem restore_zero (m : Machine) (left right : List Symbol) :
    advance 1 (compile m) 7 ⟨left, .separator, right⟩ =
      some (offset, ⟨left, .zero, right⟩) := rfl

theorem restore_one (m : Machine) (left right : List Symbol) :
    advance 1 (compile m) 8 ⟨left, .separator, right⟩ =
      some (offset, ⟨left, .one, right⟩) := rfl

/-- Rewind and restoration compose for the empty-input marker case. -/
theorem rewind_restore_empty (m : Machine) (xs right : List Symbol)
    (hxs : ∀ symbol ∈ xs, symbol ≠ .separator) :
    advance (xs.length + 1) (compile m) 6
      (tapeFromLeft (xs ++ [.separator]) right) =
      some (offset, ⟨[], .blank, xs.reverse ++ right⟩) := by
  rw [advance_add]
  have hrew := rewind_reaches_marker m 6 (by simp) xs hxs [] right
  rw [hrew]
  simpa using restore_empty m [] (xs.reverse ++ right)

/-- Rewind and restoration compose when the first input bit was zero. -/
theorem rewind_restore_zero (m : Machine) (xs right : List Symbol)
    (hxs : ∀ symbol ∈ xs, symbol ≠ .separator) :
    advance (xs.length + 1) (compile m) 7
      (tapeFromLeft (xs ++ [.separator]) right) =
      some (offset, ⟨[], .zero, xs.reverse ++ right⟩) := by
  rw [advance_add]
  have hrew := rewind_reaches_marker m 7 (by simp) xs hxs [] right
  rw [hrew]
  simpa using restore_zero m [] (xs.reverse ++ right)

/-- Rewind and restoration compose when the first input bit was one. -/
theorem rewind_restore_one (m : Machine) (xs right : List Symbol)
    (hxs : ∀ symbol ∈ xs, symbol ≠ .separator) :
    advance (xs.length + 1) (compile m) 8
      (tapeFromLeft (xs ++ [.separator]) right) =
      some (offset, ⟨[], .one, xs.reverse ++ right⟩) := by
  rw [advance_add]
  have hrew := rewind_reaches_marker m 8 (by simp) xs hxs [] right
  rw [hrew]
  simpa using restore_one m [] (xs.reverse ++ right)

/-- The three possible canonical starting symbols install the marker and
enter the appropriate scan or erase state. -/
theorem start_empty (m : Machine) (suffix : List Symbol) :
    advance 1 (compile m) 0 (Tape.ofInput (.separator :: suffix)) =
      some (3, tapeFrom [.separator] suffix) := by
  cases suffix <;> rfl

theorem start_zero (m : Machine) (suffix : List Symbol) :
    advance 1 (compile m) 0 (Tape.ofInput (.zero :: suffix)) =
      some (1, tapeFrom [.separator] suffix) := by
  cases suffix <;> rfl

theorem start_one (m : Machine) (suffix : List Symbol) :
    advance 1 (compile m) 0 (Tape.ofInput (.one :: suffix)) =
      some (2, tapeFrom [.separator] suffix) := by
  cases suffix <;> rfl

/-- The scanner erases the delimiter and starts erasing the certificate. -/
theorem separator_after_zero (m : Machine) (left suffix : List Symbol) :
    advance 1 (compile m) 1 ⟨left, .separator, suffix⟩ =
      some (4, tapeFrom (.blank :: left) suffix) := by
  cases suffix <;> rfl

theorem separator_after_one (m : Machine) (left suffix : List Symbol) :
    advance 1 (compile m) 2 ⟨left, .separator, suffix⟩ =
      some (5, tapeFrom (.blank :: left) suffix) := by
  cases suffix <;> rfl

/-- The zero-leading scan phase and separator transition compose. -/
theorem scan_zero_then_separator (m : Machine) (xs : List Bool) (left suffix : List Symbol) :
    advance (xs.length + 1) (compile m) 1
      (tapeFrom left (xs.map bitSymbol ++ .separator :: suffix)) =
      some (4, tapeFrom (.blank :: ((xs.map bitSymbol).reverse ++ left)) suffix) := by
  rw [advance_add, scan_reaches_separator m 1 (by simp) xs left suffix]
  simpa using separator_after_zero m ((xs.map bitSymbol).reverse ++ left) suffix

/-- The one-leading scan phase and separator transition compose. -/
theorem scan_one_then_separator (m : Machine) (xs : List Bool) (left suffix : List Symbol) :
    advance (xs.length + 1) (compile m) 2
      (tapeFrom left (xs.map bitSymbol ++ .separator :: suffix)) =
      some (5, tapeFrom (.blank :: ((xs.map bitSymbol).reverse ++ left)) suffix) := by
  rw [advance_add, scan_reaches_separator m 2 (by simp) xs left suffix]
  simpa using separator_after_one m ((xs.map bitSymbol).reverse ++ left) suffix

/-- For a zero-leading input, scanning, delimiter removal and certificate
blanking connect with their exact combined move count. -/
theorem scan_zero_then_erase (m : Machine) (xs c : List Bool) (left : List Symbol) :
    advance (xs.length + 1 + c.length) (compile m) 1
      (tapeFrom left (xs.map bitSymbol ++ .separator :: c.map bitSymbol)) =
      some (4, tapeFrom ((List.replicate c.length Symbol.blank).reverse ++
        (.blank :: ((xs.map bitSymbol).reverse ++ left))) []) := by
  rw [advance_add, scan_zero_then_separator m xs left (c.map bitSymbol)]
  simpa using erase_reaches_blank m 4 (by simp) c
    (.blank :: ((xs.map bitSymbol).reverse ++ left))

/-- The corresponding connected phases for a one-leading input. -/
theorem scan_one_then_erase (m : Machine) (xs c : List Bool) (left : List Symbol) :
    advance (xs.length + 1 + c.length) (compile m) 2
      (tapeFrom left (xs.map bitSymbol ++ .separator :: c.map bitSymbol)) =
      some (5, tapeFrom ((List.replicate c.length Symbol.blank).reverse ++
        (.blank :: ((xs.map bitSymbol).reverse ++ left))) []) := by
  rw [advance_add, scan_one_then_separator m xs left (c.map bitSymbol)]
  simpa using erase_reaches_blank m 5 (by simp) c
    (.blank :: ((xs.map bitSymbol).reverse ++ left))

/-- On empty input, the initial marker and complete certificate erasure
compose. -/
theorem start_empty_then_erase (m : Machine) (c : List Bool) :
    advance (1 + c.length) (compile m) 0 (Tape.ofInput (pairInput [] c)) =
      some (3, tapeFrom ((List.replicate c.length Symbol.blank).reverse ++ [.separator]) []) := by
  change advance (1 + c.length) (compile m) 0
    (Tape.ofInput (.separator :: c.map bitSymbol)) = _
  rw [advance_add, start_empty m (c.map bitSymbol)]
  simpa using erase_reaches_blank m 3 (by simp) c [.separator]

/-- The actual start configuration through certificate erasure when the input
begins with zero; the number of transitions is exact. -/
theorem start_zero_then_erase (m : Machine) (xs c : List Bool) :
    advance (1 + (xs.length + 1 + c.length)) (compile m) 0
      (Tape.ofInput (pairInput (false :: xs) c)) =
      some (4, tapeFrom ((List.replicate c.length Symbol.blank).reverse ++
        (.blank :: ((xs.map bitSymbol).reverse ++ [.separator]))) []) := by
  have hstart : advance 1 (compile m) 0 (Tape.ofInput (pairInput (false :: xs) c)) =
      some (1, tapeFrom [.separator] (xs.map bitSymbol ++ .separator :: c.map bitSymbol)) := by
    simpa [pairInput, bitSymbol, List.append_assoc] using
      start_zero m (xs.map bitSymbol ++ .separator :: c.map bitSymbol)
  rw [advance_add, hstart]
  simpa using scan_zero_then_erase m xs c [.separator]

/-- The actual start configuration through certificate erasure when the input
begins with one. -/
theorem start_one_then_erase (m : Machine) (xs c : List Bool) :
    advance (1 + (xs.length + 1 + c.length)) (compile m) 0
      (Tape.ofInput (pairInput (true :: xs) c)) =
      some (5, tapeFrom ((List.replicate c.length Symbol.blank).reverse ++
        (.blank :: ((xs.map bitSymbol).reverse ++ [.separator]))) []) := by
  have hstart : advance 1 (compile m) 0 (Tape.ofInput (pairInput (true :: xs) c)) =
      some (2, tapeFrom [.separator] (xs.map bitSymbol ++ .separator :: c.map bitSymbol)) := by
    simpa [pairInput, bitSymbol, List.append_assoc] using
      start_one m (xs.map bitSymbol ++ .separator :: c.map bitSymbol)
  rw [advance_add, hstart]
  simpa using scan_one_then_erase m xs c [.separator]

/-- Once certificate erasure reaches blank, the three erase states turn the
head left and enter the corresponding rewind state. -/
theorem turn_empty (m : Machine) (left right : List Symbol) :
    advance 1 (compile m) 3 ⟨left, .blank, right⟩ =
      some (6, tapeFromLeft left (.blank :: right)) := by
  cases left <;> rfl

theorem turn_zero (m : Machine) (left right : List Symbol) :
    advance 1 (compile m) 4 ⟨left, .blank, right⟩ =
      some (7, tapeFromLeft left (.blank :: right)) := by
  cases left <;> rfl

theorem turn_one (m : Machine) (left right : List Symbol) :
    advance 1 (compile m) 5 ⟨left, .blank, right⟩ =
      some (8, tapeFromLeft left (.blank :: right)) := by
  cases left <;> rfl

/-- A completed erase phase can turn, rewind across arbitrary non-marker
cells, and restore the first symbol. The result records all trailing cells. -/
theorem turn_rewind_restore_empty (m : Machine) (xs : List Symbol)
    (hxs : ∀ symbol ∈ xs, symbol ≠ .separator) :
    advance (1 + (xs.length + 1)) (compile m) 3
      (tapeFrom (xs ++ [.separator]) []) =
      some (offset, ⟨[], .blank, xs.reverse ++ [.blank]⟩) := by
  rw [advance_add]
  change (advance 1 (compile m) 3 ⟨xs ++ [.separator], .blank, []⟩).bind _ = _
  rw [turn_empty]
  simpa using rewind_restore_empty m xs [.blank] hxs

theorem turn_rewind_restore_zero (m : Machine) (xs : List Symbol)
    (hxs : ∀ symbol ∈ xs, symbol ≠ .separator) :
    advance (1 + (xs.length + 1)) (compile m) 4
      (tapeFrom (xs ++ [.separator]) []) =
      some (offset, ⟨[], .zero, xs.reverse ++ [.blank]⟩) := by
  rw [advance_add]
  change (advance 1 (compile m) 4 ⟨xs ++ [.separator], .blank, []⟩).bind _ = _
  rw [turn_zero]
  simpa using rewind_restore_zero m xs [.blank] hxs

theorem turn_rewind_restore_one (m : Machine) (xs : List Symbol)
    (hxs : ∀ symbol ∈ xs, symbol ≠ .separator) :
    advance (1 + (xs.length + 1)) (compile m) 5
      (tapeFrom (xs ++ [.separator]) []) =
      some (offset, ⟨[], .one, xs.reverse ++ [.blank]⟩) := by
  rw [advance_add]
  change (advance 1 (compile m) 5 ⟨xs ++ [.separator], .blank, []⟩).bind _ = _
  rw [turn_one]
  simpa using rewind_restore_one m xs [.blank] hxs

/-- If the prelude is shown to reach the relocated state on an equivalent tape
within the candidate fuel, then the compiled verifier agrees with the source.
The two premises are still the unproved whole-prelude invariant. -/
theorem compiler_correct_of_preparation (m : Machine) (x c : List Bool)
    (fuel : Nat) (prepared : Tape)
    (hprep : advance (preparationFuel x c) (compile m) 0
      (Tape.ofInput (pairInput x c)) = some (offset, prepared))
    (heq : TapeEq prepared (Tape.ofInput (x.map bitSymbol))) :
    runInput (compile m) (preparationFuel x c + fuel) (pairInput x c) =
      runInput m fuel (x.map bitSymbol) := by
  unfold runInput
  calc
    run (preparationFuel x c + fuel) (compile m) 0 (Tape.ofInput (pairInput x c)) =
        run fuel (compile m) offset prepared :=
      run_after_advance (compile m) _ fuel 0 offset _ prepared hprep
    _ = run fuel m 0 (Tape.ofInput (x.map bitSymbol)) := by
      simpa using compile_run_equivalent m fuel 0 prepared (Tape.ofInput (x.map bitSymbol)) heq

/-- Complete preparation for empty input and an arbitrary certificate. -/
theorem prepare_empty (m : Machine) (c : List Bool) :
    advance (preparationFuel [] c) (compile m) 0 (Tape.ofInput (pairInput [] c)) =
      some (offset, ⟨[], .blank, List.replicate c.length .blank ++ [.blank]⟩) := by
  let xs := (List.replicate c.length Symbol.blank).reverse
  have hxs : ∀ symbol ∈ xs, symbol ≠ .separator := by
    simp [xs]
  have hr := turn_rewind_restore_empty m xs hxs
  have hc : preparationFuel [] c = (1 + c.length) + (1 + (xs.length + 1)) := by
    simp [preparationFuel, xs]
    omega
  rw [hc, advance_add, start_empty_then_erase]
  simpa [xs] using hr

/-- The three non-marker symbols are distinct from the separator. -/
theorem blank_ne_separator : (Symbol.blank : Symbol) ≠ .separator := by
  intro h; cases h

theorem bitSymbol_ne_separator (b : Bool) : bitSymbol b ≠ .separator := by
  cases b <;> intro h <;> cases h

theorem mem_map_bitSymbol_ne_separator {l : List Bool} {s : Symbol}
    (h : s ∈ l.map bitSymbol) : s ≠ .separator := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
  exact bitSymbol_ne_separator b

theorem mem_replicate_blank_ne_separator {n : Nat} {s : Symbol}
    (h : s ∈ List.replicate n Symbol.blank) : s ≠ .separator := by
  rw [List.eq_of_mem_replicate h]
  exact blank_ne_separator

/-- Complete preparation for a zero-leading input and an arbitrary certificate. -/
theorem prepare_zero (m : Machine) (input c : List Bool) :
    advance (preparationFuel (false :: input) c) (compile m) 0
      (Tape.ofInput (pairInput (false :: input) c)) =
      some (offset, ⟨[], .zero, input.map bitSymbol ++
        (.blank :: List.replicate c.length .blank) ++ [.blank]⟩) := by
  let xs := (List.replicate c.length Symbol.blank).reverse ++
    (.blank :: (input.map bitSymbol).reverse)
  have hxs : ∀ symbol ∈ xs, symbol ≠ .separator := by
    intro symbol hm
    simp only [xs, List.mem_append, List.mem_reverse, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact mem_replicate_blank_ne_separator hm
    · exact blank_ne_separator
    · exact mem_map_bitSymbol_ne_separator hm
  have hr := turn_rewind_restore_zero m xs hxs
  have hc : preparationFuel (false :: input) c =
      (1 + (input.length + 1 + c.length)) + (1 + (xs.length + 1)) := by
    simp [preparationFuel, xs]
    omega
  rw [hc, advance_add, start_zero_then_erase]
  simpa [xs, List.append_assoc] using hr

/-- Complete preparation for a one-leading input and an arbitrary certificate. -/
theorem prepare_one (m : Machine) (input c : List Bool) :
    advance (preparationFuel (true :: input) c) (compile m) 0
      (Tape.ofInput (pairInput (true :: input) c)) =
      some (offset, ⟨[], .one, input.map bitSymbol ++
        (.blank :: List.replicate c.length .blank) ++ [.blank]⟩) := by
  let xs := (List.replicate c.length Symbol.blank).reverse ++
    (.blank :: (input.map bitSymbol).reverse)
  have hxs : ∀ symbol ∈ xs, symbol ≠ .separator := by
    intro symbol hm
    simp only [xs, List.mem_append, List.mem_reverse, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact mem_replicate_blank_ne_separator hm
    · exact blank_ne_separator
    · exact mem_map_bitSymbol_ne_separator hm
  have hr := turn_rewind_restore_one m xs hxs
  have hc : preparationFuel (true :: input) c =
      (1 + (input.length + 1 + c.length)) + (1 + (xs.length + 1)) := by
    simp [preparationFuel, xs]
    omega
  rw [hc, advance_add, start_one_then_erase]
  simpa [xs, List.append_assoc] using hr

/-- Empty-input preparation leaves only explicit blank cells on the right. -/
theorem empty_prepared_equiv_all (c : List Bool) :
    TapeEq ⟨[], .blank, List.replicate c.length .blank ++ [.blank]⟩ (Tape.ofInput []) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i; rfl
  · intro i
    simp only [Tape.ofInput]
    have h := side_append_blanks (List.replicate c.length Symbol.blank) 1 i
    simpa [readSide, readSide_replicate_blank] using h

/-- The compiled verifier agrees for empty input, every certificate, and
arbitrary simulation fuel. -/
theorem compile_empty_correct (m : Machine) (c : List Bool) (fuel : Nat) :
    runInput (compile m) (preparationFuel [] c + fuel) (pairInput [] c) =
      runInput m fuel [] := by
  exact compiler_correct_of_preparation m [] c fuel _ (prepare_empty m c)
    (empty_prepared_equiv_all c)

/-- The exact tape left by the prelude for an arbitrary subject and certificate. -/
def preparedTape (x c : List Bool) : Tape :=
  match x with
  | [] => ⟨[], .blank, List.replicate c.length .blank ++ [.blank]⟩
  | false :: rest =>
    ⟨[], .zero, rest.map bitSymbol ++ (.blank :: List.replicate c.length .blank) ++ [.blank]⟩
  | true :: rest =>
    ⟨[], .one, rest.map bitSymbol ++ (.blank :: List.replicate c.length .blank) ++ [.blank]⟩

/-- The complete prelude runs in exactly `preparationFuel` transitions for every
subject and certificate, including both empty cases. -/
theorem prepare_general (m : Machine) (x c : List Bool) :
    advance (preparationFuel x c) (compile m) 0 (Tape.ofInput (pairInput x c)) =
      some (offset, preparedTape x c) := by
  cases x with
  | nil => exact prepare_empty m c
  | cons b rest =>
    cases b
    · exact prepare_zero m rest c
    · exact prepare_one m rest c

/-- Appending a cell that is blank does not change any observed symbol. -/
theorem side_append_blank_suffix (extra : List Symbol)
    (hblank : ∀ s ∈ extra, s = .blank) : ∀ l : List Symbol, SideEq (l ++ extra) l := by
  induction extra with
  | nil =>
    intro l
    show SideEq (l ++ []) l
    rw [List.append_nil]
    exact fun _ => rfl
  | cons a rest ih =>
    intro l
    have ha : a = .blank := hblank a (by simp)
    have hrest : ∀ s ∈ rest, s = .blank := fun s hs => hblank s (by simp [hs])
    have h1 : SideEq (l ++ (a :: rest)) (l ++ [a]) := by
      simpa [List.append_assoc] using ih hrest (l ++ [a])
    have h2 : SideEq (l ++ [a]) l := by
      have hone : l ++ [a] = l ++ List.replicate 1 Symbol.blank := by rw [ha]; rfl
      rw [hone]
      exact side_append_blanks l 1
    intro i
    exact (h1 i).trans (h2 i)

/-- Every symbol of one marker followed by blanks and a trailing blank is blank. -/
theorem blank_cons_replicate_append_blank (n : Nat) :
    ∀ s ∈ (Symbol.blank :: List.replicate n Symbol.blank) ++ [Symbol.blank], s = .blank := by
  intro s hs
  rw [List.mem_append] at hs
  rcases hs with hs | hs
  · rw [List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · exact List.eq_of_mem_replicate hs
  · rw [List.mem_singleton] at hs
    exact hs

/-- The prepared tape is indistinguishable from the subject-only input tape. -/
theorem preparedTape_equiv (x c : List Bool) :
    TapeEq (preparedTape x c) (Tape.ofInput (x.map bitSymbol)) := by
  cases x with
  | nil => exact empty_prepared_equiv_all c
  | cons b rest =>
    cases b
    · refine ⟨rfl, ?_, ?_⟩
      · intro i; rfl
      · intro i
        have h := side_append_blank_suffix
          ((Symbol.blank :: List.replicate c.length Symbol.blank) ++ [Symbol.blank])
          (blank_cons_replicate_append_blank c.length) (rest.map bitSymbol) i
        simpa [preparedTape, Tape.ofInput, List.append_assoc] using h
    · refine ⟨rfl, ?_, ?_⟩
      · intro i; rfl
      · intro i
        have h := side_append_blank_suffix
          ((Symbol.blank :: List.replicate c.length Symbol.blank) ++ [Symbol.blank])
          (blank_cons_replicate_append_blank c.length) (rest.map bitSymbol) i
        simpa [preparedTape, Tape.ofInput, List.append_assoc] using h

/-- The compiled verifier agrees with the source decider for every subject,
certificate, and amount of simulation fuel. The prepended cost is exactly
`preparationFuel x c`. -/
theorem compile_correct (m : Machine) (x c : List Bool) (fuel : Nat) :
    runInput (compile m) (preparationFuel x c + fuel) (pairInput x c) =
      runInput m fuel (x.map bitSymbol) :=
  compiler_correct_of_preparation m x c fuel _
    (prepare_general m x c) (preparedTape_equiv x c)

/-- With both strings empty, the complete prelude reaches the copied program
in exactly three moves. This covers the edge case but is not the general
whole-prelude theorem. -/
theorem prepare_empty_empty (m : Machine) :
    advance (preparationFuel [] []) (compile m) 0 (Tape.ofInput (pairInput [] [])) =
      some (offset, ⟨[], .blank, [.blank]⟩) := by
  rfl

/-- The single stored blank after the head is indistinguishable from the
infinite blank continuation of the original empty tape. -/
theorem empty_prepared_equiv :
    TapeEq ⟨[], .blank, [.blank]⟩ (Tape.ofInput []) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    rfl
  · simpa [Tape.ofInput] using side_append_blanks [] 1

/-- End-to-end correctness for the empty-input, empty-certificate case,
including the three-transition preparation cost and arbitrary source fuel. -/
theorem compile_empty_empty_correct (m : Machine) (fuel : Nat) :
    runInput (compile m) (3 + fuel) (pairInput [] []) = runInput m fuel [] := by
  have h := compiler_correct_of_preparation m [] [] fuel ⟨[], .blank, [.blank]⟩
    (prepare_empty_empty m) empty_prepared_equiv
  simpa [preparationFuel] using h

end PvsNP.FiniteMachine.Preparation
