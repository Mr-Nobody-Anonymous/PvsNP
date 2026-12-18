import Init

/-!
# Experimental finite-table machine

This is a new prototype, not a proof of equivalence to the standard Turing
machine model. A program is finite data, the head moves in both directions,
and halting returns its answer explicitly. Fuel counts transition lookups.
The standard-complexity bridge, simulator constructions, and P ⊆ NP remain open.
-/
namespace PvsNP.FiniteMachine

inductive Symbol where
  | blank | zero | one | separator
  deriving DecidableEq, Repr, Inhabited

inductive Direction where
  | left | right | stay
  deriving DecidableEq, Repr

inductive Action where
  | halt (answer : Bool)
  | move (state : Nat) (write : Symbol) (direction : Direction)
  deriving DecidableEq, Repr

/-- Four entries per state, indexed by the currently scanned symbol. -/
structure Row where
  blank : Action
  zero : Action
  one : Action
  separator : Action
  deriving Repr

/-- The only program data is a finite list of finite rows. An invalid state
halts with rejection rather than consulting an arbitrary function. -/
structure Machine where
  rows : List Row
  deriving Repr

def Row.lookup (r : Row) : Symbol → Action
  | .blank => r.blank
  | .zero => r.zero
  | .one => r.one
  | .separator => r.separator

def Machine.lookup (m : Machine) (state : Nat) (symbol : Symbol) : Action :=
  match m.rows[state]? with
  | none => .halt false
  | some row => row.lookup symbol

/-- A bi-infinite blank tape represented by its scanned cell and finite sides.
The head-nearest cell is at the front of each side. -/
structure Tape where
  left : List Symbol
  current : Symbol
  right : List Symbol
  deriving Repr

def Tape.ofInput : List Symbol → Tape
  | [] => ⟨[], .blank, []⟩
  | a :: rest => ⟨[], a, rest⟩

def Tape.write (t : Tape) (s : Symbol) : Tape := { t with current := s }

def Tape.shift (t : Tape) : Direction → Tape
  | .stay => t
  | .left =>
    match t.left with
    | [] => ⟨[], .blank, t.current :: t.right⟩
    | a :: rest => ⟨rest, a, t.current :: t.right⟩
  | .right =>
    match t.right with
    | [] => ⟨t.current :: t.left, .blank, []⟩
    | a :: rest => ⟨t.current :: t.left, a, rest⟩

/-- `none` means the fuel expired, not rejection. A halting lookup costs one. -/
def run : Nat → Machine → Nat → Tape → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, m, state, tape =>
    match m.lookup state tape.current with
    | .halt b => some b
    | .move next written direction =>
      run fuel m next ((tape.write written).shift direction)

def runInput (m : Machine) (fuel : Nat) (input : List Symbol) : Option Bool :=
  run fuel m 0 (Tape.ofInput input)

/-- Input bits cannot contain the separator. -/
def bitSymbol (b : Bool) : Symbol := if b then .one else .zero

/-- The separator marks the boundary even for empty strings and trailing zeroes. -/
def pairInput (input certificate : List Bool) : List Symbol :=
  input.map bitSymbol ++ [.separator] ++ certificate.map bitSymbol

/-- Parse the certificate half; a second separator or blank is invalid. -/
def decodeRight : List Symbol → Option (List Bool)
  | [] => some []
  | .zero :: rest => (decodeRight rest).map (false :: ·)
  | .one :: rest => (decodeRight rest).map (true :: ·)
  | _ => none

/-- Parse the input half until its unique separator. -/
def decodePair : List Symbol → Option (List Bool × List Bool)
  | [] => none
  | .separator :: rest => (decodeRight rest).map (fun c => ([], c))
  | .zero :: rest => (decodePair rest).map (fun (x, c) => (false :: x, c))
  | .one :: rest => (decodePair rest).map (fun (x, c) => (true :: x, c))
  | .blank :: _ => none

/-- The certificate parser recovers every encoded bit string. -/
theorem decodeRight_bits (c : List Bool) :
    decodeRight (c.map bitSymbol) = some c := by
  induction c with
  | nil => rfl
  | cons b cs ih =>
    cases b <;> simp [bitSymbol, decodeRight, ih]

/-- Decoding recovers both components, including empty and trailing-zero strings. -/
theorem decodePair_encode (x c : List Bool) :
    decodePair (pairInput x c) = some (x, c) := by
  induction x with
  | nil => simp [pairInput, decodePair, decodeRight_bits]
  | cons b xs ih =>
    cases b <;> simp [pairInput, bitSymbol, decodePair] at ih ⊢ <;> simp [ih]

/-- A common encoding cannot represent two different input/certificate pairs. -/
theorem pairInput_injective {x c y d : List Bool}
    (h : pairInput x c = pairInput y d) : x = y ∧ c = d := by
  have hd := congrArg decodePair h
  rw [decodePair_encode, decodePair_encode] at hd
  cases hd
  exact ⟨rfl, rfl⟩

/-- Concrete checks supplement the general round-trip theorem. -/
example : decodePair (pairInput [true, false] [false, true]) =
    some ([true, false], [false, true]) := by decide
example : decodePair [.separator, .separator] = none := by decide

/-- Example: move right, then left, then accept iff the first symbol is one. -/
def returnToFirst : Machine :=
  ⟨[⟨.move 1 .blank .right, .move 1 .zero .right,
      .move 1 .one .right, .move 1 .separator .right⟩,
    ⟨.move 2 .blank .left, .move 2 .zero .left,
      .move 2 .one .left, .move 2 .separator .left⟩,
    ⟨.halt false, .halt false, .halt true, .halt false⟩]⟩

example : runInput returnToFirst 3 [.one, .zero] = some true := by decide
example : runInput returnToFirst 3 [.zero, .one] = some false := by decide
example : runInput returnToFirst 2 [.one, .zero] = none := by decide

/-- Fuel and certificate bounds depend on the input string's length. These are
prototype classes only: no claim of standard-model equivalence is made. -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ (m : Machine) (k : Nat), ∀ x,
    (L x ↔ runInput m ((x.length + 2) ^ k) (x.map bitSymbol) = some true) ∧
    (∃ b, runInput m ((x.length + 2) ^ k) (x.map bitSymbol) = some b)

def InNP (L : List Bool → Prop) : Prop :=
  ∃ (m : Machine) (k : Nat),
    (∀ x c, ∃ b, runInput m ((x.length + c.length + 2) ^ k) (pairInput x c) = some b) ∧
    (∀ x, L x ↔ ∃ c, c.length ≤ (x.length + 2) ^ k ∧
      runInput m ((x.length + c.length + 2) ^ k) (pairInput x c) = some true)

/-- A halting result persists when one more unit of fuel is supplied. -/
theorem run_succ_of_halts (m : Machine) :
    ∀ (fuel state : Nat) (tape : Tape) (answer : Bool),
      run fuel m state tape = some answer →
      run (fuel + 1) m state tape = some answer := by
  intro fuel
  induction fuel with
  | zero =>
    intro state tape answer h
    simp [run] at h
  | succ fuel ih =>
    intro state tape answer h
    cases step : m.lookup state tape.current with
    | halt b => simpa [run, step] using h
    | move next written direction =>
      simp only [run, step] at h ⊢
      exact ih next ((tape.write written).shift direction) answer h

/-- An explicit program deciding the universal language. -/
def alwaysAccept : Machine :=
  ⟨[⟨.halt true, .halt true, .halt true, .halt true⟩]⟩

/-- An explicit program deciding the empty language. -/
def alwaysReject : Machine :=
  ⟨[⟨.halt false, .halt false, .halt false, .halt false⟩]⟩

theorem alwaysAccept_runs (x : List Symbol) : runInput alwaysAccept 1 x = some true := by
  cases x with
  | nil => rfl
  | cons a rest => cases a <;> rfl

theorem alwaysReject_runs (x : List Symbol) : runInput alwaysReject 1 x = some false := by
  cases x with
  | nil => rfl
  | cons a rest => cases a <;> rfl

theorem universal_inP : InP (fun _ => True) := by
  refine ⟨alwaysAccept, 0, ?_⟩
  intro x
  have h : runInput alwaysAccept 1 (x.map bitSymbol) = some true := alwaysAccept_runs _
  constructor
  · simpa using h
  · exact ⟨true, by simpa using h⟩

theorem empty_inP : InP (fun _ => False) := by
  refine ⟨alwaysReject, 0, ?_⟩
  intro x
  constructor
  · simp [alwaysReject_runs]
  · exact ⟨false, by simpa using alwaysReject_runs (x.map bitSymbol)⟩

/-- A limited compiler for deciders that halt on their first transition.
A separator in the first cell means the original input is empty, so it is
translated to the blank seen by the decider. For nonempty input, the first
symbol is the same. This does not handle machines that move their head. -/
def compileInitialHalt (m : Machine) : Machine :=
  ⟨[⟨m.lookup 0 .blank, m.lookup 0 .zero,
      m.lookup 0 .one, m.lookup 0 .blank⟩]⟩

/-- The first transition of the decider always halts. -/
def InitialHalt (m : Machine) : Prop :=
  ∀ s : Symbol, ∃ b : Bool, m.lookup 0 s = .halt b

/-- For this restricted family the constructed verifier halts in one step and
agrees with the decider for any positive fuel, independent of the certificate. -/
theorem compileInitialHalt_correct (m : Machine) (h : InitialHalt m)
    (x c : List Bool) (u v : Nat) :
    runInput (compileInitialHalt m) (u + 1) (pairInput x c) =
      runInput m (v + 1) (x.map bitSymbol) := by
  cases x with
  | nil =>
    obtain ⟨b, hb⟩ := h .blank
    simp [runInput, pairInput, Tape.ofInput, run, compileInitialHalt,
      Machine.lookup, Row.lookup] at hb ⊢
    rw [hb]
  | cons b xs =>
    cases b with
    | false =>
      obtain ⟨answer, ha⟩ := h .zero
      simp [runInput, pairInput, bitSymbol, Tape.ofInput, run,
        compileInitialHalt, Machine.lookup, Row.lookup] at ha ⊢
      rw [ha]
    | true =>
      obtain ⟨answer, ha⟩ := h .one
      simp [runInput, pairInput, bitSymbol, Tape.ofInput, run,
        compileInitialHalt, Machine.lookup, Row.lookup] at ha ⊢
      rw [ha]

/-- Every first-step-halting decider yields a verifier for its language.
This proves the inclusion only for this restricted family, not all of P. -/
theorem initialHalt_inNP {L : List Bool → Prop} (m : Machine) (h : InitialHalt m)
    (decides : ∀ x : List Bool,
      L x ↔ runInput m 1 (x.map bitSymbol) = some true) : InNP L := by
  have total : ∀ x : List Bool, ∃ b,
      runInput m 1 (x.map bitSymbol) = some b := by
    intro x
    obtain ⟨b, hb⟩ := h (Tape.ofInput (x.map bitSymbol)).current
    exact ⟨b, by simpa [runInput, run, hb]⟩
  refine ⟨compileInitialHalt m, 0, ?_, ?_⟩
  · intro x c
    obtain ⟨b, hb⟩ := total x
    refine ⟨b, ?_⟩
    simp only [Nat.pow_zero]
    rw [compileInitialHalt_correct m h x c 0 0]
    exact hb
  · intro x
    constructor
    · intro hx
      refine ⟨[], by simp, ?_⟩
      simp only [Nat.pow_zero]
      rw [compileInitialHalt_correct m h x [] 0 0]
      exact (decides x).mp hx
    · rintro ⟨c, _, hc⟩
      simp only [Nat.pow_zero] at hc
      rw [compileInitialHalt_correct m h x c 0 0] at hc
      exact (decides x).mpr hc

/-! ## A compiler for one moving step

This restricted family takes one rightward step without changing the tape,
then halts based on the second scanned symbol. The verifier replaces the input
separator by the blank that the decider would see at the end of its input. -/

/-- A two-step decider parameterized by its four possible answers. -/
def oneRightDecider (blank zero one separator : Bool) : Machine :=
  ⟨[⟨.move 1 .blank .right, .move 1 .zero .right,
      .move 1 .one .right, .move 1 .separator .right⟩,
    ⟨.halt blank, .halt zero, .halt one, .halt separator⟩]⟩

/-- Compile the above family to verifiers which ignore the certificate.
For an empty input, the separator is in cell zero and the verifier halts
immediately with the answer the original obtains from the blank second cell. -/
def compileOneRight (blank zero one : Bool) : Machine :=
  ⟨[⟨.halt blank, .move 1 .zero .right, .move 1 .one .right, .halt blank⟩,
    ⟨.halt blank, .halt zero, .halt one, .halt blank⟩]⟩

/-- Answer preservation for all input strings, certificates and sufficient
fuel. Both machines halt within two transition lookups. This theorem only covers
the `oneRightDecider` family, not arbitrary machines. -/
theorem compileOneRight_correct (blank zero one separator : Bool)
    (x c : List Bool) (u v : Nat) :
    runInput (compileOneRight blank zero one) (u + 2) (pairInput x c) =
      runInput (oneRightDecider blank zero one separator) (v + 2) (x.map bitSymbol) := by
  cases x with
  | nil =>
    simp [runInput, pairInput, Tape.ofInput, Tape.write, Tape.shift, run,
      compileOneRight, oneRightDecider, Machine.lookup, Row.lookup]
  | cons first rest =>
    cases first <;> cases rest with
    | nil =>
      simp [runInput, pairInput, bitSymbol, Tape.ofInput, Tape.write, Tape.shift,
        run, compileOneRight, oneRightDecider, Machine.lookup, Row.lookup]
    | cons second rest =>
      cases second <;>
        simp [runInput, pairInput, bitSymbol, Tape.ofInput, Tape.write, Tape.shift,
          run, compileOneRight, oneRightDecider, Machine.lookup, Row.lookup]

/-- Every decider in the one-right family halts in two transitions. -/
theorem oneRightDecider_halts (blank zero one separator : Bool) (x : List Bool) :
    ∃ b, runInput (oneRightDecider blank zero one separator) 2
      (x.map bitSymbol) = some b := by
  cases x with
  | nil => exact ⟨blank, rfl⟩
  | cons first rest =>
    cases first <;> cases rest with
    | nil => exact ⟨blank, rfl⟩
    | cons second tail =>
      cases second with
      | false => exact ⟨zero, rfl⟩
      | true => exact ⟨one, rfl⟩

/-- The language of each one-right decider is in the prototype NP: the
verifier has a linear fuel bound and uses the empty certificate. This is a
restricted sanity check and not the general inclusion theorem. -/
theorem oneRightDecider_inNP (blank zero one separator : Bool) :
    InNP (fun x => runInput (oneRightDecider blank zero one separator) 2
      (x.map bitSymbol) = some true) := by
  refine ⟨compileOneRight blank zero one, 1, ?_, ?_⟩
  · intro x c
    obtain ⟨b, hb⟩ := oneRightDecider_halts blank zero one separator x
    refine ⟨b, ?_⟩
    simpa only [Nat.pow_one, Nat.zero_add,
      compileOneRight_correct blank zero one separator x c (x.length + c.length) 0] using hb
  · intro x
    constructor
    · intro h
      refine ⟨[], by simp, ?_⟩
      simpa only [Nat.pow_one, Nat.zero_add, List.length_nil, Nat.add_zero,
        compileOneRight_correct blank zero one separator x [] x.length 0] using h
    · rintro ⟨c, _, h⟩
      simpa only [Nat.pow_one, Nat.zero_add,
        compileOneRight_correct blank zero one separator x c (x.length + c.length) 0] using h

/-- The missing compiler obligation: turn any total bounded decider into a
verifier that ignores the certificate, preserving its answer on every pair.
This is a proposition, not an axiom or a completed machine construction. -/
def DeciderToVerifier : Prop :=
  ∀ (m : Machine) (k : Nat),
    (∀ (x : List Bool), ∃ b, runInput m ((x.length + 2) ^ k) (x.map bitSymbol) = some b) →
    ∃ (v : Machine) (j : Nat),
      (∀ (x c : List Bool), ∃ b, runInput v ((x.length + c.length + 2) ^ j) (pairInput x c) = some b) ∧
      (∀ (x c : List Bool), runInput v ((x.length + c.length + 2) ^ j) (pairInput x c) =
        runInput m ((x.length + 2) ^ k) (x.map bitSymbol))

/-- The prototype inclusion follows if that explicit compiler is constructed.
This conditional result is not an unconditional proof of P ⊆ NP. -/
theorem P_subset_NP_of_compiler (compiler : DeciderToVerifier)
    {L : List Bool → Prop} (hp : InP L) : InNP L := by
  obtain ⟨m, k, hm⟩ := hp
  have total : ∀ (x : List Bool), ∃ b, runInput m ((x.length + 2) ^ k) (x.map bitSymbol) = some b :=
    fun x => (hm x).2
  obtain ⟨v, j, hv, heq⟩ := compiler m k total
  refine ⟨v, j, hv, ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨[], ?_, ?_⟩
    · simp
    · rw [heq]
      exact (hm x).1.mp hx
  · rintro ⟨c, _, hc⟩
    rw [heq] at hc
    exact (hm x).1.mpr hc

/-- Basic verifier sanity checks for the prototype classes. -/
theorem universal_inNP : InNP (fun _ => True) := by
  refine ⟨alwaysAccept, 0, ?_, ?_⟩
  · intro x c
    exact ⟨true, by simpa using alwaysAccept_runs (pairInput x c)⟩
  · intro x
    constructor
    · intro _
      exact ⟨[], by simp, by simpa using alwaysAccept_runs (pairInput x [])⟩
    · intro _
      trivial

theorem empty_inNP : InNP (fun _ => False) := by
  refine ⟨alwaysReject, 0, ?_, ?_⟩
  · intro x c
    exact ⟨false, by simpa using alwaysReject_runs (pairInput x c)⟩
  · intro x
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨c, _, h⟩
      have hr := alwaysReject_runs (pairInput x c)
      simp at h
      rw [hr] at h
      contradiction

end PvsNP.FiniteMachine
