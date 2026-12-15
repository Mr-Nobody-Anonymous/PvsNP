import PvsNP.FiniteMachine

/-!
# Arbitrary-step semantic simulator

This module factors the existing transition semantics into explicit single
steps and proves by induction that iterating them agrees with `run` for every
fuel. The paired-input wrapper reconstructs the subject and discards the
certificate before simulating. It is a Lean-level reference specification,
NOT a construction of a finite-table verifier and NOT a polynomial-time proof.
-/
namespace PvsNP.FiniteMachine.Simulator

open PvsNP.FiniteMachine

structure Config where
  state : Nat
  tape : Tape

inductive StepResult where
  | halt (answer : Bool)
  | next (config : Config)

/-- One machine transition, including explicit accept/reject. -/
def step (m : Machine) (cfg : Config) : StepResult :=
  match m.lookup cfg.state cfg.tape.current with
  | .halt answer => .halt answer
  | .move next written direction =>
    .next ⟨next, (cfg.tape.write written).shift direction⟩

/-- Iterate single steps; `none` denotes exhaustion, not rejection. -/
def simulate : Nat → Machine → Config → Option Bool
  | 0, _, _ => none
  | fuel + 1, m, cfg =>
    match step m cfg with
    | .halt answer => some answer
    | .next cfg' => simulate fuel m cfg'

/-- Single-step iteration agrees with the original semantics for every fuel,
state, tape, and finite machine, including timeout. -/
theorem simulate_eq_run (m : Machine) :
    ∀ (fuel state : Nat) (tape : Tape),
      simulate fuel m ⟨state, tape⟩ = run fuel m state tape := by
  intro fuel
  induction fuel with
  | zero => intro state tape; rfl
  | succ fuel ih =>
    intro state tape
    cases h : m.lookup state tape.current with
    | halt answer => simp [simulate, step, run, h]
    | move next written direction =>
      simp [simulate, step, run, h, ih]

/-- A reference verifier: parse a canonical pair, discard its certificate,
reconstruct the original subject tape, and run the semantic simulator. Invalid
encodings and fuel exhaustion both return `none`. This wrapper is a Lean
function, not a compiled finite-table machine. -/
def referenceVerifier (m : Machine) (fuel : Nat) (encoded : List Symbol) : Option Bool :=
  match decodePair encoded with
  | none => none
  | some (input, _) => simulate fuel m ⟨0, Tape.ofInput (input.map bitSymbol)⟩

/-- For every machine, certificate, and number of transitions, the reference
verifier gives exactly the original result, including rejection and timeout. -/
theorem referenceVerifier_correct (m : Machine) (fuel : Nat) (x c : List Bool) :
    referenceVerifier m fuel (pairInput x c) = runInput m fuel (x.map bitSymbol) := by
  simp [referenceVerifier, decodePair_encode, simulate_eq_run, runInput]

/-- On canonical pairs the reference result is independent of the certificate. -/
theorem certificate_irrelevant (m : Machine) (fuel : Nat) (x c d : List Bool) :
    referenceVerifier m fuel (pairInput x c) = referenceVerifier m fuel (pairInput x d) := by
  rw [referenceVerifier_correct, referenceVerifier_correct]

end PvsNP.FiniteMachine.Simulator
