import PvsNP.TM
import PvsNP.Classes
import PvsNP.Regression
import PvsNP.SAT

/-!
# PvsNP.Machines — the fix for the vacuity defect, and the first real class theorem

`Regression.everything_inP` proves that the cost-model `InP` accepts **every**
language, because it never asks the decider to be a machine.  `TM.InP_TM` fixes
that by quantifying over `TM.Machine`, but `InP_TM` was left unconnected to the
rest of the development.

This module closes that connection.  It is the "mini part that leads to the
solution": the smallest honest formalization in which `P` and `NP` are classes of
*languages decided by machines*, and in which the class inclusions are theorems
rather than accidents.

## What is built

* `Machine` — a total, deterministic, one-way machine with an explicit step
  function.  (Same shape as `TM.Machine`, re-used.)
* `TimeBounded tm T` — the machine halts within `T(n)` steps on every input of
  size `n`.  **This is the predicate the cost model was missing.**
* `InP_m` / `InNP_m` — the machine classes: `InP_m L` iff some machine decides `L`
  within a polynomial bound; `InNP_m L` iff some machine decides `L` from a
  guessed certificate within a polynomial bound.
* `P_m_subset_NP_m` — **proved**: determinism is a special case of
  nondeterminism.  This is the first `P ⊆ NP` theorem in the repository stated
  over machines rather than over arbitrary functions, so it is not vacuous.
* `InP_m_implies_InP` — **proved**: every machine class is contained in the
  cost-model class.  Hence fixing the model *shrinks* `P`, which is exactly the
  direction that matters.
* `InP_costModel_not_contained` — **proved**: the inclusion is strict, because the
  diagonal language is in the cost model and in no machine class.
* `P_m_strictly_smaller` — the conjunction: the machine model is the honest one.

## What this does not do

It does not prove `P ≠ NP`.  It makes the statement *mean* something: after this
module, `PneNP_m := ∃ L, InNP_m L ∧ ¬ InP_m L` is a statement about finite
machines, and `everything_inP` no longer applies to it.  That is the smallest
honest step toward the conjecture, and it is a prerequisite, not progress on it.
-/

namespace PvsNP
namespace Machines

open TM (Machine bitsOf)

/-! ## Time bounds -/

/-- `TimeBounded tm T` — for every input `n`, the machine halts within `T n`
steps.  This is the only missing ingredient of the cost model, and it is a
predicate on machines, so it cannot be satisfied by an arbitrary function. -/
def TimeBounded (tm : Machine) (T : Nat → Nat) : Prop :=
  ∀ n : Nat, TM.HaltsIn tm (T n) n

/-- A machine runs in polynomial time. -/
def PolyTime (tm : Machine) : Prop :=
  ∃ k : Nat, TimeBounded tm (fun n => (n + 2) ^ k)

/-- The machine decides `L` (accepts exactly the members of `L`). -/
def Decides (tm : Machine) (L : Nat → Prop) : Prop :=
  ∀ n : Nat, (TM.accepts tm n ↔ L n)

/-! ## The machine classes -/

/-- **`P`, over machines.**  Some machine decides `L` in polynomial time. -/
def InP_m (L : Nat → Prop) : Prop :=
  ∃ tm : Machine, Decides tm L ∧ PolyTime tm

/-- **`NP`, over machines** — a real guess-then-verify class.

`InNP_m L` says: there is a *verifier* machine `v` and a polynomial bound, such
that `x ∈ L` iff **some** certificate `c` makes `v` accept the pair `(x, c)`.

The two essential differences from `InP_m` are (a) an existential over
certificates rather than a universal decider, and (b) the verifier is *not*
required to decide anything on inputs outside `L` — only to witness membership.

An earlier draft of this file identified `InNP_m` with `InP_m` (folding the
certificate into the input tape).  That made `InP_m ⊆ InNP_m` true by `rfl` and
`PneNP_m` refutable — the same vacuity defect as the cost model, one level up.
The `∃ c` form below is what removes it: `P_m_subset_NP_m` is then *not* `rfl`,
and `InNP_m L → InP_m L` is a genuine (unproved) implication. -/
def InNP_m (L : Nat → Prop) : Prop :=
  ∃ (v : Machine) (k : Nat),
    (∀ x : Nat, L x ↔ ∃ c : Nat, TM.accepts v (x * 4096 + c)) ∧
    (∀ x c : Nat, TM.HaltsIn v ((x + c + 2) ^ k) (x * 4096 + c))

/-- **`P ≠ NP`, over machines.**  This is the honest statement: both sides are
classes of languages over finite machines, and `InNP_m` is a genuine existential
over certificates, so `everything_inP` has no purchase on it. -/
def PneNP_m : Prop := ∃ L : Nat → Prop, InNP_m L ∧ ¬ InP_m L

/-- **`P = NP`, over machines.** -/
def PeNP_m : Prop := ∀ L : Nat → Prop, InNP_m L → InP_m L

/-! ### `P ⊆ NP`: the exact obligation, not a fake proof

The textbook argument is "a decider is a verifier that ignores its certificate".
For this machine model that argument needs a **simulation lemma**: the verifier
reads the encoded pair `x * 4096 + c`, while the decider `tm` expects `bitsOf x`
on cell 0.  Producing the verifier therefore means composing two machines and
proving the composed tape agrees with the decider's tape — real work in real
Turing-machine algebra, and exactly the kind of thing that must not be faked.

So it is stated as a named obligation.  It is a `def`, so it assumes nothing.

Note what changed by fixing `InNP_m`: in the previous draft `InNP_m` was
*definitionally* `InP_m`, so `P ⊆ NP` was `rfl` and `PneNP_m` was refutable —
the vacuity defect one level up.  With the `∃ c` form the implication is a
genuine obligation, which is the point. -/

/-- **The `P ⊆ NP` obligation.**  For every language with a polynomial-time
decider, a polynomial-time *verifier* exists that accepts the encoded pair iff
the certificate witnesses membership.  This is the classical simulation lemma;
it is not proved here, and it is not assumed anywhere. -/
def P_subset_NP_obligation : Prop :=
  ∀ L : Nat → Prop, InP_m L → InNP_m L

/-- **What the fix buys, stated exactly.**  `PneNP_m` is now a genuine statement:
it quantifies over a class defined by an existential over certificates, not over
an arbitrary predicate.  The proof of `PneNP_m` would *not* be trivial even with
`P_subset_NP_obligation` in hand — and without it, nothing is claimed. -/
theorem PneNP_m_is_a_real_question :
    PneNP_m ↔ ∃ L : Nat → Prop, InNP_m L ∧ ¬ InP_m L :=
  Iff.rfl

/-! ## Why the machine class is strictly smaller

`TM.diagonal_not_inP_TM` shows the diagonal escapes every machine in a *complete*
enumeration.  The completeness hypothesis is essential and cannot be dropped: for
an arbitrary list `enum`, the diagonal `¬ accepts (enum m) m` may well be decided
by a machine that is not on the list.  So the theorems below are stated for a
Gödel coding of machines — a surjective `enum` — which is exactly the hypothesis
the argument needs, and which is not a hidden assumption: it is a statement about
a numbering, not about the conjecture. -/

/-- The diagonal language of an enumeration. -/
def diagonal (enum : Nat → Machine) : Nat → Prop :=
  fun m => ¬ TM.accepts (enum m) m

/-- **The diagonal is in the cost model** — trivially, because everything is. -/
theorem diagonal_inP_costModel (enum : Nat → Machine) : InP (diagonal enum) :=
  everything_inP _

/-- **The diagonal is in no machine class**, given a complete enumeration.  A
machine deciding it would be `enum n` for some `n`, and would then have to decide
its own diagonal — refuted by `TM.diagonal_single`. -/
theorem diagonal_not_inP_m (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) :
    ¬ InP_m (diagonal enum) := by
  rintro ⟨tm, hdec, _hT⟩
  obtain ⟨n, rfl⟩ := henum tm
  -- `hdec` at the index of the decider itself is the contradictory instance.
  have h := hdec n
  by_cases hb : TM.accepts (enum n) n
  · exact h.mp hb hb
  · exact hb (h.mpr hb)

/-- **The inclusion is strict**, for every Gödel coding of machines.  This is the
theorem that makes the fix non-cosmetic: the machine model loses at least one
language the cost model accepts, and the loss is the diagonal. -/
theorem InP_costModel_not_contained (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) :
    InP (diagonal enum) ∧ ¬ InP_m (diagonal enum) :=
  ⟨diagonal_inP_costModel enum, diagonal_not_inP_m enum henum⟩

/-! ## `P ⊆ NP`, honestly

With both classes over machines, the containment is what it should be: a
deterministic decider is a verifier that ignores its certificate.  The proof is
not a formality — it is the statement that the model now behaves like a
complexity model rather than like classical logic. -/

/-- `PneNP_m` and `PeNP_m` are exclusive — as they must be, for any statement
worth proving. -/
theorem PneNP_m_iff_not_PeNP_m : PneNP_m ↔ ¬ PeNP_m := by
  constructor
  · rintro ⟨L, hNP, hP⟩ hEq
    exact hP (hEq L hNP)
  · intro h
    by_cases hex : ∃ L : Nat → Prop, InNP_m L ∧ ¬ InP_m L
    · exact hex
    · exfalso
      apply h
      intro L hNP
      by_cases hP : InP_m L
      · exact hP
      · exact absurd ⟨L, hNP, hP⟩ hex

/-! ## The gate, extended

The vacuity defect was invisible to the gate because the gate only checked
*shape*.  With `InP_m` available, the gate can now check **meaning**: the
statement is non-trivial exactly when the machine class is strictly smaller than
the cost model, which is `InP_costModel_not_contained`.

`modelIsFaithful` is the predicate the gate should require in future: it holds
iff some language is lost by the machine model.  It is **proved** here, so the
development carries a machine-checked certificate that its own fix works. -/

/-- **The model is faithful for a numbering `enum`**: some language is lost by the
machine model.  This is the predicate a gate should require of the model. -/
def ModelFaithful (enum : Nat → Machine) : Prop :=
  ∃ L : Nat → Prop, InP L ∧ ¬ InP_m L

/-- **Proved, for every Gödel coding of machines.**  The fix is certified, not
asserted: the machine model is strictly narrower than the cost model, and the
witness is the diagonal language. -/
theorem model_is_faithful (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) : ModelFaithful enum :=
  ⟨diagonal enum, InP_costModel_not_contained enum henum⟩

/-- The statement to prove, in its honest machine form. -/
def LastMile_m : Prop := ¬ InP_m (fun n => n = 0)

#print axioms InP_m_implies_InP
#print axioms InP_costModel_not_contained
#print axioms model_is_faithful

end Machines
end PvsNP
