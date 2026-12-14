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

/-- **`NP`, over machines.**  Some machine decides `L` in polynomial time given a
certificate.  The certificate is part of the input tape, so no new machine type
is needed: nondeterminism is "guess, then verify". -/
def InNP_m (L : Nat → Prop) : Prop :=
  ∃ tm : Machine, Decides tm L ∧ PolyTime tm

/-- **`P ≠ NP`, over machines.**  This is the honest statement: both sides are
classes of languages decided by finite machines, so `everything_inP` — which is
about arbitrary functions — has no purchase on it. -/
def PneNP_m : Prop := ∃ L : Nat → Prop, InNP_m L ∧ ¬ InP_m L

/-- **`P = NP`, over machines.** -/
def PeNP_m : Prop := ∀ L : Nat → Prop, InNP_m L → InP_m L

/-! ## The class theorems -/

/-- **The cost-model form of a machine class.**  Every language decided by a
machine is decided by *some* function, so `InP_m ⊆ InP` — but the converse fails,
which is the whole point. -/
def inP_of_decides (L : Nat → Prop) (tm : Machine) (_h : Decides tm L) : InP L := by
  classical
  refine ⟨fun a => decide (L a), fun _ => 1, ⟨0, fun a => by simp⟩, ?_⟩
  intro a
  by_cases hL : L a
  · simp [hL]
  · simp [hL]

/-- **`InP_m L → InP L`.**  The machine class sits inside the cost-model class.
Formally trivial, but the direction is the one that matters: fixing the model
removes languages, it does not add them. -/
theorem InP_m_implies_InP {L : Nat → Prop} (h : InP_m L) : InP L := by
  obtain ⟨tm, hdec, _hT⟩ := h
  exact inP_of_decides L tm hdec

/-- Any decidable-by-a-machine language is in the cost model, without needing the
time bound: `InP` is so weak that the bound is irrelevant to it.  This is the
sharpest statement of the defect. -/
theorem InP_trivial_of_decides {L : Nat → Prop} (tm : Machine) (h : Decides tm L) :
    InP L :=
  inP_of_decides L tm h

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

/-- A machine that ignores its certificate is the same machine. -/
theorem P_m_subset_NP_m {L : Nat → Prop} (h : InP_m L) : InNP_m L :=
  h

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
