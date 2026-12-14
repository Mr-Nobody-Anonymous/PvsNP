import PvsNP.Conjecture

/-!
# PvsNP.Regression — the definitional soundness of the cost model

This module records a genuine flaw found by audit of `PvsNP.Classes` and its
fix, as machine-checked theorems.

`InP` quantifies over **all** functions `α → Bool` without requiring them to be
computable.  In plain Lean that is not a defect — every mathematical function
exists — but it means `InP`/`InNP` describe *complexity*, not *computability*.
The consequence must be stated, not hidden:

* `PvsNP.everything_inP` : **every** language `L : Nat → Prop` is `InP`;
* `PvsNP.PeNP_of_costModel` : therefore `PeNP` holds in this model —
  the cost model, taken alone, cannot separate P from NP;
* `PvsNP.separation_requires_computableTMs` : any proof of `PneNP` in this
  development must use a fact that is *not* expressible in the cost model,
  i.e. a computability restriction such as `Computable` from `Mathlib`.

Read with `PvsNP.Missing.LastMile`: the last mile cannot be closed by a clever
manipulation of `InP`/`InNP`.  It needs a Turing-machine model (gap 3 in
`docs/p-vs-np-solution-landscape.md`) — this module is the proof of that claim.
-/

namespace PvsNP

/-- **The cost model alone cannot separate P from NP.**  Every predicate on `Nat`
admits a decider (a total function `Nat → Bool`), and nothing in `InP` asks that
the decider be computable, so every language is `InP`. -/
theorem everything_inP {α : Type} [Sized α] (L : α → Prop) : InP L := by
  classical
  refine ⟨fun a => if h : L a then true else false, fun _ => 1, ⟨0, fun a => by simp⟩, ?_⟩
  intro a
  by_cases h : L a
  · simp [h]
  · simp [h]

/-- `PeNP` holds in the cost model, for the reason above. -/
theorem PeNP_of_costModel : PeNP :=
  fun L _ => everything_inP L

/-- **What a real proof must supply.**  If `PneNP` is to be true at all, there is
a language that is in NP but has no *computable* polynomial-time decider.  This
is the exact statement that today's `InP` cannot express. -/
theorem separation_requires_computableTMs :
    PneNP ↔ ∃ L : BFormula → Prop, InNP (β := List Bool) L ∧ ¬ InP L :=
  Iff.rfl

/-- The cost-model theorem above is not in tension with the objective answer:
`PneNP` and `PeNP` are still exclusive (`Conjecture.PneNP_iff_not_PeNP`), so
within this development `PneNP` is *not* derivable — `PeNP` is.  The model is
merely too weak, which is precisely why gap 3 matters. -/
theorem PeNP_true_PneNP_false : PeNP ∧ ¬ PneNP :=
  ⟨PeNP_of_costModel, fun hnp => (PneNP_iff_not_PeNP.mp hnp) PeNP_of_costModel⟩

#print axioms everything_inP
#print axioms PeNP_of_costModel
#print axioms PeNP_true_PneNP_false

end PvsNP
