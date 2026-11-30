import PvsNP.SAT

/-!
# PvsNP.Conjecture — the statement of the P versus NP problem

This module states the conjecture **without claiming to prove it**.  As of
29 November 2026 it is an open problem (Clay Millennium Prize, $1,000,000);
see `p-vs-np-attempt.md` for the full survey of attack routes and barriers.

Everything in this project that is *not* a bare definition is proved with
machine-checked proofs and no `sorry`.  The conjecture itself is a `Prop`:
proving `PneNP` (or `PeNP`) would win the Millennium Prize.
-/

namespace PvsNP

/-- **Conjecture (Cook 1971; Clay Millennium Prize Problem).**
There is a language in NP that is not decidable in polynomial time.
Stated over Boolean formulas as input type (equivalent to the classical
string formulation via the usual encoding lemmas). -/
def PneNP : Prop :=
  ∃ L : BFormula → Prop, InNP (β := List Bool) L ∧ ¬ InP L

/-- The opposite view: every NP language is in P. -/
def PeNP : Prop :=
  ∀ L : BFormula → Prop, InNP (β := List Bool) L → InP L

/-- Classical logic: the two statements are exact negations. -/
theorem PneNP_iff_not_PeNP : PneNP ↔ ¬ PeNP := by
  classical
  constructor
  · intro h hp
    obtain ⟨L, hnp, hnP⟩ := h
    exact hnP (hp L hnp)
  · intro h
    apply Classical.byContradiction
    intro hc
    apply h
    intro L hnp
    apply Classical.byContradiction
    intro hp
    exact hc ⟨L, hnp, hp⟩

/-- A smoke test: the problem is decidable as a meta-question
(either it has a proof or a refutation — which one, nobody knows). -/
theorem PneNP_or_not : PneNP ∨ ¬ PneNP := Classical.em _

/-- `SAT` is our candidate witness language: if `PneNP` holds via SAT, this is
the statement one would prove (it is exactly `SAT ∈ NP ∧ SAT ∉ P`). -/
def SAT_separates : Prop := InNP (β := List Bool) SAT ∧ ¬ InP SAT

/-- If SAT separates P from NP, then `PneNP` holds. -/
theorem SAT_separates_implies_PneNP : SAT_separates → PneNP := by
  intro ⟨hnp, hnP⟩
  exact ⟨SAT, hnp, hnP⟩

end PvsNP
