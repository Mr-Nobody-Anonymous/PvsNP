import PvsNP.Conjecture

/-!
# PvsNP.Missing — the exact last mile

The question "what is missing to solve P vs NP?" has a precise answer, and this
module states it as a Lean definition with the reduction to the conjecture
machine-checked.

**The missing theorem** is `LastMile : ¬ InP SAT` — *no polynomial-time
algorithm decides SAT*.  Nothing in this repository proves it, and nobody
else has either.

What makes it "the last mile" is the theorem `lastMile_implies_PneNP`: given
`LastMile`, the conjecture follows in one step from `SAT_in_NP` (`SAT.lean`).
So the entire distance between this repository and a Millennium Prize proof is
that single `¬ InP SAT`.

Two honest gaps keep this reduction from being an *equivalence* inside the
formalization:

1. **Cook–Levin is not formalized.**  `PneNP` is "some NP language is not in
   P".  To conclude that *proving `PneNP` requires* separating SAT, one needs
   "SAT is NP-complete", i.e. a polynomial-time reduction from every NP
   language to SAT.  `SAT.lean` proves `SAT ∈ NP` (the easy half) but not
   NP-hardness.  Hence `lastMile_implies_PneNP` is an implication in one
   direction only.
2. **The cost model is abstract.**  `InP`/`InNP` are defined by poly-bounded
   cost functions (`Classes.lean`), not by an explicit Turing machine.  The
   two are classically inter-translatable with polynomial overhead, but that
   translation is out of scope here (documented in `lean/README.md`).

Beyond the formalization, the mathematics that is missing is the same thing
that has been missing since 1971: a **superpolynomial lower bound for an
explicit function against unrestricted circuits**, proved by a technique that
is simultaneously non-relativizing, non-naturalizing and non-algebrizing —
none of which exists (see `docs/p-vs-np-attempt.md`).
-/

namespace PvsNP

/-- **The last mile.**  SAT has no polynomial-time decider.  This is the
single unproved proposition separating this development from `PneNP`. -/
def LastMile : Prop := ¬ InP SAT

/-- Proving `LastMile` settles the problem: `SAT ∈ NP` is already a theorem,
so "SAT has no poly-time decider" *is* `PneNP`, verbatim. -/
theorem lastMile_implies_PneNP (h : LastMile) : PneNP :=
  ⟨SAT, SAT_in_NP, h⟩

/-- The opposite world: if every NP language is in P, SAT in particular is. -/
theorem PeNP_implies_SAT_inP (h : PeNP) : InP SAT :=
  h SAT SAT_in_NP

/-- The whole problem, seen from SAT: exactly one of these two propositions
holds, and which one is unknown.  (`LastMile` mentions no conjecture constant,
so this is also the honest "dichotomy" statement: the conjecture or a SAT
algorithm.) -/
theorem sat_dichotomy : InP SAT ∨ LastMile := Classical.em (InP SAT)

/-- The missing theorem is not derivable from its own negation: proving
`LastMile` and refuting it are different tasks (trivially, but explicitly). -/
theorem lastMile_or_not : LastMile ∨ ¬ LastMile := Classical.em _

#print axioms lastMile_implies_PneNP
#print axioms PeNP_implies_SAT_inP

end PvsNP
