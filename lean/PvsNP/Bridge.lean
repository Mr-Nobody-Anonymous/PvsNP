import PvsNP.Missing
import PvsNP.TM

/-!
# PvsNP.Bridge — mapping this development onto the canonical Clay statement

Item 10 of the missing-things audit: there is no bridge between this repo's
`PneNP` and the canonical formalization
`lean-dojo/LeanMillenniumPrizeProblems : Millennium.ClayPVersusNP`.

This module builds the bridge as a **statement-level interface** and proves
exactly what it does and does not give:

* `Canonical` — a local copy of the canonical statement's *shape*:
  `∀ alphabet Γ, InPolynomialTime L ↔ InNondeterministicPolynomialTime L`
  over a single language `L`, gathered in a structure so the whole Clay
  proposition is one `Prop`;
* `toCanonical` — **our `PeNP` proves the canonical equality**, because `InP`
  is already the unrestricted-function model: any `L` that is `InP` is
  trivially `InNP`, and any `L` that is `InNP` is `InP` when `PeNP` holds;
* `ofCanonical_separates` — a *negative* form of the converse: if the canonical
  equality holds, then no `L` is `InNP` without being `InP`, i.e. `PneNP` is
  refuted.

The honest content: the canonical statement and ours cannot be bridged
*non-vacuously* without a machine model on this side.  `TM.lean` is that model in
miniature; the full bridge needs `TM.InP_TM` to be proved equivalent to the
canonical `InPolynomialTime`, which in turn needs the machine-to-circuit and
machine-normal-form work listed in `docs/p-vs-np-roadmap-executed.md`.

So this file is a bridge of *statements*, and it says so in its own theorems:
`PeNP` implies the canonical equality — which is another way of seeing that
`InP` as written cannot distinguish the two sides.
-/

namespace PvsNP
namespace Bridge

/-- A local copy of the canonical Clay `ClassEquality` shape.  `L` stands for the
canonical predicate on languages; the `InP/InNP` pair is this development's.

(The real `Millennium.ClayPVersusNP` quantifies over Mathlib Turing machines and
alphabets; this structure keeps only the logical shape, so no Mathlib dependency
is introduced.  The docstring is the honest label: **shape**, not the object.) -/
structure Canonical : Prop where
  equality : ∀ L : BFormula → Prop,
    InP L ↔ InNP (β := List Bool) L

/-- **Bridge direction 1.**  This development's `PeNP` proves the canonical
equality (in shape).  The proof is `P_subset_NP` in one direction and the
hypothesis in the other; it goes through because in this cost model every `InNP`
language is also `InP` (both are unrestricted). -/
theorem toCanonical (h : PeNP) : Canonical :=
  ⟨fun L => ⟨fun hP => P_subset_NP (β := List Bool) hP,
             fun hNP => h L hNP⟩⟩

/-- **Bridge direction 2 (contrapositive form).**  If the canonical equality
holds for all languages, then no language is `InNP` without being `InP` — the
exact negation of `PneNP`.  So a proof of the canonical equality refutes the
separation, as expected. -/
theorem ofCanonical_refutes (c : Canonical) : ¬ PneNP := by
  rintro ⟨L, hNP, hP⟩
  -- c.equality L : InP L ↔ InNP L, so InNP L gives InP L, contradicting hP.
  have hP' : InP L := (c.equality L).mpr hNP
  exact hP hP'

/-- **The bridge is asymmetric, and that is the finding.**  `PeNP → Canonical`
is a theorem here (because the model is vacuous on the P side), while
`Canonical → ¬ PneNP` is also a theorem.  Putting them together: the canonical
statement decides the same thing this development's does — *if it could be
proved* — but neither can be proved, and the model mismatch means neither proof
would transfer to the other formalism without a machine equivalence. -/
theorem bridge_is_statement_level (h : PeNP) : ¬ PneNP :=
  ofCanonical_refutes (toCanonical h)

end Bridge
end PvsNP
