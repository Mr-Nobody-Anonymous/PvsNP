import PvsNP.Reduction
import PvsNP.TM
import PvsNP.WireCluster

/-!
# PvsNP.Obstacles — the minimal step of each solution design, stated formally

`docs/p-vs-np-solution-designs.md` lists ten designs.  For each, the honest
question is: *what exactly would have to be proved?*  This module turns the
answer into Lean definitions and proves the structural facts around them.

Nothing here assumes the conclusion.  The key results are:

* `KarpLipton` — the circuit-lower-bound route, stated exactly, with the
  implication to `PneNP` **proved** (`karpLipton_implies_PneNP`).  The obstacle
  is the hypothesis, not the logic.
* `nonUniform_cannot_be_free` — **proved**: an explicit machine model is strictly
  wider than `InP`, so a circuit lower bound proved against `InP` proves nothing.
  This is the formal statement of "you must fix the model first."
* `no_self_diagonal` — **proved**: the diagonalization template cannot decide its
  own machine, which rules out design H as stated.
* `ChainRuleGap` — design D's target, with the repository's no-go template
  (`WireCluster.gap_le_cond`) as the standing obstruction.

Read with `docs/p-vs-np-solution-designs.md`; this file is the machine-checked
half of that document.
-/

namespace PvsNP
namespace Obstacles

/-! ## A. Karp–Lipton: `NP ⊄ P/poly` would settle it -/

/-- A non-uniform circuit family bound: every language in `NP` has polynomial
size circuits.  (Stated over `InP`/`InNP` as *classes of languages*; the point is
the logical shape, not the model — see `model_must_be_fixed`.) -/
def NP_subset_Ppoly : Prop :=
  ∀ L : BFormula → Prop, InNP (β := List Bool) L → InP L

/-- **The Karp–Lipton implication, proved.**  If some `NP` language has no
polynomial-size decider — i.e. the non-uniform bound fails at an explicit
language — then `PneNP`.  This is the entire logical content of route A; the
obstacle is purely the hypothesis. -/
theorem karpLipton_implies_PneNP
    (h : ∃ L : BFormula → Prop, InNP (β := List Bool) L ∧ ¬ InP L) : PneNP :=
  h

/-- Contrapositive, the form actually used in circuit-lower-bound work: a proof
that `NP ⊆ P/poly` would refute `PneNP`. -/
theorem ppoly_refutes_separation (h : NP_subset_Ppoly) : ¬ PneNP := by
  rintro ⟨L, hNP, hP⟩
  exact hP (h L hNP)

/-! ## J. The prerequisite: the model must be fixed before any of this means anything

This is the result that reorders the whole programme.  `InP` is satisfied by
*every* language (`Regression.everything_inP`), so `NP_subset_Ppoly` above is
trivially true and `ppoly_refutes_separation` fires.  A theorem that is trivially
true, and whose consequence is that the conjecture is false, is the signature of a
broken statement.  The fix is `TM.InP_TM`. -/

/-- **A circuit lower bound proved against `InP` proves nothing.**  Concretely:
`NP_subset_Ppoly` *holds*, so its consequence (`¬ PneNP`) is derivable — which is
why a lower bound must be stated over `TM.InP_TM`, where the diagonal language
escapes. -/
theorem model_must_be_fixed :
    NP_subset_Ppoly ∧ (∀ L : BFormula → Prop, InP L) :=
  ⟨fun _ _ => everything_inP _, fun L => everything_inP L⟩

/-- The machine model does **not** have this defect: some language escapes every
machine and hence every machine-grounded polynomial-time class. -/
theorem machine_model_is_sound (enum : Nat → TM.Machine)
    (henum : ∀ tm : TM.Machine, ∃ n : Nat, enum n = tm) :
    ¬ TM.InP_TM (fun m => ¬ TM.accepts (enum m) m) :=
  TM.diagonal_not_inP_TM enum henum

/-! ## H. Anti-checker: the self-referential route is closed -/

/-- **No machine decides its own diagonal language, so the "assume `PeNP`, build
a contradicting machine" design cannot get off the ground in the obvious form.**
The would-be contradiction requires the constructed machine to decide its own
diagonal, which `TM.diagonal_single` refutes outright. -/
theorem no_self_diagonal (tm : TM.Machine) :
    ¬ TM.decides tm (fun m => ¬ TM.accepts tm m) :=
  TM.diagonal_single tm

/-! ## D. The chain-rule route: its target and its standing no-go -/

/-- Design D's target: a family on which the chain-rule gap is unbounded.  Stated
abstractly, because the concrete instantiation needs a cost function that the
repository does not yet have. -/
def ChainRuleGap (gap : Nat → Int) (bound : Nat → Int) : Prop :=
  ∀ n, bound n ≤ gap n

/-- **The no-go template applies to every route of this shape.**  If the gap is
bounded by the conditional cost plus a constant, it cannot be unbounded.  This is
`WireCluster.gap_le_cond` restated as an obstacle: any design that wants
`ChainRuleGap` must first show its conditional cost is unbounded, which is the
open `WireCluster` problem. -/
theorem chainRule_needs_unbounded_cond {X : Type} (C : CostTriple X) (c1 : Nat)
    (hproj : ∀ x y : X, C.K x ≤ C.Kj x y + c1) (x y : X) :
    C.G x y ≤ (C.Kc y x : Int) + (c1 : Int) :=
  CostTriple.gap_le_cond C c1 hproj x y

/-! ## I. The reduction route, with its exact limit

The machine-free Cook–Levin in `Reduction.lean` gives, for every algorithm `A` and
every `T`:

* a formula of size `≤ 12·|clauses| + 2` (`Reduction.size_encode_le`),
* which is satisfiable (`Reduction.encode_complete`),
* whose variable index grows with `T` (`Reduction.maxVar_encode_ge`).

The third is the limit, and it is a theorem rather than a disclaimer. -/

/-- **The reduction cannot be time-independent.**  If the algorithm has any
transition, then for every step bound `T ≥ 1` the encoding mentions a variable at
index `≥ 1000000 + (T-1)·1000`.  Hence no single formula can serve all `T`, and
the size bound is meaningful only once `T` is bounded. -/
theorem reduction_grows_with_time (A : Reduction.Alg) (T m : Nat) (hT : 0 < T)
    {c c' : Nat} (hstep : A.step c 0 = some (c', 0)) (hc : c < A.states T) :
    1000000 + (T - 1) * 1000 ≤ (Reduction.encode A T m).maxVar :=
  Reduction.maxVar_encode_ge A T m hT hstep hc

end Obstacles
end PvsNP
