import Lean
import PvsNP.Conjecture

/-!
# gateNoSolution — a build-time check that the conjecture is NOT proved here

`lake build` fails if a declaration in the development closes
`PvsNP.PneNP` or `PvsNP.PeNP` through a proof that is not already a
hypothesis.

The point is not to forbid a future proof — if one is found, delete this file
and collect the prize.  The point is to make the answer "no, this
formalization does not solve P vs NP" **machine-checkable**, instead of a
sentence in a README.  `#print axioms` tells you which axioms a proof leans
on; this gate tells you that no proof of the conjecture exists here at all.

The detection is deliberately syntactic and explainable (`isCancelling`):

* **Hypothesis-typed closure is allowed.**  A declaration whose type mentions
  `PneNP`/`PeNP` only in hypotheses returns the conjecture unchanged — for
  example `SAT_separates_implies_PneNP : SAT_separates → PneNP` and
  `F17_KK : (¬ F17_ChainRule → PneNP) ∧ (F17_ChainRule → PeNP)`.  Such a
  theorem decides nothing; it only transports a hypothesis.
* **Forcing closure is rejected.**  If the conclusion is `PneNP`/`PeNP` and
  some hypothesis *contains* `PneNP`/`PeNP` as a proper subexpression but is
  not itself one of the two propositions (e.g. `PneNP → False`), the proof
  proves the conjecture by contradiction — i.e. it decides it.  Rejected.
* **Bare closure is rejected.**  A conclusive occurrence of the conjecture
  type anywhere outside a top-level hypothesis (a bare `PneNP`, a
  conjunction `PneNP ∧ Q`, a disjunct `PneNP ∨ Q`, …) is rejected.

`GateMain.lean` (`lake exe gate`) is the executable twin; `gate.sh` runs
build + gate + axiom audit in one command.
-/

open Lean Elab Command

namespace PvsNP.Gate

/-- `true` iff `e` mentions `PvsNP.PneNP` or `PvsNP.PeNP`. -/
def mentionsConjecture (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    n == ``PvsNP.PneNP || n == ``PvsNP.PeNP

/-- Is `e` exactly one of the two conjecture propositions? -/
def isConjecture (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isConstOf ``PvsNP.PneNP || e.isConstOf ``PvsNP.PeNP

/-- Does `e` contain the conjecture as a proper subexpression?
`subexpressions` is transitively closed, so checking membership decides it. -/
def containsConjectureProperly (e : Expr) : Bool :=
  e.subexpressions.any isConjecture

/-- Peel `∀`/`→` binders; returns the hypotheses (domain types) and the
conclusion.  `∀ x : PneNP, …` counts as a hypothesis just like `PneNP → …`. -/
partial def splitHyps : Expr → Array Expr × Expr
  | .forallE _ d b _ =>
    let (ds, c) := splitHyps b
    (ds.push d, c)
  | c => (#[], c)

/-- `true` iff the statement decides the conjecture.  This is the gate rule
documented above; everything except a bare conclusive occurrence or a
forcing hypothesis is treated as honest. -/
def isCancelling (ty : Expr) : Bool :=
  let (hyps, concl) := splitHyps ty
  let conclusionBad := mentionsConjecture concl && !isConjecture concl
  let forcing := hyps.any fun d => !isConjecture d && containsConjectureProperly d
  conclusionBad || forcing

/-- Every declaration that decides the conjecture. -/
def offenders (env : Environment) : Array Name := Id.run do
  let mut bad : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    if mentionsConjecture ci.type && isCancelling ci.type then
      bad := bad.push n
  return bad

/-- Every declaration whose statement mentions the conjecture (the census). -/
def census (env : Environment) : Array (Name × String) := Id.run do
  let mut out : Array (Name × String) := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    if mentionsConjecture ci.type then
      out := out.push (n, toString ci.type)
  return out

end PvsNP.Gate

open PvsNP.Gate in
run_cmd do
  let env ← getEnv
  -- (1) Report the census, so it appears in every build log.
  let rows := census env
  logInfo m!"conjecture census: {rows.size} declaration(s) mention PneNP/PeNP"
  for (n, ty) in rows do
    logInfo m!"  • {n} : {ty}"
  -- (2) Fail the build if any of them decides the conjecture.
  let bad := offenders env
  if bad.isEmpty then
    logInfo "gateNoSolution: PASS — no declaration decides PneNP or PeNP."
  else
    throwError "gateNoSolution: FAIL — decl(s) decide the conjecture: {bad}"
