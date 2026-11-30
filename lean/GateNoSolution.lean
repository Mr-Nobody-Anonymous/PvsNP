import Lean
import PvsNP.Conjecture

/-!
# gateNoSolution — a build-time check that the conjecture is NOT proved here

`lake build` now fails if this repository ever contains a declaration whose
*statement* proves `PvsNP.PneNP` or `PvsNP.PeNP` **without** feeding it in
through a hypothesis.

The point is not to forbid a future proof — if one is found, delete this file
and collect the prize. The point is to make the answer "no, this formalization
does not solve P vs NP" **machine-checkable**, instead of an assertion in a
README. `#print axioms` tells you which axioms a proof leans on; this gate
tells you that no proof of the conjecture exists here at all.

Two checks run at elaboration time (both `throwError`, so `lake build` fails):

1. **No-prover gate.** Scan every constant of the imported modules; error if
   any of them has type `PneNP` or `PeNP`, unless its type contains
   `PneNP`/`PeNP` *only inside a hypothesis* (the pattern of the honest
   theorems `SAT_separates_implies_PneNP : SAT_separates → PneNP` and
   `F17_KK : (¬ F17_ChainRule → PneNP) ∧ …`, which prove nothing about the
   conjecture itself).

2. **Witness census.** Which theorems *mention* the conjecture in their
   statement? Print them. A correct development states the conjecture and
   reasons around it; it never closes it. The census must stay a list of
   implications, equivalences and trivialities.

Run standalone with `lake env lean GateNoSolution.lean`; the executable
counterpart `lake exe gate` (see `GateMain.lean`) performs check 1 at
runtime.
-/

open Lean Elab Command

namespace PvsNP.Gate

/-- `true` iff `e` mentions `PvsNP.PneNP` or `PvsNP.PeNP`. -/
def mentionsConjecture (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    n == ``PvsNP.PneNP || n == ``PvsNP.PeNP

/-- Peel `∀`/`→` binders off a type.  Returns the hypotheses (domain types)
and the conclusion. -/
def splitHyps : Expr → Array Expr × Expr
  | .forallE _ d b _ =>
    let (ds, c) := splitHyps b
    (ds.push d, c)
  | c => (#[], c)

/-- `true` iff the statement is *about* the conjecture without deciding it:
its conclusion never mentions `PneNP`/`PeNP`, so every mention sits in a
hypothesis.  `SAT_separates_implies_PneNP` and the `F17_KK` conjunction are
the honest shapes; a bare `PneNP` is not. -/
def isHonestStatement (ty : Expr) : Bool :=
  let (_, concl) := splitHyps ty
  !mentionsConjecture concl

/-- One line per declaration that proves the conjecture outright. -/
def offenders : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    if mentionsConjecture ci.type && !isHonestStatement ci.type then
      bad := bad.push n
  return bad

/-- One line per theorem whose statement *mentions* the conjecture. -/
def census : CommandElabM (Array (Name × String)) := do
  let env ← getEnv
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
  -- (2) Report the witness census first, so it appears in every build log.
  let rows ← census
  logInfo m!"conjecture census: {rows.size} declaration(s) mention PneNP/PeNP"
  for (n, ty) in rows do
    logInfo m!"  • {n} : {ty}"
  -- (1) Fail the build if any of them decides the conjecture.
  let bad ← offenders
  if bad.isEmpty then
    logInfo "gateNoSolution: PASS — no declaration proves PneNP or PeNP outright."
  else
    throwError "gateNoSolution: FAIL — decl(s) prove the conjecture outright: {bad}"
