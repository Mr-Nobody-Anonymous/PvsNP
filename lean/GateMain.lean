import Lean
import PvsNP.Conjecture

/-!
# gate — runtime no-solution gate (`lake exe gate`)

Exits `0` when no declaration in the imported modules proves `PneNP` or
`PeNP` outright, and `1` otherwise (printing the offenders).  This is the
executable twin of the elaboration-time check in `GateNoSolution.lean`, which
already fails `lake build` in the same situation; running both means the gate
cannot be bypassed by a build that skips the command.

The logic mirrors `GateNoSolution.lean`: a declaration is an offender iff its
type mentions `PvsNP.PneNP`/`PvsNP.PeNP` and its *conclusion* mentions them
too.  Mentions confined to hypotheses (`SAT_separates → PneNP`) are the honest
shape of every theorem about the conjecture and are not offenders.
-/

open Lean

namespace PvsNP.Gate

def mentionsConjecture (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    n == ``PvsNP.PneNP || n == ``PvsNP.PeNP

/-- Peel `∀`/`→` binders; returns (hypotheses, conclusion). -/
partial def splitHyps : Expr → Array Expr × Expr
  | .forallE _ d b _ =>
    let (ds, c) := splitHyps b
    (ds.push d, c)
  | c => (#[], c)

def isHonestStatement (ty : Expr) : Bool :=
  let (_, concl) := splitHyps ty
  !mentionsConjecture concl

def offenders (env : Environment) : Array Name := Id.run do
  let mut bad : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    if mentionsConjecture ci.type && !isHonestStatement ci.type then
      bad := bad.push n
  return bad

end PvsNP.Gate

def main : IO UInt32 := do
  let env ← Lean.getEnv
  let bad := PvsNP.Gate.offenders env
  if bad.isEmpty then
    IO.println "gate: PASS — no declaration in the development proves PneNP or PeNP."
    IO.println "gate: (the conjecture is stated, never decided; see PvsNP/Verdict.lean)"
    return 0
  else
    IO.println s!"gate: FAIL — declaration(s) prove the conjecture outright: {bad.toList}"
    return 1
