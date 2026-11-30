import Lean
import PvsNP.Conjecture

/-!
# gate — runtime no-solution gate (`lake exe gate`)

Exits `0` when no declaration in the imported modules proves `PneNP` or
`PeNP` outright, and `1` otherwise (printing the offenders).  This is the
executable twin of the elaboration-time check in `GateNoSolution.lean`, which
already fails `lake build` in the same situation; running both means the gate
cannot be bypassed by a build that skips the command.

The rule is the one documented in `GateNoSolution.lean` (`isCancelling`): a
declaration is an offender iff its conclusion mentions `PvsNP.PneNP` or
`PvsNP.PeNP` without being one of them, or some hypothesis contains the
conjecture as a proper subexpression (`PneNP → False`).  Bare-hypothesis
transport (`SAT_separates → PneNP`) decides nothing and is allowed.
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

def isConjecture (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isConstOf ``PvsNP.PneNP || e.isConstOf ``PvsNP.PeNP

partial def containsConjectureProperly (e : Expr) : Bool :=
  go e.consumeMData
where
  go : Expr → Bool
  | .app f a => containsConjectureProperly f || containsConjectureProperly a
  | .lam _ t b _ => containsConjectureProperly t || containsConjectureProperly b
  | .forallE _ t b _ => containsConjectureProperly t || containsConjectureProperly b
  | .letE _ t v b _ =>
    containsConjectureProperly t || containsConjectureProperly v || containsConjectureProperly b
  | .mdata _ b => containsConjectureProperly b
  | .proj _ _ b => containsConjectureProperly b
  | e => isConjecture e

/-- Gate rule, identical to `GateNoSolution.isCancelling`. -/
def isCancelling (ty : Expr) : Bool :=
  let (hyps, concl) := splitHyps ty
  let conclusionBad := mentionsConjecture concl && !isConjecture concl
  let forcing := hyps.any fun d => !isConjecture d && containsConjectureProperly d
  conclusionBad || forcing

def offenders (env : Environment) : Array Name := Id.run do
  let mut bad : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    if mentionsConjecture ci.type && isCancelling ci.type then
      bad := bad.push n
  return bad

end PvsNP.Gate

def main : IO UInt32 := do
  -- Layer 1: the environment of the imported library (`PvsNP.Conjecture`).
  let env ← Lean.importModules #[{ module := `PvsNP.Conjecture }] {} (loadExts := false)
  let bad₁ := PvsNP.Gate.offenders env
  IO.println s!"gate[library]: {if bad₁.isEmpty then "PASS" else "FAIL"} \
— {bad₁.size} offending declaration(s)"
  -- Layer 2: re-parse the sources of `lean/` and re-run the rule in each.
  let bad₂ ← PvsNP.Gate.checkSources "."
  IO.println s!"gate[sources]: {if bad₂.isEmpty then "PASS" else "FAIL"} \
— {bad₂.size} offending declaration(s)"
  if bad₁.isEmpty && bad₂.isEmpty then
    IO.println "gate: PASS — the conjecture is stated, never decided (see PvsNP/Verdict.lean)."
    return 0
  else
    for b in bad₁ do IO.println s!"  library offender: {b}"
    for b in bad₂ do IO.println s!"  source offender:  {b}"
    return 1
