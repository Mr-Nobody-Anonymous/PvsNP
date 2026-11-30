import Lean
import PvsNP.Conjecture

/-!
# gateNoSolution — a build-time check that the conjecture is NOT proved here

`lake build` fails if a declaration in the development decides
`PvsNP.PneNP` or `PvsNP.PeNP`.

The point is not to forbid a future proof — if one is found, delete this
module and collect the prize.  The point is to make the answer "no, this
formalization does not solve P vs NP" **machine-checkable**, instead of a
sentence in a README.  `#print axioms` tells you which axioms a proof leans
on; this gate tells you that no proof of the conjecture exists here at all.

The rule (`PvsNP.Gate.isCancelling`, shared with `GateMain.lean`):

* a **bare conclusive** occurrence of `PneNP`/`PeNP` — the whole type, a
  conjunct `PneNP ∧ Q`, a disjunct `PneNP ∨ Q`, … — decides the conjecture;
* a **forcing hypothesis** — a hypothesis that contains the conjecture as a
  proper subexpression, e.g. `PneNP → False` — proves it by contradiction;
* **hypothesis transport** (`SAT_separates → PneNP`) and identity-flavoured
  shapes (`PneNP → PneNP`) decide nothing and are allowed.

Two checks run at elaboration time; both `throwError`, so `lake build` fails:

1. **Library census.**  Every declaration of this module (hence every
   declaration of `PvsNP` and its imports, re-exported here) is scanned and
   offenders are reported.  Wired into `lake build` as `lean_lib
   gateNoSolution`.
The executable twin `lake exe gate` (`GateMain.lean`) additionally re-parses
the sources of `lean/` and re-runs the same rule in each import environment,
so a proof that bypasses this module's imports is still caught.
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
`Expr.getUsedConstants` only collects `Expr.const` nodes, so this walks the
syntax explicitly (cheap: statements are small). -/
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

/-- Peel `∀`/`→` binders; returns the hypotheses (domain types) and the
conclusion.  `∀ x : PneNP, …` counts as a hypothesis just like `PneNP → …`. -/
partial def splitHyps : Expr → Array Expr × Expr
  | .forallE _ d b _ =>
    let (ds, c) := splitHyps b
    (ds.push d, c)
  | c => (#[], c)

/-- `true` iff the statement decides the conjecture.  This is the gate rule
documented above. -/
def isCancelling (ty : Expr) : Bool :=
  let (hyps, concl) := splitHyps ty
  let conclusionBad := mentionsConjecture concl && !isConjecture concl
  let forcing := hyps.any fun d => !isConjecture d && containsConjectureProperly d
  conclusionBad || forcing

/-- Every declaration in `env` that decides the conjecture. -/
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
  -- (1) Census, so it appears in every build log.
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
