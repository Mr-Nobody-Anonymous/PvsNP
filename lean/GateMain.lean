import Lean
import PvsNP.Conjecture

/-!
# gate — runtime no-solution gate (`lake exe gate`)

Exits `0` when no declaration in the development decides `PneNP` or `PeNP`,
and `1` otherwise (printing the offenders).  This is the executable twin of
the elaboration-time check in `GateNoSolution.lean`; running both means the
gate cannot be bypassed by a build that skips one of them.

Two layers:

* **library**: import `PvsNP.Conjecture` and scan its whole environment;
* **sources**: re-parse every `.lean` file of `lean/` (one module per file,
  plus the top-level `TestMain` / `GateMain` / `GateNoSolution`), build each
  file's import environment, and apply the same rule — so a proof that the
  library imports never reach is still caught.

The rule (`isCancelling`, documented in `GateNoSolution.lean`): a declaration
is an offender iff its conclusion mentions `PvsNP.PneNP` or `PvsNP.PeNP`
without *being* one of them, or some hypothesis contains the conjecture as a
proper subexpression (`PneNP → False`).  Bare hypothesis transport
(`SAT_separates → PneNP`) decides nothing and is allowed.
-/

open Lean

namespace PvsNP.Gate

def mentionsConjecture (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    n == ``PvsNP.PneNP || n == ``PvsNP.PeNP

def isConjecture (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isConstOf ``PvsNP.PneNP || e.isConstOf ``PvsNP.PeNP

/-- Proper-subexpression test for the conjecture, by hand (statements are
small, and this avoids depending on metadata APIs). -/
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

/-- Peel `∀`/`→` binders; returns (hypotheses, conclusion). -/
partial def splitHyps : Expr → Array Expr × Expr
  | .forallE _ d b _ =>
    let (ds, c) := splitHyps b
    (ds.push d, c)
  | c => (#[], c)

/-- The gate rule. -/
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

/-- Top-level files of `lean/` (add files here when the layout changes). -/
def RULES : Array String :=
  #["TestMain.lean", "GateMain.lean", "GateNoSolution.lean"]

/-- Re-parse each source file of `lean/` and apply the rule in its environment. -/
def checkSources (leanDir : System.FilePath := ".") : IO (Array String) := do
  let sub : Array String ← try
      let entries ← (leanDir / "PvsNP").readDir
      pure (entries.map fun e => "PvsNP/" ++ e.fileName)
    catch _ => pure #[]
  let files := sub.toList ++ RULES.toList
  let mut bad : Array String := #[]
  for f in files do
    let path := leanDir / f
    unless (← path.pathExists) do continue
    let input ← IO.FS.readFile path
    let (imports, _, _) ← Lean.Elab.parseImports input (fileName := path.toString)
    let env ← Lean.importModules imports {} (loadExts := false)
    for n in offenders env do
      bad := bad.push s!"{f}: {n}"
  return bad

end PvsNP.Gate

def main : IO UInt32 := do
  -- Layer 1: the environment of the library itself.
  let env ← Lean.importModules #[{ module := `PvsNP.Conjecture }] {} (loadExts := false)
  let bad₁ := PvsNP.Gate.offenders env
  IO.println s!"gate[library]: {if bad₁.isEmpty then "PASS" else "FAIL"} — {bad₁.size} offending declaration(s)"
  -- Layer 2: the sources of `lean/`.
  let bad₂ ← PvsNP.Gate.checkSources "."
  IO.println s!"gate[sources]: {if bad₂.isEmpty then "PASS" else "FAIL"} — {bad₂.size} offending declaration(s)"
  if bad₁.isEmpty && bad₂.isEmpty then
    IO.println "gate: PASS — the conjecture is stated, never decided (see PvsNP/Verdict.lean)."
    return 0
  else
    for b in bad₁ do IO.println s!"  library offender: {b}"
    for b in bad₂ do IO.println s!"  source offender:  {b}"
    return 1
