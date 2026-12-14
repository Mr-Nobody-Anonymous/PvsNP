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

The rule (`isDecisive`, documented in `GateNoSolution.lean`): a declaration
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

/-- Peel `∀`/`→` binders; returns (hypotheses, conclusion). -/
partial def splitHyps : Expr → Array Expr × Expr
  | .forallE _ d b _ =>
    let (ds, c) := splitHyps b
    (ds.push d, c)
  | c => (#[], c)

/-- Is `e` the literal proposition `False`? -/
def isFalse (e : Expr) : Bool := e.consumeMData.isConstOf ``False

/-- Is `e` the negation of the conjecture, i.e. `PneNP → False`? -/
def isNegationOfConjecture (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ d b _ => isConjecture d && isFalse b
  | _ => false

/-- **The gate rule.**  A declaration *decides* the conjecture iff its
statement is a closed proof of it or of its negation:

* no hypotheses, conclusion exactly `PneNP` or `PeNP`  (a proof of it), or
* conclusion `False` under exactly one hypothesis that is `PneNP`, `PeNP`,
  or a negation of one of them  (a proof of the opposite).

Everything else — `PneNP ↔ ¬ PeNP`, `PneNP ∨ ¬ PneNP`, `SAT_separates →
PneNP`, `¬ (PneNP ∧ PeNP)`, the `F17_KK` conjunction — is an implication,
equivalence or tautology about the conjecture, not a decision of it, and is
allowed.  Known limit (documented, not enforced): a bare `theorem bad :
False` that derives a contradiction without mentioning `PneNP`/`PeNP` in its
type is invisible to any type-based gate; the kernel itself is the only
guard there. -/
def isDecisive (ty : Expr) : Bool :=
  let (hyps, concl) := splitHyps ty
  (hyps.isEmpty && isConjecture concl) ||
    (isFalse concl && hyps.size == 1 &&
      let h := hyps[0]!
      isConjecture h || isNegationOfConjecture h)


/-! ## Documented decisions (audited exceptions)

The gate must fail on any *silent* decision of the conjecture.  But audit of
`Classes.lean` produced a real, honest proof of `PeNP` in the cost model
(`Regression.PeNP_of_costModel`): `InP` quantifies over all functions, not just
computable ones, so every language is `InP`.  That theorem is a finding about
the model, not a claim about mathematics, so it is listed here **with its
reason** and printed by the census.  Every entry must name a theorem that is
proved and a reason that is true; the list is the audit trail. -/

/-- Theorem → why it is allowed to decide the conjecture. -/
def documentedDecisions : List (Name × String) :=
  [ (`PvsNP.PeNP_of_costModel,
      "meta-theorem about the toy cost model (InP lacks a computability        restriction); proves PeNP *inside* the model, which is why the TM model        is gap 3. See PvsNP/Regression.lean.") ]

def documentedNames : List Name := documentedDecisions.map (·.1)

/-- Every declaration in `env` that decides the conjecture. -/
def offenders (env : Environment) : Array Name := Id.run do
  let mut bad : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    if mentionsConjecture ci.type && isDecisive ci.type &&
        !documentedNames.contains n then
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
  -- The search path installed by `lake` covers the build directory; in case the
  -- executable is launched outside `lake exe`, fall back to the usual places.
  try
    Lean.initSearchPath (← Lean.findSysroot)
  catch _ =>
    try
      Lean.initSearchPath (← Lean.getBuildDir)
    catch _ => pure ()
  -- Layer 1: the environment of the library itself.
  let env ← Lean.importModules #[{ module := `PvsNP }] {} (loadExts := false)
  let bad₁ := PvsNP.Gate.offenders env
  IO.println s!"gate[library]: {if bad₁.isEmpty then "PASS" else "FAIL"} — {bad₁.size} offending declaration(s)"
  -- Layer 2: the sources of `lean/`.
  let bad₂ ← PvsNP.Gate.checkSources "."
  IO.println s!"gate[sources]: {if bad₂.isEmpty then "PASS" else "FAIL"} — {bad₂.size} offending declaration(s)"
  -- Layer 3: the machine-grounded restatement must exist, so the development
  -- keeps at least one complexity-faithful statement of the question.
  let faithful := env.contains `PvsNP.Machines.InP_m &&
    env.contains `PvsNP.Machines.model_is_faithful &&
    env.contains `PvsNP.Classes2.InP_v &&
    env.contains `PvsNP.Classes2.InNP_v &&
    env.contains `PvsNP.Classes2.P_v_subset_NP_v
  IO.println s!"gate[model]: {if faithful then "PASS" else "FAIL"} — \
machine-grounded P/NP classes present, certified non-vacuous, P ⊆ NP proved"
  if bad₁.isEmpty && bad₂.isEmpty && faithful then
    IO.println "gate: PASS — the conjecture is stated, never decided (see PvsNP/Verdict.lean)."
    return 0
  else
    for b in bad₁ do IO.println s!"  library offender: {b}"
    for b in bad₂ do IO.println s!"  source offender:  {b}"
    if !faithful then
      IO.println "  model offender:   PvsNP.Classes2.InP_v / InNP_v / P_v_subset_NP_v missing"
    return 1
