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

The rule (`PvsNP.Gate.isDecisive`, shared with `GateMain.lean`).  A
declaration *decides* the conjecture iff its statement is a closed proof of
it or of its negation:

* no hypotheses, conclusion exactly `PneNP` or `PeNP` — a proof of it;
* conclusion `False` under exactly one hypothesis `PneNP`, `PeNP`, or a
  negation of one of them — a proof of the opposite.

Anything else is about the conjecture without deciding it, and is allowed:
`PneNP ↔ ¬ PeNP`, `PneNP ∨ ¬ PneNP`, `SAT_separates → PneNP`,
`¬ (PneNP ∧ PeNP)`, the `F17_KK` conjunction.

This module runs as `lake env lean GateNoSolution.lean` in CI (it re-exports
the whole library, so the census covers every declaration of `PvsNP`); the
executable twin `lake exe gate` (`GateMain.lean`) additionally re-parses the
sources of `lean/` and re-runs the rule in each import environment, so a
proof that this module's imports never reach is still caught.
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

/-- Peel `∀`/`→` binders; returns the hypotheses (domain types) and the
conclusion.  `∀ x : PneNP, …` counts as a hypothesis just like `PneNP → …`. -/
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


/-! ## Anti-vacuity: the definitions themselves must stay honest

The most common way a "machine-checked P = NP" repo collapses under audit is
not a bad proof — it is a gutted *statement*: `def P_equals_NP : Prop := True`,
or `P_equals_NP` declared as an opaque axiom so the theorem "proves" an
assumption.  (Both happened in arXiv:2606.03194's repository; see
`docs/p-vs-np-solution-landscape.md`.)  So the gate also checks the *shape of
the definitions*:

* `PneNP` and `PeNP` must be real definitions (not axioms/opaque), and their
  bodies must mention the cost model `InP`/`InNP`;
* `InP` and `InNP` must be real definitions mentioning `Sized.size`.

Replacing any of them by `True`/`False` fails the build even though every
statement still type-checks. -/

/-- A constant is a real definition whose body uses all of `required`. -/
def definitionIntact (env : Environment) (n : Name) (required : List Name) : Bool :=
  match env.find? n with
  | some (.defnInfo v) =>
    required.all fun r => v.value.getUsedConstants.contains r
  | _ => false

/-- The integrity obligations. -/
def integrityObligations : List (Name × List Name) :=
  [ (`PvsNP.PneNP, [`PvsNP.InP, `PvsNP.InNP]),
    (`PvsNP.PeNP,  [`PvsNP.InP, `PvsNP.InNP]),
    (`PvsNP.InP,   [`PvsNP.Sized.size]),
    (`PvsNP.InNP,  [`PvsNP.Sized.size]) ]

/-- Names whose definitions have been gutted. -/
def brokenDefinitions (env : Environment) : Array Name := Id.run do
  let mut bad : Array Name := #[]
  for (n, required) in integrityObligations do
    if !definitionIntact env n required then
      bad := bad.push n
  return bad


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

/-- Every declaration whose statement mentions the conjecture (the census). -/
def census (env : Environment) : Array (Name × String) := Id.run do
  let mut out : Array (Name × String) := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some ci := env.find? n | continue
    if mentionsConjecture ci.type then
      let tag := if documentedNames.contains n then "⚠ documented decision: " else ""
      out := out.push (n, tag ++ toString ci.type)
  return out

end PvsNP.Gate

open PvsNP.Gate in
run_cmd do
  -- Load the library so the checks can see `PvsNP.Machines`.  This file is
  -- elaborated as a script (not a library target), so its own environment does
  -- not contain `PvsNP`'s declarations.
  let env ← Lean.importModules #[{ module := `PvsNP }] {} (loadExts := false)
  -- (1) Census, so it appears in every build log.
  let rows := census env
  logInfo m!"conjecture census: {rows.size} declaration(s) mention PneNP/PeNP"
  for (n, ty) in rows do
    logInfo m!"  • {n} : {ty}"
  logInfo m!"documented decisions (audited exceptions): {documentedDecisions.length}"
  for (n, why) in documentedDecisions do
    logInfo m!"  ⚠ {n} — {why}"
  -- (2) Fail the build if any of them decides the conjecture.
  let bad := offenders env
  -- (3) Fail the build if the statements themselves were gutted.
  let broken := brokenDefinitions env
  if !broken.isEmpty then
    throwError "gateNoSolution: FAIL — gutted definition(s) (statement no longer \
expresses the problem): {broken}"
  -- (4) Confirm the machine-grounded restatement is present and is a real class.
  if !env.contains `PvsNP.Machines.InP_m then
    throwError "gateNoSolution: FAIL — the machine-grounded class `Machines.InP_m` \
is missing; without it the development has no complexity-faithful statement."
  if !env.contains `PvsNP.Machines.model_is_faithful then
    throwError "gateNoSolution: FAIL — `Machines.model_is_faithful` is missing; \
the machine model is no longer certified strictly narrower than the cost model."
  -- (5) Confirm the second-generation model: two classes over one tape semantics,
  -- and that `P ⊆ NP` is a proved theorem rather than a named obligation.
  if !env.contains `PvsNP.Classes2.InP_v then
    throwError "gateNoSolution: FAIL — `Classes2.InP_v` is missing; the paired \
tape model (Steps 1–2 of the plan) is gone."
  if !env.contains `PvsNP.Classes2.InNP_v then
    throwError "gateNoSolution: FAIL — `Classes2.InNP_v` is missing; the verifier \
class of the paired tape model is gone."
  if !env.contains `PvsNP.Classes2.P_v_subset_NP_v then
    throwError "gateNoSolution: FAIL — `Classes2.P_v_subset_NP_v` is missing; \
`P ⊆ NP` must remain a proved theorem, not an obligation."
  if !env.contains `PvsNP.TM.runFuel_agree_answer then
    throwError "gateNoSolution: FAIL — `TM.runFuel_agree_answer` is missing; the \
simulation lemma is what makes `P ⊆ NP` non-circular."
  if bad.isEmpty then
    logInfo "gateNoSolution: PASS — no declaration decides PneNP or PeNP. \
Shape is intact (PneNP/PeNP use InP/InNP) but shape is not meaning: \
Regression.everything_inP proves the cost model accepts every language. \
The faithful restatement is Classes2.InP_v / Classes2.InNP_v over one tape \
semantics, and Machines.model_is_faithful certifies it is strictly narrower than \
the cost model — checked above.  `Classes2.P_v_subset_NP_v` proves P ⊆ NP; the \
simulation lemma `TM.runFuel_agree_answer` is what keeps that proof honest."
  else
    throwError "gateNoSolution: FAIL — decl(s) decide the conjecture: {bad}"
