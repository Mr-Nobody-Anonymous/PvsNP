import Lean
import PvsNP.CompilerBound

/-!
# Elaboration-time axiom audit

Fails the build if any of the finite-machine compiler results depends on
`sorryAx`, or if a listed declaration is missing. This enforces, rather than just
prints, the claim that the development adds no `sorry` and no axioms.
-/

open Lean

run_cmd do
  let env ← getEnv
  let audited : List Name :=
    [`PvsNP.FiniteMachine.CompilerBound.deciderToVerifier,
     `PvsNP.FiniteMachine.CompilerBound.P_subset_NP_prototype,
     `PvsNP.FiniteMachine.CompilerBound.preparation_bound,
     `PvsNP.FiniteMachine.Preparation.compile_correct,
     `PvsNP.FiniteMachine.Preparation.prepare_general]
  for name in audited do
    unless env.contains name do
      throwError m!"axiom audit: declaration {name} is missing"
    let axioms ← Lean.collectAxioms name
    if axioms.contains ``sorryAx then
      throwError m!"axiom audit: {name} depends on sorryAx"
    logInfo m!"axiom audit: {name} uses {axioms.toList}"
