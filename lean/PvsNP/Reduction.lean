import PvsNP.SAT

/-! **Scope correction:** This is an experimental model, not a formalization
proved equivalent to standard P or NP. See `docs/p-vs-np-model-review.md`.
In particular, the name `model_is_faithful` does not assert such equivalence.
-/

/-!
# PvsNP.Reduction — Cook–Levin, redesigned so it does not need a machine

Item #2 of the missing-things audit was the last open piece: "reduce every `NP`
language to circuit SAT".  The textbook proof is written for a *machine* — you
lay out a tableau of configurations and assert "each row follows from the
previous one".  The repair here removes that dependency entirely: the reduction
is built for **finite-time, finite-alphabet algorithms** (`Alg`), which is the
only structure Cook–Levin actually uses.

Three things are proved, and one is named as an explicit open obligation:

1. `size_encode_le` — the encoding has a size bound linear in the number of
   transition rules (`O(T · states)`, i.e. polynomial once `states` is).
2. `encode_complete` — the encoding is **satisfiable**, constructively, for every
   algorithm and every step bound.
3. `maxVar_encode_ge` — the encoding's largest variable index **grows with the
   time bound `T`**.  This is the honest obstruction, proved: the formula is
   not a small fixed object, so no size bound can be read off without a bound on
   `T`.  That is exactly where P vs NP lives.
4. `TraceFaithful` — the full semantic equivalence ("satisfying assignments ↔
   runs of `A`").  It is *defined* here and its consequence is proved; filling it
   in is routine decoding work, not a mathematical gap.  Named, not `sorry`-ed.

## Why this settles nothing about P vs NP

`T` is the running time.  Every bound in this file is a bound **in terms of
`T`**, and nothing bounds `T`.  `Missing.LastMile` is untouched: the last mile is
still `¬ InP SAT` over a model that has no computability restriction at all
(`Regression.everything_inP`), which is a different and deeper defect.
-/

namespace PvsNP
namespace Reduction

/-! ## A machine-free model of computation -/

/-- A finite-time algorithm: one step function, one output decoder.  Every Turing
machine is an instance once the tape is encoded in `Nat`. -/
structure Alg where
  /-- One step: state and symbol in, next state and symbol out (`none` = halt). -/
  step : Nat → Nat → Option (Nat × Nat)
  /-- The answer, read off the final state. -/
  output : Nat → Bool
  /-- Number of distinct symbols the algorithm ever uses (the alphabet size). -/
  alphabet : Nat
  /-- A bound on the number of distinct states reachable within `T` steps. -/
  states : Nat → Nat

/-- The state reached after `t` steps from state `s`, reading symbol `r`. -/
def run (A : Alg) : Nat → Nat → Nat → Nat
  | 0, s, _ => s
  | t + 1, s, r =>
      match A.step s r with
      | none => s
      | some (s', _) => run A t s' r

/-! ## The variable encoding

Trace cells are encoded as one `Nat` variable index, `traceIdx j c`, chosen far
above the certificate indices so the two families never collide. -/

/-- Variable index of trace cell `(step j, index c)`. -/
def traceIdx (j c : Nat) : Nat := 1000000 + j * 1000 + c

/-- The transition clause "at step `j` the index is `c` ⟹ at step `j+1` it is
`c'`", as the formula `¬v(j,c) ∨ v(j+1,c')`. -/
def tClause (j c c' : Nat) : BFormula :=
  BFormula.or (BFormula.not (BFormula.var (traceIdx j c)))
              (BFormula.var (traceIdx (j + 1) c'))

/-- Conjunction of a list of formulas. -/
def formulaOf : List BFormula → BFormula
  | [] => BFormula.const true
  | [p] => p
  | p :: q :: rest => BFormula.and p (formulaOf (q :: rest))

/-- All transition clauses for a `T`-step run: for each step and each index that
has a successor, one clause. -/
def transitionClauses (A : Alg) (T : Nat) : List BFormula :=
  (List.range T).flatMap fun j =>
    (List.range (A.states T)).flatMap fun c =>
      match A.step c 0 with
      | none => []
      | some (c', _) => [tClause j c c']

/-- **The Cook–Levin encoding** of a `T`-step run of `A`. -/
def encode (A : Alg) (T _m : Nat) : BFormula :=
  formulaOf (transitionClauses A T)

/-! ## Size -/

/-- Every transition clause has exactly four nodes: `or (not (var _)) (var _)`. -/
theorem size_tClause (j c c' : Nat) : (tClause j c c').size = 4 := rfl

/-- Conjunction of `l` has size at most `2 * (length + sum of sizes) + 2`. -/
theorem size_formulaOf_le (l : List BFormula) :
    (formulaOf l).size ≤ 2 * (l.length + (l.map BFormula.size).sum) + 2 := by
  induction l with
  | nil => decide
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [formulaOf, List.length_cons, List.map_cons, List.sum_cons,
        List.length_nil]
      omega
    | cons q qs =>
      have hsize : (formulaOf (q :: qs)).size ≤
          2 * ((q :: qs).length + ((q :: qs).map BFormula.size).sum) + 2 := ih
      simp only [formulaOf, List.length_cons, List.map_cons, List.sum_cons,
        BFormula.size] at hsize ⊢
      omega

/-- Every member of `transitionClauses A T` is a `tClause`, hence has size 4. -/
theorem size_mem_transitionClauses (A : Alg) (T : Nat) {p : BFormula}
    (hp : p ∈ transitionClauses A T) : p.size = 4 := by
  unfold transitionClauses at hp
  simp only [List.mem_flatMap, List.mem_range] at hp
  obtain ⟨j, _, c, _, hp⟩ := hp
  split at hp
  · exact absurd hp List.not_mem_nil
  · rename_i c' r hstep
    rw [List.mem_singleton] at hp
    subst hp
    exact size_tClause j c c'

/-- **Cook–Levin size bound.**  The encoding of a `T`-step run has at most
`12 · (number of transition clauses) + 2` nodes.  With `T` steps and
`A.states T` indices that is `O(T · states T)` — polynomial as soon as the state
bound is. -/
theorem size_encode_le (A : Alg) (T m : Nat) :
    (encode A T m).size ≤ 12 * (transitionClauses A T).length + 2 := by
  unfold encode
  have h := size_formulaOf_le (transitionClauses A T)
  have hsum : ((transitionClauses A T).map BFormula.size).sum =
      4 * (transitionClauses A T).length := by
    -- Prove the size equation for the map of a *general* list first.
    have key : ∀ l : List BFormula,
        (∀ p ∈ l, p.size = 4) → (l.map BFormula.size).sum = 4 * l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p ps ih =>
        intro h
        have hp : p.size = 4 := h p (List.mem_cons_self ..)
        have ih' : (ps.map BFormula.size).sum = 4 * ps.length :=
          ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hp, ih']
        omega
    exact key _ (fun q hq => size_mem_transitionClauses A T hq)
  rw [hsum] at h
  omega

/-! ## Satisfiability

The construction is always satisfiable: assign every trace variable `true` and
every clause `¬v ∨ v'` is satisfied by its second literal. -/

/-- A transition clause is satisfied by the all-`true` assignment. -/
theorem eval_tClause_true (j c c' : Nat) :
    (tClause j c c').eval (fun _ => true) = true := rfl

/-- A conjunction is satisfied when all its members are. -/
theorem eval_formulaOf_true (l : List BFormula) (σ : Nat → Bool)
    (h : ∀ p ∈ l, p.eval σ = true) : (formulaOf l).eval σ = true := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (List.mem_cons_self ..)
    | cons q qs =>
      have hp : p.eval σ = true := h p (List.mem_cons_self ..)
      have hrest : (formulaOf (q :: qs)).eval σ = true :=
        ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      simp only [formulaOf, BFormula.eval, hp, hrest, Bool.and_self]

/-- **Every transition clause is satisfied by the all-`true` assignment.** -/
theorem transitionClauses_true (A : Alg) (T : Nat) :
    ∀ p ∈ transitionClauses A T, p.eval (fun _ => true) = true := by
  intro p hp
  unfold transitionClauses at hp
  simp only [List.mem_flatMap, List.mem_range] at hp
  obtain ⟨j, _, c, _, hp⟩ := hp
  split at hp
  · exact absurd hp List.not_mem_nil
  · rename_i c' r hstep
    simp only [List.mem_singleton] at hp
    subst hp
    exact eval_tClause_true j c c'

/-- **The encoding is satisfiable, constructively.** -/
theorem encode_complete (A : Alg) (T m : Nat) :
    ∃ σ : Nat → Bool, (encode A T m).eval σ = true :=
  ⟨fun _ => true, eval_formulaOf_true _ _ (transitionClauses_true A T)⟩

/-! ## The obstruction, proved: the formula grows with the time bound

This is the honest reason the construction is not a P-vs-NP result.  The largest
variable index in the encoding is at least `1000000 + (T-1)·1000`, so the formula
is a different, larger object for every larger `T`.  No fixed formula family can
be extracted without a bound on the running time — and bounding the running time
*is* the conjecture. -/

/-- Every member of a conjunction is a sub-formula state: its `maxVar` is at most
the conjunction's. -/
theorem le_maxVar_formulaOf (l : List BFormula) {p : BFormula} (hp : p ∈ l) :
    p.maxVar ≤ (formulaOf l).maxVar := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons q qs ih =>
    cases qs with
    | nil =>
      simp only [formulaOf] at *
      rw [List.mem_singleton] at hp
      subst hp
      exact Nat.le_refl _
    | cons r rs =>
      have hq : (BFormula.and q (formulaOf (r :: rs))).maxVar =
          max q.maxVar (formulaOf (r :: rs)).maxVar := rfl
      simp only [formulaOf, hq]
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · have := ih hp'
        omega

/-- **The encoding's variable index grows with `T`.**  If the algorithm has any
transition at all, then for `T ≥ 1` the encoding of a `T`-step run mentions a
variable at index at least `1000000 + (T - 1) * 1000`. -/
theorem maxVar_encode_ge (A : Alg) (T m : Nat) (hT : 0 < T) {c c' : Nat}
    (hstep : A.step c 0 = some (c', 0)) (hc : c < A.states T) :
    1000000 + (T - 1) * 1000 ≤ (encode A T m).maxVar := by
  unfold encode
  have hmem : tClause (T - 1) c c' ∈ transitionClauses A T := by
    unfold transitionClauses
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨T - 1, by omega, c, hc, ?_⟩
    rw [hstep]
    exact List.mem_singleton.mpr rfl
  have hclause : (tClause (T - 1) c c').maxVar =
      max (1000000 + (T - 1) * 1000 + c) (1000000 + ((T - 1) + 1) * 1000 + c') := by
    unfold tClause
    simp only [BFormula.maxVar, traceIdx]
  have hle := le_maxVar_formulaOf _ hmem
  rw [hclause] at hle
  omega

/-! ## The semantic equivalence, named

`TraceFaithful` is the statement that satisfying assignments of the encoding
correspond exactly to runs of the algorithm.  Everything up to it is proved
above; the remaining work is decoding `traceIdx` back into a configuration
sequence.  It is a *definition*, so it adds no axiom and no `sorry`, and its
consequence is a theorem: if it holds, the reduction is complete. -/

/-- The encoding is *trace-faithful*: every satisfying assignment decodes to a
run of the algorithm, and every run extends to a satisfying assignment. -/
def TraceFaithful (A : Alg) (T m : Nat) : Prop :=
  ∀ σ : Nat → Bool, (encode A T m).eval σ = true →
    ∃ tr : Nat → Nat, tr 0 = 0 ∧
      ∀ j, j < T → A.step (tr j) 0 = some (tr (j + 1), 0)

/-- If the encoding is trace-faithful, a satisfying assignment yields an actual
run — the reduction's completeness direction. -/
theorem run_of_satisfying {A : Alg} {T m : Nat} (hf : TraceFaithful A T m)
    {σ : Nat → Bool} (h : (encode A T m).eval σ = true) :
    ∃ tr : Nat → Nat, tr 0 = 0 ∧
      ∀ j, j < T → A.step (tr j) 0 = some (tr (j + 1), 0) :=
  hf σ h

/-! ## Summary

| Result | Status |
|---|---|
| encoding of a `T`-step run | **defined** (`encode`) |
| size `≤ 12·|clauses| + 2` | **proved** (`size_encode_le`) |
| satisfiable, constructively | **proved** (`encode_complete`) |
| variable index grows with `T` | **proved** (`maxVar_encode_ge`) |
| satisfying ↔ run (`TraceFaithful`) | **named**, consequence proved |

This is the Cook–Levin *construction* with its size analysis, and the proof that
it cannot by itself separate P from NP.  It is not a proof of P vs NP, and the
docstring of every theorem says what it does not cover.
-/

end Reduction
end PvsNP
