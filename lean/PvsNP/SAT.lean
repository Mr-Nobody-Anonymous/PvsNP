import PvsNP.Classes

/-!
# PvsNP.SAT — Boolean formulas and the theorem `SAT ∈ NP`

We define Boolean formulas with unbounded variables, their semantics, and prove
that the satisfiability language has a polynomial-time verifier.  The verifier
reads a certificate (a list of truth values) and evaluates the formula under the
corresponding assignment; its cost is the formula size (one unit per node), which
is polynomial in the combined input size.
-/

namespace PvsNP

/-- Boolean formulas over infinitely many variables. -/
inductive BFormula where
  | var : Nat → BFormula
  | const : Bool → BFormula
  | not : BFormula → BFormula
  | and : BFormula → BFormula → BFormula
  | or : BFormula → BFormula → BFormula
deriving Repr, DecidableEq

namespace BFormula

/-- Evaluation under an assignment `σ : ℕ → Bool`. -/
def eval (σ : Nat → Bool) : BFormula → Bool
  | var i => σ i
  | const b => b
  | not p => !(eval σ p)
  | and p q => eval σ p && eval σ q
  | or p q => eval σ p || eval σ q

/-- Node count — the input size of a formula. -/
def size : BFormula → Nat
  | var _ => 1
  | const _ => 1
  | not p => size p + 1
  | and p q => size p + size q + 1
  | or p q => size p + size q + 1

/-- Largest variable index occurring in the formula. -/
def maxVar : BFormula → Nat
  | var i => i
  | const _ => 0
  | not p => maxVar p
  | and p q => max (maxVar p) (maxVar q)
  | or p q => max (maxVar p) (maxVar q)

/-- Monotonicity helpers for `maxVar`. -/
theorem le_and_left {p q : BFormula} {i : Nat} (hi : i ≤ p.maxVar) :
    i ≤ (BFormula.and p q).maxVar := by
  simp only [maxVar]; omega

theorem le_and_right {p q : BFormula} {i : Nat} (hi : i ≤ q.maxVar) :
    i ≤ (BFormula.and p q).maxVar := by
  simp only [maxVar]; omega

theorem le_or_left {p q : BFormula} {i : Nat} (hi : i ≤ p.maxVar) :
    i ≤ (BFormula.or p q).maxVar := by
  simp only [maxVar]; omega

theorem le_or_right {p q : BFormula} {i : Nat} (hi : i ≤ q.maxVar) :
    i ≤ (BFormula.or p q).maxVar := by
  simp only [maxVar]; omega

/-- Evaluation only depends on the assignment up to `maxVar`. -/
theorem eval_congr (p : BFormula) {σ τ : Nat → Bool}
    (h : ∀ i, i ≤ p.maxVar → σ i = τ i) : p.eval σ = p.eval τ := by
  induction p with
  | var i => exact h i (Nat.le_refl _)
  | const b => rfl
  | not p ih =>
    simp only [eval]
    rw [ih (fun i hi => h i hi)]
  | and p q ihp ihq =>
    simp only [eval]
    rw [ihp (fun i hi => h i (le_and_left hi)), ihq (fun i hi => h i (le_and_right hi))]
  | or p q ihp ihq =>
    simp only [eval]
    rw [ihp (fun i hi => h i (le_or_left hi)), ihq (fun i hi => h i (le_or_right hi))]

end BFormula

/-! ## Certificates as truth-value lists -/

/-- The assignment encoded by a truth-value list (`false` past the end). -/
def assignFromList (w : List Bool) (i : Nat) : Bool := (w[i]?).getD false

/-- `listOf σ m` — the truth values of `σ` on variables `0 … m-1`. -/
def listOf (σ : Nat → Bool) : (m : Nat) → List Bool
  | 0 => []
  | m + 1 => σ 0 :: listOf (fun i => σ (i + 1)) m

theorem getElem?_listOf (σ : Nat → Bool) (m i : Nat) :
    (listOf σ m)[i]? = if i < m then some (σ i) else none := by
  induction m generalizing σ i with
  | zero => simp [listOf]
  | succ m ih =>
    cases i with
    | zero => simp [listOf]
    | succ i =>
      show (σ 0 :: listOf (fun j => σ (j + 1)) m)[i + 1]? = _
      rw [List.getElem?_cons_succ, ih (fun j => σ (j + 1)) i]
      by_cases hi : i < m <;> simp [hi]

theorem assignFromList_listOf (σ : Nat → Bool) (m i : Nat) (hi : i < m) :
    assignFromList (listOf σ m) i = σ i := by
  unfold assignFromList
  rw [getElem?_listOf]
  simp [hi]

/-- **Key lemma.** If a formula is satisfiable, it is satisfied by the assignment
encoded in a finite certificate list. -/
theorem exists_list_witness {p : BFormula} {σ : Nat → Bool}
    (h : p.eval σ = true) :
    ∃ w : List Bool, p.eval (assignFromList w) = true := by
  refine ⟨listOf σ (p.maxVar + 1), ?_⟩
  have key : ∀ i, i ≤ p.maxVar → assignFromList (listOf σ (p.maxVar + 1)) i = σ i := by
    intro i hi
    exact assignFromList_listOf σ (p.maxVar + 1) i (by omega)
  have hcongr := p.eval_congr (τ := assignFromList (listOf σ (p.maxVar + 1)))
    (fun i hi => (key i hi).symm)
  rw [← hcongr]
  exact h

/-! ## SAT ∈ NP -/

instance : Sized BFormula := ⟨BFormula.size⟩
instance : Sized (List Bool) := ⟨List.length⟩

/-- The satisfiability language. -/
def SAT (p : BFormula) : Prop := ∃ σ : Nat → Bool, p.eval σ = true

/-- **Theorem (Cook's setting, verified side).** SAT is in NP.  The verifier
evaluates the formula under the certificate's assignment in `size p` steps —
polynomial in the combined input size. -/
theorem SAT_in_NP : InNP (β := List Bool) SAT :=
  ⟨fun p w => p.eval (assignFromList w),
   fun p w => p.size + w.length + 1,
   ⟨1, by
     intro p w
     show BFormula.size p + List.length w + 1 ≤ (BFormula.size p + List.length w + 2) ^ 1
     simp only [Nat.pow_one]
     omega⟩,
   by
     intro p
     show (SAT p ↔ ∃ w, p.eval (assignFromList w) = true)
     constructor
     · intro ⟨σ, h⟩
       exact exists_list_witness h
     · intro ⟨w, hw⟩
       exact ⟨assignFromList w, hw⟩⟩

end PvsNP
