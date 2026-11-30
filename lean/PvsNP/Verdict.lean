import PvsNP.Conjecture
import PvsNP.Mini

/-!
# PvsNP.Verdict — what can and cannot be machine-checked about P vs NP

`PvsNP.Conjecture` states the problem; this module is the formal answer to
"did this project solve it?".  Everything here is proved in Lean's kernel:

1. **The two worlds are exclusive.** `¬ (PneNP ∧ PeNP)`, and the two
   statements are not interchangeable (`PneNP_not_iff_PeNP`).
2. **Excluded middle is the only proof of `PneNP ∨ ¬ PneNP` here**
   (`Conjecture.PneNP_or_not`); nothing in the development says which
   disjunct holds.
3. **The Shannon counting principle, in general form** (not one numeric
   table): fewer than `N` candidates cannot cover `0, …, N-1`.
4. **A concrete corollary, re-derived by logic from counting**: some Boolean
   function of 4 variables needs at least 4 NAND gates
   (`shannon_requires_4_gates`).

Point 4 is the honest shape of *every* unconditional lower bound in this
repository: counting proves that some function is hard, never which one, and
says nothing about SAT or polynomial time.  That gap is the Millennium Prize.

**What is NOT in this file.** No term of type `PneNP` and no term of type
`PeNP`.  The build-time gate in `GateNoSolution.lean` / `GateMain.lean`
enforces this mechanically: `lake build` fails if any declaration ever
decides the conjecture, and `lake exe gate` re-checks it at runtime.  The
absence of such a term is the machine-checkable content of the answer
"no, this does not solve P vs NP".
-/

namespace PvsNP

/-! ## 1. The two conjectures are exclusive -/

/-- `PneNP` and `PeNP` are not logically equivalent — no proof of one can be
recycled as a proof of the other. -/
theorem PneNP_not_iff_PeNP : ¬ (PneNP ↔ PeNP) := by
  intro h
  have hnp : PneNP := PneNP_iff_not_PeNP.mpr fun hpe => h.mp hpe |>.mp hpe
  exact (PneNP_iff_not_PeNP.mp hnp) (h.mp hnp)

/-- At most one of the two worlds is the real one. -/
theorem not_both_PneNP_and_PeNP : ¬ (PneNP ∧ PeNP) :=
  fun h => (PneNP_iff_not_PeNP.mp h.1) h.2

/-! ## 2. The Shannon counting principle, proved in general

`Mini.pigeonhole` checks one numeric inequality by computation.  The theorem
below is the principle behind it, for an arbitrary candidate list and target
range — the engine of every counting lower bound in this repository. -/

/-- Remove every occurrence of `a` from a list of naturals. -/
def removeAll (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: t => if b = a then removeAll a t else b :: removeAll a t

/-- An element different from `a` survives removal of `a`. -/
theorem mem_removeAll {a b : Nat} {l : List Nat} (hb : b ∈ l) (hne : b ≠ a) :
    b ∈ removeAll a l := by
  induction l with
  | nil => cases hb
  | cons c t ih =>
    by_cases hca : c = a
    · have he : removeAll a (c :: t) = removeAll a t := by simp [removeAll, hca]
      rw [he]
      cases hb with
      | head => exact absurd hca.symm hne
      | tail _ hbt => exact ih hbt
    · have he : removeAll a (c :: t) = c :: removeAll a t := by simp [removeAll, hca]
      rw [he]
      cases hb with
      | head => exact .head ..
      | tail _ hbt => exact .tail _ (ih hbt)

theorem length_removeAll_le (a : Nat) (l : List Nat) :
    (removeAll a l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b t ih =>
    by_cases h : b = a
    · have he : removeAll a (b :: t) = removeAll a t := by simp [removeAll, h]
      rw [he]
      simp only [List.length_cons]
      omega
    · have he : removeAll a (b :: t) = b :: removeAll a t := by simp [removeAll, h]
      rw [he]
      simp only [List.length_cons]
      omega

/-- Removing an element that occurs strictly shortens the list. -/
theorem length_removeAll_lt {a : Nat} {l : List Nat} (h : a ∈ l) :
    (removeAll a l).length < l.length := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    by_cases hba : b = a
    · have he : removeAll a (b :: t) = removeAll a t := by simp [removeAll, hba]
      rw [he]
      simp only [List.length_cons]
      have := length_removeAll_le a t
      omega
    · have he : removeAll a (b :: t) = b :: removeAll a t := by simp [removeAll, hba]
      rw [he]
      simp only [List.length_cons]
      cases h with
      | head => exact absurd rfl hba
      | tail _ hbt =>
        have := ih hbt
        omega

/-- Transitivity, spelled out (avoids relying on the `Order` hierarchy). -/
theorem lt_of_lt_of_le {a b c : Nat} (h₁ : a < b) (h₂ : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h₁ h₂

/-- **Pigeonhole, list form.**  If every `y < N` occurs in `l`, then `l` has
at least `N` entries. -/
theorem le_length_of_forall_mem : ∀ (N : Nat) (l : List Nat),
    (∀ y, y < N → y ∈ l) → N ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | N + 1, l, h => by
    have hN : N ∈ l := h N (Nat.lt_succ_self N)
    have h' : ∀ y, y < N → y ∈ removeAll N l := by
      intro y hy
      exact mem_removeAll (h y (Nat.lt_succ_of_lt hy)) (Nat.ne_of_lt hy)
    have ih := le_length_of_forall_mem N (removeAll N l) h'
    have hlt := length_removeAll_lt hN
    exact lt_of_lt_of_le ih hlt.le

/-- **Shannon counting principle.**  Fewer than `N` candidates cannot cover
all of `0, …, N - 1`: some value is missed. -/
theorem exists_not_mem {N : Nat} {l : List Nat} (h : l.length < N) :
    ∃ y, y < N ∧ y ∉ l := by
  by_contra hc
  have hall : ∀ y, y < N → y ∈ l := by
    intro y hy
    by_contra hmem
    exact hc ⟨y, hy, hmem⟩
  have := le_length_of_forall_mem N l hall
  omega

/-! ## 3. The concrete instance, re-derived from the counting principle

`Mini.counting_instance` obtains the same conclusion with a `native_decide`
brute force over all 6954 formulas.  Here the brute force is only the
inequality `6954 < 65536`; the step from "a function is uncovered" to "every
formula computing it needs ≥ 4 gates" is pure logic. -/

/-- **Shannon, 4 variables, machine-checked.**  Some Boolean function of 4
variables is computed by no NAND formula of size ≤ 3. -/
theorem shannon_requires_4_gates :
    ∃ y, y < 65536 ∧ ∀ t : FT, Mini.LeafOK t → t.size ≤ 3 → Mini.eval4 t ≠ y := by
  obtain ⟨y, hy, hmiss⟩ :=
    exists_not_mem (l := (Mini.allUpTo 3).map Mini.eval4) (by
      rw [List.length_map]
      exact Mini.count_allUpTo_3_lt)
  refine ⟨y, hy, ?_⟩
  intro t ht hs heq
  have hmem : Mini.eval4 t ∈ (Mini.allUpTo 3).map Mini.eval4 :=
    List.mem_map_of_mem (Mini.mem_allUpTo t ht hs)
  rw [heq] at hmem
  exact hmiss hmem

/-! ## Axiom audit

The first two theorems are pure classical logic over the definitions.  The
counting theorems use only the kernel.  `shannon_requires_4_gates` inherits
the documented `native_decide` trust axiom from `Mini.count_allUpTo_3_lt` and
adds nothing else.  No theorem here has a `sorry`, and no axiom mentions
`PneNP` or `PeNP`. -/

#print axioms PneNP_not_iff_PeNP
#print axioms not_both_PneNP_and_PeNP
#print axioms exists_not_mem
#print axioms shannon_requires_4_gates

end PvsNP
