import PvsNP.Conjecture
import PvsNP.Mini

/-!
# PvsNP.Verdict — what can and cannot be machine-checked about P vs NP

This module is the *formal answer* to the question "did this project solve
P vs NP?".  It adds nothing about the conjecture itself beyond what
`PvsNP.Conjecture` already states, and it proves, in Lean's kernel:

1. **The conjecture is not self-dual.**  `PneNP` and `PeNP` are not merely
   "two names for the same thing": `¬ (PneNP ↔ PeNP)` is a theorem.  So no
   proof of one can be repurposed as a proof of the other, and the two
   statements are genuinely opposite worlds.
2. **Both cannot hold.**  `¬ (PneNP ∧ PeNP)`.
3. **The Shannon counting principle, in general form** (not by
   `native_decide` on one table, as in `Mini.pigeonhole`): if a list of
   candidates has fewer than `N` entries, then some value below `N` is
   missed.  `exists_not_mem`.
4. **A concrete machine-checked corollary of it**, re-derived without a
   brute-force decision procedure: some Boolean function of 4 variables
   needs at least 4 NAND gates.  `shannon_requires_4_gates`.

Point (4) is the honest shape of every unconditional lower bound in the
repository: counting says *some* function is hard, but it never says *which*
one, and it says nothing at all about SAT or about polynomial time.  That is
exactly the gap between what is proved here and the Millennium Prize.

**What is NOT in this file.**  There is no term of type `PneNP` and no term of
type `PeNP`.  If there were, the `#print axioms` audit below would show it and
the Clay Institute would have a new submission.  The absence of such a term is
the machine-checkable content of the answer "no, this does not solve P vs NP".
-/

namespace PvsNP

/-! ## 1–2. The two conjectures are opposite, and cannot both hold -/

/-- `PneNP` and `PeNP` are not equivalent: assuming both would decide the
conjecture twice, in opposite directions. -/
theorem PneNP_not_iff_PeNP : ¬ (PneNP ↔ PeNP) := by
  intro h
  have hnp : PneNP := by
    apply Classical.byContradiction
    intro hc
    exact hc (PneNP_iff_not_PeNP.mpr (fun hpe => hc (h.mpr hpe)))
  exact (PneNP_iff_not_PeNP.mp hnp) (h.mp hnp)

/-- At most one of the two worlds is real. -/
theorem not_both_PneNP_and_PeNP : ¬ (PneNP ∧ PeNP) :=
  fun h => (PneNP_iff_not_PeNP.mp h.1) h.2

/-! ## 3. The Shannon counting principle, proved in general

`Mini.pigeonhole` checks one numeric inequality by computation.  The theorem
below is the principle behind it, for an arbitrary candidate list and an
arbitrary target range — the engine of every counting lower bound in the
repository. -/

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
    cases hb with
    | head =>
      have : removeAll a (c :: t) = c :: removeAll a t := by simp [removeAll, hne]
      rw [this]
      exact List.Mem.head _
    | tail _ hbt =>
      by_cases hca : c = a
      · have : removeAll a (c :: t) = removeAll a t := by simp [removeAll, hca]
        rw [this]
        exact ih hbt
      · have : removeAll a (c :: t) = c :: removeAll a t := by simp [removeAll, hca]
        rw [this]
        exact List.Mem.tail _ (ih hbt)

/-- Removal never increases length. -/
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
    cases h with
    | head =>
      have he : removeAll b (b :: t) = removeAll b t := by simp [removeAll]
      rw [he]
      simp only [List.length_cons]
      have := length_removeAll_le b t
      omega
    | tail _ hbt =>
      by_cases hba : b = a
      · have he : removeAll a (b :: t) = removeAll a t := by simp [removeAll, hba]
        rw [he]
        simp only [List.length_cons]
        have := length_removeAll_le a t
        omega
      · have he : removeAll a (b :: t) = b :: removeAll a t := by simp [removeAll, hba]
        rw [he]
        simp only [List.length_cons]
        have := ih hbt
        omega

/-- **Pigeonhole, list form.**  If every `y < N` occurs in `l`, then `l` has
at least `N` entries. -/
theorem le_length_of_forall_mem : ∀ (N : Nat) (l : List Nat),
    (∀ y, y < N → y ∈ l) → N ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | N + 1, l, h => by
    have hN : N ∈ l := h N (Nat.lt_succ_self N)
    have h' : ∀ y, y < N → y ∈ removeAll N l := by
      intro y hy
      exact mem_removeAll (h y (Nat.lt_succ_of_lt hy)) (by omega)
    have ih := le_length_of_forall_mem N (removeAll N l) h'
    have hlt := length_removeAll_lt hN
    omega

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

/-! ## 4. The concrete instance, re-derived from the counting principle

`Mini.counting_instance` obtains the same conclusion with a `native_decide`
brute force.  Here the inequality is the only computed input; the step from
"a function is uncovered" to "every formula computing it needs ≥ 4 gates" is
pure logic. -/

/-- **Shannon, 4 variables, machine-checked.**  Some Boolean function of 4
variables is computed by no NAND formula of size ≤ 3. -/
theorem shannon_requires_4_gates :
    ∃ y, y < 65536 ∧ ∀ t : FT, Mini.LeafOK t → t.size ≤ 3 → Mini.eval4 t ≠ y := by
  obtain ⟨y, hy, hmiss⟩ := exists_not_mem (l := (Mini.allUpTo 3).map Mini.eval4)
    (by simpa using Mini.count_allUpTo_3_lt)
  refine ⟨y, hy, ?_⟩
  intro t ht hs heq
  have hmem : Mini.eval4 t ∈ (Mini.allUpTo 3).map Mini.eval4 :=
    List.mem_map_of_mem (Mini.mem_allUpTo t ht hs)
  rw [heq] at hmem
  exact hmiss hmem

/-! ## Axiom audit

The first two theorems are pure classical logic over the definitions (no
computation, no extra assumptions).  The counting theorems use only the
kernel; `shannon_requires_4_gates` inherits the `native_decide` trust axiom
from `Mini.count_allUpTo_3_lt`, exactly as documented in `lean/README.md`,
and adds nothing else.  No theorem here has a `sorry`, and no axiom mentions
`PneNP` or `PeNP`. -/

#print axioms PneNP_not_iff_PeNP
#print axioms not_both_PneNP_and_PeNP
#print axioms exists_not_mem
#print axioms shannon_requires_4_gates

end PvsNP
