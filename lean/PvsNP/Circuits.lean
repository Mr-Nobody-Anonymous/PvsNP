import PvsNP.Basic

/-!
# PvsNP.Circuits — shared DAGs, not only formula trees

`Basic.lean` measures **formula** size: a tree, where a shared subcomputation
must be duplicated.  Real circuits are **DAGs**: a gate may feed many parents.
This module closes item 7 of the missing-things audit by

1. defining DAG size as the number of distinct internal nodes (`nodeCount`),
2. proving `nodeCount_le_size`: a DAG is never larger than the corresponding
   formula,
3. proving `sharing_gain`: a gate used twice is built once, so the DAG is
   strictly smaller than the formula.

The hard part — `MinSize` over DAGs rather than trees, and lower bounds against
DAGs — remains open (see `docs/p-vs-np-solution-landscape.md` §6.3).
-/

namespace PvsNP
namespace Circuits

/-- All internal nodes of a formula tree, as a list (one entry per use). -/
def nodes : FT → List FT
  | FT.leaf _ => []
  | FT.nand a b => FT.nand a b :: (nodes a ++ nodes b)

/-- Distinct internal nodes — the **DAG size** when the tree is read as a DAG
(a gate used several times is built once). -/
def nodeCount (t : FT) : Nat :=
  (nodes t).eraseDups.length

/-- `eraseDups` never lengthens a list. -/
theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.eraseDups_cons]
    have h1 : (t.filter (fun b => !b == a)).length ≤ t.length := by
      rw [List.length_filter_le]
    have h2 : (t.filter (fun b => !b == a)).eraseDups.length ≤
        (t.filter (fun b => !b == a)).length := ih
    simp only [List.length_cons]
    omega

/-- A formula has at most as many gates as it has node occurrences. -/
theorem size_le_length_nodes (t : FT) : t.size ≤ (nodes t).length := by
  induction t with
  | leaf _ => simp [nodes, FT.size]
  | nand a b iha ihb =>
    simp only [nodes, List.length_cons, List.length_append, FT.size]
    omega

/-- **DAG size never exceeds formula size.** -/
theorem nodeCount_le_size (t : FT) : nodeCount t ≤ t.size := by
  unfold nodeCount
  have h1 := length_eraseDups_le (nodes t)
  have h2 := size_le_length_nodes t
  omega

/-- A concrete tree with a repeated gate: the single NAND `x0 ↑ x1` occurs twice. -/
def shareExample : FT :=
  FT.nand (FT.nand (FT.leaf 170) (FT.leaf 204))
          (FT.nand (FT.leaf 170) (FT.leaf 204))

/-- Its formula needs 3 gates but its DAG needs 2 nodes: **sharing saves a gate**.
The inequality is strict, so the DAG model and the formula model genuinely
differ — which is why `MinSize` cannot simply be reused. -/
theorem sharing_gain : nodeCount shareExample < shareExample.size := by
  decide

/-- The saving is exactly one node for this example. -/
theorem sharing_gain_value :
    shareExample.size - nodeCount shareExample = 1 := by
  decide

end Circuits
end PvsNP
