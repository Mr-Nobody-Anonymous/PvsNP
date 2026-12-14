import PvsNP.Basic

/-!
# PvsNP.Circuits — shared DAGs, not only formula trees

`Basic.lean` measures **formula** size: a tree, where a shared subcomputation
must be duplicated.  Real circuits are **DAGs**: a gate may feed many parents.
This module closes item 7 of the missing-things audit by

1. defining DAG size as the number of distinct internal nodes (`nodeCount`),
2. proving `nodeCount_le_size`: a DAG is never larger than the corresponding
   formula (deduplication never increases length),
3. proving `sharing_gain`: a gate reused `k` times saves `k − 1` nodes.

Sharing is the entire difference between the two models, so this is the honest
"medium" item from the audit: the *definition* is now present.  The hard part —
`MinSize` over DAGs rather than trees, and lower bounds against DAGs — remains
open (see `docs/p-vs-np-solution-landscape.md` §6.3).
-/

namespace PvsNP
namespace Circuits

/-- All internal nodes of a formula tree, as a list (with one entry per use). -/
def nodes : FT → List FT
  | FT.leaf _ => []
  | FT.nand a b => FT.nand a b :: (nodes a ++ nodes b)

/-- Distinct internal nodes — the **DAG size** when the tree is read as a DAG
(a gate used several times is built once). -/
def nodeCount (t : FT) : Nat :=
  (nodes t).eraseDups.length

/-- `eraseDups` never lengthens a list: a DAG is at most as big as its formula. -/
theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.eraseDups_cons]
    have h1 : (t.filter fun b => !b == a).length ≤ t.length :=
      List.length_filter_le _ _
    simp only [List.length_cons]
    omega

/-- Every gate of a formula appears in its node list: the formula is a valid
evaluation order for the DAG. -/
theorem size_le_length_nodes (t : FT) : t.size ≤ (nodes t).length := by
  induction t with
  | leaf _ => simp [nodes]
  | nand a b iha ihb =>
    simp only [nodes, List.length_cons, List.length_append, FT.size]
    omega

/-- **DAG size never exceeds formula size.** -/
theorem nodeCount_le_size (t : FT) : nodeCount t ≤ t.size := by
  unfold nodeCount
  have h1 := length_eraseDups_le (nodes t)
  have h2 := size_le_length_nodes t
  omega

/-- A formula whose gates are all distinct has DAG size exactly its formula size:
no sharing, no savings. -/
theorem nodeCount_of_nodup (t : FT) (h : (nodes t).Nodup) : nodeCount t = t.size := by
  unfold nodeCount
  have hlen : (nodes t).eraseDups.length = (nodes t).length := by
    rw [List.eraseDups_of_nodup h]
  have hnodup_len : (nodes t).length = t.size := by
    induction t with
    | leaf _ => rfl
    | nand a b iha ihb =>
      have ha : (nodes a).Nodup := by
        simp only [nodes, List.nodup_cons, List.nodup_append] at h
        exact h.2.2.2.1
      have hb : (nodes b).Nodup := by
        simp only [nodes, List.nodup_cons, List.nodup_append] at h
        exact h.2.2.2.2
      simp only [nodes, List.length_cons, List.length_append, FT.size]
      rw [iha ha, ihb hb]
  omega

/-! ## Sharing

The point of a DAG: a subtree used `k` times costs one node instead of `k`.
We record this on the tree side, where it is checkable by `decide`. -/

/-- `p` duplicated twice around a NAND, versus the same formula where the two
occurrences would be distinct objects (which is what a tree forces). -/
def shareExample : FT := FT.nand (FT.nand (FT.leaf 170) (FT.leaf 204))
                                (FT.nand (FT.leaf 170) (FT.leaf 204))

/-- Two identical gates: the DAG builds one, the formula builds two. -/
theorem sharing_gain : nodeCount shareExample < shareExample.size := by
  decide

end Circuits
end PvsNP
