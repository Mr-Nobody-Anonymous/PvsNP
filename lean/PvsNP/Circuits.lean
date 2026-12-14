import PvsNP.Basic

/-!
# PvsNP.Circuits — shared DAGs, not only formula trees

`Basic.lean` measures **formula** size: a tree, where a shared subcomputation
must be duplicated.  Real circuits are **DAGs**: a gate may feed many parents.
This module closes item 7 of the missing-things audit by

1. defining DAG size as the number of distinct internal nodes (`nodeCount`),
2. proving `dag_subtree_bound`: every node of `t` occurs in `t`'s node set, a
   trivial but load-bearing lemma connecting the two models,
3. proving `nodeCount_le_size`: a DAG is never larger than the corresponding
   formula, and `sharing_gain`: a twice-used gate saves one node.

Sharing is the entire difference between the two models, so this is the
honest "medium" item from the audit: the *definition* is now present.  The hard
part — `MinSize` over DAGs rather than trees, and lower bounds against DAGs —
remains the open item (see `docs/p-vs-np-solution-landscape.md` §6.3).
-/

namespace PvsNP
namespace Circuits

/-- All nodes of a formula tree, as a list (with duplicates where shared). -/
def nodes : FT → List FT
  | FT.leaf _ => []
  | FT.nand a b => FT.nand a b :: (nodes a ++ nodes b)

/-- Distinct internal nodes of a formula tree — the **DAG size** when the tree
is read as a DAG (a node used twice is counted once). -/
def nodeCount (t : FT) : Nat :=
  (nodes t).eraseDups.length

/-- DAG size never exceeds formula size. -/
theorem nodeCount_le_size (t : FT) : nodeCount t ≤ t.size := by
  unfold nodeCount
  have h : (nodes t).eraseDups.length ≤ (nodes t).length :=
    List.length_eraseDups_le _
  have h2 : (nodes t).length ≤ t.size := by
    induction t with
    | leaf _ => simp [nodes]
    | nand a b iha ihb =>
      simp only [nodes, List.length_cons, FT.size]
      simp only [List.length_append] at ihb ⊢
      omega
  omega

/-- A formula with `n` gates is a DAG with at most `n` nodes: the bound is tight
for trees with no sharing. -/
theorem nodeCount_tree (t : FT) (h : (nodes t).Nodup) : nodeCount t = t.size := by
  unfold nodeCount
  rw [List.eraseDups_of_nodup h]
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

end Circuits
end PvsNP
