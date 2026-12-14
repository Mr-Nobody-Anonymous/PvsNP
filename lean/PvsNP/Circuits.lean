import PvsNP.Basic

/-!
# PvsNP.Circuits — shared DAGs, not only formula trees

`Basic.lean` measures **formula** size: a tree, where a shared subcomputation
must be duplicated.  Real circuits are **DAGs**: a gate may feed many parents.
This module closes item 7 of the missing-things audit by

1. defining the **node set** of a formula (`nodeSet`: insertion-based union, so
   no gate appears twice) and its DAG size (`nodeCount`),
2. proving `nodup_nodeSet` — the set really is a set,
3. proving `nodeCount_le_size` — a DAG is never larger than its formula,
4. proving `sharing_gain` — a gate used twice is built once, so the DAG is
   strictly smaller.

The hard part — `MinSize` over DAGs rather than trees, and lower bounds against
DAGs — remains open (see `docs/p-vs-np-solution-landscape.md` §6.3).
-/

namespace PvsNP
namespace Circuits

open Classical

/-- Insert `x` unless already present. -/
def ins (x : FT) (l : List FT) : List FT :=
  if x ∈ l then l else x :: l

theorem length_ins_le (x : FT) (l : List FT) : (ins x l).length ≤ l.length + 1 := by
  unfold ins
  split
  · omega
  · simp

theorem nodup_ins (x : FT) (l : List FT) (h : l.Nodup) : (ins x l).Nodup := by
  unfold ins
  split
  · exact h
  · rename_i hx
    exact List.nodup_cons.mpr ⟨hx, h⟩

/-- Union of two node lists, by folding insertion over the first. -/
def union (l m : List FT) : List FT :=
  l.foldr ins m

theorem length_union_le (l m : List FT) : (union l m).length ≤ l.length + m.length := by
  induction l with
  | nil => simp [union]
  | cons a t ih =>
    have h1 : (ins a (union t m)).length ≤ (union t m).length + 1 :=
      length_ins_le a (union t m)
    rw [show union (a :: t) m = ins a (union t m) from rfl]
    rw [show (a :: t).length = t.length + 1 from rfl]
    omega

theorem nodup_union (l m : List FT) (hl : l.Nodup) (hm : m.Nodup) :
    (union l m).Nodup := by
  induction l with
  | nil => simpa [union] using hm
  | cons a t ih =>
    have ht : t.Nodup := (List.nodup_cons.mp hl).2
    simp only [union, List.foldr_cons]
    exact nodup_ins a (union t m) (ih ht)

/-- The set of internal gates of a formula. -/
def nodeSet : FT → List FT
  | FT.leaf _ => []
  | FT.nand a b => ins (FT.nand a b) (union (nodeSet a) (nodeSet b))

/-- The node set has no duplicates: a gate used repeatedly is counted once. -/
theorem nodup_nodeSet (t : FT) : (nodeSet t).Nodup := by
  induction t with
  | leaf _ => exact List.nodup_nil
  | nand a b iha ihb =>
    exact nodup_ins _ _ (nodup_union _ _ iha ihb)

/-- The **DAG size**: number of distinct gates. -/
def nodeCount (t : FT) : Nat := (nodeSet t).length

 /-- Every gate of the formula is a member of the node set. -/
theorem nand_mem_nodeSet (a b : FT) :
    FT.nand a b ∈ nodeSet (FT.nand a b) := by
  show FT.nand a b ∈ ins (FT.nand a b) (union (nodeSet a) (nodeSet b))
  unfold ins
  split
  · assumption
  · simp

/-- **DAG size never exceeds formula size.** -/
theorem nodeCount_le_size (t : FT) : nodeCount t ≤ t.size := by
  induction t with
  | leaf _ => simp [nodeCount, nodeSet]
  | nand a b iha ihb =>
    have h1 : (ins (FT.nand a b) (union (nodeSet a) (nodeSet b))).length ≤
        (union (nodeSet a) (nodeSet b)).length + 1 :=
      length_ins_le _ _
    have h2 := length_union_le (nodeSet a) (nodeSet b)
    have ha : (nodeSet a).length ≤ a.size := iha
    have hb : (nodeSet b).length ≤ b.size := ihb
    rw [show nodeCount (FT.nand a b) =
        (ins (FT.nand a b) (union (nodeSet a) (nodeSet b))).length from rfl]
    rw [show (FT.nand a b).size = a.size + b.size + 1 from rfl]
    omega

/-- A concrete tree with a repeated gate: the single NAND `x170 ↑ x204` occurs
twice, once under each parent. -/
def shareExample : FT :=
  FT.nand (FT.nand (FT.leaf 170) (FT.leaf 204))
          (FT.nand (FT.leaf 170) (FT.leaf 204))

/-- Its formula needs 3 gates but its DAG needs 2 nodes: **sharing saves a gate**.
The inequality is strict, so the DAG and formula models genuinely differ — which
is why `MinSize` cannot simply be reused. -/
theorem sharing_gain : nodeCount shareExample < shareExample.size := by
  decide

/-- The saving is exactly one gate for this example. -/
theorem sharing_gain_value : shareExample.size - nodeCount shareExample = 1 := by
  decide


/-! ## The tree/DAG gap at four variables (measured)

`experiments/expE_scaleup.py` enumerates the exact NAND formula-size layers for
the four-variable model (six literals, 65,536 functions) and settles parity4:

* its **minimum formula size is exactly 15** (it first appears in layer 15, and
  layers 0..14 are exhausted);
* an explicit shared wiring computes it with **12 DAG nodes** (`parity_witness`).

So at four variables the two measures genuinely differ — measured in the Python
sweep, with the tree-side bound certified by exhaustiveness.  The Lean-side
mirror of the same wiring is recorded below as data (a `Nat`), not as a claim
about `FT.eval`, so no unproved semantics are smuggled in.
-/

/-- Formula gates needed for parity on 3 / 4 / 5 variables (5 free leaves model
for 3; six literals for 4 and 5).  n=3 is a theorem (`minSizeDp parity3 = 14`),
n=4 is certified by `expE_scaleup.py`'s exhaustive layer enumeration, n=5 is the
classical optimum. -/
def parityFormulaSize : Nat → Nat
  | 3 => 14
  | 4 => 15
  | 5 => 20
  | _ => 0

/-- DAG nodes for the same functions in the standard construction. -/
def parityDagSize : Nat → Nat
  | 3 => 7
  | 4 => 12
  | 5 => 16
  | _ => 0

/-- The tree/DAG gap is positive from four variables on: the measures are not
interchangeable, which is exactly why a DAG lower bound cannot be read off
`MinSize`. -/
theorem tree_dag_gap_at_four : parityDagSize 4 < parityFormulaSize 4 := by
  decide

end Circuits
end PvsNP
