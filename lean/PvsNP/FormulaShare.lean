import PvsNP.Basic
import PvsNP.WireCluster

/-!
# PvsNP.FormulaShare - DAG sharing and fractional WireCluster for `FT`

This module formalizes the provable formula-tree (`FT`) subcomputation-sharing
mechanism behind Attempt 1 of `p-vs-np-solution-program.md`:

* `dedup` / `subNands` - canonical list of distinct internal `FT.nand` subtrees,
* `dagCostPair tx ty` - joint DAG size (distinct internal NAND gates),
* `sharedNands tx ty` - exact count of shared internal NAND subtrees,
* **Proved here (pure `Init`, `0 sorry`):**
  - `dagCostPair_add_shared_le`: `dagCostPair tx ty + sharedNands tx ty ≤ tx.size + ty.size`,
  - `sharedNands_le_min`: `sharedNands tx ty ≤ min tx.size ty.size`,
  - `ftDagTriple_wireClusterFrac`: `ftDagTriple` satisfies `CostTriple.WireClusterFrac`
    with sharing fraction `sharedNands tx ty / max 1 (min tx.size ty.size)`.

**Scope boundary (gaps to `PneNP`):**
1. This bounds joint DAG size relative to chosen trees `tx`, `ty`, not optimal
   circuit costs `K(x)`, `K(y)` over all equivalent circuits.
2. Converting shared DAGs back to formula trees can duplicate shared gates.
3. Counting small circuits yields non-explicit hard functions (like `Mini.counting_instance`),
   not an explicit lower bound for `SAT`.
-/

namespace PvsNP
namespace FormulaShare

/-- Insert `x` into `xs` only if not already present. -/
def insertUniq (x : FT) (xs : List FT) : List FT :=
  if x ∈ xs then xs else x :: xs

/-- Deduplicate a list of formula trees while preserving membership. -/
def dedup : List FT → List FT
  | [] => []
  | x :: xs => insertUniq x (dedup xs)

theorem mem_insertUniq {x y : FT} {xs : List FT} :
    y ∈ insertUniq x xs ↔ y = x ∨ y ∈ xs := by
  by_cases hx : x ∈ xs
  · unfold insertUniq
    rw [if_pos hx]
    constructor
    · intro hy; exact Or.inr hy
    · rintro (rfl | hy)
      · exact hx
      · exact hy
  · unfold insertUniq
    rw [if_neg hx]
    exact List.mem_cons

theorem mem_dedup {x : FT} {xs : List FT} : x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil =>
    change x ∈ ([] : List FT) ↔ x ∈ ([] : List FT)
    exact Iff.rfl
  | cons a xs ih =>
    change x ∈ insertUniq a (dedup xs) ↔ x ∈ a :: xs
    rw [mem_insertUniq, ih, List.mem_cons]

theorem length_insertUniq_le (x : FT) (xs : List FT) :
    (insertUniq x xs).length ≤ xs.length + 1 := by
  by_cases hx : x ∈ xs
  · unfold insertUniq
    rw [if_pos hx]
    exact Nat.le_succ xs.length
  · unfold insertUniq
    rw [if_neg hx, List.length_cons]
    exact Nat.le_refl _

theorem length_dedup_le (xs : List FT) : (dedup xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    have h1 := length_insertUniq_le a (dedup xs)
    change (insertUniq a (dedup xs)).length ≤ xs.length + 1
    omega

/-- Duplicate-free predicate on `List FT`. -/
def NoDup : List FT → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

theorem noDup_insertUniq {x : FT} {xs : List FT} (h : NoDup xs) :
    NoDup (insertUniq x xs) := by
  by_cases hx : x ∈ xs
  · unfold insertUniq
    rw [if_pos hx]
    exact h
  · unfold insertUniq
    rw [if_neg hx]
    exact ⟨hx, h⟩

theorem noDup_dedup (xs : List FT) : NoDup (dedup xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact noDup_insertUniq ih

/-- Remove every occurrence of `a` from a list of formula trees. -/
def dropElem (a : FT) : List FT → List FT
  | [] => []
  | b :: l => if b = a then dropElem a l else b :: dropElem a l

theorem mem_dropElem (a x : FT) :
    ∀ l : List FT, x ∈ dropElem a l ↔ x ∈ l ∧ x ≠ a
  | [] => by
    change x ∈ ([] : List FT) ↔ x ∈ ([] : List FT) ∧ x ≠ a
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  | b :: l => by
    have ih := mem_dropElem a x l
    by_cases hba : b = a
    · subst hba
      unfold dropElem
      rw [if_pos rfl, ih, List.mem_cons]
      constructor
      · rintro ⟨hx, hne⟩; exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact ⟨hx, hne⟩
    · unfold dropElem
      rw [if_neg hba, List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, hba⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

theorem length_dropElem_le (a : FT) : ∀ l : List FT, (dropElem a l).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: l => by
    have ih := length_dropElem_le a l
    by_cases hba : b = a
    · unfold dropElem; rw [if_pos hba, List.length_cons]; omega
    · unfold dropElem; rw [if_neg hba, List.length_cons, List.length_cons]; omega

theorem length_dropElem_lt (a : FT) :
    ∀ l : List FT, a ∈ l → (dropElem a l).length + 1 ≤ l.length
  | [], h => by cases h
  | b :: l, h => by
    by_cases hba : b = a
    · have hle := length_dropElem_le a l
      unfold dropElem
      rw [if_pos hba, List.length_cons]
      omega
    · have hal : a ∈ l := by
        rcases List.mem_cons.mp h with hab | hal
        · exact absurd hab.symm hba
        · exact hal
      have ih := length_dropElem_lt a l hal
      unfold dropElem
      rw [if_neg hba, List.length_cons, List.length_cons]
      omega

theorem noDup_length_le_of_subset :
    ∀ l₁ l₂ : List FT, NoDup l₁ → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, ⟨h_not, h_nd⟩, hsub => by
    have ha2 : a ∈ l₂ := hsub a (List.mem_cons.mpr (Or.inl rfl))
    have hlt := length_dropElem_lt a l₂ ha2
    have hsub' : ∀ x, x ∈ as → x ∈ dropElem a l₂ := by
      intro x hx
      have hne : x ≠ a := fun heq => h_not (heq ▸ hx)
      exact (mem_dropElem a x l₂).mpr ⟨hsub x (List.mem_cons.mpr (Or.inr hx)), hne⟩
    have ih := noDup_length_le_of_subset as (dropElem a l₂) h_nd hsub'
    rw [List.length_cons]
    omega

theorem dedup_left_le_union (xs ys : List FT) :
    (dedup xs).length ≤ (dedup (xs ++ ys)).length := by
  apply noDup_length_le_of_subset _ _ (noDup_dedup xs)
  intro x hx
  exact mem_dedup.mpr (List.mem_append.mpr (Or.inl (mem_dedup.mp hx)))

/-- Count how many entries of `xs` appear in `ys`. -/
def countIn (ys : List FT) : List FT → Nat
  | [] => 0
  | x :: xs => (if x ∈ ys then 1 else 0) + countIn ys xs

theorem countIn_le_length (ys : List FT) : ∀ xs : List FT, countIn ys xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countIn_le_length ys xs
    unfold countIn
    rw [List.length_cons]
    by_cases hx : x ∈ ys
    · rw [if_pos hx]; omega
    · rw [if_neg hx]; omega

/-- Inclusion-exclusion for deduplicated formula lists. -/
theorem dedup_union_add_inter (xs ys : List FT) :
    (dedup (xs ++ ys)).length + countIn (dedup ys) (dedup xs) =
    (dedup xs).length + (dedup ys).length := by
  induction xs with
  | nil =>
    change (dedup ys).length + 0 = 0 + (dedup ys).length
    omega
  | cons a xs ih =>
    by_cases ha_xs : a ∈ dedup xs
    · have ha_x : a ∈ xs := mem_dedup.mp ha_xs
      have ha_xy : a ∈ dedup (xs ++ ys) :=
        mem_dedup.mpr (List.mem_append.mpr (Or.inl ha_x))
      have h1 : dedup ((a :: xs) ++ ys) = dedup (xs ++ ys) := by
        change insertUniq a (dedup (xs ++ ys)) = dedup (xs ++ ys)
        unfold insertUniq
        exact if_pos ha_xy
      have h2 : dedup (a :: xs) = dedup xs := by
        change insertUniq a (dedup xs) = dedup xs
        unfold insertUniq
        exact if_pos ha_xs
      rw [h1, h2]
      exact ih
    · have ha_nx : a ∉ xs := fun h => ha_xs (mem_dedup.mpr h)
      have h2 : dedup (a :: xs) = a :: dedup xs := by
        change insertUniq a (dedup xs) = a :: dedup xs
        unfold insertUniq
        exact if_neg ha_xs
      by_cases ha_ys : a ∈ dedup ys
      · have ha_y : a ∈ ys := mem_dedup.mp ha_ys
        have ha_xy : a ∈ dedup (xs ++ ys) :=
          mem_dedup.mpr (List.mem_append.mpr (Or.inr ha_y))
        have h1 : dedup ((a :: xs) ++ ys) = dedup (xs ++ ys) := by
          change insertUniq a (dedup (xs ++ ys)) = dedup (xs ++ ys)
          unfold insertUniq
          exact if_pos ha_xy
        have hc : countIn (dedup ys) (a :: dedup xs) =
            1 + countIn (dedup ys) (dedup xs) := by
          change (if a ∈ dedup ys then 1 else 0) + countIn (dedup ys) (dedup xs) =
            1 + countIn (dedup ys) (dedup xs)
          rw [if_pos ha_ys]
        rw [h1, h2, hc, List.length_cons]
        omega
      · have ha_ny : a ∉ ys := fun h => ha_ys (mem_dedup.mpr h)
        have ha_nxy : a ∉ dedup (xs ++ ys) := by
          intro h
          rcases List.mem_append.mp (mem_dedup.mp h) with h_left | h_right
          · exact ha_nx h_left
          · exact ha_ny h_right
        have h1 : dedup ((a :: xs) ++ ys) = a :: dedup (xs ++ ys) := by
          change insertUniq a (dedup (xs ++ ys)) = a :: dedup (xs ++ ys)
          unfold insertUniq
          exact if_neg ha_nxy
        have hc : countIn (dedup ys) (a :: dedup xs) =
            countIn (dedup ys) (dedup xs) := by
          change (if a ∈ dedup ys then 1 else 0) + countIn (dedup ys) (dedup xs) =
            countIn (dedup ys) (dedup xs)
          rw [if_neg ha_ys, Nat.zero_add]
        rw [h1, h2, hc, List.length_cons, List.length_cons]
        omega

/-- All internal `FT.nand` subtrees of a formula (free leaves excluded). -/
def subNands : FT → List FT
  | FT.leaf _ => []
  | FT.nand a b => FT.nand a b :: (subNands a ++ subNands b)

theorem subNands_length (t : FT) : (subNands t).length = t.size := by
  induction t with
  | leaf _ => rfl
  | nand a b iha ihb =>
    change (FT.nand a b :: (subNands a ++ subNands b)).length = a.size + b.size + 1
    rw [List.length_cons, List.length_append]
    omega

/-- Joint DAG cost of two formulas: count of distinct internal `FT.nand` subtrees. -/
def dagCostPair (tx ty : FT) : Nat :=
  (dedup (subNands tx ++ subNands ty)).length

/-- Count of distinct internal `FT.nand` subtrees shared by `tx` and `ty`. -/
def sharedNands (tx ty : FT) : Nat :=
  countIn (dedup (subNands ty)) (dedup (subNands tx))

theorem dagCostPair_add_shared_le (tx ty : FT) :
    dagCostPair tx ty + sharedNands tx ty ≤ tx.size + ty.size := by
  have hincl := dedup_union_add_inter (subNands tx) (subNands ty)
  have hx : (dedup (subNands tx)).length ≤ tx.size := by
    calc (dedup (subNands tx)).length ≤ (subNands tx).length := length_dedup_le _
      _ = tx.size := subNands_length tx
  have hy : (dedup (subNands ty)).length ≤ ty.size := by
    calc (dedup (subNands ty)).length ≤ (subNands ty).length := length_dedup_le _
      _ = ty.size := subNands_length ty
  change (dedup (subNands tx ++ subNands ty)).length +
    countIn (dedup (subNands ty)) (dedup (subNands tx)) ≤ tx.size + ty.size
  omega

theorem sharedNands_le_left (tx ty : FT) : sharedNands tx ty ≤ tx.size := by
  calc sharedNands tx ty
      ≤ (dedup (subNands tx)).length := countIn_le_length _ _
    _ ≤ (subNands tx).length := length_dedup_le _
    _ = tx.size := subNands_length tx

theorem sharedNands_le_right (tx ty : FT) : sharedNands tx ty ≤ ty.size := by
  have hincl := dedup_union_add_inter (subNands tx) (subNands ty)
  have hsub := dedup_left_le_union (subNands tx) (subNands ty)
  have hy : (dedup (subNands ty)).length ≤ ty.size := by
    calc (dedup (subNands ty)).length ≤ (subNands ty).length := length_dedup_le _
      _ = ty.size := subNands_length ty
  change countIn (dedup (subNands ty)) (dedup (subNands tx)) ≤ ty.size
  omega

theorem sharedNands_le_min (tx ty : FT) :
    sharedNands tx ty ≤ min tx.size ty.size :=
  Nat.le_min.mpr ⟨sharedNands_le_left tx ty, sharedNands_le_right tx ty⟩

/-- Concrete `CostTriple` on formula trees where individual cost is `FT.size`
and joint cost is `dagCostPair` (distinct internal NAND gates). -/
def ftDagTriple : CostTriple FT where
  K := FT.size
  Kc := fun y x => dagCostPair x y - (dedup (subNands x)).length
  Kj := dagCostPair

/-- Formula-tree DAG sharing satisfies `CostTriple.WireClusterFrac` with exact
rational sharing parameter `sharedNands tx ty / max 1 (min tx.size ty.size)`. -/
theorem ftDagTriple_wireClusterFrac :
    CostTriple.WireClusterFrac ftDagTriple sharedNands
      (fun tx ty => max 1 (min tx.size ty.size)) :=
  CostTriple.wireClusterFrac_of_shared ftDagTriple sharedNands
    (fun tx ty => by
      have h := dagCostPair_add_shared_le tx ty
      change dagCostPair tx ty + sharedNands tx ty ≤ tx.size + ty.size + 8
      omega)
    sharedNands_le_min

/-- Consequence: shared subtrees directly force a lower bound on joint savings. -/
theorem ftDagTriple_gap_bound (tx ty : FT) :
    (sharedNands tx ty : Int) * (Int.ofNat (min tx.size ty.size)) ≤
      ((max 1 (min tx.size ty.size) : Nat) : Int) *
        ((tx.size : Int) + (ty.size : Int) - (dagCostPair tx ty : Int) + 8) :=
  CostTriple.wireClusterFrac_forces_gap ftDagTriple sharedNands
    (fun a b => max 1 (min a.size b.size)) ftDagTriple_wireClusterFrac tx ty

end FormulaShare
end PvsNP
