import PvsNP.Basic

/-!
# PvsNP.Mini — machine-checked solutions of the tractable mini-problems

Contents:
* A **counting / Kannan-style instance, fully proved**: there is a Boolean
  function of 4 variables that needs NAND formulas of size ≥ 4.  The proof is
  a complete finite search (enumeration + completeness lemma + pigeonhole),
  with every computational step checked by `native_decide`.
* Supporting theory: exhaustive formula enumeration `allUpTo` and its
  completeness theorem (`LeafOK t → t ∈ allUpTo t.size`).
-/

namespace PvsNP
namespace Mini

/-! ## 4-variable truth tables (16-bit words)

Bit `j` (input `j ∈ {0,…,15}`, bits of `j` are the variables) is the value. -/

def nand16 (a b : Nat) : Nat := 65535 - (a &&& b)

/-- Free leaves for 4 variables: constants 0/1 and the four variable tables
(0xAAAA = x0, 0xCCCC = x1, 0xF0F0 = x2, 0xFF00 = x3). -/
def leafVals4 : List Nat := [0, 65535, 43690, 52428, 61680, 65280]

/-- Evaluate a formula tree as a 4-variable truth table. -/
def eval4 : FT → Nat
  | FT.leaf a => a
  | FT.nand a b => nand16 (eval4 a) (eval4 b)

/-- All leaves of the tree come from `leafVals4`. -/
def LeafOK : FT → Prop
  | FT.leaf a => a ∈ leafVals4
  | FT.nand a b => LeafOK a ∧ LeafOK b

/-! ## Exhaustive enumeration of formula trees -/

/-- `allUpTo s` — all formula trees with the six free leaves and size ≤ s.
Level `s+1` extends the previous levels by one NAND root whose two subtrees
have sizes summing to exactly `s`. -/
def allUpTo : Nat → List FT
  | 0 => leafVals4.map FT.leaf
  | s + 1 =>
    allUpTo s ++
      (allUpTo s).flatMap (fun a =>
        (allUpTo s).flatMap (fun b =>
          if a.size + b.size = s then [FT.nand a b] else []))

theorem mem_allUpTo_zero {a : Nat} (h : a ∈ leafVals4) : FT.leaf a ∈ allUpTo 0 :=
  List.mem_map_of_mem h

theorem mem_allUpTo_succ {t : FT} {s : Nat} (h : t ∈ allUpTo s) : t ∈ allUpTo (s + 1) :=
  List.mem_append_left _ h

theorem mem_allUpTo_of_le {t : FT} {u s : Nat} (h : t ∈ allUpTo u) (hs : u ≤ s) :
    t ∈ allUpTo s := by
  induction hs with
  | refl => exact h
  | step _ ih => exact mem_allUpTo_succ ih

/-- **Completeness.** every well-leafed formula tree occurs in the enumeration
at its own size. -/
theorem mem_allUpTo_self (t : FT) (hleaf : LeafOK t) : t ∈ allUpTo t.size := by
  induction t with
  | leaf a =>
    show FT.leaf a ∈ allUpTo 0
    exact mem_allUpTo_zero hleaf
  | nand a b iha ihb =>
    have ha : a ∈ allUpTo (a.size + b.size) :=
      mem_allUpTo_of_le (iha hleaf.1) (Nat.le_add_right _ _)
    have hb : b ∈ allUpTo (a.size + b.size) :=
      mem_allUpTo_of_le (ihb hleaf.2) (Nat.le_add_left _ _)
    have hmem : FT.nand a b ∈
        (allUpTo (a.size + b.size)).flatMap (fun x =>
          (allUpTo (a.size + b.size)).flatMap (fun y =>
            if x.size + y.size = a.size + b.size then [FT.nand x y] else [])) := by
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      refine List.mem_flatMap.mpr ⟨b, hb, by simp⟩
    show FT.nand a b ∈ allUpTo (a.size + b.size + 1)
    exact List.mem_append_right _ hmem

theorem mem_allUpTo (t : FT) (hleaf : LeafOK t) {s : Nat} (hs : t.size ≤ s) :
    t ∈ allUpTo s :=
  mem_allUpTo_of_le (mem_allUpTo_self t hleaf) hs

/-! ## The counting / Kannan instance (machine-checked) -/

/-- The enumeration at size ≤ 3 contains exactly 6 + 36 + 432 + 6480 = 6954 trees. -/
theorem count_allUpTo_3 : (allUpTo 3).length = 6954 := by native_decide

theorem count_allUpTo_3_lt : (allUpTo 3).length < 65536 := by native_decide

/-- A concrete truth table (0x1234) that no size-≤ 3 formula computes. -/
theorem witness_free : ∀ t ∈ allUpTo 3, eval4 t ≠ 0x1234 := by native_decide

theorem witness_bound : 0x1234 < 65536 := by decide

/-- **Theorem (counting instance — a concrete Kannan/Shannon-style lower bound).**
There is a Boolean function of 4 variables (namely 0x1234) that requires
NAND formulas of size ≥ 4 over the free leaves.  Proof: 6954 formulas of size
≤ 3 cannot cover all 65536 functions; the witness is exhibited explicitly. -/
theorem counting_instance : ∃ y < 65536, ∀ t : FT, LeafOK t → t.size ≤ 3 → eval4 t ≠ y :=
  ⟨0x1234, witness_bound, fun t hleaf hsize =>
    witness_free t (mem_allUpTo t hleaf hsize)⟩

/-- Pigeonhole restated: formulas are far fewer than functions. -/
theorem pigeonhole : (allUpTo 3).length < 2 ^ 16 := by native_decide

end Mini
end PvsNP
