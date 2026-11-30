/-!
# PvsNP.Basic — NAND formulas on three variables, and semantic minimal formula size

This module formalizes the *experiment* of `p-vs-np-attempt.md` §7:

* truth tables of Boolean functions on 3 variables (`TT`, one byte),
* the NAND operation on truth tables,
* formula trees (`FT`) over the five free leaves (constants 0/1 and the three variables),
* the semantic statement `MinSize f c` — "the minimal NAND-formula size of `f` is `c`",
* machine-checked **upper bounds** via explicit formula witnesses.

Lower bounds (the `∀ t, …` half of `MinSize`) are established by the exhaustive
search in `PvsNP.Search` (see the comments there).
-/

namespace PvsNP

/-- Truth table of a Boolean function on three variables, as a byte:
bit `j` (for input `j ∈ {0,…,7}`, whose bits are the variables x0,x1,x2)
is the value of the function on that input. -/
abbrev TT := Nat

/-- NAND on truth tables (values ≤ 255): bitwise `¬(a ∧ b)`. -/
def nand8 (a b : TT) : TT := 255 - (a &&& b)

/-- The five free leaves: constants 0 / 1 and the three variables
truth tables `170 = x0`, `204 = x1`, `240 = x2`. -/
def leafVals : List TT := [0, 255, 170, 204, 240]

/-- A NAND formula over the free leaves: a finite binary tree. -/
inductive FT where
  | leaf : TT → FT
  | nand : FT → FT → FT
deriving Repr, DecidableEq, Inhabited

namespace FT

/-- Denotation: evaluate the tree to a truth table. -/
def eval : FT → TT
  | leaf a => a
  | nand a b => nand8 a.eval b.eval

/-- Formula size = number of NAND gates (leaves are free). -/
def size : FT → Nat
  | leaf _ => 0
  | nand a b => a.size + b.size + 1

/-- All leaves of the tree come from the five free leaves `leafVals`. -/
def LeafOK : FT → Prop
  | leaf a => a ∈ leafVals
  | nand a b => a.LeafOK ∧ b.LeafOK

/-- Boolean decision procedure for `LeafOK`. -/
def leafOKBool : FT → Bool
  | leaf a => decide (a ∈ leafVals)
  | nand a b => a.leafOKBool && b.leafOKBool

theorem leafOK_of_leafOKBool {t : FT} (h : t.leafOKBool = true) : t.LeafOK := by
  induction t with
  | leaf a =>
    have h' : decide (a ∈ leafVals) = true := h
    exact of_decide_eq_true h'
  | nand a b iha ihb =>
    cases ha : a.leafOKBool <;> simp [leafOKBool, ha] at h
    exact ⟨iha ha, ihb h⟩

theorem leafVals_lt_256 {a : TT} (h : a ∈ leafVals) : a < 256 := by
  simp [leafVals] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem nand8_lt_256 (a b : TT) : nand8 a b < 256 := by
  unfold nand8
  exact Nat.lt_succ_of_le (Nat.sub_le 255 (a &&& b))

theorem eval_lt_256 (t : FT) (h : t.LeafOK) : t.eval < 256 := by
  cases t with
  | leaf a => exact leafVals_lt_256 h
  | nand a b => exact nand8_lt_256 a.eval b.eval

end FT

/-- `MinSize f c` - "the minimal NAND-formula size of truth table `f` is exactly `c`":
some valid-leaf formula of size `c` computes `f`, and no smaller valid-leaf formula does. -/
def MinSize (f : TT) (c : Nat) : Prop :=
  (∃ t : FT, t.LeafOK ∧ t.eval = f ∧ t.size = c) ∧
  ∀ t : FT, t.LeafOK → t.eval = f → c ≤ t.size

-- Named truth tables (verified against the Python experiment).
def zero8 : TT := 0
def one8 : TT := 255
def v0 : TT := 170   -- 0b10101010
def v1 : TT := 204   -- 0b11001100
def v2 : TT := 240   -- 0b11110000

/-- 3-way parity `x0 ⊕ x1 ⊕ x2` = 0x96 = 150 — the hardest 3-variable function. -/
def parity3 : TT := 150

/-- Majority of three bits = 0xe8 = 232. -/
def majority3 : TT := 232

/-! ## Explicit witnesses (machine-checked upper bounds)

Formulas extracted from the argmin DP (see `experiments.py`), transcribed verbatim. -/

open FT (leaf nand)

/-- A size-14 formula computing 3-way parity. -/
def parityW : FT :=
  nand (leaf one8)
    (nand
      (nand (nand (leaf v0) (leaf v1))
            (nand (nand (leaf v0) (leaf v2)) (nand (leaf v1) (leaf v2))))
      (nand (nand (leaf one8) (leaf v2))
            (nand (nand (leaf v0) (leaf v1))
                  (nand (nand (leaf one8) (leaf v0)) (nand (leaf one8) (leaf v1))))))

/-- A size-6 formula computing majority. -/
def majW : FT :=
  nand (nand (leaf v0) (leaf v1))
    (nand (leaf one8)
      (nand (nand (leaf v0) (leaf v2)) (nand (leaf v1) (leaf v2))))

theorem parityW_eval : parityW.eval = parity3 := by native_decide
theorem parityW_size : parityW.size = 14 := by decide

theorem majW_eval : majW.eval = majority3 := by native_decide
theorem majW_size : majW.size = 6 := by decide

theorem parityW_leafOK : parityW.LeafOK :=
  FT.leafOK_of_leafOKBool (by decide)

theorem majW_leafOK : majW.LeafOK :=
  FT.leafOK_of_leafOKBool (by decide)

/-- **Upper bound:** 3-way parity has a NAND formula of size 14. -/
theorem parity3_le : ∃ t : FT, t.eval = parity3 ∧ t.size = 14 :=
  ⟨parityW, parityW_eval, parityW_size⟩

/-- **Upper bound:** majority has a NAND formula of size 6. -/
theorem majority3_le : ∃ t : FT, t.eval = majority3 ∧ t.size = 6 :=
  ⟨majW, majW_eval, majW_size⟩

end PvsNP
