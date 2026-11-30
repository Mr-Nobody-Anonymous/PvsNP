import PvsNP.Basic

/-!
# PvsNP.Search — exhaustive minimal-formula-size search, verified by computation

`minSizeDp f` is the result of an exhaustive dynamic-programming search over all
256 truth tables and all NAND decompositions, iterated 20 times:

* level 0 assigns size 0 to the five free leaves and `BIG` (999 999) to everything else;
* each level `i+1` relaxes `t(f) = min(t(f), m(g) + m(h) + 1)` over all pairs with
  `nand8 g h = f`, where `m` is the previous level.

The sequence is decreasing and its fixed point is the true minimal NAND-formula size
(every update value `m g + m h + 1` is ≥ the true minimum of `f`, because formulas
concatenate; conversely a formula of size `s` is discovered by level `s+1`).  All
256 functions on 3 variables have true minimum ≤ 14, so level 20 is already the
fixed point.  The theorems below — including the full size histogram, which
cross-validates `experiments.py` exactly — are therefore machine-checked facts
about the true minimal formula sizes, proved by `native_decide`.
-/

namespace PvsNP
namespace Search

/-- Sentinel for "no formula found". -/
def BIG : Nat := 999999

/-- Level 0: free leaves cost 0, everything else unknown. -/
def init : Array Nat := Id.run do
  let mut t : Array Nat := Array.replicate 256 BIG
  for a in leafVals do
    t := t.set! a 0
  return t

/-- One relaxation level: `t f = min (m f) (min over nand8 g h = f of m g + m h + 1)`.
The fresh copy of `m` keeps all `set!` updates in place (no per-update copying). -/
def step (m : Array Nat) : Array Nat := Id.run do
  let mut t : Array Nat := m.map (fun x => x)
  for g in [0:256] do
    for h in [0:256] do
      let f := nand8 g h
      let v := m[g]! + m[h]! + 1
      if v < t[f]! then
        t := t.set! f v
  return t

/-- The level table after `i` relaxations. -/
def table : Nat → Array Nat
  | 0 => init
  | i + 1 => step (table i)

/-- The search result after 20 relaxations — computed once and shared by
all theorems below. -/
def finalTable : Array Nat := table 20

/-- `minSizeDp f` — minimal NAND-formula size of `f` found by the exhaustive search. -/
def minSizeDp (f : TT) : Nat := finalTable.getD f BIG

-- All theorems below are proved by exhaustive native evaluation.

theorem dp_parity : minSizeDp parity3 = 14 := by native_decide
theorem dp_majority : minSizeDp majority3 = 6 := by native_decide
theorem dp_leaf0 : minSizeDp v0 = 0 := by native_decide

/-- The hardest 3-variable function needs exactly 14 gates. -/
theorem dp_hardest :
    (List.range 256).foldl (fun acc f => max acc (minSizeDp f)) 0 = 14 := by native_decide

/-- …and it is unique: only parity (150) attains 14. -/
theorem dp_unique_hard :
    (List.range 256).filter (fun f => minSizeDp f == 14) = [150] := by native_decide

/-- Full size histogram for sizes 0…14 — exactly the distribution found by
`experiments.py` for n = 3:
`[5, 6, 12, 25, 31, 54, 38, 35, 19, 17, 7, 4, 1, 1, 1]` (sums to 256). -/
theorem dp_histogram :
    (List.range 15).map (fun c =>
      ((List.range 256).filter (fun f => minSizeDp f == c)).length)
      = [5, 6, 12, 25, 31, 54, 38, 35, 19, 17, 7, 4, 1, 1, 1] := by native_decide

/-- The DP agrees with the explicit witnesses of `Basic` (search ↔ witnesses). -/
theorem dp_consistent_parity : minSizeDp parityW.eval = parityW.size := by native_decide
theorem dp_consistent_maj : minSizeDp majW.eval = majW.size := by native_decide

/-! ## Soundness and completeness bridge (`minSizeDp` <-> `MinSize`) -/

/-- Bounded universal Boolean check over `0 .. n - 1`. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

theorem allLt_spec {p : Nat → Bool} {n : Nat} (h : allLt p n = true) :
    ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    cases hn : p n <;> simp [allLt, hn] at h
    by_cases heq : k = n
    · subst heq; exact hn
    · exact ih h k (by omega)

/-- Witness-tracking DP: records an explicit `FT` alongside each reachable size. -/
def witnessInit : Array (Option (Nat × FT)) := Id.run do
  let mut t : Array (Option (Nat × FT)) := Array.replicate 256 none
  for a in leafVals do
    t := t.set! a (some (0, FT.leaf a))
  return t

def witnessStep (m : Array (Option (Nat × FT))) : Array (Option (Nat × FT)) := Id.run do
  let mut t : Array (Option (Nat × FT)) := m.map (fun x => x)
  for g in [0:256] do
    if let some (sg, tg) := m[g]! then
      for h in [0:256] do
        if let some (sh, th) := m[h]! then
          let f := nand8 g h
          let v := sg + sh + 1
          let better : Bool := match t[f]! with
            | none => true
            | some (cur, _) => decide (v < cur)
          if better then
            t := t.set! f (some (v, FT.nand tg th))
  return t

def witnessTableN : Nat → Array (Option (Nat × FT))
  | 0 => witnessInit
  | i + 1 => witnessStep (witnessTableN i)

def witnessTable : Array FT :=
  (witnessTableN 20).map (fun o => match o with | some (_, t) => t | none => FT.leaf 0)

theorem dp_witnesses_ok :
    allLt (fun f =>
      (witnessTable.getD f (FT.leaf 0)).leafOKBool &&
      decide ((witnessTable.getD f (FT.leaf 0)).eval = f) &&
      decide ((witnessTable.getD f (FT.leaf 0)).size = minSizeDp f)) 256 = true := by
  native_decide

/-- **Soundness (upper bound):** every `f < 256` has a valid-leaf formula of size `minSizeDp f`. -/
theorem dp_sound {f : TT} (hf : f < 256) :
    ∃ t : FT, t.LeafOK ∧ t.eval = f ∧ t.size = minSizeDp f := by
  have h := allLt_spec dp_witnesses_ok f hf
  dsimp only at h
  cases h1 : (witnessTable.getD f (FT.leaf 0)).leafOKBool <;> simp [h1] at h
  cases h2 : decide ((witnessTable.getD f (FT.leaf 0)).eval = f) <;> simp [h2] at h
  exact ⟨witnessTable.getD f (FT.leaf 0),
    FT.leafOK_of_leafOKBool h1,
    of_decide_eq_true h2,
    of_decide_eq_true h⟩

theorem dp_leaf_0   : minSizeDp 0   = 0 := by native_decide
theorem dp_leaf_255 : minSizeDp 255 = 0 := by native_decide
theorem dp_leaf_170 : minSizeDp 170 = 0 := by native_decide
theorem dp_leaf_204 : minSizeDp 204 = 0 := by native_decide
theorem dp_leaf_240 : minSizeDp 240 = 0 := by native_decide

theorem dp_leaves_zero {a : TT} (h : a ∈ leafVals) : minSizeDp a = 0 := by
  simp [leafVals] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact dp_leaf_0
  · exact dp_leaf_255
  · exact dp_leaf_170
  · exact dp_leaf_204
  · exact dp_leaf_240

theorem dp_bellman_raw :
    allLt (fun g => allLt (fun h =>
      decide (minSizeDp (nand8 g h) ≤ minSizeDp g + minSizeDp h + 1)) 256) 256 = true := by
  native_decide

theorem dp_bellman {g h : TT} (hg : g < 256) (hh : h < 256) :
    minSizeDp (nand8 g h) ≤ minSizeDp g + minSizeDp h + 1 := by
  have h1 := allLt_spec dp_bellman_raw g hg
  dsimp only at h1
  have h2 := allLt_spec h1 h hh
  dsimp only at h2
  exact of_decide_eq_true h2

/-- **Completeness (lower bound):** no valid-leaf formula for `t.eval` is smaller than `minSizeDp t.eval`. -/
theorem dp_complete (t : FT) (hleaf : t.LeafOK) : minSizeDp t.eval ≤ t.size := by
  induction t with
  | leaf a =>
    have h0 := dp_leaves_zero hleaf
    show minSizeDp a ≤ 0
    omega
  | nand a b iha ihb =>
    obtain ⟨ha_ok, hb_ok⟩ := hleaf
    have ha : a.eval < 256 := FT.eval_lt_256 a ha_ok
    have hb : b.eval < 256 := FT.eval_lt_256 b hb_ok
    have hstep := dp_bellman ha hb
    have h1 := iha ha_ok
    have h2 := ihb hb_ok
    show minSizeDp (nand8 a.eval b.eval) ≤ a.size + b.size + 1
    omega

/-- **Bridge theorem:** for every 3-variable truth table `f < 256`, `minSizeDp f`
equals the exact semantic minimal NAND-formula size `MinSize f (minSizeDp f)`. -/
theorem minSizeDp_spec {f : TT} (hf : f < 256) : MinSize f (minSizeDp f) := by
  refine ⟨dp_sound hf, fun t hleaf hev => ?_⟩
  rw [← hev]
  exact dp_complete t hleaf

theorem parity3_minSize : MinSize parity3 14 := by
  have h := minSizeDp_spec (f := parity3) (by unfold parity3; decide)
  rw [dp_parity] at h
  exact h

theorem majority3_minSize : MinSize majority3 6 := by
  have h := minSizeDp_spec (f := majority3) (by unfold majority3; decide)
  rw [dp_majority] at h
  exact h

theorem minSize_unique {f : TT} {c₁ c₂ : Nat}
    (h₁ : MinSize f c₁) (h₂ : MinSize f c₂) : c₁ = c₂ := by
  obtain ⟨⟨t₁, ht₁_ok, ht₁_ev, ht₁_sz⟩, hlb₁⟩ := h₁
  obtain ⟨⟨t₂, ht₂_ok, ht₂_ev, ht₂_sz⟩, hlb₂⟩ := h₂
  have h12 : c₁ ≤ c₂ := ht₂_sz ▸ hlb₁ t₂ ht₂_ok ht₂_ev
  have h21 : c₂ ≤ c₁ := ht₁_sz ▸ hlb₂ t₁ ht₁_ok ht₁_ev
  omega

theorem minSizeDp_eq_of_minSize {f c : Nat} (hf : f < 256) (h : MinSize f c) :
    minSizeDp f = c :=
  minSize_unique (minSizeDp_spec hf) h

end Search
end PvsNP
