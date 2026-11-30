import PvsNP.Conjecture

/-!
# PvsNP.WireCluster — Route 1's target, stated formally

This module pins down the ONE missing lemma of the compression + diagonalization
route (see `p-vs-np-solution-program.md`):

* `CostTriple` — an abstract description-cost model (K, Kc y x = cost of y given
  x, Kj = joint cost).  Kt, formula size, and circuit cost are instances.
* `G` — the chain-rule gap.  The chain rule asserts `G = O(log)`; failure
  (`G = ω(log)`) is the counterexample family of Route 2.
* **Proved here** (`gap_le_cond` and corollaries): the *template no-go master
  theorem* — for ANY triple with a projection bound, the gap never exceeds the
  conditional cost plus the projection slack.  Hence masks, relabelings, and
  shared-core constructions provably cannot manufacture gap (the rigorous form
  of `p-vs-np-final-attempt.md` §2).
* `WireCluster` — the OPEN lemma (wire-clustering / composition bound for
  general circuits).  Proving `WireCluster` for circuit-induced triples and
  feeding it to the counting machinery completes Route 1:
  SAT ∉ SIZE(n^k) for some k ⟹ P ≠ NP.

No `sorry`, no axioms: the open lemma is a named `def`, not an assumption.
-/

namespace PvsNP

/-- Abstract description-cost triple. -/
structure CostTriple (X : Type) where
  K  : X → Nat            -- cost of a string
  Kc : X → X → Nat        -- Kc y x = cost of y given x
  Kj : X → X → Nat        -- joint cost of the pair (x, y)

namespace CostTriple

/-- Chain-rule gap G(x,y) = K x + Kc(y|x) − Kj(x,y), in ℤ (no Nat subtraction). -/
def G {X : Type} (C : CostTriple X) (x y : X) : Int :=
  (C.K x : Int) + (C.Kc y x : Int) - (C.Kj x y : Int)

/-- **Master no-go theorem.**  For any triple with projection slack `c1`
(joint cost determines x), the gap never exceeds the conditional cost + c1.
Every natural gap-family template is an instance of this with a cheap
conditional side, hence gap = O(1). -/
theorem gap_le_cond {X : Type} (C : CostTriple X) (c1 : Nat)
    (hproj : ∀ x y : X, C.K x ≤ C.Kj x y + c1) (x y : X) :
    C.G x y ≤ C.Kc y x + c1 := by
  have h := hproj x y
  have hcast : (C.K x : Int) ≤ (C.Kj x y : Int) + c1 := by exact_mod_cast h
  show (C.K x : Int) + (C.Kc y x : Int) - (C.Kj x y : Int) ≤ (C.Kc y x : Int) + c1
  omega

/-- Corollary 1 (relabeling template: y = π(x) with cheap π). -/
theorem relabel_gap {X : Type} (C : CostTriple X) (c1 c3 : Nat) (π : X → X)
    (hproj : ∀ x y : X, C.K x ≤ C.Kj x y + c1)
    (hcheap : ∀ x : X, C.Kc (π x) x ≤ c3) (x : X) :
    C.G x (π x) ≤ c1 + c3 := by
  have h1 := gap_le_cond C c1 hproj x (π x)
  have h2 : (C.Kc (π x) x : Int) ≤ c3 := by exact_mod_cast (hcheap x)
  calc C.G x (π x) ≤ (C.Kc (π x) x : Int) + c1 := h1
    _ ≤ c3 + c1 := by omega
    _ = c1 + c3 := by omega

/-- Corollary 2 (cheap-conditional template: shared cores, XOR masks with
small masks — anything where y|x costs ≤ c3). -/
theorem cheap_cond_gap {X : Type} (C : CostTriple X) (c1 c3 : Nat)
    (hproj : ∀ x y : X, C.K x ≤ C.Kj x y + c1)
    (hcheap : ∀ x y : X, C.Kc y x ≤ c3) (x y : X) :
    C.G x y ≤ c1 + c3 := by
  have h1 := gap_le_cond C c1 hproj x y
  have h2 : (C.Kc y x : Int) ≤ c3 := by exact_mod_cast (hcheap x y)
  calc C.G x y ≤ (C.Kc y x : Int) + c1 := h1
    _ ≤ c3 + c1 := by omega
    _ = c1 + c3 := by omega

/-- **The wire-clustering lemma (ROUTE 1 — OPEN).**
For circuit-induced triples with a sharing parameter σ(x,y) ≥ 0 (fraction of
shared subcomputation), the joint cost beats the parts by a fraction
σ/(1+σ) of the smaller part:

    Kj(x,y) ≤ K x + K y − [σ/(1+σ)] · min(K x, K y) + 8.

Clearing denominators gives the form below.  Proving this for poly-size circuit
triples (the composition mechanism measured in Exp A/A′/A″) and feeding it to
the counting machinery yields SAT ∉ SIZE(n^k) for some k, hence P ≠ NP. -/
def WireCluster {X : Type} (C : CostTriple X) (σ : X → X → Int) : Prop :=
  ∀ x y : X, 0 ≤ σ x y ∧
    (1 + σ x y) * ((C.Kj x y : Int) - 8) ≤
      (1 + σ x y) * ((C.K x : Int) + (C.K y : Int))
        - σ x y * Int.ofNat (min (C.K x) (C.K y))

/-- **Derived theorem.** `WireCluster` forces real gap whenever σ > 0:
σ·min(K x, K y) ≤ (1+σ)·(K x + K y − Kj(x,y) + 8).
Proof: immediate rearrangement of the defining inequality. -/
theorem wireCluster_forces_gap {X : Type} (C : CostTriple X) (σ : X → X → Int)
    (hW : WireCluster C σ) (x y : X) :
    (σ x y) * (Int.ofNat (min (C.K x) (C.K y))) ≤
      (1 + σ x y) * ((C.K x : Int) + (C.K y : Int) - (C.Kj x y : Int) + 8) := by
  obtain ⟨_, h⟩ := hW x y
  have hsub : ((C.K x : Int) + (C.K y : Int) - (C.Kj x y : Int) + 8)
      = ((C.K x : Int) + (C.K y : Int)) - ((C.Kj x y : Int) - 8) := by omega
  have key : (1 + σ x y) * ((C.K x : Int) + (C.K y : Int) - (C.Kj x y : Int) + 8)
      = (1 + σ x y) * ((C.K x : Int) + (C.K y : Int))
        - (1 + σ x y) * ((C.Kj x y : Int) - 8) := by rw [hsub, Int.mul_sub]
  rw [key]
  omega

/-- Rational wire-clustering inequality with sharing fraction `num x y / den x y`
(`0 < den x y`, `num x y ≤ den x y`).  Putting `num * min (K x) (K y)` on the LHS
avoids integer-only `σ` and avoids `Nat` subtraction underflow. -/
def WireClusterFrac {X : Type} (C : CostTriple X) (num den : X → X → Nat) : Prop :=
  ∀ x y : X, 0 < den x y ∧ num x y ≤ den x y ∧
    den x y * C.Kj x y + num x y * min (C.K x) (C.K y) ≤
      den x y * (C.K x + C.K y) + 8 * den x y

/-- **Derived theorem (fractional form).** `WireClusterFrac` forces real gap
whenever `num x y > 0`:
`num · min(K x, K y) ≤ den · (K x + K y - Kj(x,y) + 8)`. -/
theorem wireClusterFrac_forces_gap {X : Type} (C : CostTriple X)
    (num den : X → X → Nat) (hW : WireClusterFrac C num den) (x y : X) :
    (num x y : Int) * (Int.ofNat (min (C.K x) (C.K y))) ≤
      (den x y : Int) * ((C.K x : Int) + (C.K y : Int) - (C.Kj x y : Int) + 8) := by
  obtain ⟨_, _, h⟩ := hW x y
  have h1 : Int.ofNat (den x y * C.Kj x y + num x y * min (C.K x) (C.K y)) ≤
      Int.ofNat (den x y * (C.K x + C.K y) + 8 * den x y) :=
    Int.ofNat_le.mpr h
  have add_cast (a b : Nat) : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := rfl
  have mul_cast (a b : Nat) : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := rfl
  have hcast :
      (den x y : Int) * (C.Kj x y : Int) + (num x y : Int) * Int.ofNat (min (C.K x) (C.K y)) ≤
        (den x y : Int) * ((C.K x : Int) + (C.K y : Int)) + (8 : Int) * (den x y : Int) := by
    change ((den x y * C.Kj x y + num x y * min (C.K x) (C.K y) : Nat) : Int) ≤
      ((den x y * (C.K x + C.K y) + 8 * den x y : Nat) : Int) at h1
    rw [← add_cast, ← mul_cast, ← mul_cast, ← add_cast, ← mul_cast, ← add_cast, ← mul_cast] at h1
    exact h1
  have hsub : ((C.K x : Int) + (C.K y : Int) - (C.Kj x y : Int) + 8)
      = ((C.K x : Int) + (C.K y : Int) + 8) - (C.Kj x y : Int) := by omega
  have hmul : (den x y : Int) * ((C.K x : Int) + (C.K y : Int) - (C.Kj x y : Int) + 8)
      = (den x y : Int) * ((C.K x : Int) + (C.K y : Int)) + 8 * (den x y : Int)
        - (den x y : Int) * (C.Kj x y : Int) := by
    rw [hsub, Int.mul_sub, Int.mul_add, Int.mul_comm (den x y : Int) 8]
  rw [hmul]
  omega

/-- Any cost triple with explicit shared savings `S x y ≤ min (K x) (K y)` and
joint bound `Kj x y + S x y ≤ K x + K y + 8` satisfies `WireClusterFrac` with
rational sharing fraction `S x y / max 1 (min (K x) (K y))`. -/
theorem wireClusterFrac_of_shared {X : Type} (C : CostTriple X) (S : X → X → Nat)
    (hbound : ∀ x y : X, C.Kj x y + S x y ≤ C.K x + C.K y + 8)
    (hle : ∀ x y : X, S x y ≤ min (C.K x) (C.K y)) :
    WireClusterFrac C S (fun x y => max 1 (min (C.K x) (C.K y))) := by
  intro x y
  let m := min (C.K x) (C.K y)
  let d := max 1 m
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 m)
  have hS_le_d : S x y ≤ d := Nat.le_trans (hle x y) (Nat.le_max_right 1 m)
  refine ⟨hd_pos, hS_le_d, ?_⟩
  have h1 : d * (C.Kj x y + S x y) ≤ d * (C.K x + C.K y + 8) :=
    Nat.mul_le_mul_left d (hbound x y)
  have h2 : S x y * m ≤ S x y * d :=
    Nat.mul_le_mul_left (S x y) (Nat.le_max_right 1 m)
  rw [Nat.mul_add d (C.Kj x y) (S x y), Nat.mul_add d (C.K x + C.K y) 8] at h1
  rw [Nat.mul_comm d (S x y), Nat.mul_comm d 8] at h1
  exact Nat.le_trans (Nat.add_le_add_left h2 (d * C.Kj x y)) h1

/-- Route 2 connection (Kabanets–Kolokolova): a family with
`C.G x y = ω(log)` (chain-rule failure) separates P from NP under
Gap-MKᵗP NP-hardness.  The master theorem says such a family, if it exists,
cannot come from any cheap-conditional template. -/
def GapFamily (C : CostTriple X) : Prop :=
  ∀ c : Nat, ∃ x y : X, C.G x y > (Int.ofNat (2 * (Nat.log2 (C.K x + C.K y + 2)) + c))

end CostTriple
end PvsNP
