import PvsNP.Classes
import PvsNP.SAT
import PvsNP.Mini
import PvsNP.Conjecture

/-!
# PvsNP.Statements — all 17 mini-problems as formal Lean statements

Each mini-problem of `p-vs-np-17-solved.md` appears here as a `Prop`.

**Convention.** Notions whose full model is not yet formalized (circuit size,
oracle access, AC⁰, Σ₂ᵖ) appear as `opaque` predicates standing for the standard
definitions; the file therefore formalizes the *shape* of each theorem and its
hypotheses.  Items marked [PROVED] are proved in this project without `opaque`
placeholders; items marked [INSTANCE] have machine-checked concrete instances.

This file contains **no `sorry`**.  Proving a [STATEMENT] item means instantiating
the corresponding opaque predicate with a full model and reproducing the
literature proof (sources in `p-vs-np-17-solved.md`).
-/

namespace PvsNP

--! Placeholder predicates for standard notions not yet fully modeled.
opaque HasCircuits : (Nat → Prop) → (Nat → Nat) → Prop  -- "L has circuits of size s(n)"
opaque InEXP : (Nat → Prop) → Prop
opaque InSigma2 : (Nat → Prop) → Prop
opaque AC0Computes : Nat → (Nat → Prop) → Prop    -- "depth-d AC⁰ computes L"
opaque MonotoneComputes : (Nat → Prop) → Prop
opaque PARITY : Nat → Prop
opaque CLIQUE : Nat → Prop
opaque StrongPRGs : Prop
opaque Relativizing : (Nat → Prop) → Prop
opaque ACC0 : (Nat → Prop) → Prop
opaque IsOracle : (Nat → Bool) → Prop
opaque InPOracle : (Nat → Bool) → (Nat → Prop) → Prop    -- "L in P^A"
opaque InNPOracle : (Nat → Bool) → (Nat → Prop) → Prop   -- "L in NP^A"
opaque IsAlgExt : (Nat → Bool) → (Nat → Nat) → Prop      -- "Aext is a low-degree algebraic extension of A"
opaque InPAlgOracle : (Nat → Nat) → (Nat → Prop) → Prop  -- "L in P^{Aext}"
opaque InNEXP : (Nat → Prop) → Prop
opaque ACC0SatInTime : Nat → (Nat → Nat) → Prop          -- "size-n^c ACC0 Circuit-SAT solvable in time T(n)"

/-! ## F1–F3. Foundations [PROVED]
F1 = definitions (Classes/SAT); F2 = `P_subset_NP`; F3 = `SAT_in_NP`. -/

/-- F2. P ⊆ NP — proved in `Classes.lean`. -/
theorem F2_P_subset_NP {α β : Type} [Sized α] [Sized β] [Inhabited β]
    {L : α → Prop} : InP L → InNP (β := β) L := P_subset_NP

/-- F3. SAT ∈ NP — proved in `SAT.lean`. -/
theorem F3_SAT_in_NP : InNP (β := List Bool) SAT := SAT_in_NP

/-! ## F4. P ⊊ EXP (time hierarchy) [STATEMENT] -/
def F4_TimeHierarchy : Prop := ∃ L : Nat → Prop, InEXP L ∧ ¬ InP (α := Nat) L

/-! ## F5. Shannon counting [PROVED instance; general shape stated] -/
def F5_Shannon : Prop :=
  ∀ n : Nat, ∃ L : Nat → Prop, ∀ s : Nat,
    s < 2 ^ n / (4 * (n + 2)) → ¬ HasCircuits L (fun _ => s)
-- Concrete instance PROVED: Mini.counting_instance

/-! ## F6. Kannan's theorem [STATEMENT; instance PROVED] -/
def F6_Kannan : Prop := ∀ k : Nat, ∃ L : Nat → Prop, InSigma2 L ∧ ¬ HasCircuits L (fun n => n ^ k)
-- Concrete instance PROVED: Mini.counting_instance

/-! ## F7. Karp–Lipton [STATEMENT] -/
opaque PH_CollapsesToSigma2 : Prop
def F7_KarpLipton : Prop :=
  (∀ L : Nat → Prop, InNP (β := List Bool) L → HasCircuits L (fun n => n ^ 3)) → PH_CollapsesToSigma2

/-! ## F8. Parity ∉ AC⁰ (Håstad) [STATEMENT]
(external Lean proof exists: formalcs/circuit-complexity) -/
def F8_ParityAC0 : Prop := ∀ d : Nat, ¬ AC0Computes d PARITY

/-! ## F9. Monotone circuit lower bounds (Razborov) [STATEMENT] -/
def F9_MonotoneCLIQUE : Prop := MonotoneComputes CLIQUE → False

/-! ## F10. Formula lower bounds [PROVED instances; general shape stated] -/
def F10_FormulaLB : Prop := ∀ n : Nat, ∃ c : Nat, c > 0 ∧ ¬ HasCircuits PARITY (fun _ => c)

/-! ## F11. Razborov–Rudich natural proofs [COND. THEOREM, statement] -/
structure CombProperty where
  member : Nat → Nat → Bool
opaque Large : CombProperty → Prop
opaque Useful : CombProperty → Prop
opaque Efficient : CombProperty → Prop
def F11_NaturalProofsBarrier : Prop :=
  StrongPRGs → ∀ P : CombProperty, Efficient P → Large P → Useful P → False

/-! ## F12. Relativization barrier (BGS) [STATEMENT] -/
def F12_BGS : Prop :=
  ∃ A B : Nat → Bool, IsOracle A ∧ IsOracle B ∧
    (∀ L : Nat → Prop, InNPOracle A L ↔ InPOracle A L) ∧
    (∃ L : Nat → Prop, InNPOracle B L ∧ ¬ InPOracle B L)

/-! ## F13. Algebrization barrier (AW) [STATEMENT] -/
opaque Algebrizes : (Nat → Prop) → Prop
def F13_Algebrization : Prop :=
  (∃ A : Nat → Bool, ∃ Aext : Nat → Nat, IsOracle A ∧ IsAlgExt A Aext ∧
    ∀ L : Nat → Prop, InNPOracle A L → InPAlgOracle Aext L) ∧
  (∃ B : Nat → Bool, IsOracle B ∧ ∀ Bext : Nat → Nat, IsAlgExt B Bext →
    ∃ L : Nat → Prop, InNPOracle B L ∧ ¬ InPAlgOracle Bext L) ∧
  (∃ L : Nat → Prop, Algebrizes L ∧ ¬ Relativizing L)

/-! ## F14. Williams: algorithms ⇒ lower bounds (NEXP ⊄ ACC⁰) [STATEMENT] -/
def F14_Williams : Prop :=
  (∀ c : Nat, ∃ T : Nat → Nat, ACC0SatInTime c T ∧
    ∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, T n * n ^ k ≤ 2 ^ n) →
  (∃ L : Nat → Prop, InNEXP L ∧ ¬ ACC0 L)

/-! ## F15. Murray–Williams: NQP ⊄ ACC⁰ [STATEMENT] -/
opaque InNQP : (Nat → Prop) → Prop
def F15_NQP : Prop := ∃ L : Nat → Prop, InNQP L ∧ ¬ ACC0 L

/-! ## F16. Range avoidance for ACC⁰ ∈ FP^NP [STATEMENT] -/
opaque Avoids : (Nat → Prop) → Nat → Prop
def F16_RangeAvoid : Prop := ∀ C : Nat → Prop, ACC0 C → ∃ y : Nat, Avoids C y

/-! ## F17. Kabanets–Kolokolova chain-rule equivalences [STATEMENT] -/
opaque KtC : Nat → Nat → Nat            -- Kt(x | y)
opaque Kt : Nat → Nat                   -- Kt(x)
def cantorPair (x y : Nat) : Nat := (x + y) * (x + y + 1) / 2 + y
def F17_ChainRule : Prop :=
  ∃ c : Nat, ∀ x y : Nat,
    KtC x y + Kt y ≤ Kt (cantorPair x y) +
      c * (Nat.log2 (Nat.log2 (cantorPair x y + 2) + 2) + 1)
def F17_KK : Prop :=
  (¬ F17_ChainRule → PneNP) ∧ (F17_ChainRule → PeNP)

/-! ## Cross-links to the main conjecture [PROVED] -/
-- SAT_separates_implies_PneNP, PneNP_iff_not_PeNP : Conjecture.lean  [PROVED]

end PvsNP
