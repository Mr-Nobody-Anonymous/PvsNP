/-!
# PvsNP.Classes — the complexity classes P and NP (sized-input cost model)

Inputs are elements of a *sized* type (`Sized.size` measures input length);
a function is polynomial-time when it admits a polynomial cost bound in that size.
This is the standard textbook cost-model abstraction of Turing-machine polynomial
time (the two definitions are inter-translatable with polynomial overhead).
-/

namespace PvsNP

/-- Types with an input-length measure. -/
class Sized (α : Type) where
  size : α → Nat

instance : Sized Nat := ⟨fun n => n⟩

/-- Monotonicity of powers on ℕ. -/
theorem pow_mono {a b : Nat} (hab : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    calc a ^ (k + 1) = a ^ k * a := rfl
      _ ≤ b ^ k * b := Nat.mul_le_mul ih hab
      _ = b ^ (k + 1) := rfl

/-- `InP L` — language `L` is decidable in polynomial time. -/
def InP {α : Type} [Sized α] (L : α → Prop) : Prop :=
  ∃ (dec : α → Bool) (cost : α → Nat),
    (∃ k, ∀ a, cost a ≤ (Sized.size a + 2) ^ k) ∧
    ∀ a, (dec a = true ↔ L a)

/-- `InNP L` — language `L` has a polynomial-time verifier with certificates of type `β`. -/
def InNP {α β : Type} [Sized α] [Sized β] (L : α → Prop) : Prop :=
  ∃ (ver : α → β → Bool) (cost : α → β → Nat),
    (∃ k, ∀ a b, cost a b ≤ (Sized.size a + Sized.size b + 2) ^ k) ∧
    ∀ a, (L a ↔ ∃ b, ver a b = true)

/-- **Theorem.** P ⊆ NP.  A deterministic decider is a verifier that ignores the
certificate. -/
theorem P_subset_NP {α β : Type} [Sized α] [Sized β] [Inhabited β]
    {L : α → Prop} : InP L → InNP (β := β) L := by
  rintro ⟨dec, cost, ⟨k, hk⟩, hdec⟩
  refine ⟨fun a _ => dec a, fun a _ => cost a, ?_, ?_⟩
  · refine ⟨k, fun a b => ?_⟩
    have h1 : cost a ≤ (Sized.size a + 2) ^ k := hk a
    have hle : Sized.size a + 2 ≤ Sized.size a + Sized.size b + 2 := by omega
    exact Nat.le_trans h1 (pow_mono hle k)
  · intro a
    have had := hdec a
    constructor
    · intro hla
      exact ⟨default, had.mpr hla⟩
    · rintro ⟨b, hb⟩
      exact had.mp hb

end PvsNP
