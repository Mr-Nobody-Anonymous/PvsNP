import PvsNP.Preparation

/-!
# Polynomial bound for the compiler, and the prototype inclusion

The prelude costs `2 * (x.length + c.length) + 3` transitions, which is linear.
This module proves that this cost plus the decider's own fuel fits inside the
prototype verifier's polynomial clock `(x.length + c.length + 2) ^ (k + 3)`, and
therefore discharges the explicit compiler obligation `DeciderToVerifier` for the
prototype class definitions.

This is *not* a proof of standard `P ⊆ NP`: the prototype classes `InP` and
`InNP` encode time as `(length + 2) ^ k` lookups of a finite-table machine, and
no theorem here relates them to a standard Turing-machine or random-access
model. No statement about the real P versus NP question follows.
-/

namespace PvsNP.FiniteMachine.CompilerBound

open PvsNP.FiniteMachine
open PvsNP.FiniteMachine.Preparation
open PvsNP.FiniteMachine.VerifierCompiler

/-- Once a run halts with an answer, extra fuel keeps that answer. -/
theorem run_add_of_halts (m : Machine) :
    ∀ (fuel extra state : Nat) (tape : Tape) (answer : Bool),
      run fuel m state tape = some answer →
      run (fuel + extra) m state tape = some answer := by
  intro fuel extra
  induction extra with
  | zero =>
    intro state tape answer h
    rw [Nat.add_zero]
    exact h
  | succ extra ih =>
    intro state tape answer h
    have h1 : run (fuel + extra) m state tape = some answer := ih state tape answer h
    have h2 : run (fuel + extra + 1) m state tape = some answer :=
      run_succ_of_halts m (fuel + extra) state tape answer h1
    have he : fuel + (extra + 1) = fuel + extra + 1 := by omega
    rw [he]
    exact h2

/-- A halting answer is preserved by any larger amount of fuel. -/
theorem runInput_le_of_halts {m : Machine} {f g : Nat} (hfg : f ≤ g)
    {input : List Symbol} {answer : Bool} (h : runInput m f input = some answer) :
    runInput m g input = some answer := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hfg
  exact run_add_of_halts m f extra 0 (Tape.ofInput input) answer h

theorem one_le_pow (N : Nat) (h : 1 ≤ N) : ∀ j : Nat, 1 ≤ N ^ j
  | 0 => Nat.le_refl _
  | j + 1 => by
    have h1 : 1 ≤ N ^ j := one_le_pow N h j
    have hm := Nat.mul_le_mul h1 h
    simpa [Nat.pow_succ] using hm

theorem pow_le_pow_of_le_base {a b : Nat} (h : a ≤ b) : ∀ j : Nat, a ^ j ≤ b ^ j
  | 0 => Nat.le_refl _
  | j + 1 => by
    have h1 : a ^ j ≤ b ^ j := pow_le_pow_of_le_base h j
    have hm := Nat.mul_le_mul h1 h
    simpa [Nat.pow_succ] using hm

/-- The prelude cost plus the decider's clock fits in the verifier's clock with
exponent three larger. -/
theorem preparation_bound (x c : List Bool) (k : Nat) :
    preparationFuel x c + (x.length + 2) ^ k ≤
      (x.length + c.length + 2) ^ (k + 3) := by
  have hN2 : 2 ≤ x.length + c.length + 2 := by omega
  have hN1 : 1 ≤ x.length + c.length + 2 := by omega
  have hpow : ∀ j, 1 ≤ (x.length + c.length + 2) ^ j :=
    one_le_pow _ hN1
  have hprep : preparationFuel x c ≤ (x.length + c.length + 2) ^ 2 := by
    have h1 : 2 * (x.length + c.length) + 3 ≤ 2 * (x.length + c.length) + 4 := by omega
    have h2 : 2 * (x.length + c.length) + 4 = (x.length + c.length + 2) * 2 := by omega
    have h3 : (x.length + c.length + 2) * 2 ≤
        (x.length + c.length + 2) * (x.length + c.length + 2) :=
      Nat.mul_le_mul (Nat.le_refl _) (by omega)
    calc preparationFuel x c = 2 * (x.length + c.length) + 3 := rfl
      _ ≤ 2 * (x.length + c.length) + 4 := h1
      _ = (x.length + c.length + 2) * 2 := h2
      _ ≤ (x.length + c.length + 2) * (x.length + c.length + 2) := h3
      _ = (x.length + c.length + 2) ^ 2 := (Nat.pow_two _).symm
  have hxN : (x.length + 2) ^ k ≤ (x.length + c.length + 2) ^ k := by
    apply pow_le_pow_of_le_base
    omega
  have hk : (x.length + c.length + 2) ^ k ≤ (x.length + c.length + 2) ^ (k + 2) := by
    have e : (x.length + c.length + 2) ^ (k + 2) =
        (x.length + c.length + 2) ^ k * (x.length + c.length + 2) ^ 2 :=
      Nat.pow_add _ k 2
    have h1 : 1 ≤ (x.length + c.length + 2) ^ 2 := hpow 2
    calc (x.length + c.length + 2) ^ k = (x.length + c.length + 2) ^ k * 1 :=
          (Nat.mul_one _).symm
      _ ≤ (x.length + c.length + 2) ^ k * (x.length + c.length + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.le_refl _) h1
      _ = (x.length + c.length + 2) ^ (k + 2) := e.symm
  have h2 : (x.length + c.length + 2) ^ 2 ≤ (x.length + c.length + 2) ^ (k + 2) := by
    have e : (x.length + c.length + 2) ^ (k + 2) =
        (x.length + c.length + 2) ^ k * (x.length + c.length + 2) ^ 2 :=
      Nat.pow_add _ k 2
    have h1 : 1 ≤ (x.length + c.length + 2) ^ k := hpow k
    calc (x.length + c.length + 2) ^ 2 = 1 * (x.length + c.length + 2) ^ 2 :=
          (Nat.one_mul _).symm
      _ ≤ (x.length + c.length + 2) ^ k * (x.length + c.length + 2) ^ 2 :=
          Nat.mul_le_mul h1 (Nat.le_refl _)
      _ = (x.length + c.length + 2) ^ (k + 2) := e.symm
  have h3 : (x.length + c.length + 2) ^ (k + 2) + (x.length + c.length + 2) ^ (k + 2) ≤
      (x.length + c.length + 2) ^ (k + 3) := by
    have e : (x.length + c.length + 2) ^ (k + 3) =
        (x.length + c.length + 2) ^ (k + 2) * (x.length + c.length + 2) := by
      have hk3 : k + 3 = (k + 2) + 1 := by omega
      rw [hk3, Nat.pow_succ]
    have hs : (x.length + c.length + 2) ^ (k + 2) + (x.length + c.length + 2) ^ (k + 2) =
        (x.length + c.length + 2) ^ (k + 2) * 2 := by omega
    rw [e, hs]
    exact Nat.mul_le_mul (Nat.le_refl _) hN2
  calc preparationFuel x c + (x.length + 2) ^ k
      ≤ (x.length + c.length + 2) ^ 2 + (x.length + c.length + 2) ^ k :=
        Nat.add_le_add hprep hxN
    _ ≤ (x.length + c.length + 2) ^ (k + 2) + (x.length + c.length + 2) ^ (k + 2) :=
        Nat.add_le_add h2 hk
    _ ≤ (x.length + c.length + 2) ^ (k + 3) := h3

/-- The explicit compiler obligation, discharged for the prototype classes:
every total decider with clock `(n + 2) ^ k` compiles to a verifier that is total
within `(n + m + 2) ^ (k + 3)` and preserves the answer for every certificate. -/
theorem deciderToVerifier : DeciderToVerifier := by
  intro m k htotal
  refine ⟨compile m, k + 3, ?_, ?_⟩
  · intro x c
    obtain ⟨b, hb⟩ := htotal x
    have hstep : runInput (compile m) (preparationFuel x c + (x.length + 2) ^ k)
        (pairInput x c) = some b := by
      rw [compile_correct m x c]
      exact hb
    exact ⟨b, runInput_le_of_halts (preparation_bound x c k) hstep⟩
  · intro x c
    obtain ⟨b, hb⟩ := htotal x
    have hstep : runInput (compile m) (preparationFuel x c + (x.length + 2) ^ k)
        (pairInput x c) = some b := by
      rw [compile_correct m x c]
      exact hb
    have hbig : runInput (compile m) ((x.length + c.length + 2) ^ (k + 3))
        (pairInput x c) = some b := runInput_le_of_halts (preparation_bound x c k) hstep
    rw [hbig, hb]

/-- Unconditional inclusion for the prototype classes. This says nothing about
standard P and NP, whose relation to these classes is not proved. -/
theorem P_subset_NP_prototype (L : List Bool → Prop) (h : InP L) : InNP L :=
  P_subset_NP_of_compiler deciderToVerifier h

end PvsNP.FiniteMachine.CompilerBound

/-! ## Axiom audit

These commands make the dependencies of the main results visible in the build
log. They must not list `sorryAx`; if a `sorry` is ever introduced, CI surfaces
it here. -/

#print axioms PvsNP.FiniteMachine.CompilerBound.deciderToVerifier
#print axioms PvsNP.FiniteMachine.CompilerBound.P_subset_NP_prototype
#print axioms PvsNP.FiniteMachine.CompilerBound.preparation_bound
#print axioms PvsNP.FiniteMachine.Preparation.compile_correct
#print axioms PvsNP.FiniteMachine.Preparation.prepare_general
