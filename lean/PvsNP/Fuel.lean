import PvsNP.TM

/-!
# PvsNP.Fuel — the elementary semantics that `P ⊆ NP` needs

* `runFuel_succ_eq` — the one-step unfolding as an *equation* (an equation can be
  rewritten; `rfl` cannot rewrite under a `match` scrutinee).
* `AgreeUpTo K tape tape'` — the two tapes are identical below cell `K`.
* `runFuel_agree_answer` — **the simulation lemma.**  The head starts at cell `p` and
  moves one cell per step, so a run of `j` steps reads only cells `< p + j`.  Hence
  two tapes agreeing up to `K ≥ p + j` (with `0 < K`) give the *same answer*: the run
  halts with `cell 0 = true` on one tape iff it does on the other.
* `runFuel_halting_succ`, `runFuel_halting_mono`, `runFuel_unique` — halting is
  absorbing: once `next` returns `none` nothing changes, so a halting run stays
  halting with the same final tape under any larger fuel, and a machine has at most
  one halting tape.

`runFuel_agree_answer` is the content of `P ⊆ NP`: the certificate sits *beyond* the
verifier's time bound, so the verifier's run never reaches it.
-/

namespace PvsNP
namespace TM

/-! ## Unfolding -/

/-- The one-step unfolding of `runFuel`, as an equation. -/
theorem runFuel_succ_eq (j : Nat) (tm : Machine) (s p : Nat) (tape : Nat → Bool) :
    runFuel (j + 1) tm s tape p =
      (match tm.next s (tape p) with
       | none => some tape
       | some (s', b) => runFuel j tm s' (fun i => if i = p then b else tape i) (p + 1)) :=
  rfl

/-! ## Two arithmetic facts (core Lean only — no Mathlib here) -/

/-- A positive base has positive powers. -/
theorem powPos (a k : Nat) (h : 0 < a) : 0 < a ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih h

/-- `0 + a ≤ a`, so the simulation lemma's `p + j ≤ K` can be supplied at `p = 0`. -/
theorem zeroAddLe (a : Nat) : 0 + a ≤ a := Nat.le_of_eq (Nat.zero_add a)

/-! ## Tape agreement -/

/-- Two tapes agree up to cell `K`. -/
def AgreeUpTo (K : Nat) (tape tape' : Nat → Bool) : Prop :=
  ∀ i : Nat, i < K → tape i = tape' i

/-- **Stamping.**  Writing the same symbol at the same cell keeps agreement. -/
theorem agreeUpTo_of_step {K p : Nat} {t1 t2 : Nat → Bool} {b : Bool}
    (h : AgreeUpTo K t1 t2) :
    AgreeUpTo K (fun i => if i = p then b else t1 i)
                 (fun i => if i = p then b else t2 i) := by
  intro i hi
  simp only [AgreeUpTo] at h ⊢
  by_cases hb : i = p
  · subst hb
    simp only [ite_true]
  · simp only [hb, ite_false]
    exact h i hi

/-! ## The simulation lemma -/

/-- **A run of `j` steps from cell `p` never reads a cell `≥ p + j`.**  Two tapes
agreeing up to `K ≥ p + j` (with `0 < K`) give the same answer. -/
theorem runFuel_agree_answer : ∀ (j : Nat) (tm : Machine) (s p K : Nat)
    (tape tape' : Nat → Bool), 0 < K → p + j ≤ K → AgreeUpTo K tape tape' →
      ((∃ u, runFuel j tm s tape p = some u ∧ u 0 = true) ↔
       (∃ v, runFuel j tm s tape' p = some v ∧ v 0 = true))
  | 0, _, _, _, _, _, _, _, _, _ => by
      constructor
      · rintro ⟨u, hu, _⟩
        simp only [runFuel] at hu
        nomatch hu
      · rintro ⟨v, hv, _⟩
        simp only [runFuel] at hv
        nomatch hv
  | j + 1, tm, s, p, K, tape, tape', h0, hle, h => by
      have hp_lt : p < K := Nat.lt_of_lt_of_le (by omega) hle
      have hp : tape p = tape' p := h p hp_lt
      have hnext : tm.next s (tape' p) = tm.next s (tape p) := by rw [hp]
      rw [runFuel_succ_eq j tm s p tape, runFuel_succ_eq j tm s p tape', hnext]
      cases hstep : tm.next s (tape p) with
      | none =>
          constructor
          · rintro ⟨u, h1, hu⟩
            injection h1 with h1'
            subst h1'
            exact ⟨tape', rfl, (h 0 h0).symm.trans hu⟩
          · rintro ⟨v, h1, hv⟩
            injection h1 with h1'
            subst h1'
            exact ⟨tape, rfl, (h 0 h0).trans hv⟩
      | some sb =>
          obtain ⟨s', b⟩ := sb
          exact runFuel_agree_answer j tm s' (p + 1) K _ _ h0 (by omega)
            (agreeUpTo_of_step (p := p) (b := b) h)

/-! ## Halting is absorbing -/

/-- Extending a halting run by one step keeps its final tape. -/
theorem runFuel_halting_succ : ∀ (m : Nat) (tm : Machine) (s : Nat) (tape : Nat → Bool)
    (p : Nat) (t' : Nat → Bool), runFuel m tm s tape p = some t' →
    runFuel (m + 1) tm s tape p = some t'
  | 0, _, _, _, _, _, h => by cases h
  | m + 1, tm, s, tape, p, t', h => by
      cases hstep : tm.next s (tape p) with
      | none =>
          simp only [runFuel, hstep] at h ⊢
          exact h
      | some sb =>
          obtain ⟨s', b⟩ := sb
          simp only [runFuel, hstep] at h ⊢
          exact runFuel_halting_succ m tm s' (fun i => if i = p then b else tape i)
            (p + 1) t' h

/-- **Halting is absorbing**: a halting run stays halting, with the same final tape,
under any larger fuel. -/
theorem runFuel_halting_mono {m : Nat} {tm : Machine} {s : Nat} {tape : Nat → Bool}
    {p : Nat} {t' : Nat → Bool} (h : runFuel m tm s tape p = some t') :
    ∀ j : Nat, runFuel (m + j) tm s tape p = some t'
  | 0 => by simpa using h
  | j + 1 => by
      have ih : runFuel (m + j) tm s tape p = some t' := runFuel_halting_mono h j
      have hs : runFuel (m + j + 1) tm s tape p = some t' :=
        runFuel_halting_succ (m + j) tm s tape p t' ih
      rwa [Nat.add_assoc] at hs

/-- **Halting runs are unique**: two halting runs from the same configuration leave
the same tape. -/
theorem runFuel_unique {a b : Nat} {tm : Machine} {s p : Nat} {tape : Nat → Bool}
    {t u : Nat → Bool} (ha : runFuel a tm s tape p = some t)
    (hb : runFuel b tm s tape p = some u) : t = u := by
  rcases Nat.le_total a b with h | h
  · have hm := runFuel_halting_mono ha (b - a)
    rw [Nat.add_sub_of_le h] at hm
    exact Option.some.inj (hm.symm.trans hb)
  · have hm := runFuel_halting_mono hb (a - b)
    rw [Nat.add_sub_of_le h] at hm
    exact Option.some.inj (ha.symm.trans hm)

/-- The named obligation in `TM.lean` is discharged: halting is absorbing. -/
theorem haltingAbsorbs_holds : HaltingAbsorbs :=
  fun _m _tm _s _tape _p _t' h j => runFuel_halting_mono h j

end TM
end PvsNP
