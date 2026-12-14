import PvsNP.TM

/-!
# PvsNP.Fuel — the elementary semantics that `P ⊆ NP` needs

Two structural facts about `TM.runFuel`, by induction on the fuel:

* `runFuel_agree` — **the simulation lemma.**  The head starts at cell `p` and moves
  one cell per step, so a run of length `j` reads only cells `< p + j`.  Tapes that
  agree below `p + j` therefore produce identical runs.
* `runFuel_halting_succ` / `runFuel_halting_mono` — halting is absorbing: once
  `next` returns `none` nothing changes, so a halting run stays halting with the same
  final tape under any larger fuel.

`runFuel_agree` is the content of `P ⊆ NP`: the certificate sits beyond the
verifier's time bound, so the verifier's run never reaches it.

The proofs use only `simp only` / `refine` / definitional unfolding.  They never
`rw` a hypothesis whose left-hand side sits under a `match` scrutinee, which Lean
4.36 will not do (see `docs/p-vs-np-model-fix.md`, "proof idioms").
-/

namespace PvsNP
namespace TM

/-! ## Tape agreement -/

/-- Two tapes agree up to cell `k`. -/
def AgreeUpTo (k : Nat) (tape tape' : Nat → Bool) : Prop :=
  ∀ i : Nat, i < k → tape i = tape' i

/-- **Tape stamping.**  The cell written at this step is the only one that changed;
every other cell still agrees. -/
theorem agreeUpTo_of_step {p : Nat} {t1 t2 : Nat → Bool} {b : Bool}
    (h : AgreeUpTo (p + 2) t1 t2) :
    AgreeUpTo (p + 2) (fun i => if i = p then b else t1 i)
                     (fun i => if i = p then b else t2 i) := by
  intro i hi
  by_cases hb : i = p
  · subst hb
    simp only [if_true]
  · simp only [hb, if_false]
    exact h i hi

/-! ## The simulation lemma -/

/-- **A run of length `j` from cell `p` reads only cells `< p + j`.**  Tapes that
agree below `p + j` produce identical runs. -/
theorem runFuel_agree : ∀ (j : Nat) (tm : Machine) (s p : Nat)
    (tape tape' : Nat → Bool), AgreeUpTo (p + j) tape tape' →
    runFuel j tm s tape p = runFuel j tm s tape' p
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, tm, s, p, tape, tape', h => by
      have hp : tape p = tape' p := h p (by omega)
      have hstep : tm.next s (tape' p) = tm.next s (tape p) := by rw [hp]
      simp only [runFuel]
      cases hstep2 : tm.next s (tape p) with
      | none => simp only [hstep2, hstep]
      | some sb =>
          obtain ⟨s', b⟩ := sb
          simp only [hstep2, hstep]
          -- after the step the head is at `p + 1`, and the tapes agree up to `p + 2`
          exact runFuel_agree j tm s' (p + 1)
            (fun i => if i = p then b else tape i)
            (fun i => if i = p then b else tape' i)
            (agreeUpTo_of_step (b := b) (fun k hk => h k (by omega)))

/-! ## Halting is absorbing -/

/-- Extending a halting run by one step keeps its final tape. -/
theorem runFuel_halting_succ : ∀ (m : Nat) (tm : Machine) (s : Nat) (tape : Nat → Bool)
    (p : Nat) (t' : Nat → Bool), runFuel m tm s tape p = some t' →
    runFuel (m + 1) tm s tape p = some t'
  | 0, _, _, _, _, _, h => by simp at h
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
under any larger number of steps. -/
theorem runFuel_halting_mono {m : Nat} {tm : Machine} {s : Nat} {tape : Nat → Bool}
    {p : Nat} {t' : Nat → Bool} (h : runFuel m tm s tape p = some t') :
    ∀ j : Nat, runFuel (m + j) tm s tape p = some t'
  | 0 => by simpa using h
  | j + 1 => by
      have ih : runFuel (m + j) tm s tape p = some t' := runFuel_halting_mono h j
      have hs : runFuel (m + j + 1) tm s tape p = some t' :=
        runFuel_halting_succ (m + j) tm s tape p t' ih
      rwa [Nat.add_assoc] at hs

/-- **Halting runs are unique**: two halting runs from the same configuration end at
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

end TM
end PvsNP
