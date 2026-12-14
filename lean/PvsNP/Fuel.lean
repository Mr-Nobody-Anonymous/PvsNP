import PvsNP.TM

/-!
# PvsNP.Fuel — the elementary semantics that `P ⊆ NP` needs

Four structural facts about `TM.runFuel`, all by induction on the fuel:

1. `runFuel_step` — the one-step unfolding, as an equation (so it can be rewritten,
   which `rfl` cannot do under binders).
2. `runFuel_succ` — extending a halting run by one step keeps its final tape;
   after `next` returns `none` nothing ever changes.
3. `runFuel_mono` — hence a halting run stays halting, with the *same* final tape,
   under any larger fuel.
4. `runFuel_unique` — a machine has at most one halting tape: two halting runs at
   different fuels end at the same tape.  This is what lets `PolyTime`'s bound and
   `accepts`' existential run be compared.
5. `runFuel_agree` — **the simulation lemma.**  The head starts at cell `p` and moves
   one cell per step, so a run of length `j` reads only cells `< p + j`.  Tapes that
   agree below `p + j` therefore produce identical runs.

(5) is the content of `P ⊆ NP`: the certificate is placed *beyond* the verifier's
time bound, so the verifier's run never reaches it.
-/

namespace PvsNP
namespace TM

/-! ## Unfolding -/

/-- The one-step unfolding of `runFuel`, as a rewrite rule. -/
theorem runFuel_step (j : Nat) (tm : Machine) (s p : Nat) (tape : Nat → Bool) :
    runFuel (j + 1) tm s tape p =
      (match tm.next s (tape p) with
       | none => some tape
       | some (s', b) => runFuel j tm s' (fun i => if i = p then b else tape i) (p + 1)) :=
  rfl

/-! ## Halting is absorbing -/

/-- Extending a halting run by one step keeps its final tape. -/
theorem runFuel_succ : ∀ (m : Nat) (tm : Machine) (s : Nat) (tape : Nat → Bool)
    (p : Nat) (t' : Nat → Bool), runFuel m tm s tape p = some t' →
    runFuel (m + 1) tm s tape p = some t'
  | 0, _, _, _, _, _, h => by simp at h
  | m + 1, tm, s, tape, p, t', h => by
      rw [runFuel_step] at h ⊢
      cases hstep : tm.next s (tape p) with
      | none =>
          rw [hstep] at h ⊢
          exact h
      | some sb =>
          obtain ⟨s', b⟩ := sb
          rw [hstep] at h ⊢
          exact runFuel_succ m tm s' (fun i => if i = p then b else tape i) (p + 1) t' h

/-- **Halting is absorbing**: a halting run stays halting, with the same final tape,
under any larger number of steps. -/
theorem runFuel_mono {m : Nat} {tm : Machine} {s : Nat} {tape : Nat → Bool}
    {p : Nat} {t' : Nat → Bool} (h : runFuel m tm s tape p = some t') :
    ∀ j : Nat, runFuel (m + j) tm s tape p = some t'
  | 0 => by simpa using h
  | j + 1 => by
      have ih : runFuel (m + j) tm s tape p = some t' := runFuel_mono h j
      have hs : runFuel (m + j + 1) tm s tape p = some t' :=
        runFuel_succ (m + j) tm s tape p t' ih
      rwa [Nat.add_assoc] at hs

/-- **Halting runs are unique**: a machine that halts at fuel `a` and at fuel `b`
leaves the same tape. -/
theorem runFuel_unique {a b : Nat} {tm : Machine} {s p : Nat} {tape : Nat → Bool}
    {t u : Nat → Bool} (ha : runFuel a tm s tape p = some t)
    (hb : runFuel b tm s tape p = some u) : t = u := by
  rcases Nat.le_total a b with h | h
  · have hm := runFuel_mono ha (b - a)
    rw [Nat.add_sub_of_le h] at hm
    exact Option.some.inj (hm.symm.trans hb)
  · have hm := runFuel_mono hb (a - b)
    rw [Nat.add_sub_of_le h] at hm
    exact Option.some.inj (ha.symm.trans hm)

/-! ## Short runs read few cells -/

/-- **The simulation lemma.**  A run of length `j` starting at cell `p` reads only
cells `< p + j`; two tapes that agree there give the same run. -/
theorem runFuel_agree : ∀ (j : Nat) (tm : Machine) (s p : Nat)
    (tape tape' : Nat → Bool), (∀ i : Nat, i < p + j → tape i = tape' i) →
    runFuel j tm s tape p = runFuel j tm s tape' p
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, tm, s, p, tape, tape', hagree => by
      have hp : tape p = tape' p := hagree p (by omega)
      rw [runFuel_step, runFuel_step]
      simp only [hp]
      cases hstep : tm.next s (tape p) with
      | none => rfl
      | some sb =>
          obtain ⟨s', b⟩ := sb
          rw [hstep]
          exact runFuel_agree j tm s' (p + 1)
            (fun i => if i = p then b else tape i)
            (fun i => if i = p then b else tape' i)
            (fun i hi => by
              by_cases h : i = p
              · simp only [h, if_true]
              · simp only [h, if_false]
                exact hagree i (by omega))

end TM
end PvsNP
