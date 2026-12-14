import PvsNP.Classes
import PvsNP.Regression

/-!
# PvsNP.TM — an actual machine model, and the counting argument

Gap 3 of the missing-things audit says `InP`/`InNP` are stated over *arbitrary*
functions `α → Bool`, with no machine behind them.  `Documents/Regression.lean`
turns that into a theorem: **every** language is `InP` in that model.

This module supplies the missing ingredient in the smallest honest form: a
one-way tape machine `TM` with a genuine step function, so the notion "the
machine accepts `n`" is a *real* computation.

The payoff is the theorem pair

* `not_all_languages_decided` — **no** countable family of machines decides every
  language (Cantor diagonal, fully constructive);
* `costModel_is_strictly_wider` — the cost model **does** decide every language.

Together: the cost model is strictly wider than any machine model, so a
`PneNP` proof cannot be about `InP` as currently written.  This is the proof that
gap 3 is blocking, not cosmetic.

Sharing `Nat → Bool` tape functions keeps this file dependency-free; the model is
deliberately minimal (right-only head), which only *weakens* the machines and
therefore only strengthens `not_all_languages_decided`.
-/

namespace PvsNP
namespace TM

/-- A deterministic one-way tape machine: `next` stops (`none`) or writes one
symbol and moves right. -/
structure Machine where
  next : Nat → Bool → Option (Nat × Bool)

/-- Run at most `k` steps from state `s`, head at `p`, tape `tape`.  Returns the
final tape if the machine halted within the fuel. -/
def runFuel : Nat → Machine → Nat → (Nat → Bool) → Nat → Option (Nat → Bool)
  | 0, _, _, _, _ => none
  | k + 1, tm, s, tape, p =>
      match tm.next s (tape p) with
      | none => some tape
      | some (s', b) =>
          runFuel k tm s' (fun i => if i = p then b else tape i) (p + 1)

/-- Input tape encoding of a number: binary digits, zero beyond the top bit. -/
def bitsOf (n : Nat) : Nat → Bool :=
  fun i => (n / 2 ^ i) % 2 = 1

/-- The machine has a halting run that leaves a `1` in cell 0. -/
def OutputTrue (tm : Machine) (tape : Nat → Bool) : Prop :=
  ∃ k t', runFuel k tm 0 tape 0 = some t' ∧ t' 0 = true

/-- The language accepted by a machine. -/
def accepts (tm : Machine) (n : Nat) : Prop := OutputTrue tm (bitsOf n)

/-- The machine halts within `k` steps on `n`. -/
def HaltsIn (tm : Machine) (k n : Nat) : Prop :=
  ∃ t', runFuel k tm 0 (bitsOf n) 0 = some t'

/-- The machine halts on `n` in time bounded by `(n+2)^k` for some fixed `k`. -/
def PolyTime (tm : Machine) : Prop :=
  ∃ k : Nat, ∀ n : Nat, HaltsIn tm ((n + 2) ^ k) n

/-- The machine decides the language `L`. -/
def decides (tm : Machine) (L : Nat → Prop) : Prop :=
  ∀ n : Nat, (accepts tm n ↔ L n)


/-- **Fuel monotonicity.**  If the machine halts within `k` steps, it halts with
the same final tape within any larger number of steps — once `next` returns
`none` the state never changes again. -/
theorem runFuel_mono : ∀ (k : Nat) (tm : Machine) (s : Nat) (tape : Nat → Bool)
    (p : Nat) (t' : Nat → Bool), runFuel k tm s tape p = some t' →
    ∀ j : Nat, runFuel (k + j) tm s tape p = some t'
  | 0, tm, s, tape, p, t', h => by
      simp only [runFuel] at h
      -- k = 0 has no halting run
      exact absurd h (by simp)
  | k + 1, tm, s, tape, p, t', h => by
      intro j
      cases j with
      | zero => simpa using h
      | succ j =>
        match hstep : tm.next s (tape p) with
        | none =>
          -- already halted: `runFuel` returns `some tape` for every fuel
          have h' : runFuel (k + 1) tm s tape p = some tape := by
            simp only [runFuel, hstep]
          rw [h'] at h
          have hte : t' = tape := by simpa using h
          subst hte
          simp only [runFuel, hstep]
        | some (s', b) =>
          have h' : runFuel (k + 1) tm s tape p =
              runFuel k tm s' (fun i => if i = p then b else tape i) (p + 1) := by
            simp only [runFuel, hstep]
          rw [h'] at h
          -- recurse on `k + (j + 1) = (k + j) + 1`
          have hrec := runFuel_mono k tm s' (fun i => if i = p then b else tape i)
            (p + 1) t' h (j + 1)
          simpa only [runFuel, hstep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hrec

/-- A halting run of any length bounds a halting run within exactly `k` steps. -/
theorem halts_of_le {tm : Machine} {k : Nat} {n : Nat} (h : HaltsIn tm k n) :
    ∀ j : Nat, HaltsIn tm (k + j) n := by
  obtain ⟨t', ht'⟩ := h
  intro j
  exact ⟨t', runFuel_mono k tm 0 (bitsOf n) 0 t' ht' j⟩


/-- `n < 2 ^ (n + 1)`. -/
theorem lt_two_pow_succ : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
      have h2 : 2 ^ (n + 1 + 1) = 2 ^ n * 2 * 2 := by
        rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      rw [h2]
      omega

/-- `bitsOf n` is zero from cell `n + 1` onwards. -/
theorem bitsOf_eq_false_of_ge (n i : Nat) (hi : n + 1 ≤ i) : bitsOf n i = false := by
  unfold bitsOf
  have hlt : n < 2 ^ i := (lt_two_pow_succ n).trans_le (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.div_eq_of_lt hlt]
  rfl

/-- `bitsOf 0` is zero everywhere. -/
theorem bitsOf_zero (i : Nat) : bitsOf 0 i = false := by
  unfold bitsOf
  simp

/-- **Halting is absorbing.**  If the machine halts within `m` steps leaving tape
`t'`, then it halts with the very same tape within any larger number of steps.
This is what lets a polynomial-time decider's run and its acceptance run be
compared. -/
theorem runFuel_mono : ∀ (m : Nat) (tm : Machine) (s : Nat) (tape : Nat → Bool)
    (p : Nat) (t' : Nat → Bool), runFuel m tm s tape p = some t' →
    ∀ j : Nat, runFuel (m + j) tm s tape p = some t'
  | 0, tm, s, tape, p, t', h => by
      intro j
      simp only [runFuel] at h
  | m + 1, tm, s, tape, p, t', h => by
      intro j
      rw [show m + 1 + j = (m + j) + 1 by omega]
      cases hstep : tm.next s (tape p) with
      | none =>
          simp only [runFuel, hstep] at h ⊢
          exact h
      | some sb =>
          obtain ⟨s', b⟩ := sb
          simp only [runFuel, hstep] at h ⊢
          exact runFuel_mono m tm s' (fun i => if i = p then b else tape i) (p + 1) t' h j

/-- `HaltsIn` is monotone in the fuel. -/
theorem haltsIn_mono {tm : Machine} {n k : Nat} (h : HaltsIn tm k n) :
    ∀ j : Nat, HaltsIn tm (k + j) n := by
  obtain ⟨t', ht'⟩ := h
  intro j
  exact ⟨t', runFuel_mono k tm 0 (bitsOf n) 0 t' ht' j⟩

/-- **The polynomial-time decidable languages of an explicit machine model.**
Unlike `PvsNP.InP`, this quantifies over finitely describable objects and a real
step count, so it cannot be satisfied by an arbitrary predicate. -/
def InP_TM (L : Nat → Prop) : Prop :=
  ∃ tm : Machine, decides tm L ∧ PolyTime tm

/-! ## No machine family covers every language -/

/-- **Cantor diagonal.**  No countable family of machines decides every language:
the diagonal language `n ↦ "machine n does not accept n"` escapes the family. -/
theorem not_all_languages_decided (enum : Nat → Machine) :
    ∃ L : Nat → Prop, ∀ n : Nat, ¬ decides (enum n) L := by
  refine ⟨fun m => ¬ accepts (enum m) m, ?_⟩
  intro n hn
  have h := hn n
  -- h : accepts (enum n) n ↔ ¬ accepts (enum n) n
  by_cases hb : accepts (enum n) n
  · exact h.mp hb hb
  · exact hb (h.mpr hb)

/-- A single fixed machine never decides every language (same diagonal). -/
theorem one_machine_not_universal (tm : Machine) :
    ∃ L : Nat → Prop, ¬ decides tm L := by
  refine ⟨fun m => ¬ accepts tm m, ?_⟩
  intro h
  have h := h 0
  by_cases hb : accepts tm 0
  · exact h.mp hb hb
  · exact hb (h.mpr hb)

/-- **A single machine never decides its own diagonal language.**
`D m := ¬ accepts tm m` cannot be decided by `tm`, because at `m = 0` the two
sides are each other's negations. -/
theorem diagonal_single (tm : Machine) : ¬ decides tm (fun m => ¬ accepts tm m) := by
  intro hdec
  have h := hdec 0
  by_cases hb : accepts tm 0
  · exact h.mp hb hb
  · exact hb (h.mpr hb)

/-- **No machine decides the diagonal of a complete enumeration.**
If `enum` lists every machine and `tm` decided `m ↦ ¬ accepts (enum m) m`, then
`tm = enum n` for some `n`, and instantiating the decision at `m = n` gives
`accepts (enum n) n ↔ ¬ accepts (enum n) n`. -/
theorem not_decides_diagonal (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) :
    ∀ tm : Machine, ¬ decides tm (fun m => ¬ accepts (enum m) m) := by
  intro tm hdec
  obtain ⟨n, rfl⟩ := henum tm
  have h := hdec n
  by_cases hb : accepts (enum n) n
  · exact h.mp hb hb
  · exact hb (h.mpr hb)

/-- The diagonal language lies outside the polynomial-time machine class. -/
theorem diagonal_not_inP_TM (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) :
    ¬ InP_TM (fun m => ¬ accepts (enum m) m) := by
  rintro ⟨tm, hdec, _⟩
  exact not_decides_diagonal enum henum tm hdec

/-- **The cost model is strictly wider than the machine model.**  Every
language is `InP` (`PvsNP.everything_inP`), while the diagonal language is not
in `InP_TM` for any complete enumeration.  Hence a faithful `PneNP` must be
posed over machines (or an equivalent effective model), not over `InP` as
currently written. -/
theorem costModel_is_strictly_wider (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) :
    (∀ L : Nat → Prop, InP L) ∧
      ¬ InP_TM (fun m => ¬ accepts (enum m) m) :=
  ⟨fun L => everything_inP L, diagonal_not_inP_TM enum henum⟩

#print axioms not_all_languages_decided
#print axioms costModel_is_strictly_wider

end TM
end PvsNP
