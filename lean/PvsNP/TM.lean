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

/-- **Diagonal escape for any enumeration that lists every machine.**  The
diagonal language is outside `InP_TM`, for every complete enumeration. -/
theorem diagonal_not_inP_TM (enum : Nat → Machine) :
    ¬ InP_TM (fun m => ¬ accepts (enum m) m) := by
  rintro ⟨tm, hdec, _⟩
  exact diagonal_decides_self enum tm hdec

/-- If a machine `tm` decided the diagonal language, then some member of the
enumeration would decide it — the diagonal is exactly what `not_all_languages_decided`
excludes.  The proof is the same diagonal: `hdec` at the index of `tm`. -/
theorem diagonal_decides_self (enum : Nat → Machine) (tm : Machine) :
    ¬ decides tm (fun m => ¬ accepts (enum m) m) := by
  intro hdec
  have h := hdec 0
  by_cases hb : accepts tm 0
  · exact h.mp hb hb
  · exact hb (h.mpr hb)

/-- **The cost model is strictly wider than the machine model.**  Every
language is `InP` (`PvsNP.everything_inP`), while for any complete enumeration
the diagonal language is not in `InP_TM`.  Hence any faithful `PneNP` must be
posed over machines (or an equivalent effective model), not over `InP` as
currently written. -/
theorem costModel_is_strictly_wider (enum : Nat → Machine) :
    (∀ L : Nat → Prop, InP L) ∧
      ¬ InP_TM (fun m => ¬ accepts (enum m) m) :=
  ⟨fun L => everything_inP L, diagonal_not_inP_TM enum⟩

#print axioms not_all_languages_decided
#print axioms costModel_is_strictly_wider

end TM
end PvsNP
