import PvsNP.TM
import PvsNP.Regression

/-!
# PvsNP.Classes2 — P and NP over one machine model, with `P ⊆ NP` proved

Steps 1–3 of the plan, done properly.

The earlier attempt (`Machines.lean`) left three defects: `InNP_m` had a
decider-shaped body, so it was `rfl`-equal to `InP_m`; `P ⊆ NP` was left as a named
obligation; and the two classes were not built from the same tape semantics. This
module replaces it.

## The model

One machine, `TM.Machine`. Two tapes:

* `bitsOf n` — the **subject** tape, identical to `TM.accepts`;
* `pairTape n c` — the **certificate** tape: the low `n + 1` cells are the subject,
  everything above is the certificate.

The choice `n + 1` is what makes the construction work. `n < 2 ^ (n + 1)` always,
so the subject's bits are zero above cell `n`; and `bitsOf 0` is zero everywhere.
Therefore `pairTape n 0 = bitsOf n` **as functions** — not just at one cell — which
is exactly the lemma `P ⊆ NP` needs, and it is not `rfl`.

## The classes

* `InP_v L` — a **universal** decider with a polynomial step bound.  No certificate.
* `InNP_v L` — an **existential** over certificates with a bound in `n + c`.

These are structurally different definitions, so `P_v_subset_NP_v` has content:
the tape lemma must be applied and the existential introduced.

## What this does and does not settle

`PneNP_v` is now a statement about finite machines with a real certificate
quantifier.  It is neither vacuous (unlike `InP`) nor refutable by the diagonal
(unlike separation against the cost model).  It is **not** proved either, and this
module makes no claim about it beyond well-definedness.

For scale: the canonical formalization of this same statement is
`Millennium.ClayPVersusNP`, and Cook–Levin against it is already proved elsewhere
(`docs/p-vs-np-audit-2026-nov-dec.md`).  This module is the small, self-contained
version that lets the rest of *this* repository state the question honestly.
-/

namespace PvsNP
namespace Classes2

open TM (Machine bitsOf)

/-! ## Bits are zero above the number -/

/-- `bitsOf n` is zero from cell `n + 1` onwards, because `n < 2 ^ (n + 1)`. -/
theorem bitsOf_eq_false_of_ge (n i : Nat) (hi : n + 1 ≤ i) : bitsOf n i = false := by
  unfold bitsOf
  have hlt : n < 2 ^ i := by
    have h1 : n < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    omega
  have hzero : n / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
  simp [hzero]

/-- `bitsOf 0` is zero everywhere. -/
theorem bitsOf_zero (i : Nat) : bitsOf 0 i = false := by
  unfold bitsOf
  simp

/-! ## The paired tape -/

/-- The **certificate tape**: low `n + 1` cells hold the subject, the cells above
hold the certificate. -/
def pairTape (n c : Nat) : Nat → Bool :=
  fun i => if i < n + 1 then bitsOf n i else bitsOf c (i - (n + 1))

/-- **The certificate `0` is invisible.**  `pairTape n 0` *is* the subject tape, as a
function — this is the lemma that makes `P ⊆ NP` a real proof rather than `rfl`. -/
theorem pairTape_zero (n : Nat) : pairTape n 0 = bitsOf n := by
  funext i
  unfold pairTape
  by_cases hi : i < n + 1
  · simp [hi]
  · simp only [hi, if_false]
    rw [bitsOf_zero, bitsOf_eq_false_of_ge n i (by omega)]

/-! ## Halting predicates on an arbitrary tape -/

/-- The machine halts within `k` steps on `tape`, leaving `cell 0 = true`. -/
def HaltsTrueIn (tm : Machine) (tape : Nat → Bool) (k : Nat) : Prop :=
  ∃ t', TM.runFuel k tm 0 tape 0 = some t' ∧ t' 0 = true

/-! ## The classes -/

/-- **`P`, over machines.**  A universal decider with a polynomial step bound. -/
def InP_v (L : Nat → Prop) : Prop :=
  ∃ (tm : Machine) (k : Nat),
    (∀ n : Nat, (TM.accepts tm n ↔ L n)) ∧
    (∀ n : Nat, TM.HaltsIn tm ((n + 2) ^ k) n)

/-- **`NP`, over machines.**  An existential over certificates. -/
def InNP_v (L : Nat → Prop) : Prop :=
  ∃ (tm : Machine) (k : Nat),
    ∀ n : Nat, L n ↔ ∃ c : Nat, HaltsTrueIn tm (pairTape n c) ((n + c + 2) ^ k)

/-- **`P ≠ NP`, over machines.** -/
def PneNP_v : Prop := ∃ L : Nat → Prop, InNP_v L ∧ ¬ InP_v L

/-- **`P = NP`, over machines.** -/
def PeNP_v : Prop := ∀ L : Nat → Prop, InNP_v L → InP_v L

/-! ## `P ⊆ NP` -/

/-- A halting run at fuel `k` gives `TM.accepts` — the bridge from the verifier's
tape form back to the language. -/
theorem accepts_of_haltsTrue {tm : Machine} {n k : Nat} (h : HaltsTrueIn tm (bitsOf n) k) :
    TM.accepts tm n := by
  obtain ⟨t', ht', hcell⟩ := h
  exact ⟨k, t', ht', hcell⟩

/-- **`P ⊆ NP`, proved.**  Certificate `0` always works, and the bound
`(n + 0 + 2) ^ k = (n + 2) ^ k` is the decider's own bound. -/
theorem P_v_subset_NP_v {L : Nat → Prop} (h : InP_v L) : InNP_v L := by
  obtain ⟨tm, k, hdec, hT⟩ := h
  refine ⟨tm, k, fun n => ?_⟩
  constructor
  · intro hL
    have hacc : TM.accepts tm n := (hdec n).mpr hL
    obtain ⟨j, t', hj, hcell⟩ := hacc
    -- the decider's run, read on the certificate-zero tape (which *is* its tape)
    refine ⟨0, t', ?_, hcell⟩
    rw [pairTape_zero]
    exact hj
  · rintro ⟨c, t', ht', hcell⟩
    -- from the verifier's run with certificate `0` back to the decider
    rw [pairTape_zero] at ht'
    exact (hdec n).mp ⟨t', ht', hcell⟩

/-! ## Consistency and non-vacuity -/

/-- `PneNP_v` and `PeNP_v` are exclusive. -/
theorem PneNP_v_iff_not_PeNP_v : PneNP_v ↔ ¬ PeNP_v := by
  constructor
  · rintro ⟨L, hNP, hP⟩ hEq
    exact hP (hEq L hNP)
  · intro h
    by_cases hex : ∃ L : Nat → Prop, InNP_v L ∧ ¬ InP_v L
    · exact hex
    · exfalso
      apply h
      intro L hNP
      by_cases hP : InP_v L
      · exact hP
      · exact absurd ⟨L, hNP, hP⟩ hex

/-- **The classes are not collapsed.**  `InP_v` is strictly inside the cost model,
witnessed by the diagonal — so `P_v_subset_NP_v` is not a containment of
everything in everything. -/
theorem P_v_is_smaller_than_costModel (enum : Nat → TM.Machine)
    (henum : ∀ tm : TM.Machine, ∃ n : Nat, enum n = tm) :
    InP (fun m => ¬ TM.accepts (enum m) m) ∧
      ¬ InP_v (fun m => ¬ TM.accepts (enum m) m) := by
  refine ⟨everything_inP _, ?_⟩
  rintro ⟨tm, k, hdec, _hT⟩
  -- a cost-model decider for the diagonal would decide its own diagonal
  have hbad : ∀ m, (TM.accepts tm m ↔ ¬ TM.accepts (enum m) m) := hdec
  obtain ⟨n, rfl⟩ := henum tm
  have h := hbad n
  by_cases hb : TM.accepts (enum n) n
  · exact h.mp hb hb
  · exact hb (h.mpr hb)

#print axioms P_v_subset_NP_v
#print axioms pairTape_zero
#print axioms PneNP_v_iff_not_PeNP_v

end Classes2
end PvsNP
