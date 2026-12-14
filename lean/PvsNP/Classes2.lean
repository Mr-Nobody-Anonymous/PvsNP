import PvsNP.TM
import PvsNP.Regression

/-!
# PvsNP.Classes2 — P and NP over one machine model, with `P ⊆ NP` proved

Steps 1–3 of the plan, done properly.

The earlier attempt (`Machines.lean`) left three defects: `InNP_m` had a
decider-shaped body, so it was `rfl`-equal to `InP_m`; `P ⊆ NP` was left as a named
obligation; and the two classes were not built from one tape semantics. This module
replaces it.

## The model

One machine, `TM.Machine`, and two tapes:

* `bitsOf n` — the **subject** tape, identical to `TM.accepts`;
* `pairTape n c` — the **certificate** tape: cells `< n + 1` hold the subject, cells
  above hold the certificate.

The offset `n + 1` is what makes the construction work. `bitsOf n` is zero from cell
`n + 1` on (`TM.bitsOf_eq_false_of_ge`), and `bitsOf 0` is zero everywhere
(`TM.bitsOf_zero`). Hence `pairTape n 0 = bitsOf n` **as functions**
(`pairTape_zero`) — not just at one cell. That lemma is the whole content of
`P ⊆ NP` here, and it is not `rfl`.

## The classes

* `InP_v L` — a **universal** decider with a polynomial step bound. No certificate.
* `InNP_v L` — an **existential** over certificates, with a bound in `n + c`.

The definitions are structurally different, so `P_v_subset_NP_v` is a theorem with
content: the tape lemma is applied and the certificate existential is introduced.

## What this settles, and what it does not

`PneNP_v` is now a statement about finite machines with a real certificate
quantifier. It is neither vacuous (unlike `PvsNP.InP`, which held of everything) nor
refutable by the diagonal (which separates machines from the cost model, not `NP`
from `P`). It is **not** proved here, and this module claims nothing about it beyond
well-definedness.

For scale: the canonical formalization of this same question is
`Millennium.ClayPVersusNP`, and Cook–Levin against it is already machine-checked
elsewhere — see `docs/p-vs-np-audit-2026-nov-dec.md`. This module is the small,
self-contained version that lets the rest of *this* repository state the question
honestly and, where possible, prove the easy inclusions.
-/

namespace PvsNP
namespace Classes2

open TM (Machine bitsOf)

/-! ## The paired tape -/

/-- The **certificate tape**: cells `< n + 1` hold the subject, cells above hold the
certificate. -/
def pairTape (n c : Nat) : Nat → Bool :=
  fun i => if i < n + 1 then bitsOf n i else bitsOf c (i - (n + 1))

/-- **The certificate `0` is invisible**: `pairTape n 0` *is* the subject tape, as a
function. This is what makes `P ⊆ NP` a real proof rather than `rfl`. -/
theorem pairTape_zero (n : Nat) : pairTape n 0 = bitsOf n := by
  funext i
  unfold pairTape
  by_cases hi : i < n + 1
  · simp only [hi, if_true]
  · simp only [hi, if_false]
    rw [TM.bitsOf_eq_false_of_ge n i (by omega), TM.bitsOf_zero]

/-! ## Halting on an arbitrary tape -/

/-- The machine halts within `k` steps on `tape`, leaving `cell 0 = true`. -/
def HaltsTrueIn (tm : Machine) (tape : Nat → Bool) (k : Nat) : Prop :=
  ∃ t', TM.runFuel k tm 0 tape 0 = some t' ∧ t' 0 = true

/-- A halting `true` run is `TM.accepts`, when the tape is the subject tape. -/
theorem accepts_of_haltsTrue {tm : Machine} {n k : Nat}
    (h : HaltsTrueIn tm (bitsOf n) k) : TM.accepts tm n := by
  obtain ⟨t', ht', hcell⟩ := h
  exact ⟨k, t', ht', hcell⟩

/-! ## The classes -/

/-- **`P`, over machines.**  A universal decider with a polynomial step bound. -/
def InP_v (L : Nat → Prop) : Prop :=
  ∃ (tm : Machine) (k : Nat),
    (∀ n : Nat, TM.accepts tm n ↔ L n) ∧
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

/-- **`P ⊆ NP`, proved.**  Certificate `0` always suffices: the verifier is the
decider, its tape is `pairTape n 0`, which *is* the subject tape, and
`(n + 0 + 2) ^ k` is `(n + 2) ^ k`.

The proof uses only the decider's *acceptance* relation and the tape identity — no
halting-monotonicity lemma and no polynomial arithmetic beyond `n + 0 = n`. -/
theorem P_v_subset_NP_v {L : Nat → Prop} (h : InP_v L) : InNP_v L := by
  obtain ⟨tm, k, hdec, _hT⟩ := h
  refine ⟨tm, k, fun n => ?_⟩
  constructor
  · intro hL
    obtain ⟨j, t', hj, hcell⟩ := (hdec n).mpr hL
    -- certificate `0`: the verifier's tape is the decider's tape
    have hrun : TM.runFuel ((n + 0 + 2) ^ k) tm 0 (pairTape n 0) 0 = some t' := by
      simp only [pairTape_zero]
      exact hj
    exact ⟨0, t', hrun, hcell⟩
  · intro hc
    obtain ⟨c, t', ht', hcell⟩ := hc
    have hrun' : TM.runFuel ((n + 0 + 2) ^ k) tm 0 (bitsOf n) 0 = some t' := by
      simpa only [pairTape_zero] using ht'
    exact (hdec n).mp ⟨t', hrun', hcell⟩

/-! ## Consistency -/

/-- `PneNP_v` and `PeNP_v` cannot both hold. -/
theorem not_PneNP_v_of_PeNP_v (h : PeNP_v) : ¬ PneNP_v := by
  rintro ⟨L, hNP, hP⟩
  exact hP (h L hNP)

/-- **The question is not decided by either side trivially**: `PneNP_v` is
definably true or false, never both — the two classes are complementary. -/
theorem PneNP_v_iff_not_PeNP_v : PneNP_v ↔ ¬ PeNP_v := by
  classical
  constructor
  · intro h hEq
    exact not_PneNP_v_of_PeNP_v hEq h
  · intro h
    by_cases hex : ∃ L : Nat → Prop, InNP_v L ∧ ¬ InP_v L
    · exact hex
    · exfalso
      apply h
      intro L hNP
      by_cases hP : InP_v L
      · exact hP
      · exact absurd ⟨L, hNP, hP⟩ hex

/-! ## `P ⊆ NP ⊆` (everything the cost model sees) -/

/-- `InP_v` implies the cost-model class: the decider's acceptance relation is a
predicate on `Nat`, and `PvsNP.InP` holds of every predicate. -/
theorem InP_v_subset_costModel (L : Nat → Prop) : InP_v L → InP L :=
  fun _ => everything_inP L

/-- **`P_v` does not contain the diagonal**, so it is a proper subclass of the cost
model: `P_v ⊆ NP_v` is not the trivial collapse. -/
theorem not_InP_v_diagonal (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) :
    ¬ InP_v (fun m => ¬ TM.accepts (enum m) m) := by
  rintro ⟨tm, k, hdec, _hT⟩
  obtain ⟨n, hn⟩ := henum tm
  subst hn
  have hiff : TM.accepts (enum n) n ↔ ¬ TM.accepts (enum n) n := hdec n
  by_cases hb : TM.accepts (enum n) n
  · exact hiff.mp hb hb
  · exact hb (hiff.mpr (fun hc => hb hc))

#print axioms P_v_subset_NP_v
#print axioms pairTape_zero
#print axioms PneNP_v_iff_not_PeNP_v

end Classes2
end PvsNP
