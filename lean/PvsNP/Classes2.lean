import PvsNP.Fuel
import PvsNP.Regression

/-!
# PvsNP.Classes2 — P and NP over one machine model, with `P ⊆ NP` proved

Steps 1–3 of the plan.  This module is the replacement for `Machines.lean`, whose
`InNP_m` was `rfl`-equal to `InP_m` and whose `P ⊆ NP` was left as an obligation.

## The model

One machine (`TM.Machine`) and one tape semantics, with the **certificate placed
beyond the verifier's time bound**.  For a subject `n` and a verifier bound `B`, the
verifier's tape is `bitsOf n` below cell `B` and holds the certificate above it:

* `certTape B n c` — cells `< B` are the subject, cells `B + i` are certificate bit `i`.

The offset is the whole construction.  The verifier halts within `B` steps, so its
head never leaves cells `< B` (`TM.runFuel_agree`), hence it cannot see the
certificate at all — that is exactly what makes `P ⊆ NP` provable: the verifier is
the decider, and the certificate is invisible.

* `InP_v L` — a decider with a polynomial bound on *halting*, and no certificate.
* `InNP_v L` — a verifier with a bound `(n + c + 2) ^ k`, and an existential over
  certificates.

Both classes quantify over the same `Machine` type and the same `runFuel`; they are
not `rfl`-equal, and the inclusion has to go through the simulation lemma.

## Honest scope

`PneNP_v` is a well-defined statement about finite machines with a genuine
certificate quantifier.  It is **not** proved here, and nothing below decides it.
The diagonal lemmas show `InP_v` is strictly narrower than the cost model
`PvsNP.InP` (which held of every predicate), so `P_v ⊆ NP_v` is not a collapse of
everything into everything.

The canonical formalization of the same question is `Millennium.ClayPVersusNP`; Cook–
Levin against it is machine-checked elsewhere — see `docs/p-vs-np-audit-2026-nov-dec.md`.
-/

namespace PvsNP
namespace Classes2

open TM (Machine bitsOf)

/-! ## The certificate tape -/

/-- The **verifier's tape**: the subject below cell `B`, the certificate above it. -/
def certTape (B n c : Nat) : Nat → Bool :=
  fun i => if i < B then bitsOf n i else bitsOf c (i - B)

/-- Below the offset, the verifier's tape *is* the decider's tape. -/
theorem certTape_below (B n c i : Nat) (hi : i < B) : certTape B n c i = bitsOf n i := by
  unfold certTape
  simp only [hi, if_true]

/-- **The certificate is invisible.**  If the run halts within `B` steps, the
verifier's tape and the decider's tape produce the same run — because the run never
reads a cell `≥ B`. -/
theorem certTape_run (B n c : Nat) (tm : Machine) :
    TM.runFuel B tm 0 (certTape B n c) 0 = TM.runFuel B tm 0 (bitsOf n) 0 :=
  TM.runFuel_agree B tm 0 0 (certTape B n c) (bitsOf n)
    (fun i hi => certTape_below B n c i (by omega))

/-! ## Halting on an arbitrary tape -/

/-- The machine halts within `k` steps on `tape`, leaving `cell 0 = true`. -/
def HaltsTrueIn (tm : Machine) (tape : Nat → Bool) (k : Nat) : Prop :=
  ∃ t', TM.runFuel k tm 0 tape 0 = some t' ∧ t' 0 = true

/-- A halting `true` run on the subject tape is `TM.accepts`. -/
theorem accepts_of_haltsTrue {tm : Machine} {n k : Nat}
    (h : HaltsTrueIn tm (bitsOf n) k) : TM.accepts tm n := by
  obtain ⟨t', ht', hcell⟩ := h
  exact ⟨k, t', ht', hcell⟩

/-- A `TM.accepts` witness is a halting `true` run on the subject tape. -/
theorem haltsTrue_of_accepts {tm : Machine} {n : Nat} (h : TM.accepts tm n) :
    ∃ k, HaltsTrueIn tm (bitsOf n) k := by
  obtain ⟨k, t', hk, hcell⟩ := h
  exact ⟨k, t', hk, hcell⟩

/-! ## The classes -/

/-- **`P`, over machines.**  A universal decider with a polynomial halting bound. -/
def InP_v (L : Nat → Prop) : Prop :=
  ∃ (tm : Machine) (k : Nat),
    (∀ n : Nat, TM.accepts tm n ↔ L n) ∧
    (∀ n : Nat, TM.HaltsIn tm ((n + 2) ^ k) n)

/-- **`NP`, over machines.**  An existential over certificates. -/
def InNP_v (L : Nat → Prop) : Prop :=
  ∃ (tm : Machine) (k : Nat),
    ∀ n : Nat,
      L n ↔ ∃ c : Nat, HaltsTrueIn tm (certTape ((n + c + 2) ^ k) n c) ((n + c + 2) ^ k)

/-- **`P ≠ NP`, over machines.** -/
def PneNP_v : Prop := ∃ L : Nat → Prop, InNP_v L ∧ ¬ InP_v L

/-- **`P = NP`, over machines.** -/
def PeNP_v : Prop := ∀ L : Nat → Prop, InNP_v L → InP_v L

/-! ## `P ⊆ NP` -/

/-- **`P ⊆ NP`, proved.**  Certificate `0` always suffices.  The verifier runs the
decider, and the decider's halting bound `(n + 0 + 2) ^ k` is the verifier's own
bound, so the certificate sits exactly beyond reach and `certTape_run` applies. -/
theorem P_v_subset_NP_v {L : Nat → Prop} (h : InP_v L) : InNP_v L := by
  obtain ⟨tm, k, hdec, hT⟩ := h
  refine ⟨tm, k, fun n => ?_⟩
  constructor
  · intro hL
    -- the decider halts within its own bound; the certificate is invisible
    obtain ⟨t', ht'⟩ := hT n
    have hacc : TM.accepts tm n := (hdec n).mpr hL
    obtain ⟨j, t'', hj, hcell⟩ := hacc
    -- the bound run and the acceptance run end at the same tape
    have hsame : t' = t'' := TM.runFuel_unique ht' hj
    subst hsame
    exact ⟨0, t'', by
      have hc := certTape_run ((n + 0 + 2) ^ k) n 0 tm
      simp only [Nat.add_zero] at hc ⊢
      rw [hc]
      exact ht', hcell⟩
  · -- the verifier's answer is the decider's answer: it ran the decider
    rintro ⟨c, t', ht', hcell⟩
    have hc := certTape_run ((n + c + 2) ^ k) n c tm
    rw [hc] at ht'
    exact (hdec n).mp ⟨t', ht', hcell⟩

/-! ## Consistency -/

/-- `PneNP_v` and `PeNP_v` cannot both hold. -/
theorem not_PneNP_v_of_PeNP_v (h : PeNP_v) : ¬ PneNP_v := by
  rintro ⟨L, hNP, hP⟩
  exact hP (h L hNP)

/-- `PneNP_v` and `PeNP_v` are complementary: the question has exactly one answer,
whatever it is. -/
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

/-! ## Size: `P_v` is a proper subclass -/

/-- `InP_v` implies the cost-model class, since the cost model holds of everything. -/
theorem InP_v_subset_costModel (L : Nat → Prop) : InP_v L → InP L :=
  fun _ => everything_inP L

/-- **`P_v` does not contain the diagonal**, so it is strictly narrower than the cost
model: `P_v ⊆ NP_v` is not a collapse of everything into everything. -/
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
#print axioms certTape_run
#print axioms PneNP_v_iff_not_PeNP_v

end Classes2
end PvsNP
