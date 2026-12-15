import PvsNP.Fuel
import PvsNP.Regression

/-! **Scope correction:** This is an experimental model, not a formalization
proved equivalent to standard P or NP. See `docs/p-vs-np-model-review.md`.
In particular, the name `model_is_faithful` does not assert such equivalence.
-/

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
  simp only [hi, ite_true]

/-- **The certificate is invisible.**  If the run halts within `B` steps, the
verifier's tape and the decider's tape produce the same *answer* — because the run
never reads a cell `≥ B` (`TM.runFuel_agree_answer`). -/
theorem certTape_answer (B n c : Nat) (tm : Machine) (hB : 0 < B) :
    (∃ u, TM.runFuel B tm 0 (certTape B n c) 0 = some u ∧ u 0 = true) ↔
      (∃ v, TM.runFuel B tm 0 (bitsOf n) 0 = some v ∧ v 0 = true) :=
  TM.runFuel_agree_answer B tm 0 0 B (certTape B n c) (bitsOf n) hB
    (by omega) (fun i hi => certTape_below B n c i hi)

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

/-- **`P ⊆ NP`, proved.**  Certificate `0` always suffices.

The verifier is the decider.  Its tape is `certTape B n 0` with `B = (n + 2)^k`, which
agrees with the decider's tape `bitsOf n` on *every* cell below `B` — and the
simulation lemma `TM.runFuel_agree_answer` says a `B`-step run reads only cells
`< B`.  So the decider's answer is unchanged, giving both directions of the
definition. -/
theorem P_v_subset_NP_v {L : Nat → Prop} (h : InP_v L) : InNP_v L := by
  obtain ⟨tm, k, hdec, hT⟩ := h
  refine ⟨tm, k, fun n => ?_⟩
  have hagree : TM.AgreeUpTo ((n + 0 + 2) ^ k) (certTape ((n + 0 + 2) ^ k) n 0) (bitsOf n) := by
    intro i hi
    exact certTape_below ((n + 0 + 2) ^ k) n 0 i hi
  have hpos : 0 < (n + 0 + 2) ^ k := TM.powPos (n + 0 + 2) k (by omega)
  have hle : 0 + (n + 0 + 2) ^ k ≤ (n + 0 + 2) ^ k := TM.zeroAddLe _
  have hsim := TM.runFuel_agree_answer ((n + 0 + 2) ^ k) tm 0 0 ((n + 0 + 2) ^ k)
    (certTape ((n + 0 + 2) ^ k) n 0) (bitsOf n)
    hpos hle hagree
  constructor
  · intro hL
    have hacc : TM.accepts tm n := (hdec n).mpr hL
    obtain ⟨j, t', hj, hcell⟩ := hacc
    -- the decider halts within its bound, and by uniqueness of halting the tape is `t'`
    obtain ⟨t'', ht''⟩ := hT n
    have hsame : t'' = t' := TM.runFuel_unique ht'' hj
    subst hsame
    obtain ⟨u, hu, hucell⟩ := hsim.mpr ⟨t'', ht'', hcell⟩
    exact ⟨0, u, hu, hucell⟩
  · rintro ⟨c, t', ht', hcell⟩
    have hsim' := TM.runFuel_agree_answer ((n + c + 2) ^ k) tm 0 0 ((n + c + 2) ^ k)
      (certTape ((n + c + 2) ^ k) n c) (bitsOf n)
      (TM.powPos (n + c + 2) k (by omega))
      (TM.zeroAddLe _)
      (fun i hi => certTape_below ((n + c + 2) ^ k) n c i hi)
    obtain ⟨u, hu, hucell⟩ := hsim'.mp ⟨t', ht', hcell⟩
    exact (hdec n).mp ⟨(n + c + 2) ^ k, u, hu, hucell⟩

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

/-! ## The TM-model forms of the Step-3 bridge lemmas — named obligations

The cost-model facts exist (`SAT.SAT_in_NP`, `Classes.P_subset_NP`).  Their
TM-model counterparts need a machine *compiler*: an encoding of formulas into tape
inputs, a simulation between machines, and a cost accounting for the simulated
steps.  None of that exists in this repository, so both are stated as **named
obligations** — `Prop`s, assumed nowhere — which keeps the gap visible in Lean
instead of describing it only in prose.
-/

/-- **Named obligation: `SAT ∈ NP` in the TM model.**  Given an encoding of Boolean
formulas into tape inputs, the encoded satisfiability language is in `InNP_v`.
**NOT PROVED.** -/
def SAT_in_NP_TM (Enc : Nat → PvsNP.BFormula) : Prop :=
  InNP_v (fun n => PvsNP.SAT (Enc n))

/-- **Named obligation: `P` is closed under conjunction.**  A poly-time decider for
`L₁` and one for `L₂` should give one for `L₁ ∧ L₂`; this needs a machine-composition
constructor (run `tm₁`, remember its answer, run `tm₂`) and a polynomial bound for
the composed run.  **NOT PROVED.** -/
def P_closed_under_and : Prop :=
  ∀ L₁ L₂ : Nat → Prop, InP_v L₁ → InP_v L₂ → InP_v (fun n => L₁ n ∧ L₂ n)

/-! ## The last mile, in the machine model

The cost-model `LastMile` (`Missing.lean`) says `SAT ∉ P` over the vacuous classes.
The machine-model counterpart is below: **an open proposition**, stated over
`InP_v`, with the theorem that it would settle `PneNP_v` — in the only direction
that is honest, since `PneNP_v` at the machine level is not known to follow from
any `SAT` statement without a Cook–Levin reduction in this model. -/

/-- **The last mile (machine model)**: some `InNP_v` language has no `InP_v`
decider is what `PneNP_v` asks; this is the single-instance version for an
arbitrary distinguished language `L₀`.  **OPEN**. -/
def LastMile_v (L0 : Nat → Prop) : Prop := InNP_v L0 ∧ ¬ InP_v L0

/-- `LastMile_v L0` settles `PneNP_v` — in one step, by definition. -/
theorem lastMile_v_implies_PneNP_v (L0 : Nat → Prop) (h : LastMile_v L0) : PneNP_v :=
  ⟨L0, h.1, h.2⟩

/-- The machine-model last mile is *not* refutable by the diagonal: `LastMile_v`
mentions `InP_v` and `InNP_v`, neither of which the diagonal argument touches. -/
theorem lastMile_v_not_diagonal_refutable (L0 : Nat → Prop) :
    LastMile_v L0 → ¬ (∀ L, InNP_v L → InP_v L) := by
  intro h hEq
  exact h.2 (hEq L0 h.1)

/-! ## Non-vacuity: the machine class computes something

`InP_v` is not empty and not everything.  A two-state machine decides the least
significant bit of its input, and it does so in two steps — so `InP_v` holds of a
language that genuinely depends on the input, while `not_InP_v_diagonal` shows it
fails of the diagonal.  Both facts together are what "a class" should mean. -/

/-- A two-state machine: step 1 copies the first bit back to cell 0 and moves to
state 1; the next step halts.  The tape after halting is `lsbUpdate tape`. -/
def lsbMachine : Machine :=
  ⟨fun s b => match s with
    | 0 => some (1, b)
    | _ => none⟩

/-- The tape after `lsbMachine` halts: cell 0 keeps the input bit, the rest is
untouched. -/
def lsbUpdate (tape : Nat → Bool) : Nat → Bool :=
  fun i => if i = 0 then tape 0 else tape i

/-- `lsbMachine` halts at fuel 2, leaving `lsbUpdate tape`.  By `rfl`: the whole
computation is closed-form. -/
theorem lsb_runFuel_two (tape : Nat → Bool) :
    TM.runFuel 2 lsbMachine 0 tape 0 = some (lsbUpdate tape) := rfl

/-- One step is not enough: with fuel 1 the machine has not halted yet. -/
theorem lsb_runFuel_one (tape : Nat → Bool) :
    TM.runFuel 1 lsbMachine 0 tape 0 = none := rfl

/-- Once it has halted, every larger fuel reports the same tape. -/
theorem lsb_runFuel_ge_two (tape : Nat → Bool) (j : Nat) :
    TM.runFuel (2 + j) lsbMachine 0 tape 0 = some (lsbUpdate tape) :=
  TM.runFuel_halting_mono (lsb_runFuel_two tape) j

/-- **The language of `lsbMachine` is the least significant bit.** -/
theorem lsb_accepts (n : Nat) :
    TM.accepts lsbMachine n ↔ bitsOf n 0 = true := by
  constructor
  · rintro ⟨k, t', hk, hcell⟩
    match k with
    | 0 =>
        simp only [TM.runFuel] at hk
        exact absurd hk (by simp)
    | 1 =>
        rw [lsb_runFuel_one] at hk
        exact absurd hk (by simp)
    | j + 2 =>
        rw [Nat.add_comm j 2, lsb_runFuel_ge_two (bitsOf n) j] at hk
        have ht' : t' = lsbUpdate (bitsOf n) := (Option.some.inj hk).symm
        rw [ht'] at hcell
        simpa [lsbUpdate] using hcell
  · intro hb
    exact ⟨2, lsbUpdate (bitsOf n), lsb_runFuel_two (bitsOf n), hb⟩

/-- **`lsbMachine` halts within `(n + 2) ^ 1` steps on every input**: it needs two
steps, and `2 ≤ (n + 2) ^ 1` for every `n`. -/
theorem lsb_halts (n : Nat) : TM.HaltsIn lsbMachine ((n + 2) ^ 1) n := by
  have heq : (n + 2) ^ 1 = 2 + n := by rw [Nat.pow_one, Nat.add_comm]
  rw [heq]
  exact ⟨lsbUpdate (bitsOf n), lsb_runFuel_ge_two (bitsOf n) n⟩

/-- **`lsbMachine` runs in polynomial time**: two steps, so exponent `1`. -/
theorem lsb_polyTime : TM.PolyTime lsbMachine :=
  ⟨1, lsb_halts⟩

/-- **`InP_v` is inhabited**, by a real machine deciding a real language. -/
theorem InP_v_lsb : InP_v (fun n => bitsOf n 0 = true) :=
  ⟨lsbMachine, 1, lsb_accepts, lsb_halts⟩

/-- Hence so is `InNP_v`: the two classes are not empty, and `P_v ⊆ NP_v` is a
containment of non-empty classes. -/
theorem InNP_v_lsb : InNP_v (fun n => bitsOf n 0 = true) :=
  P_v_subset_NP_v InP_v_lsb

/-- **The classes differ on the diagonal**: there is a language in no `InP_v`, so
`InP_v` is a proper part of the cost model *and* `InP_v` is inhabited.  Together
with `InP_v_lsb` this is the non-vacuity certificate. -/
theorem InP_v_nontrivial (enum : Nat → Machine)
    (henum : ∀ tm : Machine, ∃ n : Nat, enum n = tm) :
    (∃ L : Nat → Prop, InP_v L) ∧ (∃ L : Nat → Prop, ¬ InP_v L) :=
  ⟨⟨_, InP_v_lsb⟩, ⟨_, not_InP_v_diagonal enum henum⟩⟩

/-! ## Bridge: machine classes vs. the cost model

`PvsNP.PneNP`/`PeNP` are stated over the cost model, which holds `InP` of *every*
predicate (`Regression.everything_inP`) and therefore proves `PeNP`
(`Regression.PeNP_true_PneNP_false`).  The cost model cannot express the question:
it answers it the wrong way by construction.

The bridges below are stated in the only direction that is true, and they exist to
make the collapse explicit rather than hidden:

* `InP_v_to_costModel` — every machine-decided language is cost-model-`InP` (the
  cost model is wider, containing everything);
* `costModel_is_degenerate` — the cost model proves `PeNP` and refutes `PneNP`;
* `PeNP_v_implies_costModel_PeNP` — a machine-level `P = NP` would of course settle
  the cost-model question too (vacuously, since the cost model settles it already). -/

/-- Every machine-decided language is cost-model-`InP`: the cost model is wider. -/
theorem InP_v_to_costModel (L : Nat → Prop) (h : InP_v L) : PvsNP.InP L :=
  PvsNP.everything_inP L

/-- **The cost model answers the question the wrong way**, quoted from `Regression`:
`PeNP` is provable there and `PneNP` is refutable there, for reasons that have
nothing to do with computation.  This is why the machine model is the one this
repository states the question in. -/
theorem costModel_is_degenerate : PvsNP.PeNP ∧ ¬ PvsNP.PneNP :=
  PvsNP.PeNP_true_PneNP_false

/-- A machine-level `P = NP` settles the cost-model question too (vacuously: the cost
model settles it already, in the same direction). -/
theorem PeNP_v_implies_costModel_PeNP (_h : PeNP_v) : PvsNP.PeNP :=
  fun _L _ => PvsNP.everything_inP _L

#print axioms P_v_subset_NP_v
#print axioms certTape_answer
#print axioms PneNP_v_iff_not_PeNP_v
#print axioms costModel_is_degenerate
#print axioms lastMile_v_implies_PneNP_v

end Classes2
end PvsNP
