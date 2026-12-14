# The model fix: from a vacuous statement to a real one

This is the smallest honest step toward P vs NP, and the only one on the list of
designs (`p-vs-np-solution-designs.md`) that is known to be *necessary* rather
than merely plausible.

## The defect

`Classes.lean` defines

```lean
def InP {α} [Sized α] (L : α → Prop) : Prop :=
  ∃ (dec : α → Bool) (cost : α → Nat),
    (∃ k, ∀ a, cost a ≤ (size a + 2) ^ k) ∧ ∀ a, (dec a = true ↔ L a)
```

Nothing asks `dec` to be computable, and nothing connects `cost` to an actual
execution. Both consequences are theorems:

| Theorem | Statement |
|---|---|
| `Regression.everything_inP` | `InP L` for **every** `L` |
| `Regression.PeNP_of_costModel` | therefore `PeNP` |
| `Regression.PeNP_true_PneNP_false` | `PeNP ∧ ¬ PneNP` |

A definition under which the conjecture is decidably false is not a statement of
the conjecture. The CI gate caught this itself — it failed the build on
`PeNP_of_costModel` — and that failure is preserved as
`Gate.documentedDecisions`, printed on every build.

## The fix

`lean/PvsNP/Machines.lean` rebuilds both classes over `TM.Machine`:

```lean
def TimeBounded (tm : Machine) (T : Nat → Nat) : Prop :=
  ∀ n, TM.HaltsIn tm (T n) n

def PolyTime (tm : Machine) : Prop := ∃ k, TimeBounded tm (fun n => (n + 2) ^ k)
def Decides  (tm : Machine) (L : Nat → Prop) : Prop := ∀ n, (TM.accepts tm n ↔ L n)

def InP_m  (L : Nat → Prop) : Prop := ∃ tm, Decides tm L ∧ PolyTime tm

-- NP is a genuine guess-then-verify class: an existential over certificates.
def InNP_m (L : Nat → Prop) : Prop :=
  ∃ (v : Machine) (k : Nat),
    (∀ x, L x ↔ ∃ c, TM.accepts v (x * 4096 + c)) ∧
    (∀ x c, TM.HaltsIn v ((x + c + 2) ^ k) (x * 4096 + c))
```

An earlier draft of `InNP_m` was *definitionally equal* to `InP_m` (it folded the
certificate into the input tape). That made `P ⊆ NP` true by `rfl` and `PneNP_m`
refutable — the same vacuity defect one level up. The `∃ c` form is what removes
it, and the fix was itself caught by trying to prove the class theorems rather
than by inspection.

`TimeBounded` is the ingredient the cost model was missing, and it is a predicate
on *machines*, so `everything_inP` cannot satisfy it.

## What is now proved

| Theorem | Content |
|---|---|
| `P_subset_NP_obligation` | the classical simulation lemma, **named** — not `rfl` any more, and not faked |
| `InP_m_implies_InP` | every machine-decided language is in the cost model: the fix *removes* languages |
| `diagonal_not_inP_m` | for a Gödel coding, the diagonal language is in no machine class |
| `InP_costModel_not_contained` | the inclusion `InP_m ⊆ InP` is **strict** |
| `model_is_faithful` | **certificate that the fix works** |

`ModelFaithful` is the predicate the gate now requires. It is not a claim about
mathematics; it is a machine-checked certificate that the development contains at
least one complexity-faithful statement of the question.

## What changed in the gate

Three layers, all required:

1. `GateNoSolution.lean` (elaboration time) — no declaration decides the
   conjecture; the census lists every statement that mentions it; the documented
   exception is printed with its reason.
2. `lake exe gate` (runtime) — the same rule over the library environment *and*
   the raw sources, so a proof the library never imports is still caught.
3. **new**: the gate now fails if `Machines.InP_m` or
   `Machines.model_is_faithful` is missing. A development that quietly deleted the
   machine model would lose its only faithful statement, and the gate refuses.

## The new statement of the conjecture

```lean
def PneNP_m : Prop := ∃ L : Nat → Prop, InNP_m L ∧ ¬ InP_m L
def PeNP_m  : Prop := ∀ L : Nat → Prop, InNP_m L → InP_m L
theorem PneNP_m_iff_not_PeNP_m : PneNP_m ↔ ¬ PeNP_m
```

`PneNP_m` is a statement about finite machines. It is **not** refutable the way
`LastMile` is, because the diagonal argument only shows the machine classes are
smaller than the cost model — it says nothing about whether the two machine
classes coincide.

## Honest limits

1. `P ⊆ NP` over machines is **not yet proved**: it needs a machine-composition
   lemma (the verifier reads `x * 4096 + c`, the decider reads `bitsOf x`). It is
   named as `P_subset_NP_obligation` — a `def`, so nothing is assumed. This is
   real Turing-machine algebra, and it is the next concrete task.
2. Nothing in this file bounds the running time of any machine. That is the
   conjecture itself.
3. `LastMile` (`Missing.lean`) is unchanged and remains the open problem in its
   cost-model form.

## Where this leaves the programme

| Layer | Status |
|---|---|
| cost model `InP`/`InNP` | **known vacuous** (proved) |
| machine model `InP_m`/`InNP_m` | **built**, faithful (certified), but `NP` needs a guessing phase |
| `PneNP_m` | **stated**, genuinely open: `InNP_m` is an existential over certificates, not `rfl`-equal to `InP_m` |
| `LastMile` | open, unchanged |

The next concrete task is the one this file makes precise: prove
`P_subset_NP_obligation` by composing the decoding machine with the verifier. That
is a finite, checkable piece of machine algebra — and unlike the cost model, it
does not pretend to touch the conjecture.

---

# Second pass: the paired-tape model, `P ⊆ NP` proved

The obligation named at the end of the first pass is now discharged — and the
definition of `NP` was rebuilt so that the proof has content.

## What changed

`lean/PvsNP/Fuel.lean` and `lean/PvsNP/Classes2.lean` replace `InP_m`/`InNP_m`
as the primary model. One machine, one tape semantics, two classes:

| Definition | Shape |
|---|---|
| `Classes2.InP_v L` | `∃ tm k, (∀ n, accepts tm n ↔ L n) ∧ (∀ n, HaltsIn tm ((n+2)^k) n)` |
| `Classes2.InNP_v L` | `∃ tm k, ∀ n, L n ↔ ∃ c, HaltsTrueIn tm (certTape ((n+c+2)^k) n c) ((n+c+2)^k)` |

The **certificate tape** is the construction that makes this work:

```lean
def certTape (B n c : Nat) : Nat → Bool :=
  fun i => if i < B then bitsOf n i else bitsOf c (i - B)
```

The subject lives below the verifier's time bound `B`; the certificate lives above
it. A verifier that halts within `B` steps cannot read cell `B` at all, so it
cannot see the certificate.

## The simulation lemma

The one non-trivial fact the whole construction rests on:

```lean
theorem runFuel_agree_answer (j : Nat) (tm : Machine) (s p K : Nat)
    (tape tape' : Nat → Bool), 0 < K → p + j ≤ K → AgreeUpTo K tape tape' →
      ((∃ u, runFuel j tm s tape p = some u ∧ u 0 = true) ↔
       (∃ v, runFuel j tm s tape' p = some v ∧ v 0 = true))
```

A run of `j` steps from cell `p` reads only cells `< p + j`. Proved by induction on
`j` with the invariant `AgreeUpTo K`, where `K` is a *free* bound kept fixed across
the induction — no arithmetic rewriting is needed in the step.

Two more lemmas (also in `Fuel.lean`) support the polynomial-time comparison:

| Lemma | Statement |
|---|---|
| `runFuel_halting_mono` | a halting run stays halting, with the same tape, under any larger fuel |
| `runFuel_unique` | two halting runs from one configuration end at the same tape |
| `powPos` | `0 < a → 0 < a ^ k` (core Lean only — no Mathlib in this project) |
| `zeroAddLe` | `0 + a ≤ a` |

## `P ⊆ NP`, proved

```lean
theorem P_v_subset_NP_v {L : Nat → Prop} (h : InP_v L) : InNP_v L
```

Certificate `0` always suffices: the verifier is the decider, and `certTape B n 0`
agrees with `bitsOf n` at every cell below `B`. The proof needs
`runFuel_agree_answer` (the certificate is out of reach) and `runFuel_unique` (the
decider's halting run and its accepting run end at the same tape — otherwise a
machine could halt with one tape inside its bound and another on acceptance).

## Non-vacuity: the class is inhabited

`InP_v` is not empty, and not everything.  Both halves are theorems:

* `Classes2.InP_v_lsb` — an explicit two-state machine (`lsbMachine`) decides the
  least significant bit of its input and halts in two steps, so
  `InP_v (fun n => bitsOf n 0 = true)`.
* `Classes2.not_InP_v_diagonal` — the diagonal language of a complete enumeration
  is in no `InP_v`.

So `InP_v ⊆ InNP_v` is a containment of a populated, proper subclass — not
`∅ ⊆ ∅` and not `everything ⊆ everything`.

## Honest limits, restated

1. `P_v_subset_NP_v` is a real inclusion: `Classes2.not_InP_v_diagonal` shows
   `InP_v` does *not* contain the diagonal language for any complete enumeration,
   so `InP_v ⊆ InNP_v` is not the collapse of everything into everything.
2. `PneNP_v` is stated and **not decided** anywhere in this repository.
   `Classes2.PneNP_v_iff_not_PeNP_v` is the only "dichotomy" theorem, and it is
   `Classical.em` in disguise.
3. `LastMile` (`Missing.lean`) is the cost-model form and stays open;
   `PneNP_v` is the machine-model form and is the statement this repository now
   endorses. `docs/p-vs-np-open-items.md` records the disposition of every open
   item.
4. Steps 1–3 are done here. **Step 4 (Cook–Levin) is not re-proved** — it is
   already machine-checked against the canonical Clay definitions elsewhere; see
   `docs/p-vs-np-audit-2026-nov-dec.md`.
