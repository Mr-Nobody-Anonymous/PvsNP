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
