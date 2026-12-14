# Audit: the two P = NP claims of November–December 2026

Both postdate the previous landscape sweep. Both are refutable, and the refutation
of each is specific — an axiom, or a false step in an argument — not a matter of
taste.

---

## Claim 1 — `FibonacciAi/pnp-lean` (Nov 2026, 29★)

**What it says.** A Lean 4 / Mathlib development of ~1.1k lines proving
`PNP.P_eq_NP : P = NP`, via a "polynomial certificate": a unit-propagation trace
guided by a self-reducible witness oracle of circuit size `O(|φ|³)`. The README
states: *"#print axioms PNP.P_eq_NP reports the three standard axioms."*

**What is actually there.** `PNP/Certificate/Polynomial.lean`, line 150:

```lean
/-- For every `n` there is a certificate whose circuit size is cubic. -/
axiom polynomial_certificate_exists :
  ∃ C : PolyCertificate, C.size = X ^ 3 ∧
    ∀ φ : CNF, φ.IsKCNF 3 → (∃ σ, φ.eval σ = true) →
      ∀ ρ, (∃ σ, (restrict ρ φ).eval σ = true) → restrict ρ φ ≠ [] →
        (step C.W φ ρ).isSome
```

This is an **`axiom` declaration**, not a theorem. It is used by
`trace_consistent` (line 158, `obtain ⟨C, -, hC⟩ := polynomial_certificate_exists`),
which feeds `certificate_decides`, then `threeSAT_mem_P`, then `P_eq_NP`.

So the dependency chain is

```
polynomial_certificate_exists  (axiom)
  → trace_consistent
  → certificate_decides
  → threeSAT_mem_P
  → P_eq_NP
```

and `#print axioms PNP.P_eq_NP` must report `polynomial_certificate_exists` in
addition to `propext, Classical.choice, Quot.sound`. The README's claim to the
contrary is false.

**Why the axiom cannot be discharged.** Read it carefully. It asserts that for
**every satisfiable 3-CNF**, the oracle `C.W` never gets stuck, for **every**
consistent partial assignment `ρ`. A function `W : CNF → Option Literal` that
never gets stuck on any consistent restriction is, by definition, a **polynomial-size
circuit that decides 3-SAT**. The axiom therefore says: *∃ a cubic-size circuit
family that decides 3-SAT.* That is a lower-bound statement strictly stronger than
`NP ⊆ P/poly` for 3-SAT — i.e. it is a (very strong) consequence of `P = NP`, assumed
in order to prove `P = NP`.

This is circularity of the exact kind this repository's gate exists to catch. It is
the same failure as the earlier `TiruArt/Pedigree-Polytopes-Lean4` claim
(`axiom P_equals_NP : Prop`), just better disguised: the axiom is phrased as a
technical lemma about an oracle, and it is stated for "residuals that actually
arise", which sounds weaker but is not — the axiom quantifies over **all** `ρ`.

**Verdict: CIRCULAR.** The one non-trivial step is an axiom equivalent to the
conclusion. Nothing here is a proof of `P = NP`.

---

## Claim 2 — Nielsen & Semita, *P = NP in Logic* (PhilArchive NIEPND, Dec 2026)

**What it says.** Encode satisfiable 3-CNF formulas into `S³` via the Hopf bundle
`U(1) ↪ S³ → CP¹`. The closure `F` of the encoded image is compact, so the Levin
budget stages `{Ũ_k}`, which form an open cover, admit a **finite subcover**. Since
the family is nested, a single stage `Ũ_K` contains all of `F`, hence all encodings,
hence stage `K` solves every formula: `∀φ ∃k` becomes `∃K ∀φ`.

**The argument's shape is valid.** If `{Ũ_k}` really is an open cover of the compact
set `F`, and the family is nested, then there is a `K` with `F ⊆ Ũ_K`, and every
encoding lies in stage `K`. The topology step is not the problem.

**Where it fails.** The whole proof rests on establishing `F ⊆ ⋃_k Ũ_k`. For
*image* points (genuine formula encodings) this is Levin exhaustiveness, which is
correct pointwise. For *boundary* points `x ∈ F \ image`, the paper argues:

> "the holonomy produces a boundary representation `ρ_x` with no nonzero invariant
> vectors on `H_{≥1}` … `T_x|_{H_{≥1}} = 0` and `‖λ(x)‖ = 0 < 1`. By the
> Archimedean property, the vanishing eigenvalue modulus places `x` into every
> finite charge sector, hence into the open cover `⋃_k Ũ_k`."

This is the gap. A vanishing eigenvalue for a representation attached to the
Hořmander point `x` establishes a fact about **`ρ_x`**, a representation of `U(2)`.
It says nothing about whether `x` lies in `Ũ_K`, which is a set defined by a
**Levin time-rank bound** — a computability notion. There is no stated bridge from
"the eigenvalue is 0" to "the encoded formula is solved within `K·(n+1)^K` steps".
The two are objects in unrelated categories.

**The tell.** The abstract says the uniform bound is "unwitnessable":

> "Inside — checking instances one at a time — the uniform bound is unwitnessable:
> the quantifier `∀φ` ranges over an infinite set and no finite computation
> exhausts it."

But a polynomial-time algorithm *is* a finite object, and its running-time bound is
an explicit polynomial. If `SAT ∈ P` were true, the bound would be a concrete,
witnessable fact: there is a machine, it has a step count, and one can print it.
"Unwitnessable" is not a property of a true polynomial bound. This is an admission
that what the paper derives is an existence statement detached from any algorithm —
which is precisely the vacuity pattern this repository proofs against.

**Secondary issues.**
- The Lean formalization is stated to have "50 theorems, zero custom axioms", but
  the abstract lists the boundary contraction hypothesis `|λ(x)| < 1` as
  **discharged from "published theorems"** in §7, and separately lists group (a)
  and (b) parameters. A development whose main theorem takes its geometric content
  as a *parameter* proves a conditional, not `P = NP`.
- Compactness over `S³` cannot produce a **computable** `K`. Even if the inclusion
  held, extracting a machine from the subcover would need the subcover to be
  effective, and it is not argued.

**Verdict: UNSOUND.** The compactness step is fine; the cover it is applied to is
not established for boundary points, and the derived `K` is not connected to any
algorithm.

---

## What these two have in common with everything else audited

Ten claims were audited previously (`p-vs-np-solution-landscape.md`). Adding these
two makes twelve, and the failure modes are *exactly* the same three:

| Failure mode | Claims |
|---|---|
| Conclusion assumed as an axiom/def | TiruArt, **FibonacciAi** |
| Structure without content (vacuous defs) | TiruArt (`Aₙ := Unit`), vjt (parody), this repo's own `InP` |
| True statement sold as the goal | wbnns (equivalence), this repo's `Bridge` |

Not one of the twelve has a step that is *both* new and correct.

---

## What is genuinely done in this field (so we do not redo it)

This is the part that matters for planning Step 4 of the roadmap.

| Work | What it establishes | Status |
|---|---|---|
| Gäher & Kunze, ITP 2021 (Coq) | Cook–Levin | complete |
| Balbach, AFP 2023 (Isabelle) | Cook–Levin | complete |
| **JoshuaTan42/millennium-cook-levin** (Lean 4) | Cook–Levin **against the LeanMillenniumPrizeProblems definitions**: `NondeterministicPolynomialTimeComplete (fin_encoding_string Bool) SAT` | **complete, ~11.6k lines**, axioms `[propext, Classical.choice, Quot.sound]` |
| starpos/lean-np-complete | Cook–Levin + 3SAT, Mathlib TM0/TM2 | complete |
| PierreSenellart/descriptive-complexity | Cook–Levin machine-free via Fagin, 212k lines, 726 modules | complete |
| wbnns/monteverde | `ClayPVersusNP ↔ CslibPEqNP` | statement-level |
| **this repository** | the canonical statement is non-vacuous; *our own* cost model is | audit |

The loading-bearing fact from the audit: the canonical definitions **are** sound.
`Millennium.lean` line 92:

```lean
def InPolynomialTime {α} (ea : FinEncoding α) (L : Language α) : Prop :=
  ∃ (f : α → Bool) (_comp : TM2ComputableInPolyTime ea.encode finEncodingBoolBool.encode f),
    ∀ a, L a ↔ f a = true
```

`TM2ComputableInPolyTime` is Mathlib's multi-stack machine with an explicit
polynomial step bound. There is no free predicate: a decider must be a machine.
Line 286's `InNondeterministicPolynomialTime` is a genuine verifier with a
certificate-length bound `y.length ≤ (ea.encode a).length ^ k`.

So the canonical `ClayPVersusNP` is **not** vacuous, Cook–Levin **is** proved
against it, and `sat_in_p` remains the open problem. Rebuilding Cook–Levin from
zero in this repository would duplicate 11.6k lines to arrive at a theorem that
already exists and is already checked.

**Consequence for the plan.** Steps 1–3 are the work this repository should do, and
Step 4 is best served by (a) keeping our scoped machine-free reduction in
`Reduction.lean`, and (b) pointing the bridge at JoshuaTan42's result rather than
re-proving it. That is not a shortcut: it is the difference between adding a
theorem and re-deriving someone else's.

---

## The honest position after this audit

Twelve claims, zero solutions. Two new ones in six weeks, both refutable within
minutes of reading the source. That is itself a data point worth recording: the
rate of false `P = NP` claims is high and constant, and the cost of refuting them
is low **only because** the checks are mechanical — an axiom grep, a dependency
chain, a quantifier inspection.

That is the argument for this repository's existence, and the reason the gate is
worth its maintenance cost.
