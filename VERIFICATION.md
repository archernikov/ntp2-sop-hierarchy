# Checking the hierarchy and the counterexample

The [toolchain](lean-toolchain) pins Lean 4.36.0. The [manifest](lake-manifest.json)
fixes [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and the transitive dependencies. The [Comparator configuration](comparator.json)
is at the repository root.

## Reproduce the comparison

Run the following on Linux with the Lean Comparator sandbox available.
The first command fetches the Mathlib cache.

```sh
lake exe cache get
lake build Solution Challenge
lake comparator --config comparator.json
lake comparator --config comparator.json --paranoid
```

[Challenge.lean](Challenge.lean) imports only
`Mathlib.ModelTheory.Satisfiability`. It contains five intentional `sorry` markers
for comparison. [Solution.lean](Solution.lean) uses the proof library
and has no dependency on `Challenge`.

## Use the theorems

The first example compares any two positive finite levels in an NTP₂
theory. The second compares the strict order property with each finite
level under strongness. The third gives a complete counterexample with all
finite levels and a unary pattern. The remaining examples identify the
graph consequences, use quantifier elimination, record the separation
for positive maximality and apply both decision procedures. Save the following as
`Check.lean` outside the project and run `lake env lean /path/to/Check.lean`
from the repository root.

```lean
module
import Solution

open FirstOrder FirstOrder.Language SimplicityViaCuts

#print axioms SimplicityViaCuts.simple_iff_nsopn
#print axioms SimplicityViaCuts.unary_inp_of_ntp2_nsop
#print axioms SimplicityViaCuts.strong_collapse
#print axioms SimplicityViaCuts.graph_counterexample
#print axioms SimplicityViaCuts.nsop_ntp2_not_simple
#print axioms SimplicityViaCuts.graph_with_witnesses
#print axioms SimplicityViaCuts.example_properties
#print axioms SimplicityViaCuts.pm₂_iff_positive_patterns
#print axioms SimplicityViaCuts.nsop_three_imp
#print axioms SimplicityViaCuts.example_npm₂
#print axioms OrderLaws.exampleTheory_iff
#print axioms OrderLaws.exampleExpansion_iff
#print axioms OrderLaws.exampleExpansion_properties
#print axioms OrderLaws.exampleExpansion_qe
#print axioms OrderLaws.Schemes.model_completion
#print axioms OrderLaws.Effective.expansion_correct
#print axioms OrderLaws.Effective.graph_correct

example {L : Language.{0,0}} (T : L.Theory) (h : ¬ TP₂ T)
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ SOPn T m ↔ ¬ SOPn T n :=
  (simple_iff_nsopn T h m hm).symm.trans (simple_iff_nsopn T h n hn)

example {L : Language.{0,0}} (T : L.Theory) (h : ¬ Inp T)
    (n : ℕ) (hn : 1 ≤ n) : ¬ SOP T ↔ ¬ SOPn T n :=
  (strong_collapse T h).symm.trans
    (simple_iff_nsopn T (fun e => h (tp₂_inp e)) n hn)

example : ∃ (L : Language.{0,0}) (T : L.Theory),
    T.IsComplete ∧ ¬ SOP T ∧ ¬ TP₂ T ∧ (∀ n : ℕ, 1 ≤ n → SOPn T n) ∧ UnaryInp T := by
  obtain ⟨R, _, _, _, cp, ns, nt, _, levels, pattern⟩ := graph_counterexample
  exact ⟨OrderLaws.G, graphTheory R, cp, ns, nt, levels, pattern⟩

open OrderLaws

example : exampleTheory =
    {σ | Schemes.axioms ⊨ᵇ includeGraph.onSentence σ} :=
  Set.ext exampleTheory_iff

example {α : Type} [Finite α] (φ : LStar.Formula α) :
    ∃ ψ : LStar.Formula α, ψ.IsQF ∧ QE.close (φ.iff ψ) ∈ exampleExpansion :=
  exampleExpansion_qe_mem φ

example : ¬ SOP exampleTheory ∧ ¬ PM₂ exampleTheory ∧ SOPn exampleTheory 3 :=
  example_npm₂.2

example (σ : G.Sentence) :
    Effective.decideGraph σ = true ↔ Schemes.axioms ⊨ᵇ includeGraph.onSentence σ :=
  (Effective.graph_correct σ).trans (exampleTheory_iff σ)

example (σ : Effective.Indexed.Sentence) :
    Effective.decideExpansion σ = true ↔ Schemes.axioms ⊨ᵇ Effective.decode.onSentence σ :=
  (Effective.expansion_correct σ).trans (exampleExpansion_iff _)
```

## Local verification

The checks below used Lean 4.36.0 on macOS with the pinned Mathlib
dependencies. The challenge was also compiled in a separate directory
from which the solution and all local libraries were absent. The local
runs used precomputed exports on macOS without the Linux process sandbox.
Palomar submission and review are separate steps.

| Check | Result |
| --- | --- |
| Independent challenge | Its export matched the Lake challenge export byte for byte. The source audit accepted the 2,736 transitive imports. |
| Declarations | The five theorem types, the types and values of 17 definitions, the relation symbol inductive type and its constructor matched in the compiled modules. |
| Axioms | The dependency audit covered 2,960 declarations in 164 solution modules, including private declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred in their closure. |
| Comparator | Default and paranoid modes accepted all five configured theorems. |
| Proof replay | Lean's kernel, Lean paranoid, Lean4Lean, NanoDa, con-ron and con-leche accepted the proof export and an additional export with 2,356 project roots. Both con-ron and con-leche also compared the proof with the independent challenge. |
| Repository | The [Palomar scripts](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) checked the metadata, module headers, challenge imports and local Verso rendering. The metadata also passed the v0.4 JSON schema. |

## Scope

The five statements in [Challenge](Challenge.lean) are the comparison
targets. The corresponding results of [Solution](Solution.lean) use a
single definition of each dividing line throughout. The fourth target
puts all the graph properties and the unary inp-pattern in one complete
theory. The fifth states the negative answer for ordinary NSOP and NTP₂.

The additional results below are proved in the imported solution library
and were included in the extended replay. They can be inspected directly
using the examples above.

| Result | Lean declaration |
| --- | --- |
| The expanded language is countable and the two schemes are complete | [`countable_language` and `Schemes.axioms_complete`](OrderLaws/Countable.lean) |
| Every model of the universal theory embeds into a model of the expansion, and any two extensions agree over the base | [`Schemes.model_completion`](OrderLaws/Completion.lean) |
| Elimination of quantifiers in the expansion | [`exampleExpansion_qe`](OrderLaws/Elimination.lean) |
| The two sets of sentences are the consequences in their respective languages | [`exampleExpansion_iff` and `exampleTheory_iff`](OrderLaws/Countable.lean) |
| The expanded theory is complete, NSOP and NTP₂ | [`exampleExpansion_properties`](OrderLaws.lean) |
| Directed girth five, an increasing chain of countable intersections, explicit formulas for the finite cycle levels and the unary pattern | [`graph_with_witnesses`](GraphLevels.lean) |
| Equivalence of the pattern and graph definitions of positive maximality for pairs | [`pm₂_iff_positive_patterns`](GraphLevels/Positive.lean#L78) |
| Separation for positive maximality | [`nsop_three_imp`](GraphLevels/Positive.lean) and [`example_npm₂`](GraphLevels.lean) |
| Decision procedures for the graph theory and the expansion with integer indices | [`Effective.graph_correct` and `Effective.expansion_correct`](Effective.lean) |

The negative assertions use bounds on finite configurations, then
[transfer](OrderLaws/Transfer.lean) to arbitrary models in the definitions
of SOP and TP₂. The quantifier elimination and model completion statements
allow arbitrary universes for the underlying models.
The decision procedures operate on Mathlib sentences and use rational
arithmetic. The code proves their correctness directly by recursion on
the formula. The elimination theorem is a separate proof that equivalent
quantifier-free formulas exist.
[THEORY.md](THEORY.md) gives the definitions and [formalization.yaml](formalization.yaml)
records sources, scope and AI assistance.
