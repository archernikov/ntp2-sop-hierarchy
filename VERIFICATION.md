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
finite levels and a unary pattern. Save the following as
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
#print axioms SimplicityViaCuts.graph_with_explicit_levels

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
```

## Local verification

The checks below used Lean 4.36.0 on macOS with the pinned Mathlib
dependencies. The challenge was also compiled in a separate directory
from which the solution and all local libraries were absent. The local
runs used precomputed exports without the Linux process sandbox. They do
not constitute submission, verification or review by Palomar.

| Check | Result |
| --- | --- |
| Independent challenge | Its export matched the Lake challenge export byte for byte. The source audit accepted the 2,736 transitive imports. |
| Declarations | The five theorem types, the types and values of 17 definitions, the relation symbol inductive type and its constructor matched in the compiled modules. |
| Axioms | The dependency audit covered 2,525 declarations in 137 solution modules, including private declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred in their closure. |
| Comparator | Default and paranoid modes accepted all five configured theorems. |
| Proof replay | Lean's kernel, Lean paranoid, Lean4Lean, NanoDa, con-ron and con-leche accepted the proof export and an additional export with 2,071 project roots. Both con-ron and con-leche also compared the proof with the independent challenge. |
| Repository | The [Palomar scripts](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) checked the metadata, module headers, challenge imports and local Verso rendering. The metadata also passed the v0.4 JSON schema. |

## Scope

[Solution](Solution.lean) proves all five comparison targets using a
single definition of each dividing line. [OrderLaws.Language](OrderLaws/Language.lean)
fixes the graph language and complete theory. [GraphLevels](GraphLevels.lean)
proves the additional theorem `graph_with_explicit_levels`. It records
the concrete formulas for finite cycles and a strict inclusion chain
for a countable partial type in one object variable. The comparison
targets assert the graph properties and their consequences. The exact
path formulas are checked inside the proof library.

The interval tree, NSOP and NTP₂ are proved for the graph in the language
with R alone. The proof of each negative assertion rules out sufficiently
large finite configurations. Such a configuration is expressible by a
single sentence, so an example in any model of the complete theory would
produce one in the countable graph. No restriction on tuple length occurs
other than finiteness.

The comparison does not cover the decidability observation, quantifier
elimination for the auxiliary expansion, or the application to positive
maximality in the draft. [formalization.yaml](formalization.yaml) records
the source documents and the role of AI assistance.
