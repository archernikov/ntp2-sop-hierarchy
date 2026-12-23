# Checking the hierarchy results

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
`Mathlib.ModelTheory.Satisfiability`. It contains three intentional `sorry` markers
for comparison. [Solution.lean](Solution.lean) uses the proof library
and has no dependency on `Challenge`.

## Use the theorems

The first example compares any two positive finite levels in an NTP₂
theory. The second compares the strict order property with each finite
level under strongness. Save the following as
`Check.lean` outside the project and run `lake env lean /path/to/Check.lean`
from the repository root.

```lean
module
import Solution

open FirstOrder FirstOrder.Language SimplicityViaCuts

#print axioms SimplicityViaCuts.simple_iff_nsopn
#print axioms SimplicityViaCuts.unary_inp_of_ntp2_nsop
#print axioms SimplicityViaCuts.strong_collapse

example {L : Language.{0,0}} (T : L.Theory) (h : ¬ TP₂ T)
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ SOPn T m ↔ ¬ SOPn T n :=
  (simple_iff_nsopn T h m hm).symm.trans (simple_iff_nsopn T h n hn)

example {L : Language.{0,0}} (T : L.Theory) (h : ¬ Inp T)
    (n : ℕ) (hn : 1 ≤ n) : ¬ SOP T ↔ ¬ SOPn T n :=
  (strong_collapse T h).symm.trans
    (simple_iff_nsopn T (fun e => h (tp₂_inp e)) n hn)
```

## Local verification

| Check | Outcome |
| --- | --- |
| Independent compilation | The challenge compiled with just Lean and the pinned dependencies. Its export was identical to the Lake build's challenge export. |
| Compiled declarations | The types of all three theorems and the types and bodies of all fourteen definitions match. |
| Axiom audit | Only `propext`, `Classical.choice` and `Quot.sound` occur, including in the dependency closure of the private declarations. |
| Comparator | The default and paranoid modes accepted all configured targets. |
| Kernel replay | con-ron, con-leche, NanoDa, leanchecker-paranoid and Lean4Lean accepted the solution export. Both con-ron and con-leche also compared the solution with the independent challenge. |
| Registry preparation | The v0.4 metadata, Lean source requirements, challenge imports and local Verso rendering were checked. |

The local checks ran on macOS with precomputed exports and without
the Linux sandbox. Palomar performs its own verification and review
of the submitted commit.
