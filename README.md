# Simplicity and the SOP hierarchy in NTP₂ theories

**For every positive integer $n$, an $\mathrm{NTP}_2$ theory is simple
if and only if it is $\mathrm{NSOP}_n$.** For the strict order property
without an index, the analogous equivalence holds for **strong theories**.

This Lean 4 development formalizes the following results from *Simplicity
and cuts in indiscernible sequences*, draft of December 18, 2026.
The [independent challenge](Challenge.lean) gives all definitions.
Import [`Solution`](Solution.lean) to use the theorems in the namespace
`SimplicityViaCuts`.

| Result | Statement | Proof |
| --- | --- | --- |
| Corollary 1.1 | [In NTP₂, simplicity is equivalent to NSOPₙ for each $n\ge 1$.](Challenge.lean#L120) | [`simple_iff_nsopn`](Solution.lean#L20) |
| Corollary 5.6 and Theorem 6.1 | [A nonsimple NTP₂ theory with NSOP has a unary inp-pattern of depth $\omega$ with mutually indiscernible, 2-inconsistent rows.](Challenge.lean#L127) | [`unary_inp_of_ntp2_nsop`](Solution.lean#L31) |
| Corollary 6.3 | [A strong theory is simple if and only if it is NSOP.](Challenge.lean#L132) | [`strong_collapse`](Solution.lean#L38) |

## The distinction between NSOPₙ and NSOP

Simplicity is the absence of the tree property, written `¬ TP T`.
The definitions of SOP₁ and SOP₂ use binary trees. For $n\ge 3$,
SOPₙ is witnessed by a formula with an infinite chain and no directed
cycle of length $n$. Vertices in a cycle may repeat. The first theorem
applies separately to each positive $n$.

SOP means that the sections of **one formula** form an infinite strictly
increasing chain under inclusion. NSOP is its negation. The question
whether every NTP₂ theory with NSOP is simple remains open in the
manuscript. The middle result describes what a counterexample would have
to satisfy.

An inp-pattern of depth $\omega$ has a fixed finite tuple of object
variables, inconsistent rows with a finite bound in each row, and
consistent transversals. Both the bound and the formula can vary with
the row. A theory is strong if it admits no such pattern. A TP₂ array
is a special case, so every strong theory is NTP₂. This gives the last
theorem from the middle one and the implication from SOP to nonsimplicity.

The language is single-sorted. Symbols, model domains and tuple index
types lie in `Type 0`. There is no countability assumption on the
language or completeness assumption on the theory.

## Reading the proofs

1. [Dichotomy](Cuts/Dichotomy.lean) obtains an SOP₃ witness from TP and
   NTP₂. [Intervals](Cuts/Intervals.lean) and [Hierarchy](Cuts/Hierarchy.lean)
   handle the two binary cases and the implications back to TP.
2. Starting with the witness relation, [Maximal](Cuts/Maximal.lean)
   constructs the family of cuts. [Triples](Cuts/Triples.lean) bounds
   alternation. [ChainType](Cuts/ChainType.lean) then gives a strictly
   increasing chain of type-definable sections.
3. [Ladder](Cuts/Ladder.lean) constructs decreasing approximations to the
   sections. [Cycles](Cuts/Cycles.lean) uses finitely many levels to
   obtain the required formula for each $n\ge 3$.
4. [Unary](Cuts/Unary.lean) reduces the object tuple to one variable.
   Under NSOP, [Reversal](Cuts/Reversal.lean), [Profiles](Cuts/Profiles.lean)
   and [AllOrders](Cuts/AllOrders.lean) determine the possible heights on
   an indiscernible sequence. [Pattern](Cuts/Pattern.lean) uses successive
   intervals of this sequence to construct the unary inp-pattern.
   Every transversal of this array is realized in the witnessing model.

## Build and compare

With the pinned toolchain, run the following from the repository root.
The first command downloads the Mathlib cache.

```sh
lake exe cache get
lake build Solution Challenge
lake comparator --config comparator.json
```

The last command uses Comparator's Linux sandbox. The three `sorry`
markers in `Challenge.lean` identify the statements for comparison.
The solution has no proof holes. See [VERIFICATION.md](VERIFICATION.md)
for Lean examples and local checks, [formalization.yaml](formalization.yaml)
for the alignment with the manuscript, and [NOTICE](NOTICE) for credits.
