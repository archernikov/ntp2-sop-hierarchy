# Simplicity and the SOP hierarchy in NTP₂ theories

**In NTP₂, each finite NSOPₙ condition is equivalent to simplicity.
Ordinary NSOP is strictly weaker.** There is a countable oriented graph
whose complete theory is NSOP and NTP₂ and has SOPₙ for every positive
integer n. In strong theories, ordinary NSOP is equivalent to simplicity.

This is a Lean 4 formalization. [Challenge.lean](Challenge.lean) gives
the definitions and statements independently of the proof. Import
[Solution](Solution.lean) to use the results in the namespace
`SimplicityViaCuts`.

| Statement | Proved theorem |
| --- | --- |
| [In NTP₂, simplicity is equivalent to NSOPₙ for each n ≥ 1.](Challenge.lean#L155) | [`simple_iff_nsopn`](Solution.lean#L23) |
| [Under NTP₂, NSOP and nonsimplicity imply a unary inp-pattern of depth ω with mutually indiscernible, 2-inconsistent rows.](Challenge.lean#L162) | [`unary_inp_of_ntp2_nsop`](Solution.lean#L34) |
| [A strong theory is simple if and only if it is NSOP.](Challenge.lean#L167) | [`strong_collapse`](Solution.lean#L41) |
| [A single oriented graph realizes the separation and the unary pattern.](Challenge.lean#L172) | [`graph_counterexample`](Solution.lean#L48) |
| [There is a complete NSOP, NTP₂ theory with the tree property.](Challenge.lean#L184) | [`nsop_ntp2_not_simple`](Solution.lean#L64) |

## The distinction between NSOPₙ and NSOP

Simplicity is the absence of the tree property, written `¬ TP T`.
The definitions of SOP₁ and SOP₂ use binary trees. For n ≥ 3, SOPₙ is
witnessed by a formula with an infinite chain and no directed cycle of
length n. Vertices in a cycle may repeat. SOP without an index means that
the sections of **one formula** form an infinite strictly increasing
chain under inclusion. The example has witnesses to all the indexed
properties, with the formula allowed to depend on n.

An inp-pattern of depth $\omega$ has a fixed finite tuple of object
variables, inconsistent rows with a finite bound in each row, and
consistent transversals. Both the bound and the formula can vary with
the row. A theory is strong if it admits no such pattern. A TP₂ array
is a special case, so every strong theory is NTP₂. The unary pattern theorem,
together with the implication from SOP to nonsimplicity, now gives
the equivalence for strong theories.

The language is single-sorted. Symbols, model domains and tuple index
types lie in `Type 0`. The three general theorems allow arbitrary languages
in this universe and do not assume completeness.

## Proofs of the general theorems

The first three results formalize Corollaries 1.1, 5.6 and 6.3 and
Theorem 6.1 of *Simplicity and cuts in indiscernible sequences*
(December 18, 2026).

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

## The graph

[The language](OrderLaws/Language.lean) has one sort, one binary relation
R and no functions or constants. Given R on ℕ, `graphTheory R` is the
set of all sentences true in (ℕ, R). All the auxiliary functions, orders
and relations used to construct R are absent from this language.

1. [The construction](OrderLaws/Generic.lean) starts with the rational
   order and extends finite diagrams subject to inequalities on
   probabilities of order events. The [edge bound](OrderLaws/Graph.lean)
   rules out directed triangles. The formula R(u,x) ∧ R(x,v) on
   [nested intervals](OrderLaws/Tree.lean) has the tree property.
2. [Projection](OrderLaws/Tests.lean), [amalgamation](OrderLaws/Amalgam.lean)
   and [extension](OrderLaws/Extension.lean) let one [change a finite
   collection of comparisons](OrderLaws/Reassign.lean) while fixing the
   parameters. [LocalFormulas](OrderLaws/LocalFormulas.lean) shows that
   finitely many auxiliary data determine any given first-order formula.
3. [NoChains](OrderLaws/NoChains.lean) uses convex combinations to bound
   the lengths of strict inclusion chains. [NTP](OrderLaws/NTP.lean)
   uses [a counting argument](OrderLaws/Placement.lean) to bound arrays
   with a fixed formula and row inconsistency bound. [Transfer](OrderLaws/Transfer.lean)
   transfers finite configurations from arbitrary models to the graph.
4. [GraphLevels](GraphLevels.lean) supplies [explicit graph formulas](GraphLevels/Formulas.lean)
   for all finite cycle levels. For a block Y of the rational chain, let
   $D_m(x,Y)$ assert that at least m distinct successors of x point to all
   of the first m entries of Y. For successive blocks Y, Z and m ≥ 1,
   $D_N(x,Y)$ implies $D_m(x,Z)$ whenever $N \ge 2m^2+4m+1$. See [Shift](GraphLevels/Shift.lean) and
   [Cycles](GraphLevels/Cycles.lean) for the implication and its use.
5. The [graph theorem](Solution.lean#L48) applies both general results to
   this graph to obtain SOPₙ for every positive n and a unary
   inp-pattern. The [existence theorem](Solution.lean#L64) forgets the
   extra structure of the example.

## Build and compare

With the pinned toolchain, run the following from the repository root.
The first command downloads the Mathlib cache.

```sh
lake exe cache get
lake build Solution Challenge
lake comparator --config comparator.json
```

The last command uses Comparator's Linux sandbox. The five `sorry`
markers in `Challenge.lean` identify the statements for comparison.
The solution has no proof holes. See [VERIFICATION.md](VERIFICATION.md)
for Lean examples and local checks, [formalization.yaml](formalization.yaml)
for the statements, sources and scope of the formalization, and
[NOTICE](NOTICE) for credits.
