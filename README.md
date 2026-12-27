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
| [A single oriented graph realizes the separation and the unary pattern.](Challenge.lean#L172) | [`graph_counterexample`](Solution.lean#L49) |
| [There is a complete NSOP, NTP₂ theory with the tree property.](Challenge.lean#L184) | [`nsop_ntp2_not_simple`](Solution.lean#L62) |

The [definition of the graph theory](THEORY.md) gives the two
first-order languages, both axiom schemes and a guide to the proof in
Lean. The five comparison statements and their shared definitions are
independent of these choices of construction.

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

The comparison statements use single-sorted languages. Symbols, model
domains and tuple index types lie in `Type 0`. The three general theorems allow arbitrary languages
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

The [language](OrderLaws/Language.lean) has one binary relation $R$.
For $R$ on $\mathbb N$, `graphTheory R` consists of the sentences
true in $(\mathbb N,R)$. The [expanded language](OrderLaws/Expansion.lean)
adds unary functions and predicates. The theorem
[`exampleTheory_iff`](OrderLaws/Countable.lean) identifies the graph
theory as the graph consequences of the [two schemes](OrderLaws/Schemes.lean)
in the expansion. See [THEORY.md](THEORY.md) for the definitions.

1. On a finite set, the probability of a single order can be read to
   any required accuracy by [listing its points in order and repeating
   the last point](OrderLaws/Thresholds.lean). This lets one [extend a
   prescribed marginal](OrderLaws/Marginals.lean). The [amalgamation
   proof](OrderLaws/Amalgam.lean) uses two convex combinations.
2. The [countable construction](OrderLaws/Generic.lean) starts from
   the rational order. The [universal axioms and extension
   axioms](OrderLaws/Axiomatization.lean) characterize the resulting
   class of models on the natural numbers. The expansion admits
   [quantifier elimination](OrderLaws/Elimination.lean) and its theory
   is the [model completion](OrderLaws/Completion.lean) of the universal
   theory.
3. The probability that an edge points forward is at least $79/100$.
   This [excludes directed cycles of lengths one through four](OrderLaws/Graph.lean).
   The five rotations of a cyclic ordering give [a directed
   five-cycle](OrderLaws/Pentagon.lean). The formula
   $R(u,x)\land R(x,v)$ on [nested intervals](OrderLaws/Tree.lean)
   witnesses the tree property.
4. [NoChains](OrderLaws/NoChains.lean) uses interpolation to bound
   the length of strict inclusion chains for a fixed formula.
   [NTP](OrderLaws/NTP.lean) uses a [polynomial bound](OrderLaws/Placement.lean)
   on the possible positions of the object tuple in a linear order.
   These arguments give NSOP and NTP₂ in both languages.
5. [GraphLevels](GraphLevels.lean) proves the finite levels and
   the unary inp-pattern for the graph using [explicit formulas](GraphLevels/Formulas.lean).
   For a block $Y$ of the rational chain, let $D_m(x;Y)$ assert that
   at least $m$ distinct successors of $x$ point to all the first $m$
   entries of $Y$. For blocks $Y$ strictly before $Z$ and $m\geq 1$,
   $D_N(x;Y)$ implies $D_m(x;Z)$ whenever $N\geq 2m^2+4m+1$.
   [Shift](GraphLevels/Shift.lean) proves this implication.
   [Cycles](GraphLevels/Cycles.lean) uses it to exclude directed cycles
   of the specified length and [Pattern](GraphLevels/Pattern.lean)
   uses the same path formulas on adjacent pairs of blocks.
6. [Positive](GraphLevels/Positive.lean) proves that realizing all
   positive patterns with inconsistent pairs is equivalent to realizing
   all finite graphs, as in [Bailetti, Proposition 2.5](https://arxiv.org/pdf/2611.36324#page=4).
   It derives TP₂ and SOP₃. The theorem `SimplicityViaCuts.example_npm₂`
   supplies the strictness witness for
   $\mathrm{NSOP}_3\subsetneq\mathrm{NSOP}\cap\mathrm{NPM}^{(2)}$.

## Decidability

The paper gives an effective elimination of quantifiers in the expanded
language. [Effective](Effective.lean) proves decidability for both
theories by recursion on formulas. The Boolean function
`OrderLaws.Effective.decideGraph` takes a sentence of `OrderLaws.G`.
For the expansion, `decideExpansion` uses [integer indices](Effective/Language.lean)
for the relation symbols. The two procedures exhaustively enumerate
finite diagrams, so even small quantified inputs can be impractical.
[THEORY.md](THEORY.md) describes the quantifier step.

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
