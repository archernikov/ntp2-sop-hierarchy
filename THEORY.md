# The theory of the graph

The [graph language](OrderLaws/Language.lean) $L$ has equality, one binary relation $R$ and no other symbols. The main object is the complete $L$-theory `OrderLaws.exampleTheory`. For an $L$-sentence $\sigma$ its definition can be used in the following form.

```lean
import Solution
open FirstOrder FirstOrder.Language OrderLaws

example (σ : G.Sentence) :
    σ ∈ exampleTheory ↔ Schemes.axioms ⊨ᵇ includeGraph.onSentence σ :=
  exampleTheory_iff σ
```

Here `includeGraph` is the inclusion of $L$ into the [expanded language](OrderLaws/Expansion.lean) $L^*$. Both languages have a single sort. The orders and probability measures below are used to specify which finite diagrams to allow. They are external to the structures.

## Symbols

Set $\varepsilon_1=1/100$. For $n\geq 1$ put

```math
g_n(k)=\varepsilon_n^{4^k},\qquad
N_n=4n!/g_n(n),\qquad
\varepsilon_{n+1}=1/(4N_n).
```

The [recursion](OrderLaws/Margins.lean) uses `mesh 0 = 25` to initialize these values. For positive $n$, `mesh n` is $N_n$ and `funds n` is $\varepsilon_n$.

* The only symbol at level zero is $R$.
* At each level $n\geq 1$, add $n$ unary functions $f_{n,j}$ and $N_n$ relations $P_{n,j}$ of arity $n$. These exhaust the symbols of $L^*$. The indices in Lean start at zero. In the mathematical notation below they start at one.

The [relation symbols](OrderLaws/Palette.lean) are indexed by the valid tags. For a finite set $D$, consider a probability distribution $\nu$ on its linear orders. To an atom $\alpha$ on $D$ associate an event with probability $p_\alpha$ and a threshold $t_\alpha$.

| Atom | Event | Threshold |
| --- | --- | --- |
| $R(a,b)$ | $a<b$ | $4/5$ |
| $P_{n,j}(a_1,\ldots,a_n)$ | $a_1\leq\cdots\leq a_n$ | $j/N_n$ |

By atom here we mean a relational instance on a tuple, allowing repetitions. Its support $S_\alpha$ is the set of entries, and $r(\alpha)$ denotes its level. Its signed error $e_\alpha(\nu)$ is $t_\alpha-p_\alpha$ if the diagram assigns it true and $p_\alpha-t_\alpha$ otherwise.

Lean uses a [positive unital linear functional](OrderLaws/Law.lean) on the space of all real-valued functions on the [linear orders](OrderLaws/Orders.lean) of the natural numbers. On a finite set $D$ this gives exactly the distributions just described. To obtain the mass of an order, apply the functional to the indicator of that order on $D$. Conversely, extend each order of $D$ to the natural numbers and take the weighted sum of evaluations at these extensions. The choice of extension has no effect on events concerning $D$.

## Diagrams and inequalities

A diagram on $D$ through level $n$ gives all truth values of the relations and a partial map from $D$ to $D$ for each function through that level. Restriction to $A\subseteq D$ retains exactly the function equations with both ends in $A$. Write $F_i(a)$ for the set consisting of $a$ and the defined values $f_{i,j}(a)$. Say $A$ is closed at $i$ in $D$ if $F_i(a)\subseteq A$ for $a\in A$. For an atom of level $<n$ put

```math
b_n(\alpha)=\sum_{\substack{r(\alpha)<i<n\\
\exists a\in S_\alpha\ \ S_\alpha\subseteq F_i(a)}}
(\varepsilon_i-\varepsilon_{i+1}).
```

The corresponding definitions are [`Diagram.cost` and `Diagram.before`](OrderLaws/Budget.lean). The expectation of `Diagram.delta` is $e_\alpha(\nu)-b_n(\alpha)$.

The [full diagram formula](OrderLaws/Diagrams.lean) $\operatorname{Diag}_n(D)$ asserts pairwise distinctness, the prescribed truth values, and for each $a,b\in D$ and each function through level $n$ either $f(a)=b$ or $f(a)\ne b$. The formula $\Delta_n(D)$ omits precisely the inequalities $f(a)\ne b$. The Lean expressions are `Schemes.diagram Q D n` and `Schemes.reduced Q D (n+1)`. The latter takes a strict upper bound on the levels.

## The two axiom schemes

Finite diagrams in Lean are restrictions of `Diagram` to finite subsets of the natural numbers. An undefined value is represented by a value outside the finite set.

The following two families of sentences make up [`Schemes.axioms`](OrderLaws/Schemes.lean).

**Universal axioms.** For $1\leq |D|\leq n$ test each proper subset $A$ closed at $n$ in $D$, including the empty set. A single distribution $\nu$ on the orders of $D$ must satisfy both requirements for this $A$.

* If $r(\alpha)=n$ and $S_\alpha\subseteq A$, require $e_\alpha(\nu)\leq\varepsilon_{n+1}$.
* If $r(\alpha)<n$ and $S_\alpha\nsubseteq A$, require $e_\alpha(\nu)\leq b_n(\alpha)+\varepsilon_n-g_n(|D|)$.

If this fails for any $A$, include the universal closure of $\neg\operatorname{Diag}_n(D)$. In Lean `Schemes.condition` is this test on $D$ and `Diagram.Rule` tests all subsets of size at most $n$.

**Extension axioms.** Suppose $n\geq 1$, $|D|\leq n$, the diagram passes every universal test through level $n$ on every subset of the appropriate size, and $A\subseteq D$ is closed at each level through $n$. Include

```math
\forall \bar x_A\bigl(\operatorname{Diag}_n(A)\ \longrightarrow
\exists \bar x_{D\setminus A}\ \Delta_{n-1}(D)\bigr).
```

The hypotheses are [`Diagram.Request`](OrderLaws/ExtensionData.lean). The shift leaves the new function values of level $n$ free. In the [extension proof](OrderLaws/Extension.lean) these values at each new vertex include all other points of $D$.

## What the theorems identify

* [`Diagram.model_iff_rich`](OrderLaws/Axiomatization.lean) identifies the models on the natural numbers with the structures used in [the construction](OrderLaws/Generic.lean). [`Diagram.viable_of_rules` and `Diagram.paid_unique`](OrderLaws/Canonical.lean) give the existence and uniqueness of the induced distributions on finite sets.
* The [sentence characterizations](OrderLaws/Countable.lean) `exampleExpansion_iff` and `exampleTheory_iff` identify the consequences in the two languages. [`Schemes.model_completion`](OrderLaws/Completion.lean) states existence of extensions and agreement over the base. [`exampleExpansion_qe`](OrderLaws/Elimination.lean) gives quantifier elimination for $L^*$.
* [`exampleExpansion_properties`](OrderLaws.lean) gives completeness, NSOP and NTP₂ in the expanded language. [`SimplicityViaCuts.example_properties`](GraphLevels.lean) gives completeness, NSOP, NTP₂, the tree property, all finite SOPₙ and the explicit unary pattern in the graph language. The theorem `graph_with_witnesses` identifies a single countable graph of directed girth five with this theory.

## Deciding sentences

The [language isomorphism](Effective/Language.lean) `Effective.languages` gives the expansion with integer indices, `Effective.Indexed`. The graph input language is `G` itself. The [correctness theorems](Effective.lean) `Effective.expansion_correct` and `Effective.graph_correct` state that the Boolean functions return true exactly on the sentences of the respective theories.

1. The [rational coefficients](Effective/Costs.lean) give the same inequalities as the real coefficients above. [Fourier–Motzkin elimination](Effective/Feasibility.lean) decides whether a probability distribution satisfying those inequalities exists. The [admissibility test](Effective/Admissible.lean) therefore decides the finite hypotheses of each extension axiom.
2. A [program](Effective/Quantifier.lean) of depth $k$ needs the values of the terms of depth at most $k$ in symbols of levels $<k$ on its inputs, and the relations of levels $<k$ on those values. The [compiler](Effective/Compiler.lean) assigns such a bound and a test to each formula.
3. For a universal quantifier, search for a counterexample to its matrix. For $r$ parameters, choose $n$ greater than $k$ and the number of term values needed on $r+1$ arguments. [Enumerate diagrams](Effective/Tables.lean) on $n$ points. The part generated inside the diagram by the parameter entries through level $n$ is closed there, and a shortest path from a parameter to any point in this part has length at most $n$. Thus one can [test the full diagram of the base](Effective/Parameters.lean) using terms of depth at most $n+1$. The extra step tests all function equations on that base.
4. The [two directions of the witness argument](Effective/Witness.lean) show that every actual counterexample occurs in the search, and that each successful choice yields a counterexample by the extension axiom. At a sentence there are no input values, so no information about an infinite model is needed.

This is a proof of decidability. The enumeration grows too rapidly for general use as a solver.
