module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Simplicity, the finite SOP hierarchy and the strict order property

We use finite tuples in models of a first-order theory T. Simplicity means
the absence of TP. Strongness means the absence of an inp-pattern of depth
ω in a finite tuple. The formula and inconsistency bound in such a pattern
can vary from row to row. In TP₂ both are fixed.

SOP₁ and SOP₂ use binary trees. For n ≥ 3 we use a formula with a chain
and no directed n-cycle. SOP, without an index, means that the sections
of one formula form an infinite strictly increasing chain.

The last two theorems separate the unindexed condition from all the
finite levels in a complete theory with a single binary relation.
-/

open FirstOrder FirstOrder.Language

@[expose] public section

namespace SimplicityViaCuts

variable {L : Language.{0,0}} {X Y : Type}

/-- Evaluation on an object tuple and a parameter tuple. -/
def Holds {α β M : Type} [L.Structure M] (φ : L.Formula (α ⊕ β))
    (x : α → M) (y : β → M) : Prop :=
  φ.Realize (Sum.elim x y)

/-- No increasing selection of k distinct positions has a common witness. -/
def Inconsistent (R : X → Y → Prop) (k : ℕ) (d : ℕ → Y) : Prop :=
  ∀ f : Fin k → ℕ, StrictMono f → ¬ ∃ x, ∀ j, R x (d (f j))

/-- Every finite branch has a common witness, including the root. -/
def Branches {ι : Type} (R : X → Y → Prop) (d : List ι → Y) : Prop :=
  ∀ s, ∃ x, ∀ t, t <+: s → R x (d t)

/-- The tree property. Simplicity is its negation. -/
def TP (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
    (φ : L.Formula (α ⊕ β)) (d : List ℕ → β → M) (k : ℕ),
    2 ≤ k ∧ Branches (Holds φ) d ∧
      ∀ s, Inconsistent (Holds φ) k (fun i => d (s ++ [i]))

/-- The second tree property. The same formula and inconsistency bound
are used in all rows. -/
def TP₂ (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
    (φ : L.Formula (α ⊕ β)) (d : ℕ → ℕ → β → M) (k : ℕ),
    2 ≤ k ∧ (∀ i, Inconsistent (Holds φ) k (d i)) ∧
      ∀ (f : ℕ → ℕ) (n : ℕ), ∃ x, ∀ i < n, Holds φ x (d i (f i))

/-- An inp-pattern of depth ω. The object variables are fixed.
The parameter arity, formula and inconsistency bound may vary with the row. -/
def Inp (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α : Type) (_ : Finite α)
    (β : ℕ → Type) (_ : ∀ i, Finite (β i))
    (φ : ∀ i : ℕ, L.Formula (α ⊕ β i)) (d : ∀ i : ℕ, ℕ → β i → M) (k : ℕ → ℕ),
    (∀ i, 2 ≤ k i ∧ Inconsistent (Holds (φ i)) (k i) (d i)) ∧
      ∀ (f : ℕ → ℕ) (n : ℕ), ∃ x, ∀ i < n, Holds (φ i) x (d i (f i))

/-- The binary tree definition of SOP₁. -/
def SOP₁ (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
    (φ : L.Formula (α ⊕ β)) (d : List Bool → β → M),
    Branches (Holds φ) d ∧ ∀ s t, s ++ [false] <+: t →
      ¬ ∃ x, Holds φ x (d (s ++ [true])) ∧ Holds φ x (d t)

/-- The binary tree definition of SOP₂. -/
def SOP₂ (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
    (φ : L.Formula (α ⊕ β)) (d : List Bool → β → M),
    Branches (Holds φ) d ∧ ∀ s t, ¬ s <+: t → ¬ t <+: s →
      ¬ ∃ x, Holds φ x (d s) ∧ Holds φ x (d t)

/-- A chain has every forward edge. A directed cycle may repeat vertices. -/
def OrderedWithoutCycle (R : X → X → Prop) (n : ℕ) : Prop :=
  (∃ a : ℕ → X, ∀ i j, i < j → R (a i) (a j)) ∧
  ¬ ∃ z : ℕ → X, z n = z 0 ∧ ∀ i < n, R (z i) (z (i+1))

/-- The cycle definition of SOPₙ, used for n ≥ 3. -/
def CycleSOP (T : L.Theory) (n : ℕ) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α : Type) (_ : Finite α)
    (φ : L.Formula (α ⊕ α)), OrderedWithoutCycle (Holds (M := M) φ) n

/-- The hierarchy in Corollary 1.1. The index zero is excluded by the theorem. -/
def SOPn (T : L.Theory) : ℕ → Prop
  | 0 => False
  | 1 => SOP₁ T
  | 2 => SOP₂ T
  | n+3 => CycleSOP T (n+3)

/-- The strict order property, expressed by increasing sections. -/
def SOP (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
    (φ : L.Formula (α ⊕ β)) (d : ℕ → β → M), ∀ i j, i < j →
      (∀ x, Holds φ x (d i) → Holds φ x (d j)) ∧
      (∃ x, Holds φ x (d j) ∧ ¬ Holds φ x (d i))

/-- All finite joint types are preserved by increasing reindexings
within each row. The row arities may be different. -/
def Mutual (L : Language.{0,0}) {N : Type} [L.Structure N] {B : ℕ → Type}
    (d : ∀ i, ℕ → B i → N) :=
  ∀ (k : ℕ) (r u v : Fin k → ℕ),
    (∀ a b, r a = r b → (u a < u b ↔ v a < v b)) →
    ∀ ψ : L.Formula (Σ a, B (r a)),
      ψ.Realize (fun p => d (r p.1) (u p.1) p.2) ↔
        ψ.Realize (fun p => d (r p.1) (v p.1) p.2)

/-- A one-variable inp-pattern with mutually indiscernible,
2-inconsistent rows and simultaneous realization of each transversal. -/
def UnaryInp (T : L.Theory) :=
  ∃ (M : T.ModelType.{0,0,0}) (B : ℕ → Type) (_ : ∀ i, Finite (B i))
    (ψ : ∀ i : ℕ, L.Formula (Unit ⊕ B i)) (d : ∀ i, ℕ → B i → M),
    Mutual L d ∧ (∀ i, Inconsistent (Holds (ψ i)) 2 (d i)) ∧
      ∀ f : ℕ → ℕ, ∃ x, ∀ i, Holds (ψ i) x (d i (f i))

end SimplicityViaCuts

namespace OrderLaws

/-- The only nonlogical symbol is a binary relation. -/
inductive Symbol : ℕ → Type where
  | arrow : Symbol 2

def G : Language := ⟨fun _ => Empty, Symbol⟩

/-- The graph on the natural numbers with edge relation R. -/
@[instance_reducible] def graphStructure (R : ℕ → ℕ → Prop) : G.Structure ℕ where
  funMap := fun {_} r => nomatch (show Empty from r)
  RelMap := fun {_} r => match (show Symbol _ from r) with
    | .arrow => fun v => R (v 0) (v 1)

end OrderLaws

namespace SimplicityViaCuts
open OrderLaws

/-- All first-order sentences true in the graph (ℕ, R). -/
def graphTheory (R : ℕ → ℕ → Prop) : G.Theory :=
  letI := graphStructure R
  G.completeTheory ℕ

end SimplicityViaCuts

namespace SimplicityViaCuts
variable {L : Language.{0,0}}

/-- Corollary 1.1. Each finite NSOPₙ condition is equivalent to simplicity
in an NTP₂ theory. -/
theorem simple_iff_nsopn (T : L.Theory) (h : ¬ TP₂ T) (n : ℕ) (hn : 1 ≤ n) :
    ¬ TP T ↔ ¬ SOPn T n := by
  sorry

/-- Corollary 5.6 and Theorem 6.1. A nonsimple NTP₂ theory with NSOP
has a unary inp-pattern of depth ω with mutually indiscernible,
2-inconsistent rows. -/
theorem unary_inp_of_ntp2_nsop (T : L.Theory) (h : ¬ TP₂ T) (ns : ¬ SOP T)
    (ht : TP T) : UnaryInp T := by
  sorry

/-- Corollary 6.3. A strong theory is simple if and only if it is NSOP. -/
theorem strong_collapse (T : L.Theory) (h : ¬ Inp T) : ¬ TP T ↔ ¬ SOP T := by
  sorry

/-- A countable oriented graph whose theory is NSOP, NTP₂ and nonsimple.
The forward chain is indexed by the rationals. The theory has every finite SOPₙ and a unary inp-pattern of depth ω. -/
theorem graph_counterexample :
    ∃ R : ℕ → ℕ → Prop,
      (∀ a b, R a b → ¬ R b a) ∧
      (∀ a b c, R a b → R b c → ¬ R c a) ∧
      (∃ f : Rat ↪ ℕ, ∀ a b, a < b → R (f a) (f b)) ∧
      (graphTheory R).IsComplete ∧ ¬ SOP (graphTheory R) ∧
      ¬ TP₂ (graphTheory R) ∧ TP (graphTheory R) ∧
      (∀ n : ℕ, 1 ≤ n → SOPn (graphTheory R) n) ∧
      UnaryInp (graphTheory R) := by
  sorry

/-- Ordinary NSOP and NTP₂ together do not imply simplicity. -/
theorem nsop_ntp2_not_simple :
    ∃ (L : Language.{0,0}) (T : L.Theory), T.IsComplete ∧ ¬ SOP T ∧ ¬ TP₂ T ∧ TP T := by
  sorry

end SimplicityViaCuts
end
