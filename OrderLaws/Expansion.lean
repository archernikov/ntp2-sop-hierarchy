module
public import OrderLaws.Nearby

/-!
# The auxiliary language and the graph reduct

There is a unary function for each pair (i,j) with j : Fin i. The only
relation symbols are the valid tags, with the arities prescribed by
their definitions. These are R and the finite families of threshold
predicates. Neither the orders nor real numbers form a sort.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open FirstOrder FirstOrder.Language

inductive Unary : ℕ → Type where
  | op (a : Op) : Unary 1

inductive Predicate : ℕ → Type where
  | tag (t : Tag) (h : t.valid) : Predicate t.ar

def LStar : Language := ⟨Unary, Predicate⟩

def includeGraph : G →ᴸ LStar where
  onFunction {_} x := nomatch (show Empty from x)
  onRelation {_} r := match (show Symbol _ from r) with
    | .arrow => Predicate.tag edge edge_valid

namespace Diagram

@[instance_reducible] def expansion (D : Diagram) : LStar.Structure ℕ where
  funMap {_} r := match (show Unary _ from r) with
    | .op a => fun x => D.f a.1 a.2 (x 0)
  RelMap {_} r := match (show Predicate _ from r) with
    | .tag t _ => fun x => D.yes ⟨t,x⟩

theorem expansionOn (D : Diagram) :
    letI := D.graph
    letI := D.expansion
    includeGraph.IsExpansionOn ℕ := by
  let := D.graph
  let := D.expansion
  constructor
  · intro n f
    exact (show Empty from f).elim
  · intro n r
    change Symbol _ at r
    cases r
    intro x
    change D.yes ⟨edge,x⟩ = D.yes (Atom.atPair (x 0) (x 1))
    congr 1
    unfold Atom.atPair
    congr 1
    ext i
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi]
      exact congrArg x (Fin.ext hi)
    · rw [ite_eq_right hi]
      exact congrArg x (Fin.ext (by change i.val = 1; omega))

def starTheory (D : Diagram) : LStar.Theory :=
  letI := D.expansion
  LStar.completeTheory ℕ

theorem star_complete (D : Diagram) : D.starTheory.IsComplete :=
  letI := D.expansion
  completeTheory.isComplete _ _

end Diagram
end OrderLaws
end
end
