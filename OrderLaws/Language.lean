module
public import Cuts.Statement

/-! # The language and complete theory of a directed graph -/
@[expose] public section
open FirstOrder FirstOrder.Language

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
end
