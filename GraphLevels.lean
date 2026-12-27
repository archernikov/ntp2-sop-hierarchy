module
public import GraphLevels.Cycles

/-!
# A graph counterexample with concrete formulas for all finite levels

The construction gives the graph used in Solution. The two-step path
formulas below witness all finite cycle levels in the graph language.
-/
@[expose] public section
namespace SimplicityViaCuts
open OrderLaws OrderLaws.GraphLevels

/-- The formulas in GraphLevels.Explicit witness every finite cycle level
and a strictly increasing chain of countable intersections. -/
theorem graph_with_explicit_levels :
    ∃ R : ℕ → ℕ → Prop,
      (∀ a b, R a b → ¬R b a) ∧
      (∀ a b c, R a b → R b c → ¬R c a) ∧
      (∃ f : ℚ ↪ ℕ, ∀ a b, a < b → R (f a) (f b)) ∧
      (graphTheory R).IsComplete ∧ ¬SOP (graphTheory R) ∧
        ¬TP₂ (graphTheory R) ∧ TP (graphTheory R) ∧ GraphLevels.Explicit R := by
  obtain ⟨D,base,hd⟩ := rich_over seed
  have hc : ∀ a b, a < b → D.R (ratIndex a) (ratIndex b) :=
    fun _ _ h => Based.chain base h
  exact ⟨D.R,fun _ _ => hd.asymmetric,fun _ _ _ => hd.noTriangle,
    ⟨⟨ratIndex,rat_injective⟩,hc⟩,D.complete,hd.nsop,hd.ntp₂,Diagram.tree hd hc,
    explicit_of_based hd base⟩

end SimplicityViaCuts
end
