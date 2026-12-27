module
public import GraphLevels.Cycles
public import GraphLevels.Pattern
public import GraphLevels.Positive
public import Cuts.Intervals

/-!
# A graph counterexample with concrete first-order witnesses

The two-step path formulas give the cycle witnesses and the unary
inp-pattern directly. No general collapse theorem is needed here.
-/
@[expose] public section
open FirstOrder FirstOrder.Language
namespace OrderLaws.GraphLevels
open SimplicityViaCuts

theorem Explicit.levels {R : ℕ → ℕ → Prop} (h : Explicit R) :
    ∀ n, 1 ≤ n → SOPn (graphTheory R) n := by
  let := graphStructure R
  let : ℕ ⊨ graphTheory R := model_completeTheory
  have cycle (k : ℕ) : CycleSOP (graphTheory R) (k+1) :=
    ⟨.of _ ℕ,Fin (width k),inferInstance,stepFormula k,h.1 k⟩
  rintro (_|_|_|n) hn
  · omega
  · exact sop₂_sop₁ (three_sop₂ (cycle 2))
  · exact three_sop₂ (cycle 2)
  · exact cycle (n+2)

end OrderLaws.GraphLevels
namespace SimplicityViaCuts
open OrderLaws OrderLaws.GraphLevels

/-- All the conclusions hold for the theory specified by the construction.
The last two conjuncts refer to the actual formulas. -/
theorem graph_with_witnesses :
    ∃ R : ℕ → ℕ → Prop,
      graphTheory R = exampleTheory ∧
      (∀ a b, R a b → ¬R b a) ∧
      (∀ a b c, R a b → R b c → ¬R c a) ∧
      (∀ a b c d, R a b → R b c → R c d → ¬R d a) ∧
      (∃ e : Fin 5 ↪ ℕ, ∀ i, R (e i) (e (i+1))) ∧
      (∃ f : ℚ ↪ ℕ, ∀ a b, a < b → R (f a) (f b)) ∧
      (graphTheory R).IsComplete ∧ ¬SOP (graphTheory R) ∧
        ¬TP₂ (graphTheory R) ∧ TP (graphTheory R) ∧
        GraphLevels.Explicit R ∧ PathPattern (graphTheory R) := by
  obtain ⟨D,base,hd⟩ := rich_over seed
  have hc : ∀ a b, a < b → D.R (ratIndex a) (ratIndex b) :=
    fun _ _ h => Based.chain base h
  exact ⟨D.R,hd.theory_eq,fun _ _ => hd.asymmetric,fun _ _ _ => hd.noTriangle,
    fun _ _ _ _ => hd.noSquare,hd.pentagon,⟨⟨ratIndex,rat_injective⟩,hc⟩,D.complete,
    hd.nsop,hd.ntp₂,Diagram.tree hd hc,explicit_of_based hd base,path_pattern hd base⟩

/-- The formulas in GraphLevels.Explicit witness every finite cycle level
and a strictly increasing chain of countable intersections. -/
theorem graph_with_explicit_levels :
    ∃ R : ℕ → ℕ → Prop,
      (∀ a b, R a b → ¬R b a) ∧
      (∀ a b c, R a b → R b c → ¬R c a) ∧
      (∃ f : ℚ ↪ ℕ, ∀ a b, a < b → R (f a) (f b)) ∧
      (graphTheory R).IsComplete ∧ ¬SOP (graphTheory R) ∧
        ¬TP₂ (graphTheory R) ∧ TP (graphTheory R) ∧ GraphLevels.Explicit R := by
  obtain ⟨R,_,ha,hb,_,_,hc,cp,ns,nt,tp,e,_⟩ := graph_with_witnesses
  exact ⟨R,ha,hb,hc,cp,ns,nt,tp,e⟩

theorem example_properties :
    exampleTheory.IsComplete ∧ ¬SOP exampleTheory ∧ ¬TP₂ exampleTheory ∧ TP exampleTheory ∧
    (∀ n, 1 ≤ n → SOPn exampleTheory n) ∧ PathPattern exampleTheory := by
  obtain ⟨R,e,_,_,_,_,_,cp,ns,nt,tp,h,p⟩ := graph_with_witnesses
  rw [← e]
  exact ⟨cp,ns,nt,tp,h.levels,p⟩

/-- The strictness witness for the inclusion in Bailetti's Question 1.1,
using the realization of finite graphs to express positive maximality. -/
theorem example_npm₂ :
    exampleTheory.IsComplete ∧ ¬SOP exampleTheory ∧ ¬PM₂ exampleTheory ∧ SOPn exampleTheory 3 := by
  obtain ⟨hc,hs,ht,_,levels,_⟩ := example_properties
  exact ⟨hc,hs,fun h => ht h.tp₂,levels 3 (by decide)⟩

end SimplicityViaCuts
end
