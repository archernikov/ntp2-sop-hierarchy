module
public import Effective.Compiler
public import OrderLaws.Theory
public import OrderLaws.Generic

/-!
# Decision procedures for the two theories

The two Boolean functions are computable Lean definitions. Their
correctness statements refer to the complete theories.
The expansion is given in its integer presentation,
with language isomorphism languages. The graph uses the original G.

The enumeration of finite diagrams in this proof is far too large for
practical use. These are decision procedures in the sense of computability.
-/
@[expose] public section
namespace OrderLaws.Effective
open FirstOrder FirstOrder.Language

def initial : Table := ⟨fun _ => 0,fun _ => false⟩

def decideExpansion (σ : Indexed.Sentence) : Bool :=
  (compile σ).run initial Fin.elim0

def decideGraph (σ : G.Sentence) : Bool :=
  decideExpansion (graph.onSentence σ)

theorem expansion_correct (σ : Indexed.Sentence) :
    decideExpansion σ = true ↔ decode.onSentence σ ∈ exampleExpansion := by
  obtain ⟨D,hd⟩ := exists_rich
  rw [← hd.expansion_eq]
  have h : initial.diagram.Near D (compile σ).depth (Set.range (Fin.elim0 : Fin 0 → ℕ)) :=
    (Diagram.near_empty _ _ _).mono le_rfl (by rintro _ ⟨i,_⟩; exact Fin.elim0 i)
  change _ ↔ @Sentence.Realize LStar ℕ D.expansion (decode.onSentence σ)
  rw [decideExpansion,correct σ _ _ _ hd h]
  unfold Diagram.sat Sentence.Realize Formula.Realize
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

theorem graph_correct (σ : G.Sentence) :
    decideGraph σ = true ↔ σ ∈ exampleTheory := by
  rw [decideGraph, expansion_correct]
  change (decode.onBoundedFormula ∘ graph.onBoundedFormula) σ ∈ exampleExpansion ↔
    includeGraph.onBoundedFormula σ ∈ exampleExpansion
  rw [← LHom.comp_onBoundedFormula, graph_commutes]

def expansionMembership (σ : Indexed.Sentence) :
    Decidable (decode.onSentence σ ∈ exampleExpansion) :=
  decidable_of_iff _ (expansion_correct σ)

def graphMembership (σ : G.Sentence) : Decidable (σ ∈ exampleTheory) :=
  decidable_of_iff _ (graph_correct σ)

end OrderLaws.Effective
end
