module
public import OrderLaws.LocalFormulas

/-!
# The theory in the language with one binary relation

The sentence theory of the graph is independent of all choices in the
countable construction. For a sentence the finite set of parameters in
the local determination theorem is empty, so any two rich diagrams agree.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open FirstOrder FirstOrder.Language SimplicityViaCuts

/-- The common theory of the rich expansions. -/
def exampleExpansion : LStar.Theory :=
  {σ | ∀ D : Diagram, D.Rich → σ ∈ D.starTheory}

/-- The graph consequences of the theory of the expansion. -/
def exampleTheory : G.Theory :=
  {σ | includeGraph.onSentence σ ∈ exampleExpansion}

namespace Diagram
variable {D E : Diagram}

theorem near_empty (D E : Diagram) (k : ℕ) : D.Near E k ∅ := by
  refine ⟨fun _ hx => hx.elim,?_⟩
  intro i hi a hv _ hs
  obtain ⟨x,hx⟩ := Atom.supported hv
  obtain ⟨_,h,_⟩ := hs hx
  exact h.elim

theorem Rich.same_expansion (h : D.Rich) (g : E.Rich) :
    D.starTheory = E.starTheory := by
  ext σ
  obtain ⟨k,b⟩ := local_bounded σ
  change @Sentence.Realize LStar ℕ D.expansion σ ↔ @Sentence.Realize LStar ℕ E.expansion σ
  unfold Sentence.Realize Formula.Realize
  have near (u : Empty → ℕ) (v : Fin 0 → ℕ) : D.Near E k (Set.range u ∪ Set.range v) := by
    apply (near_empty D E k).mono le_rfl
    rintro _ (⟨i,_⟩|⟨i,_⟩)
    · exact i.elim
    · exact Fin.elim0 i
  exact b D E h g _ _ (near _ _)

theorem Rich.expansion_eq (h : D.Rich) : D.starTheory = exampleExpansion := by
  ext σ
  constructor
  · intro hs E he
    rwa [← h.same_expansion he]
  · exact fun hs => hs D h

theorem Rich.theory_eq (h : D.Rich) : graphTheory D.R = exampleTheory := by
  let := D.graph
  let := D.expansion
  have := D.expansionOn
  ext σ
  change (ℕ ⊨ σ) ↔ includeGraph.onSentence σ ∈ exampleExpansion
  rw [← h.expansion_eq]
  exact (includeGraph.realize_onSentence ℕ σ).symm

theorem Rich.same_theory (h : D.Rich) (g : E.Rich) :
    graphTheory D.R = graphTheory E.R := h.theory_eq.trans g.theory_eq.symm

end Diagram

theorem exampleExpansion_complete : exampleExpansion.IsComplete := by
  obtain ⟨D,h⟩ := exists_rich
  rw [← h.expansion_eq]
  exact D.star_complete

theorem exampleTheory_complete : exampleTheory.IsComplete := by
  obtain ⟨D,h⟩ := exists_rich
  rw [← h.theory_eq]
  exact D.complete

end OrderLaws
end
end
