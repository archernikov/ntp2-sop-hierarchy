module
public import OrderLaws.Transfer
public import OrderLaws.NoChains

/-! # The graph has no strict order property -/
@[expose] public section
namespace OrderLaws
open Diagram SimplicityViaCuts

theorem Diagram.Rich.nsop_of_interprets {D : Diagram} (hd : D.Rich)
    {L : FirstOrder.Language.{0,0}} [L.Structure ℕ] (read : D.Interprets L) :
    ¬SOP (L.completeTheory ℕ) := by
  rintro ⟨M,α,β,fa,fb,φ,d,h⟩
  obtain ⟨ψ,g⟩ := read φ
  obtain ⟨N,bound⟩ := no_chains ψ
  obtain ⟨v,e⟩ := transfer M φ (fun i : Fin N => d i)
  rw [← g] at e
  apply bound D hd v
  intro i j hij
  obtain ⟨sub,x,hx,nx⟩ := h i j hij
  constructor
  · intro a ha
    obtain ⟨b,hb⟩ := same_patterns e a
    exact (hb j).mp (sub b ((hb i).mpr ha))
  · obtain ⟨a,ha⟩ := same_patterns (fun s => (e s).symm) x
    exact ⟨a,(ha j).mpr hx,fun h' => nx ((ha i).mp h')⟩

theorem Diagram.Rich.nsop {D : Diagram} (hd : D.Rich) : ¬SOP D.theory :=
  letI := D.graph
  hd.nsop_of_interprets D.interprets_graph

theorem Diagram.Rich.star_nsop {D : Diagram} (hd : D.Rich) : ¬SOP D.starTheory :=
  letI := D.expansion
  hd.nsop_of_interprets D.interprets_star

end OrderLaws
end
