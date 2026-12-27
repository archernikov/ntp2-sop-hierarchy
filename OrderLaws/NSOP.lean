module
public import OrderLaws.Transfer
public import OrderLaws.NoChains

/-! # The graph has no strict order property -/
@[expose] public section
namespace OrderLaws
open Diagram SimplicityViaCuts

theorem Diagram.Rich.nsop {D : Diagram} (hd : D.Rich) : ¬SOP D.theory := by
  rintro ⟨M,α,β,fa,fb,φ,d,h⟩
  obtain ⟨N,bound⟩ := no_chains φ
  obtain ⟨v,e⟩ := transfer D M φ (fun i : Fin N => d i)
  apply bound D hd v
  intro i j hij
  obtain ⟨sub,x,hx,nx⟩ := h i j hij
  constructor
  · intro a ha
    obtain ⟨b,hb⟩ := same_patterns e a
    exact (hb j).mp (sub b ((hb i).mpr ha))
  · obtain ⟨a,ha⟩ := same_patterns (fun s => (e s).symm) x
    exact ⟨a,(ha j).mpr hx,fun h' => nx ((ha i).mp h')⟩

end OrderLaws
end
