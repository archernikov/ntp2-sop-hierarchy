module
public import OrderLaws.NSOP
public import OrderLaws.NTP
public import OrderLaws.Completion
public import OrderLaws.Pentagon

/-!
# The example in the expanded language and its graph reduct

See exampleExpansion_iff and exampleTheory_iff for the respective
descriptions as sets of consequences of Schemes.axioms, and
exampleExpansion_qe for elimination of quantifiers. The statement
Schemes.model_completion uses the two schemes directly.
-/

public section
namespace OrderLaws
open SimplicityViaCuts

theorem exampleExpansion_properties :
    exampleExpansion.IsComplete ∧ ¬SOP exampleExpansion ∧ ¬TP₂ exampleExpansion := by
  obtain ⟨D,h⟩ := exists_rich
  rw [← h.expansion_eq]
  exact ⟨D.star_complete,h.star_nsop,h.star_ntp₂⟩

end OrderLaws
end
