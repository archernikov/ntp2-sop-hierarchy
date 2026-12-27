module
public import OrderLaws.Blocks

/-! # Only boundedly many rows can meet forbidden points off their roots -/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
variable {K : Type} {n b k r : ℕ} {W : Set ℕ} {U : Fin b → Fin k → K → ℕ}

theorem clean (h : Across U) (hf : W.Finite) (size : r + W.ncard ≤ b) :
    ∃ s : Fin r → Fin b, Function.Injective s ∧ ∀ i, Avoids (U (s i)) W := by
  let S := {i | Avoids (U i) W}
  have := hf.to_subtype
  have bad (i : ↥Sᶜ) : ∃ x : ↥W, x.val ∈ entries (U i) ∧ x.val ∉ root (U i) := by
    have no : ¬Avoids (U i.val) W := i.2
    unfold Avoids at no
    push Not at no
    obtain ⟨x,hx,hw,hn⟩ := no
    exact ⟨⟨x,hw⟩,hx,hn⟩
  choose w hw using bad
  have inj : Function.Injective w := by
    intro i j he
    by_contra ne
    have e : i.val ≠ j.val := fun h' => ne (Subtype.ext h')
    exact (hw i).2 (h _ _ e _ (hw i).1 (he.symm ▸ (hw j).1))
  have bound := Nat.card_le_card_of_injective w inj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at bound
  have card := Set.ncard_add_ncard_compl S
  rw [Nat.card_fin] at card
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := ↥S)
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; omega)
  exact ⟨fun i => (s i).val,Subtype.val_injective.comp s.injective,fun i => (s i).property⟩

end OrderLaws
end
end
