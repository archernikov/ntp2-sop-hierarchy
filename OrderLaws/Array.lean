module
public import OrderLaws.Transfer

/-! # Finite rectangular consequences of the second tree property -/
@[expose] public section
namespace OrderLaws
open SimplicityViaCuts

def ArrayPattern {X Y : Type} (R : X → Y → Prop) (k : ℕ) {b N : ℕ}
    (d : Fin b → Fin N → Y) :=
  (∀ i, ∀ g : Fin k → Fin N, StrictMono g → ¬∃ x, ∀ j, R x (d i (g j))) ∧
  ∀ f : Fin b → Fin N, ∃ x, ∀ i, R x (d i (f i))

theorem finite_arrays {D : Diagram} (h : TP₂ D.theory) :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (φ : G.Formula (α ⊕ β)) (k : ℕ),
      2 ≤ k ∧ ∀ b N, ∃ d : Fin b → Fin N → β → ℕ, ArrayPattern (D.holds φ) k d := by
  obtain ⟨M,α,β,fa,fb,φ,d,k,hk,bad,good⟩ := h
  refine ⟨α,β,fa,fb,φ,k,hk,?_⟩
  intro b N
  let y (u : Fin b × Fin N) := d u.1 u.2
  obtain ⟨v,hv⟩ := transfer D M φ y
  refine ⟨fun i j => v (i,j),?_,?_⟩
  · rintro i g hg ⟨a,ha⟩
    obtain ⟨x,hx⟩ := same_patterns hv a
    exact bad i (Fin.val ∘ g) (Fin.val_strictMono.comp hg)
      ⟨x,fun j => (hx (i,g j)).mpr (ha j)⟩
  · intro f
    let F (i : ℕ) := if h : i < b then (f ⟨i,h⟩).val else 0
    obtain ⟨x,hx⟩ := good F b
    obtain ⟨a,ha⟩ := same_patterns (fun s => (hv s).symm) x
    refine ⟨a,fun i => (ha (i,f i)).mpr ?_⟩
    simpa only [F,dite_eq_left i.isLt] using hx i i.isLt

end OrderLaws
end
