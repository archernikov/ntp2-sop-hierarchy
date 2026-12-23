module
public import Cuts.Stretch

/-!
Unary chains of arbitrary length. This proves the one-variable
conclusion for type-definable families and its characterization of
nonsimplicity in NTP₂, with no countability assumption on the language.
-/

open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {L : Language.{0,0}} {T : L.Theory} {M α β : Type} [L.Structure M]

theorem Fam.uniform [Nonempty M] [Finite α] {P : (α → M) → (β → M) → Prop}
    (h : Fam L P) : Uniform L P := by
  classical
  obtain ⟨_,t,hp⟩ := h.depends
  let g := fun (i : β) => if hi : i ∈ t then some (⟨i,hi⟩ : t) else none
  let c := fun (a : β → M) (j : Option t) => Option.elim j (Classical.arbitrary M) (a ∘ Subtype.val)
  have hq : Fam L (fun x (v : Option t → M) => P x (v ∘ g)) :=
    Fam.mk (h.app Sum.inl (Sum.inr ∘ g))
  obtain ⟨φ,hφ⟩ := hq
  exact ⟨_,inferInstance,φ,c,fun x y => (hφ x _).trans
    (hp x x _ y (fun _ _ => rfl) (fun i hi => by simp [c,g,hi]))⟩

theorem Scaled.cycles [Finite α] [Nonempty M] [M ⊨ T]
    {φ : ℕ → L.Formula (α ⊕ β)} {a : ℕ → β → M} (h : Scaled φ a)
    (n : ℕ) : CycleSOP T (n+1) := by
  let P (i : Fin (n+1)) := Holds (M := M) (φ i.val)
  obtain ⟨γ,hγ,Q,c,hQ,hc⟩ := Uniform.bundle (P := P) (L := L)
    (fun i => (Fam.holds (φ i.val)).uniform)
  refine (step_def hQ).ordered ⟨⟨c ∘ a,?_⟩,no_return Q⟩
  intro i j hij
  obtain ⟨hp,x,hx,hn⟩ := h i j hij
  exact ⟨fun k y hy => (hc _ _ _).mpr (hp k.val y ((hc _ _ _).mp hy)),
    x,(hc _ _ _).mpr (hx n),fun h' => hn ((hc _ _ _).mp h')⟩

theorem TypeOrder.cycles (h : TypeOrder T) (n : ℕ) : CycleSOP T (n+1) := by
  obtain ⟨M,hM⟩ := h.single
  obtain ⟨_,_,_,_,hs⟩ := hM.stretch (T := T)
  obtain ⟨_,_,_,ha⟩ := hs ℕ
  exact Scaled.cycles ha n

theorem TypeOrder.tp (h : TypeOrder T) : TP T := sopn_tp le_rfl (h.cycles 2)

theorem Stairs.unbounded [Nonempty M] [M ⊨ T] [Finite α] (h : Stairs L M α) :
    ∃ (β : Type) (_ : Countable β) (φ : ℕ → L.Formula (α ⊕ β)), Unbounded T φ := by
  obtain ⟨β,hβ,φ,_,hs⟩ := h.stretch (T := T)
  refine ⟨β,hβ,φ,?_⟩
  intro I _
  obtain ⟨N,c,_,hc⟩ := hs I
  exact ⟨N,c,hc.increasing⟩

/-- Any unbounded chain of type-definable sections yields one
defined by a countable partial type in a singleton object variable. -/
theorem unary_reduction (T : L.Theory) : TypeOrder T ↔ UnaryOrder T := by
  constructor
  · intro h
    obtain ⟨N,hs⟩ := h.single
    exact hs.unbounded
  · rintro ⟨β,_,φ,h⟩
    exact ⟨Unit,β,ℕ,φ,h⟩

/-- The singleton characterization of nonsimplicity from Section 5. -/
theorem unary_chain (T : L.Theory) (nt : ¬ TP₂ T) : TP T ↔ UnaryOrder T := by
  constructor
  · intro ht
    apply with_ladder nt ht
    intro N _ _ _ γ _ E hE _ H
    exact (H.stairs hE).single.unbounded
  · exact fun h => ((unary_reduction T).mpr h).tp

end
end SimplicityViaCuts
