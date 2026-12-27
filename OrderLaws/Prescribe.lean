module
public import OrderLaws.Moves

/-! # Consistency of sign prescriptions in different columns -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
open scoped Classical
variable {I J K : Type} {n : ℕ} {D : Diagram} {X : J → ℕ} {Y : I → K → ℕ}
  {B C : Set ℕ} {μ : Law World} {i j : I} {a : Atom} {p : Perm}

theorem Layout.one (l : Layout D n X Y B C) (i : I) :
    Set.range X ∪ Set.range (Y i) ⊆ B ∪ C :=
  Set.union_subset (l.wit.trans Set.subset_union_right)
    (((entries_sub _ _).trans l.params).trans Set.subset_union_left)

theorem Layout.unique (l : Layout D n X Y B C)
    (hm : Mixed a B C) (hi : a.span ⊆ Set.range X ∪ Set.range (Y i))
    (hj : a.span ⊆ Set.range X ∪ Set.range (Y j)) : i = j := by
  by_contra h
  obtain ⟨x,hx,hc⟩ := Set.not_subset.mp hm.2
  have hv : x ∉ Set.range X := fun e => hc (l.wit e)
  exact hc (l.common i j h x ((hi hx).resolve_left hv) ((hj hx).resolve_left hv))

theorem Move.supp (m : Move D n X Y i j p)
    (hs : a.span ⊆ Set.range X ∪ Set.range (Y i)) :
    (a.go p).span ⊆ Set.range X ∪ Set.range (Y j) := by
  rw [Atom.go_span,← range_sum,← m.both.image,range_sum]
  exact Set.image_mono hs

theorem Move.pool (m : Move D n X Y i j p)
    (h : a ∈ pool (Set.range X ∪ Set.range (Y i)) n) :
    a.go p ∈ pool (Set.range X ∪ Set.range (Y j)) n :=
  ⟨h.1,h.2.1,m.supp h.2.2⟩

/-- The input signs are indexed in the reference column `i`. -/
def Cheap (D : Diagram) (n : ℕ) (X : J → ℕ) (Y : I → K → ℕ)
    (B C : Set ℕ) (μ : Law World) (i : I) (q : I → Atom → Prop) :=
  ∀ j p, Move D n X Y i j p → ∀ a ∈ pool (Set.range X ∪ Set.range (Y i)) n,
    Mixed a B C → μ.ev (signCost (q j a) (a.go p)) ≤ funds n/2

theorem prescribe (l : Layout D n X Y B C)
    {q : I → Atom → Prop} (h : Cheap D n X Y B C μ i q)
    {ps : I → Perm} (move : ∀ j, Move D n X Y i j (ps j)) :
    ∃ σ : Atom → Prop,
      (∀ a ∈ pool (B ∪ C) n, Mixed a B C → μ.ev (signCost (σ a) a) ≤ funds n / 2) ∧
      (∀ j, ∀ a ∈ pool (Set.range X ∪ Set.range (Y i)) n, Mixed a B C →
        σ (a.go (ps j)) = q j a) := by
  let used (a : Atom) := ∃ j, a.span ⊆ Set.range X ∪ Set.range (Y j)
  let σ (a : Atom) :=
    if h : used a then q h.choose (a.go (ps h.choose).symm) else ordinary μ a
  have eq (j) (a : Atom) (hm : Mixed a B C)
      (hs : a.span ⊆ Set.range X ∪ Set.range (Y j)) :
      σ a = q j (a.go (ps j).symm) := by
    have hu : used a := ⟨j,hs⟩
    unfold σ
    rw [dite_eq_left hu,l.unique hm hu.choose_spec hs]
  refine ⟨σ,?_,?_⟩
  · intro a ha hm
    by_cases hu : used a
    · obtain ⟨j,hj⟩ := hu
      rw [eq _ _ hm hj]
      have b := (move j).inv.pool (a := a) ⟨ha.1,ha.2.1,hj⟩
      have ho := h j _ (move j) _ b (((move j).inv.mixed l hj).mpr hm)
      rwa [show (a.go (ps j).symm).go (ps j) = a from a.go_symm (ps j).symm] at ho
    · unfold σ
      rw [dite_eq_right hu]
      exact (sign_ordinary _ _).trans (by linarith [funds_pos n])
  · intro j a ha hm
    have s := (move j).supp ha.2.2
    rw [eq j _ (((move j).mixed l ha.2.2).mpr hm) s,Atom.go_symm]

end OrderLaws
end
end
