module
public import OrderLaws.Color

/-! # Simultaneous realization of the prescribed colors -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
open scoped Classical

variable {α β I : Type} {D : Diagram} {B C : Set ℕ} {k n : ℕ}
  {x : α → ℕ} {y : I → β → ℕ} {μ : Law World}

def Diagram.lists (D : Diagram) (k : ℕ) (y : I → β → ℕ) (i : I) := D.list k (y i)

theorem realize_colors [Finite I] [Finite α] [Finite β]
    {φ : LStar.Formula (α ⊕ β)} (h : Detects φ k) (hd : D.Rich) (hk : k ≤ n)
    (r : RowData D n (D.list k x) (D.lists k y))
    (l : Layout D n (D.list k x) (D.lists k y) B C)
    (hb : D.Partial B n μ) (hc : D.Partial C n μ) {i : I} {q : I → Atom → Prop}
    (cost : Cheap D n (D.list k x) (D.lists k y) B C μ i q) :
    ∃ z, ∀ j, D.instanceOf φ z (y j) ↔ (D.paint B C (q j)).color k φ x (y i) := by
  let X := D.list k x
  let Y := D.lists k y
  choose ps move using r.move i
  obtain ⟨σ,small,eq⟩ := prescribe l cost move
  have hf : (B ∪ C).Finite := by rw [l.cover]; exact scope_finite _ _
  have size : (B ∪ C).ncard ≤ n := by rw [l.cover]; exact r.fits
  obtain ⟨p,hp,htr⟩ := hd.reassign hf size l.left hb hc small
  refine ⟨p ∘ x,?_⟩
  intro j
  let P := D.patch B C n μ σ
  have mx : Carries (ps j) X X := (move j).fixes.carries Set.Subset.rfl
  have my : Carries (ps j) (Y i) (Y j) := (move j).params
  have sig (a : Atom) (ha : a ∈ pool (Set.range X ∪ Set.range (Y i)) k) :
      (D.paint B C (q j)).yes a ↔ P.yes (a.go (ps j)) := by
    have ho : a ∈ pool (Set.range X ∪ Set.range (Y i)) n := ⟨ha.1,ha.2.1.trans_le hk,ha.2.2⟩
    have hr : (a.go (ps j)).rank < n := ho.2.1
    rw [show P.yes (a.go (ps j)) = _ from D.patch_eq B C n μ σ hr,
      (move j).mixed l ho.2.2]
    change (if Mixed a B C then q j a else D.yes a) ↔ _
    split
    · next hm => rw [eq j a ho hm]
    · next hm => exact ((move j).same_sign r l ho hm).symm
  have h₁ : (D.paint B C (q j)).Near (P.pull (ps j)) k (Set.range x ∪ Set.range (y i)) :=
    near_transport (D := D) (x' := x) (y' := y j) rfl rfl mx my sig
  have h₂ : P.Near (D.pull p) k (ps j '' (Set.range x ∪ Set.range (y i))) := by
    rw [Set.image_union,mx.base.image,my.base.image]
    apply D.near_patch _ _ _ _ _ hk _ p htr
    rw [ball_xy]
    exact l.one j
  have rel := color_iff h ((hd.pull p).pull (ps j)) (h₁.trans (h₂.pull (ps j)))
  have fy : p ∘ y j = y j :=
    (hp.carries (((D.into_ball k k).trans ((D.term_range k k (y j)).ge)).trans
      ((entries_sub Y j).trans l.params))).comp
  rw [holds_pull,mx.base.comp,my.base.comp,holds_pull,fy] at rel
  exact rel.symm

end OrderLaws
end
end
