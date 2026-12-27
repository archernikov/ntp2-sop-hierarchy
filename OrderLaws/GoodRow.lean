module
public import OrderLaws.Realize

/-! # A row with close statistics cannot be inconsistent -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
variable {α β I : Type} {D : Diagram} {k n : ℕ}
  {x : α → ℕ} {y : I → β → ℕ} {μ : Law World}

def pairList (D : Diagram) (k : ℕ) (x : α → ℕ) (y : β → ℕ) :=
  Sum.elim (D.list k x) (D.list k y)

theorem good_row [Finite I] [Finite α] [Finite β]
    {φ : LStar.Formula (α ⊕ β)} (h : Detects φ k) (hd : D.Rich) (hk : k ≤ n)
    (r : RowData D n (D.list k x) (D.lists k y))
    (hl : D.Legal (scope (D.list k x) (D.lists k y)) μ)
    {i : I} (trueAt : D.instanceOf φ x (y i))
    (close : ∀ j, Close μ n (funds n/4) (pairList D k x (y i)) (pairList D k x (y j))) :
    ∃ z, ∀ j, D.instanceOf φ z (y j) := by
  obtain ⟨B,C,l⟩ := r.layout
  rw [← l.cover] at hl
  have small : Cheap D n (D.list k x) (D.lists k y) B C μ i (fun _ => D.yes) := by
    intro j p hp a ha hm
    have old := mixed_cost hl l.left l.right ha.1 (ha.2.2.trans (l.one i)) hm
    have mem : a ∈ pool (Set.range (pairList D k x (y i))) n := by
      rw [pairList,range_sum]
      exact ha
    have e := (close j).transport hp.both mem (D.yes a)
    change μ.ev (signCost (D.yes a) (a.go p)) ≤ μ.ev (D.cost a) + funds n / 4 at e
    linarith [funds_next ((Nat.zero_le _).trans_lt ha.2.1),funds_pos n]
  obtain ⟨z,hz⟩ := realize_colors h hd hk r l
    ((hl.restrict Set.subset_union_left).partial n)
    ((hl.restrict Set.subset_union_right).partial n) small
  exact ⟨z,fun j => (hz j).mpr ((own_color h hd B C x _).mpr trueAt)⟩

end OrderLaws
end
end
