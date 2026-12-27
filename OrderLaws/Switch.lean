module
public import OrderLaws.GoodRow
public import OrderLaws.Interpolate

/-!
# Reversing an inclusion on a pair of columns

Each endpoint has the same internal diagrams on both sides, through
the required finite level. The diagrams between the sides may differ.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
open scoped Classical

variable {α β : Type} {D E : Diagram} {B C : Set ℕ} {k n : ℕ}
  {x : α → ℕ} {y : Bool → β → ℕ} {μ ν : Law World}

theorem endpoint {y : β → ℕ} (hk : k ≤ n)
    (hx : D.list k x = E.list k x) (hy : D.list k y = E.list k y)
    (hb : ∀ i ≤ n, D.Match E B i) (hc : ∀ i ≤ n, D.Match E C i) :
    (D.paint B C E.yes).Near E k (Set.range x ∪ Set.range y) := by
  constructor
  · intro z hz w hw
    rw [equal_eval (D := D.paint B C E.yes) (E := D) rfl]
    rcases hz with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (congrFun hx ⟨j,⟨w,hw⟩⟩).symm
    · exact (congrFun hy ⟨j,⟨w,hw⟩⟩).symm
  · rw [equal_ball (D := D.paint B C E.yes) (E := D) rfl,ball_xy]
    intro i hi a hv hr hs
    change (if Mixed a B C then E.yes a else D.yes a) ↔ _
    have le := hi.le.trans hk
    split
    · rfl
    · next hm =>
      by_cases ha : a.span ⊆ B
      · exact (hb i le).2 a hv hr ha
      · exact (hc i le).2 a hv hr (by_contra fun h' => hm ⟨ha,h'⟩)

theorem reverse_pair [Finite α] [Finite β] {φ : LStar.Formula (α ⊕ β)}
    (h : Detects φ k) (hd : D.Rich) (he : E.Rich) (hk : k ≤ n)
    (r : RowData D n (D.list k x) (D.lists k y))
    (l : Layout D n (D.list k x) (D.lists k y) B C)
    (ld : D.Legal (B ∪ C) μ) (le : E.Legal (B ∪ C) ν)
    (fb : ∀ i ≤ n, E.FreeAt i B (B ∪ C)) (fc : ∀ i ≤ n, E.FreeAt i C (B ∪ C))
    (hb : ∀ i ≤ n, D.Match E B i) (hc : ∀ i ≤ n, D.Match E C i)
    (hx : D.list k x = E.list k x) (hy : D.list k (y false) = E.list k (y false))
    (no : ¬D.instanceOf φ x (y false)) (yes : E.instanceOf φ x (y false))
    (cl : Close μ n (funds n/4) (pairList D k x (y false)) (pairList D k x (y true)))
    (cl' : Close ν n (funds n/4) (pairList D k x (y false)) (pairList D k x (y true))) :
    ∃ z, D.instanceOf φ z (y false) ∧ ¬D.instanceOf φ z (y true) := by
  let P (q) := (D.paint B C q).color k φ x (y false)
  let use (a : Atom) := a ∈ pool (Set.range (D.list k x) ∪ Set.range (D.list k (y false))) n ∧
    Mixed a B C
  have start : ¬P D.yes := fun hs => no ((own_color h hd _ _ _ _).mp hs)
  have stop : P E.yes := (color_iff h he (endpoint hk hx hy hb hc)).mpr yes
  have first (a) (ha : use a) : μ.ev (signCost (D.yes a) a) ≤ funds n/8 := by
    have hm := mixed_cost ld l.left l.right ha.1.1 (ha.1.2.2.trans (l.one false)) ha.2
    exact hm.trans (by linarith [funds_next ((Nat.zero_le _).trans_lt ha.1.2.1),funds_pos n])
  have last (a) (ha : use a) : ν.ev (signCost (E.yes a) a) ≤ funds n/8 := by
    have hm := mixed_cost le fb fc ha.1.1 (ha.1.2.2.trans (l.one false)) ha.2
    exact hm.trans (by linarith [funds_next ((Nat.zero_le _).trans_lt ha.1.2.1),funds_pos n])
  obtain ⟨ρ,lo,hi,⟨t,ht,ht',rfl⟩,neg,pos,loC,hiC⟩ :=
    interpolation P use _ _ start stop (funds_pos _) first last
  let q (b : Bool) := if b then lo else hi
  have near (b) : Close (μ.mix ν t ht ht') n (funds n/4)
      (pairList D k x (y false)) (pairList D k x (y b)) := by
    cases b
    · exact Close.refl _ _ (by linarith [funds_pos n]) _
    · exact cl.mix cl' ht ht'
  have cheap : Cheap D n (D.list k x) (D.lists k y) B C (μ.mix ν t ht ht') false q := by
    intro b p hp a ha hm
    have u : use a := ⟨ha,hm⟩
    have mem : a ∈ pool (Set.range (pairList D k x (y false))) n := by
      rw [pairList,range_sum]; exact ha
    have bd : (μ.mix ν t ht ht').ev (signCost (q b a) a) ≤ funds n/4 := by
      cases b
      · exact hiC a u
      · exact loC a u
    exact ((near b).transport hp.both mem _).trans (by linarith)
  have left := ((ld.restrict Set.subset_union_left).partial n).mix
    (((le.restrict Set.subset_union_left).partial n).copy (fun i hi => (hb i hi).symm)) ht ht'
  have right := ((ld.restrict Set.subset_union_right).partial n).mix
    (((le.restrict Set.subset_union_right).partial n).copy (fun i hi => (hc i hi).symm)) ht ht'
  obtain ⟨z,hz⟩ := realize_colors h hd hk r l left right cheap
  exact ⟨z,(hz false).mpr pos,fun hz' => neg ((hz true).mp hz')⟩

end OrderLaws
end
end
