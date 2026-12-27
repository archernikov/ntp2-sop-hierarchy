module
public import OrderLaws.Array
public import OrderLaws.Clean
public import OrderLaws.Gaps

/-!
# The graph has no second tree property

The number of required rows is fixed first. Then we choose a sufficiently
large number of columns. We sample only a finite set of vertices, containing
the values of the terms of all chosen transversal witnesses and all entries.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram SimplicityViaCuts
open scoped Classical

variable {D : Diagram} {α β : Type} [Finite α] [Finite β] {k n : ℕ}

theorem no_arrays (hd : D.Rich) {φ : LStar.Formula (α ⊕ β)} (h : Detects φ k)
    (l : ℕ) (hl : 2 ≤ l) (hk : k ≤ n) (hn : 0 < n)
    (size : Nat.card (Slots α k) + Nat.card (Fin l) * Nat.card (Slots β k) ≤ n) :
    ∃ b N, ∀ d : Fin b → Fin N → β → ℕ, ¬ArrayPattern (D.instanceOf φ) l d := by
  let I := Slots α k
  let J := Slots β k
  let ε := funds n/16
  have he : 0 < ε := by unfold ε; linarith [funds_pos n]
  have he' : ε ≤ 1 := by
    have hu : funds n ≤ 1/100 := funds_small n
    unfold ε
    linarith
  obtain ⟨r,_,good⟩ := close_row_size I J n ε he he'
  let b := r + watchSize I n
  obtain ⟨L,fin,bin,hbin⟩ := bins (I ⊕ J) n he
  obtain ⟨N,sub⟩ := thin (More J n) (Set (Fin b → L)) b l n
  refine ⟨b,N,?_⟩
  intro d ar
  let A := Fin b → Fin N
  choose p hp using ar.2
  let X (a : A) := D.list k (p a)
  let Y (i) := D.lists k (d i)
  let U (i) := expand D n (Y i)
  let S := entries X ∪ entries (Function.uncurry Y)
  have hs : S.Finite := (entries_finite X).union (entries_finite _)
  obtain ⟨μ,leg⟩ := hd.1 S hs
  let color := options μ bin X Y
  obtain ⟨e,mono,hom,un,sep,across⟩ := sub D U color
  let z : Fin l := ⟨0,by omega⟩
  let a : A := fun i => e i z
  let W := watch D n (X a)
  have fw : W.Finite := D.ball_finite _ _ (Set.finite_range _)
  have room : r + W.ncard ≤ b := Nat.add_le_add_left (watch_size _ _ _) _
  obtain ⟨s,inj,avoid⟩ := clean across fw room
  have can : CanMove μ n ε X (fun i => Y i ∘ e i) z := canMove_of_options hbin hom z
  obtain ⟨u,close⟩ := good μ A l X _ z (can.select inj) a
  let i := s u
  let y := d i ∘ e i
  have row : RowData D n (X a) (Y i ∘ e i) :=
    ⟨hn,(scope_card _ _).trans size,un i,sep i,avoid u⟩
  have sr : scope (X a) (Y i ∘ e i) ⊆ S := by
    rintro x (hv|⟨j,hj⟩)
    · exact Or.inl ⟨a,hv⟩
    · exact Or.inr ⟨(i,e i j),hj⟩
  have near (j) : Close μ n (funds n/4)
      (pairList D k (p a) (y z)) (pairList D k (p a) (y j)) := by
    rw [show funds n/4 = 4*ε by unfold ε; ring]
    exact close j
  obtain ⟨w,hw⟩ := good_row (x := p a) (y := y) h hd hk row
    (leg.restrict sr) (hp a i) near
  exact ar.1 i (e i) (mono i) ⟨w,hw⟩

theorem Diagram.Rich.ntp₂_of_interprets (hd : D.Rich) {L : FirstOrder.Language.{0,0}}
    [L.Structure ℕ] (read : D.Interprets L) : ¬TP₂ (L.completeTheory ℕ) := by
  intro h
  obtain ⟨α,β,fa,fb,φ,l,hl,arr⟩ := finite_arrays read h
  obtain ⟨k,hk⟩ := detects φ
  let n := k + (Nat.card (Slots α k) + Nat.card (Fin l) * Nat.card (Slots β k)) + 1
  obtain ⟨b,N,hb⟩ := no_arrays (n := n) hd hk l hl
    (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
  obtain ⟨d,ha⟩ := arr b N
  exact hb d ha

theorem Diagram.Rich.ntp₂ (hd : D.Rich) : ¬TP₂ D.theory :=
  letI := D.graph
  hd.ntp₂_of_interprets D.interprets_graph

theorem Diagram.Rich.star_ntp₂ (hd : D.Rich) : ¬TP₂ D.starTheory :=
  letI := D.expansion
  hd.ntp₂_of_interprets D.interprets_star

end OrderLaws
end
end
