module
public import OrderLaws.Rich

/-! # Building finite closed pieces -/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
open Diagram

theorem Diagram.Viable.rule {D : Diagram} {S : Set ℕ} (h : D.Viable S) (i : ℕ) :
    D.Rule S i := h.choose_spec.2 i

def natOrder : World := ⟨(· < ·),Nat.lt_irrefl,lt_trans,Nat.lt_or_gt_of_ne⟩

theorem ordinary_valid (μ : Law World) (S : Set ℕ) :
    (Diagram.mk (fun _ _ x => x) (ordinary μ)).Legal S μ := by
  let D : Diagram := ⟨fun _ _ x => x,ordinary μ⟩
  have low (a : Atom) : μ.ev (D.cost a) ≤ 0 := sign_ordinary μ a
  have hp : D.Paid S μ :=
    fun a _ _ => D.paid_of_before ((low a).trans (D.before_nonneg a 0))
  refine ⟨hp,fun i => D.check hp ?_⟩
  intro L A _ ne _ hl
  obtain ⟨a,ha⟩ := ne
  exact (D.not_large ((low a).trans (D.before_nonneg a i)) (hl a ha)).elim

structure Piece where
  S : Set ℕ
  D : Diagram
  room : Room S
  closed : D.Closed S
  legal : D.Viable S

namespace Piece

def start : Piece where
  S := ∅
  D := ⟨fun _ _ x => x,ordinary (Law.pure natOrder)⟩
  room := ⟨0,fun _ _ hx => hx.elim⟩
  closed := fun _ _ _ hx => hx.elim
  legal := ⟨_,ordinary_valid _ _⟩

def Next (U V : Piece) := U.S ⊆ V.S ∧ V.D.Extends U.D U.S

variable {U V W : Piece} {Q : Diagram} {A B C : Set ℕ} {n : ℕ}

theorem Next.refl (U : Piece) : U.Next U :=
  ⟨Set.Subset.rfl, fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ => rfl⟩

theorem Next.trans (h : U.Next V) (k : V.Next W) : U.Next W :=
  ⟨h.1.trans k.1,fun i a ha hr hs =>
    (h.2.1 i a ha hr hs).trans (k.2.1 i a ha hr (hs.trans h.1)),
   fun i j x hx => (k.2.2 i j x (h.1 hx)).trans (h.2.2 i j x hx)⟩

theorem enlarge (U : Piece) (hs : C.Finite) : ∃ V, Next U V ∧ C ⊆ V.S := by
  let Z := C \ U.S
  let Q := U.D.blank (Law.pure natOrder)
  have r : Q.Request Z (U.S ∩ Z) Z.ncard := by
    rw [show U.S ∩ Z = ∅ from Set.inter_sdiff_self _ _]
    exact ⟨hs.sdiff,le_rfl,Set.empty_subset _,
      fun i _ => (blank_viable (U.legal.restrict (Set.empty_subset _)) _ _).rule i,
      fun _ _ _ hx => hx.elim⟩
  have same (i) (_ : i ≤ Z.ncard) : Q.Alike U.D (U.S ∩ Z) i := by
    rw [show U.S ∩ Z = ∅ from Set.inter_sdiff_self _ _]
    exact blank_empty _ _ _
  obtain ⟨E,he,cl,ok,_⟩ := extend r U.closed U.legal same
  refine ⟨⟨_,E,U.room.add r.finite,cl,ok⟩,⟨Set.subset_union_left,he⟩,?_⟩
  change C ⊆ U.S ∪ (C \ U.S)
  rw [Set.union_sdiff_self]
  exact Set.subset_union_right

theorem realize (U : Piece) (h : Q.Request C A n) (ha : A ⊆ U.S)
    (agree : ∀ i ≤ n, Q.Alike U.D A i) :
    ∃ V : Piece, U.Next V ∧ ∃ p : Perm, Fixes p A ∧ p '' C ⊆ V.S ∧
      ∀ i < n, Q.Trace (V.D.pull p) C i := by
  obtain ⟨p,hp,meet⟩ := fresh_copy h.finite U.room h.inside ha
  have req : (Q.pull p.symm).Request (p '' C) (U.S ∩ p '' C) n := by
    rw [meet,← hp.image]
    exact h.pull p.symm
  have eq (i) (hi : i ≤ n) : (Q.pull p.symm).Alike U.D (U.S ∩ p '' C) i := by
    rw [meet]
    exact (Q.alike_fixed hp.inv i).symm.trans (agree i hi)
  obtain ⟨E,ext,cl,ok,eye⟩ := extend req U.closed U.legal eq
  refine ⟨⟨_,E,U.room.add req.finite,cl,ok⟩,⟨Set.subset_union_left,ext⟩,
    p,hp,Set.subset_union_right,?_⟩
  intro i hi
  simpa using (eye i hi).pull p

end Piece
end OrderLaws
end
end
