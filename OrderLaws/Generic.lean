module
public import OrderLaws.Tickets

/-! # Existence of a countable rich structure -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram

theorem rich_over (U : Piece) : ∃ D : Diagram, D.Extends U.D U.S ∧ D.Rich := by
  obtain ⟨f,e,inc,enough,meet⟩ := Piece.stages U
  let D : Diagram :=
    ⟨fun n j x => (f (x+1)).D.f n j x,
      fun a => ∃ i, a.span ⊆ (f i).S ∧ (f i).D.yes a⟩
  have ext (i : ℕ) : D.Extends (f i).D (f i).S := by
    constructor
    · intro n a hv hr hs
      constructor
      · exact fun y => ⟨i,hs,y⟩
      · rintro ⟨j,hj,y⟩
        rcases le_total i j with h|h
        · exact ((inc _ _ h).2.1 n a hv hr hs).mpr y
        · exact ((inc _ _ h).2.1 n a hv hr hj).mp y
    · intro n j x hx
      rcases le_total i (x+1) with h|h
      · exact (inc _ _ h).2.2 n j x hx
      · exact ((inc _ _ h).2.2 n j x (enough x)).symm
  refine ⟨D,by rw [← e]; exact ext 0,?_,?_⟩
  · intro S hs
    obtain ⟨k,hk⟩ := hs.bddAbove
    have sub : S ⊆ (f (k+1)).S :=
      fun x hx => (inc _ _ (Nat.succ_le_succ (hk hx))).1 (enough x)
    obtain ⟨μ,hμ⟩ := (f (k+1)).legal.restrict sub
    exact ⟨μ,hμ.copy (fun n => (((ext _).alike n).restrict sub).weak) (fun _ _ => rfl)⟩
  · intro Q C A n req agree
    have ha := req.finite.subset req.inside
    have g (b c : Finset ℕ) (hb : (b : Set ℕ) = C) (hc : (c : Set ℕ) = A) :
        ∃ i, A ⊆ (f i).S ∧
          ((∀ j ≤ n, Q.Alike (f i).D A j) →
            ∃ p : Perm, Fixes p A ∧ p '' C ⊆ (f i).S ∧
              ∀ j < n, Q.Trace ((f i).D.pull p) C j) := by
      obtain ⟨i,h⟩ := meet (ticket b c n Q)
      subst C A
      exact ⟨i,h.1,h.2 Q req rfl⟩
    obtain ⟨i,sub,realize⟩ := g req.finite.toFinset ha.toFinset
      req.finite.coe_toFinset ha.coe_toFinset
    have agrees (j) (hj : j ≤ n) : Q.Alike (f i).D A j :=
      (agree j hj).trans (((ext i).alike j).restrict sub).symm
    obtain ⟨p,hp,sub',tr⟩ := realize agrees
    exact ⟨p,hp,fun j hj =>
      (tr _ hj).trans ((((ext i).alike j).1.restrict sub').pull p)⟩

theorem exists_rich : ∃ D : Diagram, D.Rich := by
  obtain ⟨D,_,h⟩ := rich_over Piece.start
  exact ⟨D,h⟩

end OrderLaws
end
end
