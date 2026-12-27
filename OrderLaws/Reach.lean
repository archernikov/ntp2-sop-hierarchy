module
public import OrderLaws.Paths

/-!
# Reaching vertices by paths that stay in a given finite set
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
variable {S T U : Set ℕ} {D : Diagram} {m n k : ℕ}

theorem eval_append (D : Diagram) (x) (v w : Word) :
    D.eval x (v ++ w) = D.eval (D.eval x w) v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.cons_append,eval_cons,ih,eval_cons]

theorem ball_ball (D : Diagram) (k m n) (S) :
    D.ball k m (D.ball k n S) ⊆ D.ball k (m+n) S := by
  rintro _ ⟨_,⟨x,hx,w,hw,rfl⟩,v,hv,rfl⟩
  refine ⟨x,hx,v ++ w,?_,D.eval_append _ _ _⟩
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add hv.1 hw.1,?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hv.2 a) (hw.2 a)

private theorem reachAux (D : Diagram) (k : ℕ) (ht : T.Finite) (h : S ⊆ T)
    (size : T.ncard ≤ S.ncard + m) :
    ∃ A, S ⊆ A ∧ A ⊆ T ∧ A ⊆ D.ball k m S ∧ ∀ i < k, D.FreeAt i A T := by
  induction m generalizing S with
  | zero =>
    have e : S = T := Set.eq_of_subset_of_ncard_le h (by simpa using size) ht
    subst S
    exact ⟨T,Set.Subset.rfl,Set.Subset.rfl,D.into_ball _ _,fun _ _ _ _ _ hy _ => hy⟩
  | succ m ih =>
    by_cases closed : ∀ i < k, D.FreeAt i S T
    · exact ⟨S,Set.Subset.rfl,h,D.into_ball _ _,closed⟩
    unfold FreeAt at closed
    push Not at closed
    obtain ⟨i,hi,x,hx,y,hy,⟨_,j,hj⟩,hn⟩ := closed
    have sub := Set.insert_subset hy h
    have card : S.ncard < (insert y S).ncard :=
      Set.ncard_lt_ncard (Set.ssubset_insert hn) (ht.subset sub)
    obtain ⟨A,ha,hb,hc,hd⟩ := ih sub (by omega)
    have one : insert y S ⊆ D.ball k 1 S := by
      apply Set.insert_subset _ (D.into_ball _ _)
      rw [← hj]
      exact D.f_ball (D.into_ball k 0 hx) hi j
    exact ⟨A,(Set.subset_insert _ _).trans ha,hb,
      (hc.trans (D.ball_mono le_rfl le_rfl one)).trans (D.ball_ball k m 1 S),hd⟩

theorem reach (D : Diagram) (k : ℕ) (ht : T.Finite) (h : S ⊆ T)
    (size : T.ncard ≤ m) :
    ∃ A, S ⊆ A ∧ A ⊆ T ∧ A ⊆ D.ball k m S ∧ ∀ i < k, D.FreeAt i A T :=
  D.reachAux k ht h (by omega)

end OrderLaws.Diagram
end
end
