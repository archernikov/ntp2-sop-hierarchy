module
public import OrderLaws.Reassign

/-! # Placing finite tuples in common coordinates -/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

variable {I J K : Type}

def Eqs (u : I → ℕ) : I → I → Prop := fun i j => u i = u j

def Carries (p : Perm) (u v : I → ℕ) := ∀ i, p (u i) = v i

variable {p q : Perm} {u v w : I → ℕ}

theorem Carries.comp (h : Carries p u v) : p ∘ u = v := funext h

theorem Carries.image (h : Carries p u v) : p '' Set.range u = Set.range v := by
  rw [← Set.range_comp,h.comp]

theorem Carries.mem (h : Carries p u v) {x} (hx : x ∈ Set.range u) :
    p x ∈ Set.range v := h.image ▸ Set.mem_image_of_mem p hx

theorem Carries.inv (h : Carries p u v) : Carries p.symm v u :=
  fun i => p.symm_apply_eq.mpr (h i).symm

theorem Carries.trans (h : Carries p u v) (g : Carries q v w) :
    Carries (p.trans q) u w := fun i => (congrArg q (h i)).trans (g i)

theorem Carries.sum {a b : J → ℕ} (h : Carries p u v) (g : Carries p a b) :
    Carries p (Sum.elim u a) (Sum.elim v b) := by rintro (i|i); exact h i; exact g i

theorem Carries.left {a b : J → ℕ} (h : Carries p (Sum.elim u a) (Sum.elim v b)) :
    Carries p u v := fun i => h (.inl i)

theorem Carries.right {a b : J → ℕ} (h : Carries p (Sum.elim u a) (Sum.elim v b)) :
    Carries p a b := fun i => h (.inr i)

theorem Carries.fixed (h : Carries p u u) : Fixes p (Set.range u) := by
  rintro _ ⟨i,rfl⟩
  exact h i

theorem Fixes.carries {A} (h : Fixes p A) (hs : Set.range u ⊆ A) :
    Carries p u u := fun i => h _ (hs ⟨i,rfl⟩)

theorem Carries.eqs (h : Carries p u v) : Eqs u = Eqs v := by
  ext i j
  change u i = u j ↔ v i = v j
  rw [← h i,← h j,p.apply_eq_iff_eq]

theorem Eqs.same (h : Eqs u = Eqs v) (i j) : u i = u j ↔ v i = v j :=
  Iff.of_eq (congrFun (congrFun h i) j)

theorem Eqs.align [Finite I] (h : Eqs u = Eqs v) : ∃ p : Perm, Carries p u v := by
  let f (x : ↥(Set.range u)) := x.property.choose
  have hf (x : ↥(Set.range u)) : u (f x) = x.val := x.property.choose_spec
  have inj : Function.Injective (v ∘ f) := by
    intro x y he
    have e := (Eqs.same h (f x) (f y)).mpr he
    rw [hf,hf] at e
    exact Subtype.ext e
  have := (Set.finite_range u).to_subtype
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val _ Subtype.val_injective inj
  refine ⟨p,fun i => ?_⟩
  let x : ↥(Set.range u) := ⟨u i,i,rfl⟩
  exact (hp x).trans ((Eqs.same h _ _).mp (hf x))

theorem range_sum (u : I → ℕ) (a : J → ℕ) :
    Set.range (Sum.elim u a) = Set.range u ∪ Set.range a := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl j => exact Or.inl ⟨j,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl j,rfl⟩
    · exact ⟨.inr j,rfl⟩

/-- Fix finitely many additional points when there are no conflicting
identifications between these points and the tuple being moved. -/
theorem align_fix [Finite I] [Finite J] (h : Eqs u = Eqs v) (x : J → ℕ)
    (hx : ∀ i, u i ∈ Set.range x ∨ v i ∈ Set.range x → u i = v i) :
    ∃ p : Perm, Carries p u v ∧ Fixes p (Set.range x) := by
  have h' : Eqs (Sum.elim u x) = Eqs (Sum.elim v x) := by
    ext a b
    change Sum.elim u x a = Sum.elim u x b ↔ Sum.elim v x a = Sum.elim v x b
    have e (i j) : u i = x j ↔ v i = x j := by
      constructor
      · intro he
        exact (hx i (Or.inl ⟨j,he.symm⟩)).symm.trans he
      · intro he
        exact (hx i (Or.inr ⟨j,he.symm⟩)).trans he
    cases a with
    | inl i => cases b with
      | inl j => exact Eqs.same h i j
      | inr j => exact e i j
    | inr i => cases b with
      | inl j => exact eq_comm.trans ((e j i).trans eq_comm)
      | inr _ => rfl
  obtain ⟨p,hp⟩ := Eqs.align h'
  exact ⟨p,hp.left,hp.right.fixed⟩

end OrderLaws
end
end
