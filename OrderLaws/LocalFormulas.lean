module
public import OrderLaws.Truth
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod

/-!
# A uniform finite bound for each formula

The witnesses in an existential step can be placed by the extension
property using only a larger finite ball of the parameters. This gives
a uniform bound on the terms and relations needed in the expansion.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open FirstOrder FirstOrder.Language
variable {α β : Type} {n k : ℕ} {D E : Diagram}

/-- Every term in this language is a word in one free variable. -/
theorem term_word (t : LStar.Term α) :
    ∃ k a w, w ∈ words k k ∧ ∀ (D : Diagram) u, D.value u t = D.eval (u a) w := by
  induction t with
  | var x => exact ⟨0,x,[],empty_word 0 0,fun _ _ => rfl⟩
  | func f ts ih =>
    change Unary _ at f
    cases f with
    | op b =>
      obtain ⟨k,x,w,hw,he⟩ := ih 0
      refine ⟨k+b.1+1,x,b::w,cons_word (by omega) (words_mono (by omega) (by omega) hw),?_⟩
      intro D u
      exact congrArg (D.f b.1 b.2) (he D u)

theorem term_bound (t : LStar.Term α) :
    ∃ k, ∀ l ≥ k, ∀ (D E : Diagram) (u : α → ℕ) S, Set.range u ⊆ S → D.Near E l S →
      E.value u t = D.value u t ∧ D.value u t ∈ D.ball l l S := by
  obtain ⟨k,a,w,hw,he⟩ := term_word t
  refine ⟨k,?_⟩
  intro l hl D E u S hs h
  rw [he,he]
  exact ⟨h.terms _ (hs ⟨a,rfl⟩) _ (words_mono hl hl hw),
    _,hs ⟨a,rfl⟩,_,words_mono hl hl hw,rfl⟩

theorem ranges (u : α → ℕ) (v : β → ℕ) :
    Set.range (Sum.elim u v) ⊆ Set.range u ∪ Set.range v := by
  rintro _ (⟨a|b,rfl⟩)
  · exact Or.inl ⟨a,rfl⟩
  · exact Or.inr ⟨b,rfl⟩

def LocalAt (φ : LStar.BoundedFormula α n) (k : ℕ) :=
  ∀ (D E : Diagram), D.Rich → E.Rich → ∀ u v,
    D.Near E k (Set.range u ∪ Set.range v) → (D.sat φ u v ↔ E.sat φ u v)

theorem all_forward [Finite α] {φ : LStar.BoundedFormula α (n+1)}
    (h : LocalAt φ k) (hd : D.Rich) (he : E.Rich)
    {u : α → ℕ} {v : Fin n → ℕ}
    (a : D.Near E (extensionSize k (Nat.card α + n)+1) (Set.range u ∪ Set.range v))
    (ht : E.sat (.all φ) u v) : D.sat (.all φ) u v := by
  let S := Set.range u ∪ Set.range v
  have hs : S.Finite := (Set.finite_range u).union (Set.finite_range v)
  have hb : S.ncard ≤ Nat.card α + n :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add (range_bound u)
      ((range_bound v).trans_eq (Nat.card_fin n)))
  rw [sat_all] at ht ⊢
  intro x
  obtain ⟨p,hp,eq⟩ := extend_near hd he hs hb a x
  have sub : Set.range u ∪ Set.range (Fin.snoc v x) ⊆ insert x S := by
    rw [Fin.range_snoc]
    exact Set.union_subset ((Set.subset_union_left).trans (Set.subset_insert _ _))
      (Set.insert_subset (Set.mem_insert _ _) (Set.subset_union_right.trans (Set.subset_insert _ _)))
  apply (h D (E.pull p) hd (he.pull p) u (Fin.snoc v x) (eq.mono le_rfl sub)).mpr
  have eu : p ∘ u = u := funext fun j => hp _ (Or.inl ⟨j,rfl⟩)
  have ev : p ∘ v = v := funext fun j => hp _ (Or.inr ⟨j,rfl⟩)
  rw [sat_pull, Fin.comp_snoc,eu,ev]
  exact ht _

theorem local_bounded [Finite α] (φ : LStar.BoundedFormula α n) :
    ∃ k, LocalAt φ k := by
  induction φ with
  | falsum => exact ⟨0,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t s =>
    obtain ⟨i,hi⟩ := term_bound t
    obtain ⟨j,hj⟩ := term_bound s
    refine ⟨max i j,?_⟩
    intro D E _ _ u v h
    rw [sat_equal,sat_equal,(hi _ (le_max_left ..) D E _ _ (ranges u v) h).1,
      (hj _ (le_max_right ..) D E _ _ (ranges u v) h).1]
  | rel r ts =>
    change Predicate _ at r
    cases r with
    | tag t hv =>
      choose k hk using fun i => term_bound (ts i)
      obtain ⟨m,hm⟩ := (Set.finite_range k).bddAbove
      refine ⟨m+t.level+1,?_⟩
      intro D E _ _ u v h
      have ht (i) := hk i _ (show k i ≤ m+t.level+1 by
        have : k i ≤ m := hm ⟨i,rfl⟩
        omega) D E _ _ (ranges u v) h
      have e : (fun j => E.value (Sum.elim u v) (ts j)) =
          (fun j => D.value (Sum.elim u v) (ts j)) := funext fun j => (ht j).1
      rw [sat_rel,sat_rel,e]
      apply h.signs t.level (by omega) _ hv rfl
      rintro _ ⟨j,rfl⟩
      exact (ht j).2
  | imp φ ψ hf hg =>
    obtain ⟨i,hi⟩ := hf
    obtain ⟨j,hj⟩ := hg
    refine ⟨max i j,?_⟩
    intro D E hd he u v h
    rw [sat_imp,sat_imp,hi D E hd he u v (h.mono (le_max_left _ _) Set.Subset.rfl),
      hj D E hd he u v (h.mono (le_max_right _ _) Set.Subset.rfl)]
  | @all m φ ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨extensionSize k (Nat.card α + m)+1,fun _ _ hd he _ _ a =>
      ⟨all_forward h he hd a.symm,all_forward h hd he a⟩⟩

def Detects (φ : LStar.Formula (α ⊕ β)) (k : ℕ) :=
  ∀ (D E : Diagram), D.Rich → E.Rich → ∀ x y,
    D.Near E k (Set.range x ∪ Set.range y) → (D.instanceOf φ x y ↔ E.instanceOf φ x y)

theorem detects [Finite α] [Finite β] (φ : LStar.Formula (α ⊕ β)) :
    ∃ k, Detects φ k := by
  obtain ⟨k,h⟩ := local_bounded φ
  refine ⟨k,?_⟩
  intro D E hd he x y a
  let v : Fin 0 → ℕ := default
  have sub : Set.range (Sum.elim x y) ∪ Set.range v ⊆ Set.range x ∪ Set.range y := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · cases i with
      | inl j => exact Or.inl ⟨j,rfl⟩
      | inr j => exact Or.inr ⟨j,rfl⟩
    · exact Fin.elim0 i
  have eq := h D E hd he _ _ (a.mono le_rfl sub)
  unfold sat at eq
  unfold instanceOf truth Formula.Realize
  convert eq using 2

end OrderLaws.Diagram
end
end
