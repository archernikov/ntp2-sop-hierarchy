module
public import OrderLaws.Truth

/-!
# A uniform finite bound for each formula

The witnesses in an existential step can be placed by the extension
property using only a larger finite ball of the parameters. This gives
a semantic form of quantifier elimination for formulas of the reduct.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open FirstOrder FirstOrder.Language
variable {α β : Type} {n k : ℕ} {D E : Diagram}

theorem Near.edge {S : Set ℕ} {x y : ℕ} (h : D.Near E 1 S) (hx : x ∈ S) (hy : y ∈ S) :
    D.R x y ↔ E.R x y := by
  apply h.signs 0 (by decide) (Atom.atPair x y) edge_valid rfl
  rw [Atom.pair_span]
  exact (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)).trans (D.into_ball _ _)

def LocalAt (φ : G.BoundedFormula α n) (k : ℕ) :=
  ∀ (D E : Diagram), D.Rich → E.Rich → ∀ u v,
    D.Near E k (Set.range u ∪ Set.range v) → (D.sat φ u v ↔ E.sat φ u v)

theorem all_forward [Finite α] {φ : G.BoundedFormula α (n+1)}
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

theorem local_bounded [Finite α] (φ : G.BoundedFormula α n) :
    ∃ k, LocalAt φ k := by
  induction φ with
  | falsum => exact ⟨0,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t s =>
    obtain ⟨_,rfl⟩ := variable_term t
    obtain ⟨_,rfl⟩ := variable_term s
    exact ⟨0,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | rel r ts =>
    change Symbol _ at r
    cases r
    obtain ⟨x,hx⟩ := variable_term (ts 0)
    obtain ⟨y,hy⟩ := variable_term (ts 1)
    refine ⟨1,?_⟩
    intro D E _ _ u v h
    rw [sat_rel _ _ _ _ hx hy,sat_rel _ _ _ _ hx hy]
    have mem (a) : Sum.elim u v a ∈ Set.range u ∪ Set.range v := by
      cases a with
      | inl b => exact Or.inl ⟨b,rfl⟩
      | inr b => exact Or.inr ⟨b,rfl⟩
    exact h.edge (mem x) (mem y)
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

def Detects (φ : G.Formula (α ⊕ β)) (k : ℕ) :=
  ∀ (D E : Diagram), D.Rich → E.Rich → ∀ x y,
    D.Near E k (Set.range x ∪ Set.range y) → (D.holds φ x y ↔ E.holds φ x y)

theorem detects [Finite α] [Finite β] (φ : G.Formula (α ⊕ β)) :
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
  unfold holds truth Formula.Realize
  convert eq using 2

end OrderLaws.Diagram
end
end
