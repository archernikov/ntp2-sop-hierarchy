module
public import GraphLevels.Bridge

/-! # The shift from one block of the rational chain to the next -/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open Diagram Atom
variable {D : Diagram} {m N : ℕ} {x : ℕ} {y z : ℕ → ℕ}

/-- The parameter block is an injective list on the initial chain. -/
structure Block (y : ℕ → ℕ) : Prop where
  inj : Function.Injective y
  base : ∀ i, y i ∈ seed.S

def Earlier (y z : ℕ → ℕ) := ∀ i j, denseOrder.lt (y i) (z j)

theorem fin_inj {f : ℕ → ℕ} (h : Function.Injective f) (k : ℕ) :
    Function.Injective (fun i : Fin k => f i) :=
  fun _ _ e => Fin.ext (h e)

theorem Block.old_point (hy : Block y) (hw : nextWidth m ≤ N) (hm : 0 < m)
    (v : ℕ) (D : Diagram) :
    ∃ i : Fin N, ∀ j ≤ 2*m+1, ¬D.names j v (y i) := by
  obtain ⟨f,_,hf⟩ := choose_away (fin_inj hy.inj N) hw v D
  obtain ⟨⟨i,hi⟩,ho⟩ := hf ⟨0,hm⟩
  refine ⟨i,?_⟩
  rintro j hj ⟨_,k,hk⟩
  apply ho
  change y i = f ⟨0,hm⟩ at hi
  rw [← hi,← hk]
  exact images_mem hj k

/-- The bound 2m² + 4m + 1 comes from the number of available unary
functions through 2m + 1 and the m distinct witnesses that are needed. -/
theorem shift (hd : D.Rich) (base : Based D) (hy : Block y) (hz : Block z)
    (order : Earlier y z) (hm : 0 < m) (hw : nextWidth m ≤ N)
    (hyp : Paths D.R N x y) : Paths D.R m x z := by
  obtain ⟨u,hu,eu⟩ := hyp
  obtain ⟨w,hw',hw''⟩ := choose_away hu hw x D
  let V := Set.range w
  let Y := Set.range (fun i : Fin N => y i)
  let Z := Set.range (fun j : Fin m => z j)
  let B := insert x Z
  let C := insert x V
  let n := 2*m+1
  have pos : 0 < N := hm.trans ((width_gt _).trans_le hw)
  let i₀ : Fin N := ⟨0,pos⟩
  have edges (v) (hv : v ∈ V) : D.R x v ∧ ∀ i : Fin N, D.R v (y i) := by
    obtain ⟨j,rfl⟩ := hv
    obtain ⟨i,rfl'⟩ := (hw'' j).1
    rw [← rfl']
    exact eu i
  have zv (a) (ha : a ∈ Z) (v) (hv : v ∈ V) : a ≠ v := by
    obtain ⟨j,rfl⟩ := ha
    rintro rfl
    exact hd.asymmetric ((edges _ hv).2 i₀) (base.arrow (hy.base _) (hz.base _) (order _ _))
  have zx (a) (ha : a ∈ Z) : a ≠ x := by
    obtain ⟨j,rfl⟩ := ha
    rintro rfl
    exact hd.noTriangle (eu i₀).1 ((eu i₀).2 i₀)
      (base.arrow (hy.base _) (hz.base _) (order _ _))
  have vb : ∀ v ∈ V, v ∉ B := by
    intro v hv e
    rcases Set.mem_insert_iff.mp e with rfl|h
    · exact hd.asymmetric (edges _ hv).1 (edges _ hv).1
    · exact zv _ h _ hv rfl
  have zc : ∀ a ∈ Z, a ∉ C := by
    intro a ha e
    rcases Set.mem_insert_iff.mp e with eq|h
    · exact zx _ ha eq
    · exact zv _ ha _ h rfl
  have finite : (B ∪ C).Finite :=
    ((Set.finite_range _).insert _).union ((Set.finite_range _).insert _)
  have card : (B ∪ C).ncard ≤ n := by
    unfold B C
    rw [← Set.insert_union_distrib]
    have e := Set.ncard_union_le Z V
    have a : Z.ncard ≤ m := (range_bound _).trans_eq (Nat.card_fin m)
    have b : V.ncard ≤ m := (range_bound _).trans_eq (Nat.card_fin m)
    exact (Set.ncard_insert_le _ _).trans (by unfold n; omega)
  have free : ∀ i ≤ n, D.FreeAt i B (B ∪ C) := by
    rintro i hi a ha b hb ⟨ne,k,eq⟩
    rcases hb with h|h
    · exact h
    rcases Set.mem_insert_iff.mp h with rfl|hv
    · exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp ha with rfl|h
    · obtain ⟨j,rfl⟩ := hv
      exact ((hw'' j).2 (eq ▸ images_mem (D := D) hi k)).elim
    obtain ⟨j,rfl⟩ := h
    exact (ne ((base.self (hz.base _) i k).symm.trans eq)).elim
  obtain ⟨μ,legal⟩ := hd.1 ((B ∪ C) ∪ Y) (finite.union (Set.finite_range _))
  have cheap : ∀ v ∈ V, ∀ a ∈ Z, μ.ev (atPair v a).pay ≤ funds n / 2 := by
    rintro v hv a ⟨j,rfl⟩
    obtain ⟨i,free'⟩ := hy.old_point hw hm v D
    apply base.forward_cost hd (show 2 ≤ n by unfold n; omega) legal.1
      (Or.inl (Or.inr (Set.mem_insert_of_mem _ hv))) (Or.inr (show y i ∈ Y from ⟨i,rfl⟩))
      (Or.inl (Or.inl (Set.mem_insert_of_mem _ (show z j ∈ Z from ⟨j,rfl⟩))))
      (hy.base _) (hz.base _) (order _ _) ((edges v hv).2 i) free'
  obtain ⟨p,hp⟩ := bridge hd (show 0 < n by unfold n; omega) finite card free
    (legal.restrict Set.subset_union_left) (Set.mem_insert _ _) (Set.mem_insert _ _)
    (Set.subset_insert _ _) vb (Set.subset_insert _ _) zc (fun v hv => (edges v hv).1) cheap
  exact ⟨p ∘ w,p.injective.comp hw',fun i => ⟨(hp _ ⟨i,rfl⟩).1,
    fun j => (hp _ ⟨i,rfl⟩).2 _ ⟨j,rfl⟩⟩⟩

end OrderLaws.GraphLevels
end
end
