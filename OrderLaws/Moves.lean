module
public import OrderLaws.Geometry

/-! # Moving between columns with the witness held fixed -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
variable {I J K L : Type} {n : ℕ} {D : Diagram} {X : J → ℕ} {Y : I → K → ℕ}
  {A B C S : Set ℕ} {i j : I} {p : Perm} {a : Atom}

theorem Layout.subrow (l : Layout D n X Y B C) {f : L → I} (hf : Function.Injective f) :
    Layout D n X (Y ∘ f) (B ∩ scope X (Y ∘ f)) (C ∩ scope X (Y ∘ f)) := by
  let T := scope X (Y ∘ f)
  have sub : T ⊆ B ∪ C := (scope_mono X Y f).trans l.cover.ge
  have e : (B ∩ T) ∪ (C ∩ T) = T := by rw [← Set.union_inter_distrib_right,Set.inter_eq_self_of_subset_right sub]
  have rs : root (expand D n Y) ⊆ root (expand D n (Y ∘ f)) := by
    rintro x ⟨a,ha⟩
    exact ⟨a,fun i => ha (f i)⟩
  refine ⟨e,fun _ hx => ⟨l.params (entries_mono Y f hx),Or.inr hx⟩,
    fun _ hx => ⟨l.wit hx,Or.inl hx⟩,
    fun _ hx => rs (l.bx ⟨hx.1.1,hx.2⟩),
    fun _ hx => rs (l.cu ⟨hx.1.1,entries_mono _ f hx.2⟩),?_,?_,?_⟩
  · exact fun i j ne x hi hj => ⟨l.common _ _ (hf.ne ne) _ hi hj,Or.inr ⟨i,hi⟩⟩
  · rw [e]
    exact fun i hi x hx y hy h => ⟨l.left i hi x hx.1 y (sub hy) h,hy⟩
  · rw [e]
    exact fun i hi x hx y hy h => ⟨l.right i hi x hx.1 y (sub hy) h,hy⟩

structure Move (D : Diagram) (n : ℕ) (X : J → ℕ) (Y : I → K → ℕ)
    (i j : I) (p : Perm) : Prop where
  maps : Carries p (expand D n Y i) (expand D n Y j)
  fixes : Fixes p (Set.range X)

theorem RowData.move [Finite J] [Finite K] (h : RowData D n X Y) (i j : I) :
    ∃ p, Move D n X Y i j p := by
  obtain ⟨p,hp,fix⟩ := align_fix (profile_eqs (h.uniform i j)) X (by
    intro a ha
    rcases ha with hi|hj
    · exact (h.uniform.constant (i := i) (a := a)
        (h.avoid _ ⟨i,a,rfl⟩ (watch_sub _ _ _ hi)) j).symm
    · exact h.uniform.constant (i := j) (a := a)
        (h.avoid _ ⟨j,a,rfl⟩ (watch_sub _ _ _ hj)) i)
  exact ⟨p,hp,fix⟩

namespace Move
variable (m : Move D n X Y i j p)
include m

theorem inv : Move D n X Y j i p.symm := ⟨m.maps.inv,m.fixes.inv⟩

theorem params : Carries p (Y i) (Y j) := fun b => m.maps (here n b)

theorem both : Carries p (Sum.elim X (Y i)) (Sum.elim X (Y j)) :=
  (m.fixes.carries Set.Subset.rfl).sum m.params

theorem fixed_root : Fixes p (root (expand D n Y)) := by
  rintro x ⟨a,ha⟩
  exact (congrArg p (ha i)).symm.trans ((m.maps a).trans (ha j))

theorem fixed_C (l : Layout D n X Y B C) : Fixes p C := by
  intro x hx
  have hs : x ∈ scope X Y := l.cover ▸ (show x ∈ B ∪ C from Or.inr hx)
  rcases hs with hv|ht
  · exact m.fixes x hv
  · exact m.fixed_root _ (l.cu ⟨hx,expand_sub _ _ _ ht⟩)

theorem inB (l : Layout D n X Y B C) {x}
    (hs : x ∈ Set.range X ∪ Set.range (Y i)) (hb : x ∈ B) : p x ∈ B := by
  rcases hs with hx|hy
  · exact (m.fixes x hx).symm ▸ hb
  · exact l.params (entries_sub Y j (m.params.mem hy))

theorem mixed (l : Layout D n X Y B C)
    (hs : a.span ⊆ Set.range X ∪ Set.range (Y i)) :
    Mixed (a.go p) B C ↔ Mixed a B C := by
  rw [Mixed,Mixed,Atom.go_span]
  have hb : p '' a.span ⊆ B ↔ a.span ⊆ B := by
    constructor
    · intro h x hx
      have hs' : p x ∈ Set.range X ∪ Set.range (Y j) := by
        rw [← range_sum]
        exact m.both.mem (by rw [range_sum]; exact hs hx)
      simpa using m.inv.inB l hs' (h (Set.mem_image_of_mem p hx))
    · rintro h _ ⟨x,hx,rfl⟩
      exact m.inB l (hs hx) (h hx)
  have hc : p '' a.span ⊆ C ↔ a.span ⊆ C := by
    conv => lhs; rhs; rw [← (m.fixed_C l).image]
    exact Set.image_subset_image_iff p.injective
  rw [hb,hc]

theorem same_sign (r : RowData D n X Y) (l : Layout D n X Y B C)
    (ha : a ∈ pool (Set.range X ∪ Set.range (Y i)) n) (hm : ¬ Mixed a B C) :
    D.yes (a.go p) ↔ D.yes a := by
  by_cases hb : a.span ⊆ B
  · have hs : a.span ⊆ Set.range (expand D n Y i) := by
      intro x hx
      rcases ha.2.2 hx with hv|hy
      · exact root_sub _ _ (l.bx ⟨hb hx,hv⟩)
      · exact expand_single D n Y i hy
    exact ((profile_match (r.uniform i j) m.maps ha.2.1.le).2 a ha.1 rfl hs).symm
  · have hc : a.span ⊆ C := by_contra fun hn => hm ⟨hb,hn⟩
    rw [Atom.go_fixed (m.fixed_C l) hc]

end Move

end OrderLaws
end
end
