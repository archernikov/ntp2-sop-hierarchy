module
public import OrderLaws.Rows

/-!
# Closing the two sides of a finite row

Expand the parameter terms by the paths that could be followed inside
the finite configuration. A moving coordinate must miss the witness and
all its one-step successors.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram

variable {I J K L : Type} {n : ℕ} {D : Diagram} {X : J → ℕ} {Y : I → K → ℕ}
  {A B C S : Set ℕ}

def scope (X : J → ℕ) (Y : I → K → ℕ) := Set.range X ∪ entries Y

theorem scope_finite [Finite I] [Finite J] [Finite K] (X : J → ℕ) (Y : I → K → ℕ) :
    (scope X Y).Finite := (Set.finite_range _).union (entries_finite _)

theorem scope_card [Finite I] [Finite J] [Finite K] (X : J → ℕ) (Y : I → K → ℕ) :
    (scope X Y).ncard ≤ Nat.card J + Nat.card I * Nat.card K :=
  (Set.ncard_union_le _ _).trans (Nat.add_le_add (range_bound _) (entries_size _))

theorem scope_mono (X : J → ℕ) (Y : I → K → ℕ) (f : L → I) :
    scope X (Y ∘ f) ⊆ scope X Y := Set.union_subset_union Set.Subset.rfl (entries_mono _ _)

abbrev More (K : Type) (n) := K × Words (n+1) n

def expand (D : Diagram) (n : ℕ) (Y : I → K → ℕ) (i : I) : More K n → ℕ :=
  D.terms (n+1) n (Y i)

def watch (D : Diagram) (n : ℕ) (X : J → ℕ) := D.ball (n+1) 1 (Set.range X)

def here (n : ℕ) (a : K) : More K n := ⟨a,[],empty_word _ _⟩

theorem expand_here (D : Diagram) (n) (Y : I → K → ℕ) (i a) :
    expand D n Y i (here n a) = Y i a := rfl

theorem expand_single (D : Diagram) (n) (Y : I → K → ℕ) (i) :
    Set.range (Y i) ⊆ Set.range (expand D n Y i) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨here n a,rfl⟩

theorem expand_sub (D : Diagram) (n) (Y : I → K → ℕ) :
    entries Y ⊆ entries (expand D n Y) := by
  rintro x ⟨i,h⟩
  exact ⟨i,expand_single D n Y i h⟩

theorem expand_ball (D : Diagram) (n) (Y : I → K → ℕ) :
    D.ball (n+1) n (entries Y) ⊆ entries (expand D n Y) := by
  rintro _ ⟨_,⟨i,a,rfl⟩,w,hw,rfl⟩
  exact ⟨i,⟨a,⟨w,hw⟩⟩,rfl⟩

theorem watch_sub (D : Diagram) (n) (X : J → ℕ) : Set.range X ⊆ watch D n X :=
  D.into_ball _ _

theorem watch_successor (D : Diagram) (X : J → ℕ) {x} (hx : x ∈ Set.range X)
    {i n} (hi : i ≤ n) (j : Fin i) : D.f i j x ∈ watch D n X :=
  D.f_ball (D.into_ball _ 0 hx) (Nat.lt_succ_of_le hi) j

structure RowData (D : Diagram) (n : ℕ) (X : J → ℕ) (Y : I → K → ℕ) : Prop where
  pos : 0 < n
  fits : (scope X Y).ncard ≤ n
  uniform : Uniform D n (expand D n Y)
  separate : Separate (expand D n Y)
  avoid : Avoids (expand D n Y) (watch D n X)

structure Layout (D : Diagram) (n : ℕ) (X : J → ℕ) (Y : I → K → ℕ) (B C : Set ℕ) : Prop where
  cover : B ∪ C = scope X Y
  params : entries Y ⊆ B
  wit : Set.range X ⊆ C
  bx : B ∩ Set.range X ⊆ root (expand D n Y)
  cu : C ∩ entries (expand D n Y) ⊆ root (expand D n Y)
  common : ∀ i j, i ≠ j → ∀ x, x ∈ Set.range (Y i) → x ∈ Set.range (Y j) → x ∈ C
  left : ∀ i ≤ n, D.FreeAt i B (B ∪ C)
  right : ∀ i ≤ n, D.FreeAt i C (B ∪ C)

theorem RowData.select [Finite I] [Finite J] [Finite K] (h : RowData D n X Y)
    {f : L → I} (hf : Function.Injective f) : RowData D n X (Y ∘ f) :=
  ⟨h.pos,(Set.ncard_le_ncard (scope_mono _ _ f) (scope_finite X Y)).trans h.fits,
    h.uniform.select f,h.separate.select hf,h.avoid.select f⟩

theorem RowData.layout [Finite I] [Finite J] [Finite K] (h : RowData D n X Y) :
    ∃ B C, Layout D n X Y B C := by
  let U := expand D n Y
  let V := Set.range X
  let T := entries Y
  let R := root U
  let C := V ∪ (T ∩ R)
  obtain ⟨B,hb,hs,reach,free⟩ := D.reach (n+1) (scope_finite X Y)
    (show T ⊆ scope X Y from Set.subset_union_right) h.fits
  have cover : B ∪ C = scope X Y := by
    exact Set.Subset.antisymm (Set.union_subset hs
      (Set.union_subset_union Set.Subset.rfl Set.inter_subset_left))
      (Set.union_subset (fun _ hx => Or.inr (Or.inl hx)) (hb.trans Set.subset_union_left))
  have touch : C ∩ entries U ⊆ R := by
    rintro x ⟨hx,hu⟩
    rcases hx with hv|ht
    · exact h.avoid x hu (watch_sub _ _ _ hv)
    · exact ht.2
  refine ⟨B,C,cover,hb,Set.subset_union_left,?_,touch,?_,?_,?_⟩
  · intro x hx
    exact h.avoid x (expand_ball _ _ _ (reach hx.1)) (watch_sub _ _ _ hx.2)
  · intro i j ne x hi hj
    exact Or.inr ⟨⟨i,hi⟩,h.separate _ _ ne x (expand_single _ _ _ _ hi)
      (expand_single _ _ _ _ hj)⟩
  · rw [cover]
    exact fun i hi => free i (Nat.lt_succ_of_le hi)
  · rw [cover]
    rintro i hi x hx y hy ⟨_,j,rfl⟩
    rcases hy with hv|ht
    · exact Or.inl hv
    refine Or.inr ⟨ht,?_⟩
    rcases hx with hv|⟨⟨a,b,rfl⟩,hr⟩
    · exact h.avoid _ (expand_sub _ _ _ ht) (watch_successor _ _ hv hi j)
    · have e (l) : Y l b = Y a b :=
        h.uniform.constant (i := a) (a := here n b) hr l
      have hw : ([⟨i,j⟩] : Word) ∈ words (n+1) n := by
        refine ⟨h.pos,?_⟩
        intro t h'
        rw [List.mem_singleton.mp h']
        exact Nat.lt_succ_of_le hi
      refine ⟨⟨b,⟨_,hw⟩⟩,fun l => ?_⟩
      exact congrArg (D.f i j) (e l)

end OrderLaws
end
end
