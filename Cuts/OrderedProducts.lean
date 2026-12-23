module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
Adapted from Kueker/EMOrder.lean, Artem Chernikov, Yatir Halevi and
Itay Kaplan, Apache-2.0. The ordered product is used here to transfer
truth values of finite tests to a homogeneous sequence.

For a nonprincipal ultrafilter on an infinite set, take its ordered finite
products. Extend these to one ultrafilter on all functions out of the
index order. The resulting coordinate functions form an indiscernible
sequence of distinct elements in the ultrapower, even if all relations on
the original set have been named.
-/

open Filter
namespace SimplicityViaCuts.EM
@[expose] public section
noncomputable section

variable {I J M : Type}

lemma bind_mem {X Y : Type} {u : Ultrafilter X}
    {v : X → Ultrafilter Y} {s : Set Y} :
    s ∈ u.bind v ↔ {x | s ∈ v x} ∈ u := by
  exact Filter.mem_bind' (f := u.toFilter) (m := fun x => (v x).toFilter)

lemma bind_const {X Y : Type} (u : Ultrafilter X) (v : Ultrafilter Y) :
    u.bind (fun _ => v) = v := by
  apply Ultrafilter.ext
  intro s
  rw [bind_mem]
  exact eventually_const (f := u.toFilter) (p := s ∈ v)

/-- Iterate the ultrafilter along an ordered list, using a default off the list. -/
def draws [DecidableEq I] (u : Ultrafilter M) (d : M) : List I → Ultrafilter (I → M)
  | [] => pure (fun _ => d)
  | i :: l => u.bind fun a => (draws u d l).map (fun f => Function.update f i a)

lemma map_bind {X Y Z : Type} (g : Y → Z) (u : Ultrafilter X) (v : X → Ultrafilter Y) :
    (u.bind v).map g = u.bind (fun x => (v x).map g) := by
  apply Ultrafilter.ext
  intro s
  simp only [Ultrafilter.mem_map, bind_mem]

open scoped Classical in
theorem draws_project [DecidableEq I] [DecidableEq J]
    (u : Ultrafilter M) (d : M) (g : J → I) (hg : Function.Injective g)
    (l : List I) (l' : List J)
    (h : l.filter (fun i => decide (i ∈ Set.range g)) = l'.map g) :
    (draws u d l).map (fun f => f ∘ g) = draws u d l' := by
  induction l generalizing l' with
  | nil =>
    have hl : l' = [] := by simpa using h.symm
    rw [hl, draws, draws, Ultrafilter.map_pure]
    rfl
  | cons i l ih =>
    rw [draws, map_bind]
    by_cases hi : i ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hi
      rw [List.filter_cons_of_pos (by simp)] at h
      cases l' with
      | nil => simp at h
      | cons k l' =>
        simp only [List.map_cons, List.cons.injEq] at h
        have he := hg h.1
        subst k
        rw [draws, ← ih l' h.2]
        congr 1
        funext a
        rw [Ultrafilter.map_map, Ultrafilter.map_map]
        congr 1
        funext f
        exact Function.update_comp_eq_of_injective f hg j a
    · rw [List.filter_cons_of_neg (by simp [hi])] at h
      have hc : ∀ a : M, (fun f : I → M => Function.update f i a ∘ g) =
          (fun f => f ∘ g) := by
        intro a
        funext f j
        exact Function.update_of_ne (show g j ≠ i from fun h' => hi ⟨j,h'⟩) a f
      have hh : ∀ a : M, ((draws u d l).map (fun f => Function.update f i a)).map
          (fun f => f ∘ g) = draws u d l' := by
        intro a
        rw [Ultrafilter.map_map]
        change (draws u d l).map (fun f => Function.update f i a ∘ g) = _
        rw [hc]
        exact ih l' h
      simp only [hh, bind_const]

variable [LinearOrder I] {n : ℕ}

open scoped Classical in
theorem sorted_project (u : Ultrafilter M) (d : M)
    (g : Fin n ↪o I) (s : Finset I) (h : ∀ j, g j ∈ s) :
    (draws u d s.sort).map (fun f => f ∘ g) = draws u d (List.finRange n) := by
  apply draws_project u d g g.injective
  have hs := s.sortedLT_sort.pairwise.filter
    (fun i => @decide (i ∈ Set.range g) (Classical.propDecidable _))
  have ht := (List.sortedLT_finRange n).pairwise.map g (fun _ _ hj => g.strictMono hj)
  apply hs.sortedLT.eq_of_mem_iff ht.sortedLT
  intro i
  simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq, List.mem_map,
    List.mem_finRange, true_and]
  exact ⟨fun hh => hh.2, fun ⟨j,hj⟩ => ⟨hj ▸ h j, j,hj⟩⟩

/-- An ultrafilter on the full function space with prescribed ordered marginals. -/
def product (I : Type) [LinearOrder I] (u : Ultrafilter M) (d : M) :
    Ultrafilter (I → M) :=
  (Ultrafilter.of (atTop : Filter (Finset I))).bind fun s => draws u d s.sort

theorem product_project (u : Ultrafilter M) (d : M) (g : Fin n ↪o I) :
    (product I u d).map (fun f => f ∘ g) = draws u d (List.finRange n) := by
  apply Ultrafilter.ext
  intro s
  rw [product, map_bind, bind_mem]
  let f := Ultrafilter.of (atTop : Filter (Finset I))
  have he : ∀ᶠ t in f.toFilter, (draws u d t.sort).map (fun v => v ∘ g) =
      draws u d (List.finRange n) := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    refine eventually_atTop.2 ⟨Finset.univ.image g,fun t ht => sorted_project _ _ _ _ ?_⟩
    exact fun j => ht (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  exact (eventually_congr (he.mono fun t ht => iff_of_eq (congrArg (s ∈ ·) ht))).trans
    eventually_const

end
end
end SimplicityViaCuts.EM
