module
public import Cuts.Indiscernibles
public import Cuts.Intervals
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sublists

/-!
Every countable layout in the proof is placed in one rationally
indexed copy. We use successive blocks, and may specify a different
countable order for the entries of each block.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section
variable {X I J Z : Type} {R : X → X → Prop} {A : Set X}

theorem count_lex [Countable I] [Countable J] : Countable (I ×ₗ J) :=
  (ofLex : (I ×ₗ J) ≃ I × J).injective.countable

noncomputable def place (I : Type) [LinearOrder I] [Countable I] : I ↪o ℚ :=
  Classical.choice (Order.embedding_from_countable_to_dense I ℚ)

noncomputable def slot {I J : Type} [LinearOrder I] [LinearOrder J]
    [Countable I] [Countable J] (i : I) (j : J) : ℚ :=
  let _ : Countable (I ×ₗ J) := count_lex
  place (I ×ₗ J) (toLex (i,j))

theorem slot_lt [LinearOrder I] [LinearOrder J] [Countable I] [Countable J]
    {i k : I} {j l : J} :
    slot i j < slot k l ↔ i < k ∨ i = k ∧ j < l := by
  unfold slot
  rw [OrderEmbedding.lt_iff_lt,Prod.Lex.toLex_lt_toLex]

theorem slot_early [LinearOrder I] [LinearOrder J] [Countable I] [Countable J]
    {i k : I} {j l : J} (h : i < k) : slot i j < slot k l :=
  slot_lt.mpr (.inl h)

theorem slot_mono [LinearOrder I] [LinearOrder J] [Countable I] [Countable J]
    (i : I) : StrictMono (slot (J := J) i) :=
  fun _ _ h => slot_lt.mpr (.inr ⟨rfl,h⟩)

abbrev Inc [LT I] (l : List I) := l.Pairwise (· < ·)
def Before [LT I] (l r : List I) := ∀ i ∈ l, ∀ j ∈ r, i < j

theorem inc_append [LT I] {l r : List I} :
    Inc (l ++ r) ↔ Inc l ∧ Inc r ∧ Before l r := List.pairwise_append

theorem inc_map [LinearOrder I] [LinearOrder J] {l : List I} (h : Inc l)
    {f : I → J} (hf : StrictMono f) : Inc (l.map f) :=
  h.map _ fun _ _ h' => hf h'

theorem before_map [LinearOrder I] [LinearOrder J] {l r : List I} (h : Before l r)
    {f : I → J} (hf : StrictMono f) : Before (l.map f) (r.map f) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  exact hf (h x hx y hy)

theorem inc_middle [LinearOrder I] {l r : List I} {i : I}
    (h : Inc (l ++ r)) (hl : ∀ j ∈ l, j < i) (hr : ∀ j ∈ r, i < j) :
    Inc (l ++ i :: r) := by
  obtain ⟨a,b,c⟩ := inc_append.mp h
  refine inc_append.mpr ⟨a,List.pairwise_cons.mpr ⟨hr,b⟩,?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact hl _ hx
  · exact c _ hx _ hy

theorem ev_inc [LinearOrder I] {l : List I} (hl : Inc l) :
    ∀ᶠ v in (EM.draw I).toFilter, Inc (l.map v) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => by simp
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.pairwise_cons.mp hl
    refine ((ev_list l (fun j hj => EM.increasing (hi j hj))).and (ih h)).mono ?_
    intro f hf
    refine List.pairwise_cons.mpr ⟨?_,hf.2⟩
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact hf.1 a ha

theorem increasing_list [LinearOrder I] {l : List I} (h : Inc l) :
    StrictMono l.get := fun i j hij => List.pairwise_iff_get.mp h i j hij

theorem list_as_map [LinearOrder I] {l : List I} {n : ℕ} (hl : Inc l)
    (he : l.length = n) :
    ∃ f : Fin n → I, StrictMono f ∧ List.ofFn f = l := by
  subst n
  exact ⟨l.get,increasing_list hl,List.ofFn_get l⟩

/-- Distribution of a finite increasing list, with an arbitrary color
attached to each position. -/
theorem ev_colored [LinearOrder I] [LinearOrder J] {u : List I} {v : List J}
    {p : I → Z} {q : J → Z} (hu : Inc u) (hv : Inc v)
    (he : u.map p = v.map q) (P : List (Z × ℕ) → Prop) :
    (∀ᶠ t in (EM.draw I).toFilter, P (u.map fun i => (p i,t i))) ↔
    ∀ᶠ t in (EM.draw J).toFilter, P (v.map fun i => (q i,t i)) := by
  have e : u.length = v.length := by simpa using congrArg List.length he
  generalize hn : v.length = n at e
  obtain ⟨f,hf,ef⟩ := list_as_map hu e
  obtain ⟨g,hg,eg⟩ := list_as_map hv hn
  rw [← ef,← eg,List.map_ofFn,List.map_ofFn] at he
  have he' : p ∘ f = q ∘ g := List.ofFn_injective he
  have hs : Shape f g := fun i j => hf.lt_iff_lt.trans hg.lt_iff_lt.symm
  rw [← ef,← eg]
  simp only [List.map_ofFn]
  have h := EM.marginal hs (fun z => P (List.ofFn (fun i => ((p ∘ f) i,z i))))
  refine h.trans ?_
  rw [he']
  exact Iff.rfl

theorem Ind.word [LinearOrder I] {c : I → X} (h : Ind R A c)
    {u v : List I} (hu : Inc u) (hv : Inc v) (he : u.length = v.length)
    (P : List X → Prop)
    (hp : ∀ (ι : Type) (l : List ι), Over R A (fun f => P (l.map f))) :
    P (u.map c) ↔ P (v.map c) := by
  generalize hn : v.length = n at he
  obtain ⟨f,hf,ef⟩ := list_as_map hu he
  obtain ⟨g,hg,eg⟩ := list_as_map hv hn
  have hs : Shape f g := fun i j => hf.lt_iff_lt.trans hg.lt_iff_lt.symm
  have h' := h _ _ hs _ (hp _ (List.ofFn (id : Fin n → Fin n)))
  rw [← ef,← eg]
  simpa only [List.map_ofFn,Function.comp_id] using h'

/-- The first n points of an ω-subblock. -/
noncomputable def seg (i n : ℕ) : List ℚ := (List.range n).map (slot i)

@[simp] theorem seg_length (i n : ℕ) : (seg i n).length = n := by simp [seg]
theorem seg_inc (i n : ℕ) : Inc (seg i n) := inc_map List.pairwise_lt_range (slot_mono _)

theorem seg_before {i j m n : ℕ} (h : i < j) : Before (seg i m) (seg j n) := by
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact slot_early h

end
end SimplicityViaCuts
