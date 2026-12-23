module
public import Cuts.Separation

/-!
The finite array argument. A triple consists of two blocks witnessing
failure followed by a block passing the positive tests. In one row
only the first block stays fixed. The rightmost block of an earlier
entry lies between the first two blocks of each later entry.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {X I J ι : Type} {R : X → X → Prop} {s : Data R} {δ : Check}

/-- Separated ranges, with no requirement of endpoints. -/
def Ahead {I J : Type} (x : I → ℚ) (y : J → ℚ) := ∀ i j, x i < y j

theorem Ahead.trans [Nonempty J] {x : I → ℚ} {y : J → ℚ} {z : ι → ℚ}
    (h : Ahead x y) (g : Ahead y z) : Ahead x z :=
  fun i j => let k := Classical.arbitrary J; lt_trans (h i k) (g k j)

theorem Ahead.comp {x : I → ℚ} {y : J → ℚ} (h : Ahead x y)
    {K D : Type} (f : K → I) (g : D → J) : Ahead (x ∘ f) (y ∘ g) :=
  fun i j => h (f i) (g j)

structure Three (x y z : I → ℚ) [LinearOrder I] : Prop where
  first : StrictMono x
  second : StrictMono y
  third : StrictMono z
  left : Ahead x y
  right : Ahead y z

abbrev Triple := ℕ ⊕ ℕ ⊕ ℕ

def pack3 (x y z : ℕ → X) : Triple → X := Sum.elim x (Sum.elim y z)

theorem Three.shape {x y z u v w : ℕ → ℚ} (h : Three x y z) (g : Three u v w) :
    Shape (pack3 x y z) (pack3 u v w) := by
  have l := h.left.trans h.right
  have m := g.left.trans g.right
  rintro (i|i|i) (j|j|j)
  · exact h.first.lt_iff_lt.trans g.first.lt_iff_lt.symm
  · exact iff_of_true (h.left i j) (g.left i j)
  · exact iff_of_true (l i j) (m i j)
  · exact iff_of_false (h.left j i).not_gt (g.left j i).not_gt
  · exact h.second.lt_iff_lt.trans g.second.lt_iff_lt.symm
  · exact iff_of_true (h.right i j) (g.right i j)
  · exact iff_of_false (l j i).not_gt (m j i).not_gt
  · exact iff_of_false (h.right j i).not_gt (g.right j i).not_gt
  · exact h.third.lt_iff_lt.trans g.third.lt_iff_lt.symm

theorem triple_in_slots {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    Three (slot (J := ℕ) i) (slot j) (slot k) :=
  ⟨slot_mono _,slot_mono _,slot_mono _,fun _ _ => slot_early hij,fun _ _ => slot_early hjk⟩

theorem Three.map [LinearOrder I] {x y z : I → ℚ} (h : Three x y z)
    {f : ℚ → ℚ} (hf : StrictMono f) : Three (f ∘ x) (f ∘ y) (f ∘ z) :=
  ⟨hf.comp h.first,hf.comp h.second,hf.comp h.third,fun i j => hf (h.left i j),
    fun i j => hf (h.right i j)⟩

theorem shape_union [LinearOrder I] {f g : I → ι → ℚ}
    (hf : ∀ i j, i < j → Ahead (f i) (f j))
    (hg : ∀ i j, i < j → Ahead (g i) (g j))
    (hs : ∀ i, Shape (f i) (g i)) :
    Shape (Function.uncurry f) (Function.uncurry g) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact iff_of_true (hf i j h a b) (hg i j h a b)
  · exact hs i a b
  · exact iff_of_false (hf j i h b a).not_gt (hg j i h b a).not_gt

theorem Test.and {A : Set X} {P Q : X → (ι → X) → Prop} (h : Test R A P)
    (g : Test R A Q) : Test R A (fun b a => P b a ∧ Q b a) := Over.and h g

namespace Fence

def Entry (F : Fence s δ) (b : X) (d : Triple → X) :=
  F.N b (d ∘ Sum.inl) (d ∘ Sum.inr ∘ Sum.inl) ∧ F.G b (d ∘ Sum.inr ∘ Sum.inr)

theorem entry_test (F : Fence s δ) (hs : s.Ready) : Test R s.A F.Entry :=
  (F.test_N hs Sum.inl (Sum.inr ∘ Sum.inl)).and
    ((F.test_G hs).comp (Sum.inr ∘ Sum.inr))

theorem separated (F : Fence s δ) (hs : s.Ready) {x y z : ℕ → ℚ}
    (h : Three x y z) (b : X)
    (hn : F.N b (s.c ∘ x) (s.c ∘ z)) (hg : F.G b (s.c ∘ y)) : False := by
  have he := s.ind _ _ (h.shape (triple_in_slots (i := 0) (j := 1) (k := 2)
    (by decide) (by decide)))
  have ht := (F.test_N hs Sum.inl (Sum.inr ∘ Sum.inr)).and
    ((F.test_G hs).comp (Sum.inr ∘ Sum.inl))
  obtain ⟨a,ha,hb⟩ := (he _ ht.exists).mp ⟨b,hn,hg⟩
  exact F.blocks a ha hb

/-- Realizations of arbitrarily many successive triples. -/
def Runs (F : Fence s δ) : Prop :=
  ∀ n : ℕ, ∃ (b : X) (x z y : Fin n → ℕ → ℚ),
    (∀ i, Three (x i) (z i) (y i)) ∧
    (∀ i j, i < j → Ahead (y i) (x j)) ∧
    ∀ i, F.N b (s.c ∘ x i) (s.c ∘ z i) ∧ F.G b (s.c ∘ y i)

theorem triples_ahead {x z y u v w : ℕ → ℚ}
    (h : Three x z y) (g : Three u v w) (a : Ahead y u) :
    Ahead (pack3 x z y) (pack3 u v w) := by
  have l : Ahead (pack3 x z y) u := by
    rintro (i|i|i) j
    · exact (h.left.trans (h.right.trans a)) i j
    · exact (h.right.trans a) i j
    · exact a i j
  rintro i (j|j|j)
  · exact l i j
  · exact (l.trans g.left) i j
  · exact (l.trans (g.left.trans g.right)) i j

theorem grid (F : Fence s δ) (hs : s.Ready) (h : F.Runs) (n : ℕ) :
    Grid F.Entry 2 n := by
  let a (i j : ℕ) := slot i ∘ slot (J := ℕ) j
  let d (i j : ℕ) := pack3 (a i 0) (a i (2*j+1)) (a i (2*j+2))
  apply Grid.ofPairs n (fun i j => s.c ∘ d i j)
  · intro i _ j k hjk b h₁ h₂
    have e : Three (a i 0) (a i (2*j+2)) (a i (2*k+1)) :=
      (triple_in_slots (by omega) (by omega)).map (slot_mono _)
    exact F.separated hs e b h₂.1 h₁.2
  intro f
  obtain ⟨b,x,z,y,ht,ha,hg⟩ := h n
  let src := fun i => pack3 (x i) (z i) (y i)
  let dst := fun i : Fin n => d i.val (f i.val)
  have e (i : Fin n) : Three (a i.val 0) (a i.val (2 * f i.val + 1))
      (a i.val (2 * f i.val + 2)) :=
    (triple_in_slots (by omega) (by omega)).map (slot_mono _)
  have hh : Shape (Function.uncurry src) (Function.uncurry dst) :=
    shape_union (fun i j hij => triples_ahead (ht i) (ht j) (ha i j hij))
      (fun i j hij => triples_ahead (e i) (e j) (fun _ _ =>
        slot_early (show i.val < j.val from hij)))
      (fun i => (ht i).shape (e i))
  have test : Test R s.A (fun v (u : Fin n × Triple → X) =>
      ∀ i, F.Entry v (u ∘ Prod.mk i)) :=
    Over.all fun i => (F.entry_test hs).comp (Prod.mk i)
  obtain ⟨b',hb⟩ := (s.ind _ _ hh _ test.exists).mp ⟨b,hg⟩
  exact ⟨b',fun i hi => hb ⟨i,hi⟩⟩

theorem no_runs {L : Language.{0,0}} {T : L.Theory} {M α : Type} [L.Structure M]
    [Finite α] [Nonempty M] [M ⊨ T] {E : (α → M) → (α → M) → Prop}
    {t : Data E} (F : Fence t δ) (ht : t.Ready) (hE : Fam L E)
    (h : ¬ TP₂ T) : ¬ F.Runs :=
  fun hr => h (((F.entry_test ht).uniform hE).tp₂ le_rfl (F.grid ht hr))

end Fence
end
end SimplicityViaCuts
