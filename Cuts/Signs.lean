module
public import Cuts.Subblocks

/-!
The signs in the proof of the countable partial order. A fault is
a single negative test on two disjoint, ordered ω-subblocks. Although
there are uncountably many embeddings, there are only countably many
distinct predicates. Positive blocks omit every fault.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {X I : Type} {R : X → X → Prop} {A : Set X}

theorem test_countable (R : X → X → Prop) (A : Set X) (I : Type)
    [Countable I] [Countable A] : {P : X → (I → X) → Prop | Test R A P}.Countable := by
  let f := fun (Q : (Unit ⊕ I → X) → Prop) x a => Q (attach x a)
  refine ((over_countable R A (Unit ⊕ I)).image f).mono ?_
  intro P h
  exact ⟨_,h,rfl⟩

structure Scheme (R : X → X → Prop) where
  s : Data R
  sat : Full R
  tri : TriangleFree R
  ready : s.Ready
  test : ∀ δ, Fence s δ
  bound : ∀ δ, ¬ (test δ).Runs

theorem scheme_of_order {L : Language.{0,0}} {T : L.Theory} {M α : Type} [L.Structure M]
    [Finite α] [Nonempty M] [M ⊨ T] {E : (α → M) → (α → M) → Prop}
    (hE : Fam L E) (nt : ¬ TP₂ T) (sat : Full E) (he : OrderedWithoutCycle E 3) :
    Nonempty (Scheme E) := by
  obtain ⟨⟨a,ha⟩,h⟩ := he
  obtain ⟨c,hi,hc⟩ := ind_chain sat a ha
  obtain ⟨s,hs⟩ := maximal_family hE nt sat c hi hc
  let F δ := Classical.choice (Fence.exists_of_maximal sat hs δ)
  exact ⟨s,sat,triangle_iff.mpr h,hs.1,F,fun δ => (F δ).no_runs hs.1 hE nt⟩

namespace Scheme

variable (S : Scheme R)

def Fault := {P : X → (ℚ → X) → Prop //
  ∃ (δ : Check) (f g : ℕ → ℚ), StrictMono f ∧ StrictMono g ∧ Ahead f g ∧
    P = fun b Y => (S.test δ).N b (Y ∘ f) (Y ∘ g)}

variable {S}

theorem fault_test (d : S.Fault) : Test R S.s.A d.val := by
  obtain ⟨δ,f,g,_,_,_,e⟩ := d.property
  rw [e]
  exact (S.test δ).test_N S.ready f g

instance countFault (S : Scheme R) : Countable S.Fault := by
  have : Countable S.s.A := S.s.count
  unfold Fault
  change Set.Countable {P : X → (ℚ → X) → Prop | ∃ (δ : Check) (f g : ℕ → ℚ),
    StrictMono f ∧ StrictMono g ∧ Ahead f g ∧
      P = fun b Y => (S.test δ).N b (Y ∘ f) (Y ∘ g)}
  apply (test_countable R S.s.A ℚ).mono
  exact fun P hp => fault_test (S := S) ⟨P,hp⟩

variable (S)

def standard (δ : Check) : S.Fault :=
  ⟨_,δ,slot (0 : ℕ),slot (1 : ℕ),slot_mono _,slot_mono _,
    fun _ _ => slot_early (by decide : (0 : ℕ) < 1),rfl⟩

instance nonemptyFault (S : Scheme R) : Nonempty S.Fault := ⟨S.standard basicCheck⟩

def Plus (b : X) (Y : ℚ → X) := ∀ d : S.Fault, ¬ d.val b Y

def Minus (R : X → X → Prop) (b : X) (Y : ℚ → X) := ∀ q, R (Y q) b

theorem minus_test (R : X → X → Prop) (A : Set X) (q : ℚ) :
    Test R A (fun b Y => R (Y q) b) :=
  Over.atom R (Coord.var A (Sum.inr q)) (Coord.var A (Sum.inl ()))

variable {S} {b : X} {Y : ℚ → X}

theorem Plus.sub (h : S.Plus b Y) {u : ℚ → ℚ} (hu : StrictMono u) :
    S.Plus b (Y ∘ u) := by
  rintro ⟨P,δ,f,g,hf,hg,hl,rfl⟩
  exact h ⟨_,δ,u ∘ f,u ∘ g,hu.comp hf,hu.comp hg,fun i j => hu (hl i j),rfl⟩

theorem Minus.sub (h : Minus R b Y) (u : ℚ → ℚ) : Minus R b (Y ∘ u) :=
  fun i => h (u i)

theorem plus_of_good (h : S.s.Good b Y) : S.Plus b Y := by
  rintro ⟨P,δ,f,g,hf,hg,hl,rfl⟩ hn
  obtain ⟨t,ht⟩ := (S.test δ).some_neg
  exact ((fail_iff t b Y f g).mp (hn t ht)) (h _ _ _ (outside_inc t hf hg hl))

theorem plus_tail (S : Scheme R) {t : ℚ} {u : ℚ → ℚ}
    (hu : StrictMono u) (ht : ∀ i, t < u i) :
    S.Plus (S.s.c t) (S.s.c ∘ u) := by
  apply plus_of_good
  intro p l r hil
  have h := inc_map hil hu
  have he : Inc ((t :: l.map u) ++ r.map u) := by
    rw [List.cons_append,← List.map_append]
    refine List.pairwise_cons.mpr ⟨?_,h⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ht i
  obtain ⟨x,hx,h₁,h₂⟩ := S.ready.fills p _ _ he
  exact ⟨x,hx,h₁ t List.mem_cons_self,(cut_map _ _ _ _ _ _).mp
    ⟨fun i hi => h₁ i (List.mem_cons_of_mem _ hi),h₂⟩⟩

theorem minus_fault (S : Scheme R) (h : Minus R b Y) : (S.standard basicCheck).val b Y := by
  intro t _ hp
  have hr : t.val.2.length = 1 := t.property.2.2.2
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hr
  obtain ⟨x,_,hbx,_,hx⟩ := hp
  have hm : Sum.inr (α := ℕ) i ∈ t.val.2.map Sum.inr := by simp [hi]
  exact S.tri _ _ _ hbx (hx _ hm) (h _)

theorem Plus.good (h : S.Plus b Y) (hi : Ind R (insert b S.s.A) Y) :
    S.s.Good b Y := by
  intro p l r hl
  by_contra no
  let δ : Check := (p,l.length,r.length)
  apply h (S.standard δ)
  intro t _
  have hf := slot_mono (J := ℕ) (0 : ℕ)
  have hg := slot_mono (J := ℕ) (1 : ℕ)
  have he : Ahead (slot (J := ℕ) (0 : ℕ)) (slot (J := ℕ) (1 : ℕ)) :=
    fun _ _ => slot_early (by decide : (0 : ℕ) < 1)
  apply (fail_iff t b Y (slot (0 : ℕ)) (slot (1 : ℕ))).mpr
  intro e
  apply no
  exact (Data.Pass.word S.ready hi p (outside_inc t hf hg he) hl
    (by rw [List.length_map]; exact t.property.2.2.1)
    (by rw [List.length_map]; exact t.property.2.2.2)).mp e

/-- One positive block supplies the finite positive tests for any
fixed fence. No indiscernibility over b is assumed of the input. -/
theorem Plus.extract (h : S.Plus b Y) (δ : Check) :
    ∃ u : ℕ → ℚ, StrictMono u ∧ (S.test δ).G b (Y ∘ u) := by
  let B := insert b S.s.A
  have he : S.s.A ⊆ B := Set.subset_insert _ _
  have hb : b ∈ B := Set.mem_insert _ _
  have : Countable B := S.s.count.insert b
  obtain ⟨Z,hi,hz⟩ := Full.subblock S.sat B Y
  have hp : S.Plus b Z := by
    intro d hd
    obtain ⟨u,hu,e⟩ := hz _ ((fault_test d).fix b he hb) hd
    exact h.sub hu d e
  have hg := hp.good hi
  have good : (S.test δ).G b (Z ∘ place ℕ) := by
    intro t _
    apply (pass_map _ _ _ _ _ _ _).mp
    apply hg
    rw [← List.map_append]
    exact inc_map t.property (place ℕ).strictMono
  obtain ⟨u,hu,hg⟩ := hz _ ((((S.test δ).test_G S.ready).comp (place ℕ)).fix b he hb) good
  exact ⟨u ∘ place ℕ,hu.comp (place ℕ).strictMono,hg⟩

end Scheme
end
end SimplicityViaCuts
