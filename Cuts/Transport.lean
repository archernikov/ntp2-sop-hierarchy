module
public import Cuts.Signs

/-!
Moving blocks while fixing a tail. In the construction every point
has two rational indices. The first names a block and the second is
the position in that block. No automorphism of a saturated model is
assumed. All parameter moves are applications of countable saturation.
-/

namespace SimplicityViaCuts
@[expose] public section

variable {X I J K : Type} {R : X → X → Prop} {A : Set X} {s : Data R}

theorem Same.name {a b : I → X} (u : J → X)
    (h : Same R A (Sum.elim a u) (Sum.elim b u)) :
    Same R (A ∪ Set.range u) a b := by
  rintro P ⟨Q,hQ,he⟩
  let B := A ∪ Set.range u
  have hp (x : B) : ∃ j : (I ⊕ J) ⊕ A, ∀ t : I → X,
      readAt A (Sum.elim t u) j = x.val := by
    rcases x.property with hx|⟨j,hj⟩
    · exact ⟨.inr ⟨x.val,hx⟩,fun _ => rfl⟩
    · exact ⟨.inl (.inr j),fun _ => hj⟩
  choose p hp' using hp
  let f : I ⊕ B → (I ⊕ J) ⊕ A := Sum.elim (Sum.inl ∘ Sum.inl) p
  have eq (t : I → X) : readAt A (Sum.elim t u) ∘ f = readAt B t := by
    funext i
    cases i with
    | inl i => rfl
    | inr x => exact hp' x t
  have e := h (fun v => Q (readAt A v ∘ f)) ⟨_,hQ.comp f,fun _ => Iff.rfl⟩
  rw [eq,eq] at e
  exact (he _).symm.trans (e.trans (he _))

theorem Same.test {a b : I → X} {x y : X}
    (h : Same R A (attach x a) (attach y b)) {P : X → (J → X) → Prop}
    (hp : Test R A P) (f : J → I) : P x (a ∘ f) ↔ P y (b ∘ f) :=
  h _ (hp.comp f)

theorem Test.mono {P : X → (I → X) → Prop} {B : Set X}
    (hp : Test R A P) (h : A ⊆ B) : Test R B P := Over.mono hp h

theorem Test.not {P : X → (I → X) → Prop}
    (hp : Test R A P) : Test R A (fun b Y => ¬ P b Y) := Over.not hp

theorem Shape.adjoin {f g : I → ℚ} (h : Shape f g) (u : J → ℚ)
    (he : ∀ i j, (f i < u j ↔ g i < u j) ∧ (u j < f i ↔ u j < g i)) :
    Shape (Sum.elim f u) (Sum.elim g u) := by
  rintro (i|i) (j|j)
  · exact h _ _
  · exact (he i j).1
  · exact (he j i).2
  · exact Iff.rfl

theorem Ind.adjoin {c : ℚ → X} (hi : Ind R A c)
    {f g : I → ℚ} (h : Shape f g) (u : J → ℚ)
    (he : ∀ i j, (f i < u j ↔ g i < u j) ∧ (u j < f i ↔ u j < g i)) :
    Same R (A ∪ Set.range (c ∘ u)) (c ∘ f) (c ∘ g) := by
  apply Same.name
  have e (v : I → ℚ) : c ∘ Sum.elim v u = Sum.elim (c ∘ v) (c ∘ u) :=
    funext fun i => by cases i <;> rfl
  rw [← e,← e]
  exact hi _ _ (h.adjoin u he)

theorem Shape.blocks {f g : I → ℚ} (h : Shape f g) :
    Shape (fun i : I × ℚ => slot (f i.1) i.2) (fun i : I × ℚ => slot (g i.1) i.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  have he : f i = f j ↔ g i = g j :=
    ⟨fun e => h.eq e,fun e => (show Shape g f from fun i j => (h i j).symm).eq e⟩
  simp only [slot_lt,h i j,he]

/-- A rational block of the fixed sequence. -/
noncomputable def Data.block (s : Data R) (t : ℚ) : ℚ → X := s.c ∘ slot t

def Replay (s : Data R) (b b' : X) (Y Y' : ℚ → X) :=
  ∀ P, Test R s.A P → (P b Y ↔ P b' Y')

namespace Replay
variable {b b' : X} {Y Y' : ℚ → X} {S : Scheme R}

theorem plus (h : Replay S.s b b' Y Y') (p : S.Plus b Y) : S.Plus b' Y' :=
  fun d => (h _ (Scheme.fault_test d).not).mp (p d)

theorem minus (h : Replay S.s b b' Y Y') (p : Scheme.Minus R b Y) :
    Scheme.Minus R b' Y' := fun q => (h _ (Scheme.minus_test R _ q)).mp (p q)

theorem fault (h : Replay S.s b b' Y Y') {d : S.Fault} (p : d.val b Y) :
    d.val b' Y' := (h _ (Scheme.fault_test d)).mp p

end Replay

abbrev ThreeQ := ℚ ⊕ ℚ ⊕ ℚ
def join3 (x y z : ℚ → ℚ) : ThreeQ → ℚ := Sum.elim x (Sum.elim y z)

theorem Three.order {x y z u v w : ℚ → ℚ} (h : Three x y z) (g : Three u v w) :
    Shape (join3 x y z) (join3 u v w) := by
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

theorem Three.early {x y z : ℚ → ℚ} (h : Three x y z) {u : I → ℚ} (a : Ahead z u) :
    Ahead (join3 x y z) u := by
  rintro (i|i|i) j
  · exact (h.left.trans (h.right.trans a)) i j
  · exact (h.right.trans a) i j
  · exact a i j

theorem Data.transfer (s : Data R) (sat : Full R) (b : X)
    {x y z u v w : ℚ → ℚ} (h : Three x y z) (g : Three u v w)
    (B : Set ℚ) (hz : ∀ t ∈ B, Ahead z (slot (J := ℚ) t))
    (hw : ∀ t ∈ B, Ahead w (slot (J := ℚ) t)) :
    ∃ b', Replay s b b' (s.c ∘ x) (s.c ∘ u) ∧ Replay s b b' (s.c ∘ y) (s.c ∘ v) ∧
      Replay s b b' (s.c ∘ z) (s.c ∘ w) ∧
      ∀ t ∈ B, Replay s b b' (s.block t) (s.block t) := by
  have : Countable s.A := s.count
  let r := fun i : B × ℚ => slot i.1.val i.2
  have h₁ := h.early (u := r) (fun i j => hz j.1 j.1.property i j.2)
  have h₂ := g.early (u := r) (fun i j => hw j.1 j.1.property i j.2)
  have he := s.ind _ _ ((h.order g).adjoin r (fun i j =>
    ⟨iff_of_true (h₁ i j) (h₂ i j),iff_of_false (h₁ i j).not_gt (h₂ i j).not_gt⟩))
  obtain ⟨b',hb⟩ := sat.move he b
  exact ⟨b',fun _ hp => hb.test hp (Sum.inl ∘ Sum.inl),
    fun _ hp => hb.test hp (Sum.inl ∘ Sum.inr ∘ Sum.inl),
    fun _ hp => hb.test hp (Sum.inl ∘ Sum.inr ∘ Sum.inr),
    fun t ht _ hp => hb.test hp (Sum.inr ∘ Prod.mk (⟨t,ht⟩ : B))⟩

end
end SimplicityViaCuts
