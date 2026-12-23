module
public import Cuts.Word

/-!
The chain of sections of a countable partial type. One distinguished
conjunct already separates the two sections at every ordered pair.
The element variable b has the same arity as one vertex of the
original relation. The parameter variable is a rational block.
-/
namespace SimplicityViaCuts
@[expose] public section

variable {X I : Type} {R : X → X → Prop} {A : Set X}

/-- The data retained for both collapse arguments. -/
structure ChainType (R : X → X → Prop) where
  A : Set X
  base : A.Countable
  c : ℚ → ℚ → X
  ind : BlockInd R A c
  D : Type
  count : Countable D
  seed : D
  p : D → X → (ℚ → X) → Prop
  test : ∀ d, Test R A (p d)
  up : ∀ i j, i < j → ∀ b, (∀ d, p d b (c i)) → ∀ d, p d b (c j)
  gap : ∀ i j, i < j → ∃ b, (∀ d, p d b (c j)) ∧ ¬ p seed b (c i)

theorem Unary.ignore {Q : X → Prop} (h : Unary R A Q) (I : Type) :
    Test R A (fun b (_ : I → X) => Q b) :=
  h.atCoord (Sum.inl ())

namespace Scheme
open Layout
variable {S : Scheme R} (D : ℕ → S.Fault) (w : ℕ → Prop)

abbrev Conditions := S.Fault ⊕ ℚ ⊕ {i : ℕ // w i} × (S.Fault ⊕ Unit)

noncomputable def requirement : Conditions (S := S) w → X → (ℚ → X) → Prop
  | .inl d => fun b Y => ¬ d.val b Y
  | .inr (.inl q) => fun b _ => R (S.s.block L q) b
  | .inr (.inr (i,.inl d)) => fun b _ => ¬ d.val b (S.s.block (E i.val))
  | .inr (.inr (i,.inr _)) => fun b _ => (D i.val).val b (S.s.block (F i.val))

theorem requirement_test (d : Conditions (S := S) w) :
    Test R (exterior S.s) (requirement D w d) := by
  rcases d with d|q|⟨⟨i,hi⟩,d|u⟩
  · exact (fault_test d).not.mono (exterior_sub _)
  · exact Unary.ignore ((minus_test R _ q).specialize _
      (exterior_sub _) (exterior_left _)) ℚ
  · exact Unary.ignore (Q := fun b => ¬ d.val b (S.s.block (E i))) ((fault_test d).not.specialize _
      (exterior_sub _) (exterior_right _ (2*i+1))) ℚ
  · exact Unary.ignore (Q := fun b => (D i).val b (S.s.block (F i))) ((fault_test (D i)).specialize _
      (exterior_sub _) (exterior_right _ (2*i))) ℚ

theorem requirements (b : X) (Y : ℚ → X) :
    (∀ d, requirement D w d b Y) ↔ OutsideWord D w b ∧ S.Plus b Y := by
  constructor
  · intro h
    exact ⟨⟨fun q => h (.inr (.inl q)),fun i hi =>
      ⟨fun d => h (.inr (.inr (⟨i,hi⟩,.inl d))),h (.inr (.inr (⟨i,hi⟩,.inr ())))⟩⟩,
      fun d => h (.inl d)⟩
  · rintro ⟨⟨hl,hp⟩,h⟩ (d|q|⟨⟨i,hi⟩,d|u⟩)
    · exact h d
    · exact hl q
    · exact (hp i hi).1 d
    · exact (hp i hi).2

theorem chainType (S : Scheme R) : Nonempty (ChainType R) := by
  obtain ⟨D,h⟩ := schedule S.Fault
  have hd : ∀ d, ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ n, D (v n) = d := by
    intro d
    obtain ⟨v,hv,he⟩ := h d 0
    exact ⟨v,hv,fun n => (he n).2⟩
  obtain ⟨w,hw⟩ := greedy D
  refine ⟨exterior S.s,exterior_count _,S.s.block ∘ M,middle_ind _,
    Conditions (S := S) w,inferInstance,.inl (S.standard basicCheck),requirement D w,
    requirement_test D w,?_,?_⟩
  · intro i j hij b hb
    obtain ⟨he,hp⟩ := (requirements D w b _).mp hb
    exact (requirements D w b _).mpr ⟨he,hw.up hd he hij hp⟩
  · intro i j hij
    obtain ⟨b,he,hp,hb⟩ := hw.gap hij
    exact ⟨b,(requirements D w b _).mpr ⟨he,hp⟩,fun h' => h' hb⟩

end Scheme
end
end SimplicityViaCuts
