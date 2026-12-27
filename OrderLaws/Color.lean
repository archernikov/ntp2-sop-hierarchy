module
public import OrderLaws.Prescribe

/-!
# Reading a formula on a finite assignment of signs

A color is defined even for an assignment with no realization. When a
realization exists the value is independent of the realization.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
open scoped Classical

variable {α β I J : Type} {D E F : Diagram} {S B C : Set ℕ} {k n : ℕ}
  {p : Perm} {x x' : α → ℕ} {y y' : β → ℕ}

theorem ball_union (D : Diagram) (k m) (S T) :
    D.ball k m (S ∪ T) = D.ball k m S ∪ D.ball k m T := by
  ext a
  constructor
  · rintro ⟨x,hx,w,hw,rfl⟩
    exact hx.elim (fun h => Or.inl ⟨x,h,w,hw,rfl⟩) (fun h => Or.inr ⟨x,h,w,hw,rfl⟩)
  · rintro (h|h)
    · exact D.ball_mono le_rfl le_rfl Set.subset_union_left h
    · exact D.ball_mono le_rfl le_rfl Set.subset_union_right h

theorem Diagram.Near.pull (p : Perm) (h : D.Near E k (p '' S)) :
    (D.pull p).Near (E.pull p) k S := by
  constructor
  · intro a ha w hw
    apply p.injective
    rw [pull_eval,pull_eval]
    exact h.terms _ (Set.mem_image_of_mem p ha) w hw
  · intro i hi a hv hr hs
    apply h.signs i hi (a.go p) hv hr
    rw [Atom.go_span]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨b,hb,w,hw,rfl⟩ := hs hz
    exact ⟨p b,Set.mem_image_of_mem _ hb,w,hw,(D.pull_eval p b w).symm⟩

abbrev Slots (α : Type) (k : ℕ) := α × Words k k

def Diagram.list (D : Diagram) (k) (x : α → ℕ) := D.terms k k x

theorem Carries.base (h : Carries p (D.list k x) (D.list k x')) :
    Carries p x x' := fun a => h ⟨a,⟨[],empty_word _ _⟩⟩

theorem Carries.eval (h : Carries p (D.list k x) (D.list k x')) (a)
    {w} (hw : w ∈ words k k) : p (D.eval (x a) w) = D.eval (x' a) w :=
  h ⟨a,⟨_,hw⟩⟩

theorem Diagram.ball_xy (D : Diagram) (k) (x : α → ℕ) (y : β → ℕ) :
    D.ball k k (Set.range x ∪ Set.range y) =
    Set.range (D.list k x) ∪ Set.range (D.list k y) := by
  rw [ball_union]
  simp only [list,term_range]

theorem Diagram.equal_eval (h : D.f = E.f) (a w) : D.eval a w = E.eval a w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [eval_cons,eval_cons,ih,h]

theorem Diagram.equal_ball (h : D.f = E.f) :
    D.ball k n S = E.ball k n S := by simp only [ball,equal_eval h]

theorem near_transport (he : E.f = D.f) (hf : F.f = D.f)
    (hx : Carries p (D.list k x) (D.list k x'))
    (hy : Carries p (D.list k y) (D.list k y'))
    (hs : ∀ a ∈ pool (Set.range (D.list k x) ∪ Set.range (D.list k y)) k,
      E.yes a ↔ F.yes (a.go p)) :
    E.Near (F.pull p) k (Set.range x ∪ Set.range y) := by
  constructor
  · intro z hz w hw
    apply p.injective
    rw [pull_eval,equal_eval he,equal_eval hf]
    rcases hz with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [hx.base j,hx.eval j hw]
    · rw [hy.base j,hy.eval j hw]
  · rw [equal_ball he,D.ball_xy]
    intro i hi a ha hr sub
    exact hs a ⟨ha,hr.trans_lt hi,sub⟩

namespace Diagram

def paint (D : Diagram) (B C : Set ℕ) (q : Atom → Prop) : Diagram :=
  ⟨D.f,fun a => if Mixed a B C then q a else D.yes a⟩

def color (D : Diagram) (k : ℕ) (φ : LStar.Formula (α ⊕ β)) (x : α → ℕ) (y : β → ℕ) :=
  ∃ E : Diagram, E.Rich ∧ D.Near E k (Set.range x ∪ Set.range y) ∧ E.instanceOf φ x y

theorem color_iff {φ : LStar.Formula (α ⊕ β)} (h : Detects φ k) (he : E.Rich)
    (hn : D.Near E k (Set.range x ∪ Set.range y)) :
    D.color k φ x y ↔ E.instanceOf φ x y := by
  constructor
  · rintro ⟨F,hf,g,t⟩
    exact (h F E hf he _ _ (g.symm.trans hn)).mp t
  · exact fun t => ⟨E,he,hn,t⟩

theorem own_color {φ : LStar.Formula (α ⊕ β)} (h : Detects φ k) (hd : D.Rich)
    (B C : Set ℕ) (x : α → ℕ) (y : β → ℕ) :
    (D.paint B C D.yes).color k φ x y ↔ D.instanceOf φ x y := by
  have eq : D.paint B C D.yes = D := by cases D; simp [paint]
  rw [eq]
  exact color_iff h hd (Near.refl ..)

end Diagram
end OrderLaws
end
end
