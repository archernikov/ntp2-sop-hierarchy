module
public import OrderLaws.Tree

/-!
# Finite sets of unary terms

Here `k` bounds the symbol levels strictly, and `m` bounds the depth
inclusively. The words are written with the last operation at the head.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

abbrev Op := Σ i : ℕ, Fin i
abbrev Word := List Op

def words (k m : ℕ) : Set Word :=
  {w | w.length ≤ m ∧ ∀ a ∈ w, a.1 < k}

variable {k m i j : ℕ} {w : Word}

theorem empty_word (k m) : [] ∈ words k m :=
  ⟨Nat.zero_le _,fun _ h => (List.not_mem_nil h).elim⟩

theorem cons_word {a : Op} (ha : a.1 < k) (hw : w ∈ words k m) :
    a :: w ∈ words k (m+1) := by
  refine ⟨Nat.succ_le_succ hw.1,?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|h
  · exact ha
  · exact hw.2 _ h

theorem tail_word {a : Op} (h : a :: w ∈ words k m) :
    w ∈ words k m :=
  ⟨(Nat.le_succ _).trans h.1,fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩

theorem words_mono (hk : i ≤ k) (hm : j ≤ m) : words i j ⊆ words k m :=
  fun _ h => ⟨h.1.trans hm,fun a ha => (h.2 a ha).trans_le hk⟩

theorem finite_words (k m) : (words k m).Finite := by
  induction m with
  | zero =>
    apply (Set.finite_singleton ([] : Word)).subset
    intro w h
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1)
  | succ m ih =>
    let head : (Σ i : Fin k, Fin i.val) → Op := fun a => ⟨a.1.val,a.2⟩
    let pair : Op × Word → Word := fun x => x.1 :: x.2
    apply (((Set.finite_range head).prod ih).image pair |>.insert []).subset
    intro w h
    cases w with
    | nil => exact Set.mem_insert _ _
    | cons a l =>
      have ha := h.2 a (List.mem_cons_self ..)
      exact Or.inr ⟨(a,l),⟨⟨⟨⟨a.1,ha⟩,a.2⟩,rfl⟩,Nat.le_of_succ_le_succ h.1,(tail_word h).2⟩,rfl⟩

abbrev Words (k m : ℕ) := ↥(words k m)

instance (k m) : Finite (Words k m) := (finite_words _ _).to_subtype

theorem range_bound {ι β : Type} [Finite ι] (u : ι → β) :
    (Set.range u).ncard ≤ Nat.card ι := by
  rw [← Set.image_univ,← Set.ncard_univ]
  exact Set.ncard_image_le Set.finite_univ

namespace Diagram
variable {D E : Diagram} {S T : Set ℕ}

def eval (D : Diagram) (x : ℕ) : Word → ℕ
  | [] => x
  | a :: w => D.f a.1 a.2 (D.eval x w)

@[simp] theorem eval_nil (D : Diagram) (x) : D.eval x [] = x := rfl
@[simp] theorem eval_cons (D : Diagram) (x) (a : Op) (w) :
    D.eval x (a :: w) = D.f a.1 a.2 (D.eval x w) := rfl

@[simp] theorem pull_eval (D : Diagram) (p : Perm) (x : ℕ) (w) :
    p ((D.pull p).eval x w) = D.eval (p x) w := by
  induction w with
  | nil => rfl
  | cons a l ih => rw [eval_cons,pull_f,ih,eval_cons]

def ball (D : Diagram) (k m : ℕ) (S : Set ℕ) :=
  {y | ∃ x ∈ S, ∃ w ∈ words k m, D.eval x w = y}

theorem into_ball (D : Diagram) (k m) : S ⊆ D.ball k m S :=
  fun x hx => ⟨x,hx,[],empty_word _ _,rfl⟩

theorem ball_mono (D : Diagram) (hk : i ≤ k) (hm : j ≤ m) (hs : S ⊆ T) :
    D.ball i j S ⊆ D.ball k m T := by
  rintro _ ⟨x,hx,w,hw,rfl⟩
  exact ⟨x,hs hx,w,words_mono hk hm hw,rfl⟩

theorem f_ball (D : Diagram) {x : ℕ} (hx : x ∈ D.ball k m S) (h : i < k) (j : Fin i) :
    D.f i j x ∈ D.ball k (m+1) S := by
  obtain ⟨a,ha,w,hw,rfl⟩ := hx
  exact ⟨a,ha,⟨i,j⟩::w,cons_word h hw,rfl⟩

theorem ball_image (D : Diagram) (k m S) :
    D.ball k m S = (fun p : ℕ × Word => D.eval p.1 p.2) '' (S ×ˢ words k m) := by
  ext y
  constructor
  · rintro ⟨x,hx,w,hw,rfl⟩
    exact ⟨⟨x,w⟩,⟨hx,hw⟩,rfl⟩
  · rintro ⟨⟨x,w⟩,⟨hx,hw⟩,rfl⟩
    exact ⟨x,hx,w,hw,rfl⟩

theorem ball_finite (D : Diagram) (k m) (h : S.Finite) :
    (D.ball k m S).Finite := by
  rw [D.ball_image]
  exact (h.prod (finite_words _ _)).image _

theorem ball_size (D : Diagram) (k m) (h : S.Finite) :
    (D.ball k m S).ncard ≤ S.ncard * (words k m).ncard := by
  rw [D.ball_image,← Set.ncard_prod]
  exact Set.ncard_image_le (h.prod (finite_words _ _))

def terms (D : Diagram) {ι : Type} (k m) (u : ι → ℕ) : ι × Words k m → ℕ :=
  fun a => D.eval (u a.1) a.2.val

theorem term_range (D : Diagram) {ι : Type} (k m) (u : ι → ℕ) :
    Set.range (D.terms k m u) = D.ball k m (Set.range u) := by
  ext
  constructor
  · rintro ⟨⟨x,w⟩,rfl⟩
    exact ⟨u x,⟨x,rfl⟩,w.1,w.2,rfl⟩
  · rintro ⟨_,⟨x,rfl⟩,w,hw,rfl⟩
    exact ⟨⟨x,⟨w,hw⟩⟩,rfl⟩

end Diagram
end OrderLaws
end
end
