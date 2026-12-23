module
public import Cuts.Reduct

/-!
Parameter sets and simultaneous substitution. Over R A P says that P is
given by one formula with parameters in A. A coordinate of a substitution
is either a variable or a named parameter.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {X ι κ γ δ : Type} {R : X → X → Prop} {A B : Set X}
  {P Q : (ι → X) → Prop}

def readAt (A : Set X) (v : ι → X) : ι ⊕ A → X := Sum.elim v Subtype.val

def Coord (A : Set X) (f : (ι → X) → X) : Prop :=
  ∃ i : ι ⊕ A, ∀ v, f v = readAt A v i

theorem Coord.var (A : Set X) (i : ι) : Coord A (fun v => v i) :=
  ⟨.inl i,fun _ => rfl⟩

theorem Coord.param {a : X} (ha : a ∈ A) : Coord A (fun _ : ι → X => a) :=
  ⟨.inr ⟨a,ha⟩,fun _ => rfl⟩

theorem Coord.comp {f : (ι → X) → X} (h : Coord A f) (g : ι → κ) :
    Coord A (fun v => f (v ∘ g)) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨Sum.map g id i, fun v => (hi (v ∘ g)).trans ?_⟩
  cases i <;> rfl

def Over (R : X → X → Prop) (A : Set X) (P : (ι → X) → Prop) : Prop :=
  ∃ Q : (ι ⊕ A → X) → Prop, Basic R Q ∧ ∀ v, Q (readAt A v) ↔ P v

theorem over_countable (R : X → X → Prop) (A : Set X) (ι : Type)
    [Countable A] [Countable ι] : {P : (ι → X) → Prop | Over R A P}.Countable := by
  let f := fun Q : (ι ⊕ A → X) → Prop => fun v => Q (readAt A v)
  refine ((basic_countable R (ι ⊕ A)).image f).mono ?_
  rintro P ⟨Q,hQ,he⟩
  exact ⟨Q,hQ,funext fun v => propext (he v)⟩

theorem Over.congr (h : Over R A P) (he : ∀ v, P v ↔ Q v) : Over R A Q :=
  (show P = Q from funext fun v => propext (he v)) ▸ h

theorem Basic.over (h : Basic R P) (A : Set X) : Over R A P :=
  ⟨_,h.comp Sum.inl,fun _ => Iff.rfl⟩

theorem Over.subst (h : Over R A P) (hAB : A ⊆ B) (g : (κ → X) → ι → X)
    (hg : ∀ i, Coord B fun v => g v i) : Over R B (fun v => P (g v)) := by
  obtain ⟨Q,hQ,he⟩ := h
  choose f hf using hg
  let u : ι ⊕ A → κ ⊕ B := Sum.elim f (fun a => .inr ⟨a.val,hAB a.property⟩)
  refine ⟨_,hQ.comp u,fun v => ?_⟩
  rw [show readAt B v ∘ u = readAt A (g v) from ?_]
  · exact he _
  · funext i
    cases i with
    | inl i => exact (hf i v).symm
    | inr a => rfl

theorem Over.mono (h : Over R A P) (hAB : A ⊆ B) : Over R B P :=
  h.subst hAB id (Coord.var B)

theorem Over.comp (h : Over R A P) (f : ι → κ) :
    Over R A (fun v => P (v ∘ f)) :=
  h.subst Set.Subset.rfl _ (fun i => Coord.var A (f i))

theorem Over.atom (R : X → X → Prop) {f g : (ι → X) → X}
    (hf : Coord A f) (hg : Coord A g) :
    Over R A (fun v => R (f v) (g v)) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨_,Basic.atom i j,fun v => by simp only [hi v,hj v]⟩

theorem Over.const (R : X → X → Prop) (A : Set X) (p : Prop) :
    Over R A (fun _ : ι → X => p) := by
  by_cases h : p
  · exact ⟨_,Basic.top,fun _ => (iff_true_intro h).symm⟩
  · exact ⟨_,Basic.top.neg,fun _ => by simp [h]⟩

theorem Over.and (h : Over R A P) (g : Over R A Q) :
    Over R A (fun v => P v ∧ Q v) := by
  obtain ⟨_,hP,hp⟩ := h
  obtain ⟨_,hQ,hq⟩ := g
  exact ⟨_,hP.and hQ,fun v => and_congr (hp v) (hq v)⟩

theorem Over.not (h : Over R A P) : Over R A (fun v => ¬ P v) := by
  obtain ⟨_,hP,hp⟩ := h
  exact ⟨_,hP.neg,fun v => not_congr (hp v)⟩

theorem Over.or (h : Over R A P) (g : Over R A Q) :
    Over R A (fun v => P v ∨ Q v) :=
  (h.not.and g.not).not.congr fun _ => by tauto

theorem Over.imp (h : Over R A P) (g : Over R A Q) :
    Over R A (fun v => P v → Q v) :=
  (h.and g.not).not.congr fun _ => by tauto

theorem Over.iff (h : Over R A P) (g : Over R A Q) :
    Over R A (fun v => P v ↔ Q v) :=
  ((h.imp g).and (g.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

theorem Over.ex {S : (ι → X) → X → Prop}
    (h : Over R A (fun v : ι ⊕ Unit → X => S (v ∘ Sum.inl) (v (.inr ())))) :
    Over R A (fun v => ∃ x, S v x) := by
  obtain ⟨Q,hQ,hq⟩ := h
  let join := fun (v : ι ⊕ A → X) x =>
    Sum.elim (Sum.elim (v ∘ Sum.inl) (fun _ : Unit => x)) (v ∘ Sum.inr)
  let u : (ι ⊕ Unit) ⊕ A → (ι ⊕ A) ⊕ Unit :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  refine ⟨fun v => ∃ x, Q (join v x),Basic.ex ?_,fun v =>
    exists_congr fun x => hq (Sum.elim v (fun _ => x))⟩
  refine (hQ.comp u).congr fun v => ?_
  have e : v ∘ u = join (v ∘ Sum.inl) (v (.inr ())) := by
    funext i
    rcases i with (i|⟨⟩)|a <;> rfl
  exact iff_of_eq (congrArg Q e)

theorem Over.forall {S : (ι → X) → X → Prop}
    (h : Over R A (fun v : ι ⊕ Unit → X => S (v ∘ Sum.inl) (v (.inr ())))) :
    Over R A (fun v => ∀ x, S v x) :=
  (Over.ex (S := fun v x => ¬ S v x) h.not).not.congr fun _ => not_exists_not

theorem Over.list {S : (ι → X) → γ → Prop} (l : List γ)
    (h : ∀ i ∈ l, Over R A (fun v => S v i)) :
    Over R A (fun v => ∀ i ∈ l, S v i) := by
  induction l with
  | nil => exact (Over.const R A True).congr fun _ => by simp
  | cons i l ih =>
    exact ((h i List.mem_cons_self).and
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).congr fun _ => by simp

theorem Over.all [Finite γ] {S : (ι → X) → γ → Prop}
    (h : ∀ i, Over R A (fun v => S v i)) :
    Over R A (fun v => ∀ i, S v i) := by
  classical
  let _ := Fintype.ofFinite γ
  exact (Over.list (S := S) Finset.univ.toList (fun i _ => h i)).congr fun _ => by simp

theorem Over.any [Finite γ] {S : (ι → X) → γ → Prop}
    (h : ∀ i, Over R A (fun v => S v i)) :
    Over R A (fun v => ∃ i, S v i) :=
  (Over.all (S := fun v i => ¬ S v i) (fun i => (h i).not)).not.congr fun _ => by simp

end
end SimplicityViaCuts
