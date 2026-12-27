module
public import OrderLaws.Extension
public import Mathlib.Logic.Equiv.Fintype

/-! # Permuting the vertices -/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

abbrev Perm := Equiv.Perm ℕ

def Arrangement.pull (o : World) (p : Perm) : World where
  lt := fun x y => o.lt (p x) (p y)
  irr _ := o.irr _
  tr := o.tr
  tot := fun h => o.tot (p.injective.ne h)

def Law.pull (μ : Law World) (p : Perm) : Law World := μ.map fun o => o.pull p

namespace Atom

def go (a : Atom) (p : Perm) : Atom := ⟨a.tag,p ∘ a.arg⟩

@[simp] theorem go_span (a : Atom) (p : Perm) : (a.go p).span = p '' a.span := by
  simp [go,span,Set.range_comp]

theorem go_fixed {S : Set ℕ} {p : Perm} {a : Atom} (hp : ∀ x ∈ S, p x = x)
    (hs : a.span ⊆ S) : a.go p = a := by
  have h : p ∘ a.arg = a.arg := funext fun j => hp _ (hs (a.val_mem j))
  change Atom.mk a.tag (p ∘ a.arg) = _
  rw [h]

theorem go_trans (a : Atom) (p q : Perm) : (a.go p).go q = a.go (p.trans q) := rfl

@[simp] theorem go_symm (a : Atom) (p : Perm) : (a.go p).go p.symm = a := by
  have h : p.symm ∘ p ∘ a.arg = a.arg := by ext; simp
  change Atom.mk a.tag (p.symm ∘ p ∘ a.arg) = _
  rw [h]

theorem go_iff {a : Atom} {p : Perm} {x : ℕ} :
    p x ∈ (a.go p).span ↔ x ∈ a.span := by
  simp

theorem pay_pull (a : Atom) (p : Perm) (μ : Law World) :
    (μ.pull p).ev a.pay = μ.ev (a.go p).pay := rfl

end Atom

namespace Diagram

def pull (D : Diagram) (p : Perm) : Diagram where
  f i j x := p.symm (D.f i j (p x))
  yes a := D.yes (a.go p)

variable (D : Diagram) (p : Perm)

@[simp] theorem pull_symm : (D.pull p).pull p.symm = D := by
  cases D
  simp [pull,show ∀ a : Atom, (a.go p.symm).go p = a from fun a => a.go_symm p.symm]

@[simp] theorem pull_id : D.pull (Equiv.refl _) = D := rfl
theorem pull_trans (q : Perm) : (D.pull p).pull q = D.pull (q.trans p) := rfl

@[simp] theorem pull_f (i : ℕ) (j : Fin i) (x : ℕ) :
    p ((D.pull p).f i j x) = D.f i j (p x) := p.apply_symm_apply _

@[simp] theorem pull_names (i x y : ℕ) :
    (D.pull p).names i x y ↔ D.names i (p x) (p y) := by
  simp [names,pull,Equiv.symm_apply_eq]

theorem pull_covers (i : ℕ) (a : Atom) :
    (D.pull p).covers i a ↔ D.covers i (a.go p) := by
  unfold covers
  rw [Atom.go_span]
  simp only [Set.exists_mem_image,Set.forall_mem_image,pull_names,ne_eq,
    Equiv.apply_eq_iff_eq]

@[simp] theorem pull_before (a : Atom) (n : ℕ) :
    (D.pull p).before a n = D.before (a.go p) n := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [credit,pull_covers]
  rfl

theorem pull_cost (a : Atom) (μ : Law World) :
    (μ.pull p).ev ((D.pull p).cost a) = μ.ev (D.cost (a.go p)) := rfl

theorem pull_delta (a : Atom) (n : ℕ) (μ : Law World) :
    (μ.pull p).ev ((D.pull p).delta a n) = μ.ev (D.delta (a.go p) n) := by
  rw [ev_delta,ev_delta,pull_before,pull_cost]

variable {D p} {S A C : Set ℕ} {μ : Law World} {n : ℕ}

theorem Rule.pull (p : Perm) (h : D.Rule (p '' S) n) : (D.pull p).Rule S n := by
  intro T A hf ht hn ha free
  have sub : p '' A ⊂ p '' T := by
    refine ⟨Set.image_mono ha.1,fun hh => ha.2 ?_⟩
    intro x hx
    simpa using hh (Set.mem_image_of_mem p hx)
  have free' : D.FreeAt n (p '' A) (p '' T) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact Set.mem_image_of_mem p (free x hx y hy ((D.pull_names p n x y).mpr he))
  have card := Set.ncard_image_of_injective T p.injective
  obtain ⟨ν,g,b⟩ := h _ _ (hf.image p) (Set.image_mono ht) (card.trans_le hn) sub free'
  refine ⟨ν.pull p,?_,?_⟩
  · intro a hv hr hs
    rw [pull_cost]
    exact g (a.go p) hv hr (by rw [Atom.go_span]; exact Set.image_mono hs)
  · intro a hv hs
    rw [pull_delta,← card]
    apply b (a.go p) ⟨hv.1,hv.2.1,by rw [Atom.go_span]; exact Set.image_mono hv.2.2⟩
    intro h'
    apply hs
    intro x hx
    simpa using h' (Atom.go_iff.mpr hx)

theorem Legal.pull (p : Perm) (h : D.Legal (p '' S) μ) :
    (D.pull p).Legal S (μ.pull p) := by
  refine ⟨?_,fun _ => (h.2 _).pull p⟩
  intro a hv hs i
  rw [pull_cost,limitAt,pull_before]
  exact h.1 (a.go p) hv (by rw [Atom.go_span]; exact Set.image_mono hs) i

theorem Viable.pull (p : Perm) (h : D.Viable (p '' S)) : (D.pull p).Viable S := by
  obtain ⟨μ,h⟩ := h
  exact ⟨_,h.pull p⟩

theorem Request.pull (p : Perm) (h : D.Request C A n) :
    (D.pull p).Request (p.symm '' C) (p.symm '' A) n := by
  refine ⟨h.finite.image _,?_,Set.image_mono h.inside,?_,?_⟩
  · rw [Set.ncard_image_of_injective _ p.symm.injective]
    exact h.size
  · intro i hi
    apply Rule.pull
    rw [p.image_symm_image]
    exact h.rules i hi
  · intro i hi
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    rw [pull_names,p.apply_symm_apply,p.apply_symm_apply] at hn
    exact Set.mem_image_of_mem _ (h.free i hi x hx y hy hn)

end Diagram
end OrderLaws
end
end
