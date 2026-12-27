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

def embed (p : Perm) : Atom ↪ Atom where
  toFun a := a.go p
  inj' := Function.LeftInverse.injective (g := fun a => a.go p.symm)
    (fun a => a.go_symm p)

theorem go_iff {a : Atom} {p : Perm} {x : ℕ} :
    p x ∈ (a.go p).span ↔ x ∈ a.span := by
  simp

theorem pay_pull (a : Atom) (p : Perm) (μ : Law World) :
    (μ.pull p).ev a.pay = μ.ev (a.go p).pay := rfl

end Atom

theorem union_go (p : Perm) (L : Finset Atom) :
    unionSpan (L.map (Atom.embed p)) = p '' unionSpan L := by
  ext x
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    change x ∈ (b.go p).span at hx
    rw [Atom.go_span] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,⟨_,hb,hy⟩,rfl⟩
  · rintro ⟨y,⟨a,ha,hy⟩,rfl⟩
    exact ⟨a.go p,Finset.mem_map.mpr ⟨a,ha,rfl⟩,Atom.go_iff.mpr hy⟩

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

variable {D p} {S A C : Set ℕ} {μ : Law World} {n : ℕ} {L : Finset Atom}

theorem active_go (h : (D.pull p).Active n L A) :
    D.Active n (L.map (Atom.embed p)) (p '' A) := by
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨x,hx,hx'⟩ := h.1 _ hb
    exact ⟨p x, Atom.go_iff.mpr hx, by simpa using hx'⟩
  · rw [union_go]
    rintro _ ⟨x,hx,rfl⟩ ha _ ⟨y,hy,rfl⟩ he
    exact Set.mem_image_of_mem p (h.2 x hx (by simpa using ha) y hy
      ((D.pull_names p n x y).mpr he))

theorem cert_go {a : Atom} (h : (D.pull p).Cert n L a) :
    D.Cert n (L.map (Atom.embed p)) (a.go p) := by
  intro ν
  obtain ⟨b,hb,hv⟩ := h (ν.pull p)
  rw [D.pull_delta p,a.pay_pull] at hv
  rw [Finset.card_map]
  exact ⟨b.go p,Finset.mem_map.mpr ⟨b,hb,rfl⟩,hv⟩

theorem Rule.pull (p : Perm) (h : D.Rule (p '' S) n) : (D.pull p).Rule S n := by
  have sub {a : Atom} (hs : a.span ⊆ S) : (a.go p).span ⊆ p '' S := by
    rw [Atom.go_span]
    exact Set.image_mono hs
  · intro L A ho ne act a hv hr hs cert
    have ok : Admissible n (p '' S) (L.map (Atom.embed p)) := by
      constructor
      · intro b hb
        obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hb
        have hh := ho.1 c hc
        exact ⟨hh.1,hh.2.1,sub hh.2.2⟩
      · rw [union_go,Set.ncard_image_of_injective _ p.injective]
        exact ho.2
    apply h _ _ ok ne.map (active_go act) (a.go p) hv hr _ (cert_go cert)
    rw [union_go,Atom.go_span,← Set.image_inter p.injective]
    exact Set.image_mono hs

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
