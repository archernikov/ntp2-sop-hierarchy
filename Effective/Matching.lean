module
public import Effective.Admissible

/-!
# Testing the full diagram over the parameters
-/
@[expose] public section
namespace OrderLaws.Effective

def injectiveOn (g : ℕ → ℕ) (l : List ℕ) : Bool :=
  l.all fun x => l.all fun y => decide (g x = g y → x = y)

theorem injectiveOn_iff (g l) :
    injectiveOn g l = true ↔ Set.InjOn g (elements l) := by
  simp only [injectiveOn,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h x hx y hy => h _ hx _ hy,fun h _ hx _ hy => h hx hy⟩

theorem extend_injection {l : List ℕ} {g : ℕ → ℕ} (h : Set.InjOn g (elements l)) :
    ∃ p : Perm, ∀ x ∈ elements l, p x = g x := by
  let := (elements_finite l).fintype
  let f (x : ↥(elements l)) := g x.1
  have hi : Function.Injective f := fun x y e => Subtype.ext (h x.2 y.2 e)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hi
  exact ⟨p,fun x hx => hp ⟨x,hx⟩⟩

theorem Fact.map_atom {a : Fact ℕ} {p : Perm} {g : ℕ → ℕ}
    (e : ∀ x ∈ a.atom.span, p x = g x) : (a.map g).atom = a.atom.go p := by
  have eq : g ∘ a.2 = p ∘ a.2 := funext fun i =>
    (e _ (a.span.symm ▸ (show a.2 i ∈ Set.range a.2 from ⟨i,rfl⟩))).symm
  unfold Fact.map
  rw [eq]
  rfl

namespace Table

def fitsAt (U T : Table) (l : List ℕ) (g : ℕ → ℕ) (i : ℕ) : Bool :=
  ((instances l i).all fun a => U.val a == T.val (a.map g)) &&
    ((List.finRange i).all fun j => l.all fun x => l.all fun y =>
      decide ((U.fn (⟨i,j⟩,x) = y) ↔ (T.fn (⟨i,j⟩,g x) = g y)))

def fits (U T : Table) (l : List ℕ) (g : ℕ → ℕ) (n : ℕ) : Bool :=
  (List.range (n+1)).all fun i => U.fitsAt T l g i

variable {U T : Table} {l : List ℕ} {g : ℕ → ℕ} {p : Perm}

theorem fitsAt_iff (e : ∀ x ∈ elements l, p x = g x) (i : ℕ) :
    U.fitsAt T l g i = true ↔ U.diagram.Alike (T.diagram.pull p) (elements l) i := by
  simp only [fitsAt,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_finRange,
    true_implies,decide_eq_true_eq]
  have sign (a : Fact ℕ) (hs : a.atom.span ⊆ elements l) :
      (U.val a = T.val (a.map g)) ↔
        (U.diagram.yes a.atom ↔ (T.diagram.pull p).yes a.atom) := by
    rw [yes]
    change _ ↔ (_ ↔ T.diagram.yes (a.atom.go p))
    rw [← Fact.map_atom (fun x hx => e x (hs hx)),yes]
    exact Bool.eq_iff_iff
  have op (j : Fin i) (x) (hx : x ∈ elements l) (y) (hy : y ∈ elements l) :
      T.fn (⟨i,j⟩,g x) = g y ↔ (T.diagram.pull p).f i j x = y := by
    rw [← e x hx,← e y hy,← p.injective.eq_iff (a := (T.diagram.pull p).f i j x),
      Diagram.pull_f]
    rfl
  constructor
  · rintro ⟨s,f⟩
    have signs : U.diagram.Signs (T.diagram.pull p) (elements l) i := by
      intro a hv hr hs
      obtain ⟨b,rfl⟩ := Fact.onto hv
      exact (sign b hs).mp (s b (mem_instances.mpr ⟨hr,hs⟩))
    refine ⟨⟨signs,?_⟩,⟨fun a hv hr hs => (signs a hv hr hs).symm,?_⟩⟩
    · intro j x hx hy
      exact (op j x hx _ hy).mp ((f j x hx _ hy).mp rfl)
    · intro j x hx hy
      exact (f j x hx _ hy).mpr ((op j x hx _ hy).mpr rfl)
  · intro h
    constructor
    · intro a ha
      obtain ⟨hr,hs⟩ := mem_instances.mp ha
      exact (sign a hs).mpr (h.1.1 _ a.valid hr hs)
    · intro j x hx y hy
      rw [op j x hx y hy]
      change U.diagram.f i j x = y ↔ _
      constructor
      · rintro rfl
        exact h.1.2 j x hx hy
      · rintro rfl
        exact h.2.2 j x hx hy

theorem fits_iff (e : ∀ x ∈ elements l, p x = g x) (n : ℕ) :
    U.fits T l g n = true ↔ ∀ i ≤ n, U.diagram.Alike (T.diagram.pull p) (elements l) i := by
  simp only [fits,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,fitsAt_iff e]

end Table
end OrderLaws.Effective
end
