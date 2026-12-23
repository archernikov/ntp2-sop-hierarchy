module
public import Cuts.AllOrders

/-!
The unary inp-pattern in Theorem 6.1. The first and second parameter
blocks in an entry are consecutive points of one interval. We keep
only those coordinates actually occurring in the row formula. This
preserves mutual indiscernibility since no new parameter is added.
-/

open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {L : Language.{0,0}} {T : L.Theory} {M β : Type} [L.Structure M]

/-- All finite joint types are preserved by increasing reindexings
within each row. The row arities may be different. -/
def Mutual (L : Language.{0,0}) {N : Type} [L.Structure N] {B : ℕ → Type}
    (d : ∀ i, ℕ → B i → N) :=
  ∀ (k : ℕ) (r u v : Fin k → ℕ),
    (∀ a b, r a = r b → (u a < u b ↔ v a < v b)) →
    ∀ ψ : L.Formula (Σ a, B (r a)),
      ψ.Realize (fun p => d (r p.1) (u p.1) p.2) ↔
        ψ.Realize (fun p => d (r p.1) (v p.1) p.2)

/-- A one-variable inp-pattern with mutually indiscernible,
2-inconsistent rows and simultaneous realization of each transversal. -/
def UnaryInp (T : L.Theory) :=
  ∃ (M : T.ModelType.{0,0,0}) (B : ℕ → Type) (_ : ∀ i, Finite (B i))
    (ψ : ∀ i : ℕ, L.Formula (Unit ⊕ B i)) (d : ∀ i, ℕ → B i → M),
    Mutual L d ∧ (∀ i, Inconsistent (Holds (ψ i)) 2 (d i)) ∧
      ∀ f : ℕ → ℕ, ∃ x, ∀ i, Holds (ψ i) x (d i (f i))

theorem UnaryInp.inp (h : UnaryInp T) : Inp T := by
  obtain ⟨N,B,hB,ψ,d,_,hi,ht⟩ := h
  refine ⟨N,Unit,inferInstance,B,hB,ψ,d,fun _ => 2,fun i => ⟨le_rfl,hi i⟩,fun f _ => ?_⟩
  obtain ⟨x,hx⟩ := ht f
  exact ⟨x,fun i _ => hx i⟩

theorem Fam.coordinates {P : (Unit → M) → (β → M) → Prop} (h : Fam L P) :
    ∃ (γ : Type) (_ : Finite γ) (f : γ → β) (ψ : L.Formula (Unit ⊕ γ)),
      ∀ x y, Holds ψ x (y ∘ f) ↔ P x y := by
  classical
  obtain ⟨_,s,hs⟩ := h.depends
  let g (i : β) : Unit ⊕ s := if hi : i ∈ s then .inr ⟨i,hi⟩ else .inl ()
  obtain ⟨ψ,hψ⟩ := h.app Sum.inl g
  refine ⟨s,inferInstance,Subtype.val,ψ,fun x y => (hψ (Sum.elim x (y ∘ Subtype.val))).trans
    (hs _ _ _ _ (fun _ _ => rfl) ?_)⟩
  intro i hi
  simp [g,hi]

namespace Pattern
noncomputable def q (i j : ℕ) (b : Bool) := slot i (2*j + if b then 1 else 0)

theorem shape {k : ℕ} (r u v : Fin k → ℕ)
    (h : ∀ a b, r a = r b → (u a < u b ↔ v a < v b)) :
    Shape (fun z : Fin k × Bool => q (r z.1) (u z.1) z.2)
      (fun z => q (r z.1) (v z.1) z.2) := by
  rintro ⟨a,p⟩ ⟨b,t⟩
  simp only [q,slot_lt]
  by_cases e : r a = r b
  · have h₁ := h a b e
    have h₂ := h b a e.symm
    cases p <;> cases t <;> simp only [e,lt_self_iff_false,false_or,true_and,
      Bool.false_eq_true,↓reduceIte] <;> omega
  · simp [e]

noncomputable def d (c : ℚ → β → M) (i j : ℕ) (z : Bool × β) :=
  c (q i j z.1) z.2

theorem row_types {c : ℚ → β → M} (hi : IndSequence L c)
    {B : ℕ → Type} (f : ∀ i, B i → Bool × β) :
    Mutual L (fun i j => d c i j ∘ f i) := by
  intro k r u v h ψ
  let b : (Σ a, B (r a)) → (Fin k × Bool) × β :=
    fun z => ((z.1,(f _ z.2).1),(f _ z.2).2)
  have hp : Def L (Formula.Realize (M := M) ψ) := ⟨ψ,fun _ => Iff.rfl⟩
  exact IndSequence.same hi (shape r u v h) (hp.comp b)

def Entry (φ : ℕ → L.Formula (Unit ⊕ β)) (i : ℕ) (x : Unit → M) (a : Bool × β → M) :=
  ¬ Holds (φ (3*i)) x (a ∘ Prod.mk false) ∧ Holds (φ (3*i+1)) x (a ∘ Prod.mk true)

theorem entry_def (φ : ℕ → L.Formula (Unit ⊕ β)) (i : ℕ) : Fam L (Entry (M := M) φ i) :=
  Fam.mk (((Fam.holds _).app Sum.inl (Sum.inr ∘ Prod.mk false)).not.and
    ((Fam.holds _).app Sum.inl (Sum.inr ∘ Prod.mk true)))

theorem transversal {φ : ℕ → L.Formula (Unit ⊕ β)} {c : ℚ → β → M}
    (he : AllHeights φ c) (f : ℕ → ℕ) : ∃ x, ∀ i, Entry φ i x (d c i (f i)) := by
  let g := fun (t : ℚ) (k : ℕ) => ∃ i, slot i (2*f i) < t ∧ k ≤ 3*i+1
  have hg : Allowed g := by
    constructor
    · rintro t k ⟨i,h,hk⟩
      exact ⟨i,h,by omega⟩
    · rintro t r h k ⟨i,hi,hk⟩
      exact ⟨i,hi.trans h,by omega⟩
  obtain ⟨x,hx⟩ := (he g).mpr hg
  refine ⟨x,fun i => ⟨?_,(hx (slot i (2*f i+1)) _).mpr
    ⟨i,slot_mono i (by omega : 2*f i < 2*f i+1),le_rfl⟩⟩⟩
  intro h
  obtain ⟨j,hj,hk⟩ := (hx (slot i (2*f i)) (3*i)).mp h
  rcases slot_lt.mp hj with hji|⟨rfl,hji⟩ <;> omega

end Pattern
open Pattern

theorem HeightFamily.unary_inp (h : HeightFamily T) : UnaryInp T := by
  obtain ⟨β,_,φ,_,hs⟩ := h
  obtain ⟨N,c,hi,hc⟩ := hs ℚ
  choose B hB f ψ he using fun i => (entry_def (M := N) φ i).coordinates
  refine ⟨N,B,hB,ψ,fun i j => d c i j ∘ f i,row_types hi f,fun i => pair_inconsistent ?_,?_⟩
  · intro j k hjk x h₁ h₂
    have h := (he i x (d c i j)).mp h₁
    have g := (he i x (d c i k)).mp h₂
    exact g.1 ((AllHeights.necessary hc x).2 (slot i (2*j+1)) (slot i (2*k))
      (slot_mono i (by omega)) _ h.2)
  · intro u
    obtain ⟨x,hx⟩ := transversal hc u
    exact ⟨x,fun i => (he i _ _).mpr (hx i)⟩

end
end SimplicityViaCuts
