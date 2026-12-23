module
public import Cuts.Unary

/-!
Transport and realization for a countable list of formulas on a
sequence. These tools concern the whole first-order language. Only
countable saturation for the displayed formulas is needed.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {X Y I J : Type} {L : Language.{0,0}} {M N α β : Type}
  [L.Structure M] [L.Structure N]

theorem Def.compare {P : (α → M) → Prop} (h : Def L P) (p : Prop) :
    Def L (fun x => (p ↔ P x)) := by
  by_cases hp : p
  · exact h.congr fun _ => by simp [hp]
  · exact h.not.congr fun _ => by simp [hp]

theorem WithParams.not {P : (α → M) → Prop} (h : WithParams L P) :
    WithParams L (fun x => ¬ P x) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.not,fun v => Formula.realize_not.trans (not_congr (hφ v))⟩

theorem WithParams.compare {P : (α → M) → Prop} (h : WithParams L P) (p : Prop) :
    WithParams L (fun x => (p ↔ P x)) := by
  by_cases hp : p
  · simpa only [hp,true_iff] using h
  · simpa only [hp,false_iff] using h.not

theorem WithParams.and {P Q : (α → M) → Prop} (h : WithParams L P) (g : WithParams L Q) :
    WithParams L (fun x => P x ∧ Q x) := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨φ ⊓ ψ,fun v => Formula.realize_inf.trans (and_congr (hφ v) (hψ v))⟩

theorem Fam.fixed {P : (α → M) → (β → M) → Prop} (h : Fam L P) (b : β → M) :
    WithParams L (fun x => P x b) := by
  refine ((h.app (Sum.inr : α → M ⊕ α) (Sum.inl ∘ b))).params (Sum.elim Sum.inl Sum.inr)

theorem Uniform.fixed {P : (α → M) → Y → Prop} (h : Uniform L P) (a : Y) :
    WithParams L (fun x => P x a) := by
  obtain ⟨_,_,φ,c,hc⟩ := h
  obtain ⟨ψ,hψ⟩ := (Fam.holds (M := M) φ).fixed (c a)
  exact ⟨ψ,fun x => (hψ _).trans (hc x a)⟩

theorem CountSat.with_fixed [Countable I] (sat : CountSat L M)
    {Q : (α → M) → Prop} (h : WithParams L Q)
    (P : I → (α → M) → Prop) (hp : ∀ i, WithParams L (P i))
    (hf : ∀ s : Finset I, ∃ x, Q x ∧ ∀ i ∈ s, P i x) :
    ∃ x, Q x ∧ ∀ i, P i x := by
  let F := Sum.elim (fun _ : Unit => Q) P
  have hF : ∀ d, WithParams L (F d) := by
    rintro (u|i)
    · exact h
    · exact hp i
  obtain ⟨x,hx⟩ := sat F hF (by
    intro s
    obtain ⟨x,hx,hu⟩ := hf (s.preimage Sum.inr Sum.inr_injective.injOn)
    refine ⟨x,?_⟩
    rintro (u|i) hi
    · exact hx
    · exact hu i (Finset.mem_preimage.mpr hi))
  exact ⟨x,hx (.inl ()),fun i => hx (.inr i)⟩

theorem IndSequence.same [LinearOrder I] [Finite J] {c : I → β → M}
    (hi : IndSequence L c) {f g : J → I} (he : Shape f g)
    {P : (J × β → M) → Prop} (hp : Def L P) :
    P (fun u => c (f u.1) u.2) ↔ P (fun u => c (g u.1) u.2) := by
  obtain ⟨n,a,b,r,rfl,rfl⟩ := he.factor
  obtain ⟨φ,hφ⟩ := hp.comp (fun u => (r u.1,u.2))
  exact (hφ _).symm.trans ((hi n _ _ a.strictMono b.strictMono φ).trans (hφ _))

theorem IndSequence.map [LinearOrder I] {c : I → β → M}
    (hi : IndSequence L c) (e : M ↪ₑ[L] N) : IndSequence L (fun i => e ∘ c i) :=
  fun k f g hf hg ψ => (e.map_formula ψ (fun t => c (f t.1) t.2)).trans
    ((hi k f g hf hg ψ).trans (e.map_formula ψ (fun t => c (g t.1) t.2)).symm)

theorem Scaled.map [LinearOrder I] [Finite α] {c : I → β → M}
    {φ : ℕ → L.Formula (α ⊕ β)} (h : Scaled φ c) (e : M ↪ₑ[L] N) :
    Scaled φ (fun i => e ∘ c i) := by
  have hm (i : ℕ) (x : α → M) (y : β → M) :
      Holds (φ i) (e ∘ x) (e ∘ y) ↔ Holds (φ i) x y := by
    unfold Holds
    rw [show Sum.elim (e ∘ x) (e ∘ y) = e ∘ Sum.elim x y from
      funext fun j => by cases j <;> rfl]
    exact e.map_formula _ _
  intro s t hst
  obtain ⟨hp,x,hx,hn⟩ := h _ _ hst
  exact ⟨fun i => sectionImp_map e (hp i),e ∘ x,fun i => (hm _ _ _).mpr (hx i),
    fun h => hn ((hm _ _ _).mp h)⟩

/-- The data used by the numerical height construction. -/
structure Scale (X Y : Type) where
  c : ℚ → Y
  p : ℕ → X → Y → Prop
  down : ∀ i x y, p (i+1) x y → p i x y
  push : ∀ i s t, s < t → ∀ x, p (i+1) x (c s) → p i x (c t)
  gap : ∀ s t, s < t → ∃ x, (∀ i, p i x (c t)) ∧ ¬ p 0 x (c s)

namespace Scale
variable (H : Scale X Y)

theorem lower {i j : ℕ} (h : i ≤ j) {x : X} {a : Y} : H.p j x a → H.p i x a :=
  Decreases.lower H.down h x a

def Moves := ∀ {I : Type} [Countable I] (f g : I → ℚ), Shape f g → ∀ x,
  ∃ y, ∀ t i, H.p i x (H.c (f t)) ↔ H.p i y (H.c (g t))

theorem moves_of_ind [Finite α] {c : ℚ → β → M}
    {φ : ℕ → L.Formula (α ⊕ β)} (hs : Scaled φ c) (hd : GlobalDown φ)
    (hi : IndSequence L c) (sat : CountSat L M) :
    (Scale.mk c (fun i => Holds (φ i)) (hd M) (fun i s t h => (hs s t h).1 i)
      (fun s t h => (hs s t h).2)).Moves := by
  intro J _ f g e x
  let P := fun (d : J × ℕ) y => Holds (φ d.2) x (c (f d.1)) ↔ Holds (φ d.2) y (c (g d.1))
  have hp (d) : WithParams L (P d) := ((Fam.holds _).fixed (c (g d.1))).compare _
  obtain ⟨y,hy⟩ := sat P hp (by
    intro s
    let Q := fun (v : s × β → M) =>
      ∃ y, ∀ d : s, Holds (φ d.val.2) x (c (f d.val.1)) ↔ Holds (φ d.val.2) y (v ∘ Prod.mk d)
    have hq : Def L Q := by
      apply Def.ex
      apply Def.all
      intro d
      exact ((Fam.holds _).app Sum.inr (Sum.inl ∘ Prod.mk d)).compare _
    obtain ⟨y,hy⟩ := (IndSequence.same hi (e.comp (fun d : s => d.val.1)) hq).mp
      ⟨x,fun _ => Iff.rfl⟩
    exact ⟨y,fun d h => hy ⟨d,h⟩⟩)
  exact ⟨y,fun t i => hy (t,i)⟩

end Scale
end
end SimplicityViaCuts
