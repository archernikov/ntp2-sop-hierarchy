module
public import Cuts.Fibres
public import Cuts.Cycles

/-!
One object variable. The fibre and projection from Cuts.Fibres are
uniform families of first-order formulas. In a fibre the additional
parameter is a finite tuple. For a projection the extra parameter is
a second copy of the index. Any further parameters are incorporated
in the finite tuples indexing formula instances.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {L : Language.{0,0}} {T : L.Theory} {M α γ δ Y : Type} [L.Structure M]

def Stairs (L : Language.{0,0}) (M : Type) [L.Structure M] (α : Type) :=
  ∃ (Y : Type) (P : ℕ → (α → M) → Y → Prop), (∀ i, Uniform L (P i)) ∧
    Decreases P ∧ Long P

def combine (e : α ≃ γ ⊕ δ) (u : γ → M) (v : δ → M) := Sum.elim u v ∘ e

theorem combine_onto (e : α ≃ γ ⊕ δ) (x : α → M) :
    ∃ u v, combine e u v = x := by
  refine ⟨x ∘ e.symm ∘ Sum.inl,x ∘ e.symm ∘ Sum.inr,?_⟩
  funext i
  conv_rhs => rw [← e.symm_apply_apply i]
  unfold combine
  simp only [Function.comp_apply]
  cases e i <;> rfl

theorem Uniform.freeze [Finite γ] (e : α ≃ γ ⊕ δ) {P : (α → M) → Y → Prop}
    (h : Uniform L P) :
    Uniform L (fun v (a : (γ → M) × Y) => P (combine e a.1 v) a.2) := by
  obtain ⟨β,hβ,φ,c,hc⟩ := h
  let Q := fun (v : δ → M) (z : γ ⊕ β → M) =>
    Holds φ (combine e (z ∘ Sum.inl) v) (z ∘ Sum.inr)
  have hq : Fam L Q := by
    apply Fam.mk
    refine ((Fam.holds φ).app (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl ∘ e)
      (Sum.inr ∘ Sum.inr)).congr fun a => ?_
    have he : a ∘ (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl ∘ e) =
        combine e ((a ∘ Sum.inr) ∘ Sum.inl) (a ∘ Sum.inl) := by
      funext i
      unfold combine
      simp only [Function.comp_apply]
      cases e i <;> rfl
    rw [he]
    rfl
  obtain ⟨ψ,hψ⟩ := hq
  exact ⟨_,inferInstance,ψ,fun a => Sum.elim a.1 (c a.2),
    fun v a => (hψ _ _).trans (hc _ _)⟩

theorem Uniform.project [Finite δ] (e : α ≃ γ ⊕ δ) {P : (α → M) → Y → Prop}
    (h : Uniform L P) : Uniform L (fun u a => ∃ v, P (combine e u v) a) := by
  obtain ⟨β,hβ,φ,c,hc⟩ := h
  let Q := fun (u : γ → M) (z : β → M) => ∃ v, Holds φ (combine e u v) z
  have hq : Fam L Q := by
    apply Fam.mk
    apply Def.ex
    refine ((Fam.holds φ).app (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∘ e)
      (Sum.inl ∘ Sum.inr)).congr fun a => ?_
    have he : a ∘ (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∘ e) =
        combine e ((a ∘ Sum.inl) ∘ Sum.inl) (a ∘ Sum.inr) := by
      funext i
      unfold combine
      simp only [Function.comp_apply]
      cases e i <;> rfl
    rw [he]
    rfl
  obtain ⟨ψ,hψ⟩ := hq
  exact ⟨β,hβ,ψ,c,fun u a => (hψ u _).trans (exists_congr fun _ => hc _ _)⟩

theorem Stairs.split [Nonempty M] [Finite γ] [Finite δ] (e : α ≃ γ ⊕ δ)
    (h : Stairs L M α) : Stairs L M δ ∨ Stairs L M γ := by
  obtain ⟨Y,P,hp,hd,hl⟩ := h
  rcases Fibres.split (combine_onto e) hl with hf|⟨k,hk⟩
  · exact .inl ⟨_,_,fun i => (hp (i+1)).freeze e,Fibres.fibre_down hd,hf⟩
  · refine .inr ⟨Y × Y,Fibres.project (combine e) P k,fun i => ?_,
      Fibres.project_down hd k,hk⟩
    exact Uniform.project e (((hp (k+1+i)).pull Prod.snd).and ((hp 1).not.pull Prod.fst))

theorem Stairs.single [Nonempty M] [Finite α] (h : Stairs L M α) : Stairs L M Unit := by
  classical
  let _ := Fintype.ofFinite α
  suffices aux : ∀ n (β : Type) [Fintype β], Fintype.card β = n → Stairs L M β →
      Stairs L M Unit from aux _ α rfl h
  intro n
  induction n with
  | zero =>
    intro β _ hb hs
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hb
    obtain ⟨_,_,_,_,hl⟩ := hs
    obtain ⟨_,hc⟩ := hl 3 0
    obtain ⟨x,hx,_⟩ := (hc 0 1 (by decide)).2
    obtain ⟨y,_,hy⟩ := (hc 1 2 (by decide)).2
    exact (hy ((Subsingleton.elim x y) ▸ hx)).elim
  | succ n ih =>
    intro β _ hb hs
    let e : β ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp [hb])
    exact (hs.split e).elim id (ih (Fin n) (Fintype.card_fin n))

theorem Ladder.stairs [Finite α] [Nonempty M]
    {E : (α → M) → (α → M) → Prop} (H : Ladder E) (hE : Fam L E) :
    Stairs L M α := by
  refine ⟨_,H.p,fun i => (H.test i).uniform hE,H.down,?_⟩
  intro n m
  refine ⟨fun i => H.c (place (Fin n) i),fun i j hij => ?_⟩
  have h := (place (Fin n)).strictMono hij
  obtain ⟨x,hx,hn⟩ := H.gap _ _ h
  exact ⟨fun k => H.push k _ _ h,x,hx m,hn⟩

end
end SimplicityViaCuts
