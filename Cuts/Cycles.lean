module
public import Cuts.Ladder
public import Cuts.Dichotomy

/-!
Closing a finite cycle. Encode the first n + 1 levels by one finite
tuple. An edge carries membership at level i+1 forward to level i.
The witness on its first edge cannot return after n more edges.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {X Y I : Type} {L : Language.{0,0}} {T : L.Theory} {M α β : Type}
  [L.Structure M] {n : ℕ}

theorem Uniform.bundle [Finite I] {P : I → (α → M) → Y → Prop}
    (h : ∀ i, Uniform L (P i)) :
    ∃ (β : Type) (_ : Finite β) (Q : I → (α → M) → (β → M) → Prop) (c : Y → β → M),
      (∀ i, Fam L (Q i)) ∧ ∀ i x y, Q i x (c y) ↔ P i x y := by
  choose B hB φ a ha using h
  let Q (i : I) (x : α → M) (z : (Σ i, B i) → M) := Holds (φ i) x (z ∘ Sigma.mk i)
  refine ⟨_,inferInstance,Q,fun y u => a u.1 y u.2,?_,ha⟩
  exact fun i => Fam.mk ((Fam.holds (φ i)).app Sum.inl (Sum.inr ∘ Sigma.mk i))

def Step (Q : Fin (n+1) → X → Y → Prop) (y z : Y) :=
  (∀ i : Fin n, ∀ x, Q i.succ x y → Q i.castSucc x z) ∧
  ∃ x, Q (Fin.last n) x z ∧ ¬ Q 0 x y

theorem no_return (Q : Fin (n+1) → X → Y → Prop) :
    ¬ ∃ z : ℕ → Y, z (n+1) = z 0 ∧ ∀ i < n+1, Step Q (z i) (z (i+1)) := by
  rintro ⟨z,he,h⟩
  obtain ⟨x,hx,hn⟩ := (h 0 (Nat.succ_pos _)).2
  have walk (t : ℕ) (ht : t ≤ n) : Q ⟨n-t,by omega⟩ x (z (t+1)) := by
    induction t with
    | zero => exact hx
    | succ t ih =>
      let k : Fin n := ⟨n-(t+1),by omega⟩
      have e : k.succ = ⟨n-t,by omega⟩ := Fin.ext (by simp only [Fin.val_succ,k]; omega)
      apply (h (t+1) (by omega)).1 k x
      rw [e]
      exact ih (by omega)
  have hc := walk n le_rfl
  rw [he,show (⟨n-n,by omega⟩ : Fin (n+1)) = 0 from Fin.ext (Nat.sub_self _)] at hc
  exact hn hc

theorem step_def [Finite α] {Q : Fin (n+1) → (α → M) → (β → M) → Prop}
    (h : ∀ i, Fam L (Q i)) : Fam L (Step Q) := by
  apply Fam.mk
  unfold Step
  apply Def.and
  · apply Def.all
    intro i
    apply Def.forall
    exact ((h i.succ).app Sum.inr (Sum.inl ∘ Sum.inl)).imp
      ((h i.castSucc).app Sum.inr (Sum.inl ∘ Sum.inr))
  · apply Def.ex
    exact ((h (Fin.last n)).app Sum.inr (Sum.inl ∘ Sum.inr)).and
      ((h 0).app Sum.inr (Sum.inl ∘ Sum.inl)).not

theorem Ladder.ordered [Finite α] [Nonempty M]
    {E : (α → M) → (α → M) → Prop} (H : Ladder E) (hE : Fam L E) (n : ℕ) :
    ∃ (β : Type) (_ : Finite β) (φ : L.Formula (β ⊕ β)),
      OrderedWithoutCycle (Holds (M := M) φ) (n+1) := by
  let P (i : Fin (n+1)) := H.p i.val
  obtain ⟨β,hβ,Q,c,hQ,hc⟩ := Uniform.bundle (P := P) (L := L)
    (fun i => (H.test i.val).uniform hE)
  obtain ⟨φ,hφ⟩ := step_def hQ
  have e : Holds (M := M) φ = Step Q := funext fun x => funext fun y => propext (hφ x y)
  refine ⟨β,hβ,φ,?_⟩
  rw [e]
  refine ⟨⟨fun i => c (H.c (place ℕ i)),?_⟩,no_return Q⟩
  intro i j hij
  have he := (place ℕ).strictMono hij
  obtain ⟨x,hx,hn⟩ := H.gap _ _ he
  exact ⟨fun k a ha => (hc _ _ _).mpr (H.push k.val _ _ he a ((hc _ _ _).mp ha)),
    x,(hc _ _ _).mpr (hx n),fun h => hn ((hc _ _ _).mp h)⟩

theorem Ladder.cycles [Finite α] [Nonempty M] [M ⊨ T]
    {E : (α → M) → (α → M) → Prop} (H : Ladder E) (hE : Fam L E) (n : ℕ) :
    CycleSOP T (n+1) := by
  obtain ⟨β,hβ,φ,hφ⟩ := H.ordered hE n
  exact ⟨.of T M,β,hβ,φ,hφ⟩

theorem with_scheme {P : Prop} (h : ¬ TP₂ T) (ht : TP T)
    (finish : ∀ (N : Type) [L.Structure N] [Nonempty N] [N ⊨ T]
      (γ : Type) [Finite γ] (E : (γ → N) → (γ → N) → Prop),
      Fam L E → Scheme E → P) : P := by
  obtain ⟨N,γ,hγ,φ,hφ⟩ := tp_three h ht
  have : OmegaPower N ⊨ T := power_model _
  have hE := Fam.holds (M := OmegaPower N) φ
  have hs : Full (Holds (M := OmegaPower N) φ) := CountSat.full power_sat hE
  obtain ⟨S⟩ := scheme_of_order hE h hs (transfer_chain hφ)
  exact finish _ _ _ hE S

theorem with_ladder {P : Prop} (h : ¬ TP₂ T) (ht : TP T)
    (finish : ∀ (N : Type) [L.Structure N] [Nonempty N] [N ⊨ T]
      (γ : Type) [Finite γ] (E : (γ → N) → (γ → N) → Prop),
      Fam L E → Full E → Ladder E → P) : P := by
  apply with_scheme h ht
  intro N _ _ _ γ _ E hE S
  obtain ⟨C⟩ := S.chainType
  obtain ⟨H⟩ := C.ladder S.sat
  exact finish _ _ _ hE S.sat H

/-- The collapse for n ≥ 3 via the ladder of formulas. -/
theorem collapse_via_ladder (T : L.Theory) (h : ¬ TP₂ T) (n : ℕ) (hn : 3 ≤ n) :
    ¬ TP T ↔ ¬ CycleSOP T n := by
  apply not_congr
  refine ⟨?_,sopn_tp hn⟩
  intro ht
  obtain _|n := n
  · omega
  apply with_ladder h ht
  intro _ _ _ _ _ _ _ hE _ H
  exact H.cycles hE n

end
end SimplicityViaCuts
