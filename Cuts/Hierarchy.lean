module
public import Cuts.Arrays

/-!
The elementary implications between the order and tree properties.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {L : Language.{0,0}} {T : L.Theory} {X : Type}

/-- A triangle can repeat vertices. -/
def TriangleFree (R : X → X → Prop) : Prop :=
  ∀ a b c, R a b → R b c → R c a → False

theorem triangle_iff {R : X → X → Prop} :
    TriangleFree R ↔ ¬ ∃ z : ℕ → X, z 3 = z 0 ∧ ∀ i < 3, R (z i) (z (i+1)) := by
  constructor
  · rintro h ⟨z,e,g⟩
    have last := g 2 (by decide)
    rw [show 2+1 = 3 from rfl,e] at last
    exact h _ _ _ (g 0 (by decide)) (g 1 (by decide)) last
  · intro h a b c u v w
    let z : ℕ → X := fun i => if i = 1 then b else if i = 2 then c else a
    refine h ⟨z,rfl,fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact u
    · exact v
    · exact w

theorem strict_three : SOP T → CycleSOP T 3 := by
  rintro ⟨M,α,β,fa,fb,φ,a,h⟩
  let R := Holds (M := M) φ
  let S (u v : β → M) := (∀ x, R x u → R x v) ∧ (∃ x, R x v ∧ ¬ R x u)
  have d : Fam L S := by
    apply Fam.mk
    apply Def.and
    · apply Def.forall
      exact ((Fam.holds φ).app Sum.inr (Sum.inl ∘ Sum.inl)).imp
        ((Fam.holds φ).app Sum.inr (Sum.inl ∘ Sum.inr))
    · apply Def.ex
      exact ((Fam.holds φ).app Sum.inr (Sum.inl ∘ Sum.inr)).and
        ((Fam.holds φ).app Sum.inr (Sum.inl ∘ Sum.inl)).not
  apply d.ordered
  refine ⟨⟨a,h⟩,triangle_iff.mp ?_⟩
  rintro u v w ⟨_,x,hx,hx'⟩ hvw hwu
  exact hx' (hwu.1 x (hvw.1 x hx))

theorem sop_step {n : ℕ} (hn : 1 ≤ n) : CycleSOP T (n+1) → CycleSOP T n := by
  rintro ⟨M,α,fa,φ,⟨a,ha⟩,hc⟩
  let R := Holds (M := M) φ
  let S (u v : α → M) := R u v ∧ ∃ w, R u w ∧ R w v
  have d : Fam L S := by
    apply Fam.mk
    refine ((Fam.holds φ).app Sum.inl Sum.inr).and ?_
    apply Def.ex
    exact ((Fam.holds φ).app (Sum.inl ∘ Sum.inl) Sum.inr).and
      ((Fam.holds φ).app Sum.inr (Sum.inl ∘ Sum.inr))
  apply d.ordered
  refine ⟨⟨fun i => a (2*i), fun i j hij =>
    ⟨ha _ _ (by omega), a (2*i+1), ha _ _ (by omega), ha _ _ (by omega)⟩⟩,?_⟩
  rintro ⟨z,hz,he⟩
  obtain ⟨w,h₀,h₁⟩ := (he 0 hn).2
  let v : ℕ → (α → M)
    | 0 => z 0
    | 1 => w
    | i+2 => z (i+1)
  have vs (i : ℕ) (hi : 1 ≤ i) : v (i+1) = z i := by
    cases i with
    | zero => omega
    | succ i => rfl
  refine hc ⟨v,(vs n hn).trans hz,?_⟩
  rintro (_|_|i) h
  · exact h₀
  · exact h₁
  · exact (he (i+1) (by omega)).1

theorem sop_three {n : ℕ} (hn : 3 ≤ n) (h : CycleSOP T n) : CycleSOP T 3 := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ i hi ih => exact ih (sop_step (by omega) h)

theorem sop₂_sop₁ : SOP₂ T → SOP₁ T := by
  rintro ⟨M,α,β,fa,fb,φ,d,hb,hi⟩
  refine ⟨M,α,β,fa,fb,φ,d,hb,fun s t ht => hi _ _ ?_ ?_⟩
  · intro h
    rcases List.prefix_or_prefix_of_prefix h ht with h'|h' <;>
      simp [List.prefix_append_right_inj,List.cons_prefix_cons] at h'
  · intro h
    have h' := ht.trans h
    simp [List.prefix_append_right_inj,List.cons_prefix_cons] at h'

theorem sop₁_tp : SOP₁ T → TP T := by
  rintro ⟨M,α,β,fa,fb,φ,d,hb,hi⟩
  let code (n : ℕ) := List.replicate n false ++ [true]
  let e (s : List ℕ) := s.flatMap code
  refine ⟨M,α,β,fa,fb,φ,d ∘ e,2,le_rfl,?_,?_⟩
  · intro s
    obtain ⟨x,hx⟩ := hb (e s)
    refine ⟨x,fun t ht => hx (e t) ?_⟩
    obtain ⟨l,rfl⟩ := ht
    simp only [e,List.flatMap_append]
    exact List.prefix_append _ _
  · intro s
    apply pair_inconsistent
    intro i j hij x ha hb'
    let u := e s ++ List.replicate i false
    have he (m : ℕ) : e (s ++ [m]) = e s ++ List.replicate m false ++ [true] := by
      simp [e,code]
    have ht : u ++ [false] <+: e (s ++ [j]) := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hij)
      rw [he,hk,List.replicate_add,List.replicate_add]
      simp only [u,List.replicate_one,List.append_assoc]
      exact (List.prefix_append_right_inj _).mpr
        ((List.prefix_append_right_inj _).mpr (List.prefix_append_of_prefix
          (List.prefix_append_of_prefix (List.prefix_refl _))))
    apply hi u _ ht
    change Holds φ x (d (e (s ++ [i]))) at ha
    rw [he] at ha
    exact ⟨x,ha,hb'⟩

end
end SimplicityViaCuts
