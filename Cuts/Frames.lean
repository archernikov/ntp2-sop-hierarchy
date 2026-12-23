module
public import Cuts.Unbounded

/-!
Use one countable tuple of variables for all levels. At level n take
the conjunction of the first n+1 formulas. This makes the formulas
decreasing on arbitrary tuples in arbitrary structures.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {L : Language.{0,0}} {M α β Y : Type} [L.Structure M]

noncomputable def cumulative (φ : ℕ → L.Formula (α ⊕ β)) (i : ℕ) :=
  Formula.iInf (fun k : Fin (i+1) => φ k.val)

theorem holds_cumulative (φ : ℕ → L.Formula (α ⊕ β)) (i : ℕ) (x : α → M) (y : β → M) :
    Holds (cumulative φ i) x y ↔ ∀ k, k ≤ i → Holds (φ k) x y :=
  Formula.realize_iInf.trans ⟨fun h k hk => h ⟨k,Nat.lt_succ_of_le hk⟩,
    fun h k => h _ (Nat.le_of_lt_succ k.isLt)⟩

def GlobalDown (φ : ℕ → L.Formula (α ⊕ β)) :=
  ∀ (N : Type) [L.Structure N] (i : ℕ) (x : α → N) (y : β → N),
    Holds (φ (i+1)) x y → Holds (φ i) x y

theorem cumulative_down (φ : ℕ → L.Formula (α ⊕ β)) : GlobalDown (cumulative φ) :=
  fun _ _ i x y h => (holds_cumulative φ i x y).mpr fun k hk =>
    (holds_cumulative φ (i+1) x y).mp h k (Nat.le_succ_of_le hk)

theorem Uniform.countable_bundle {P : ℕ → (α → M) → Y → Prop}
    (hu : ∀ i, Uniform L (P i)) (hd : Decreases P) :
    ∃ (β : Type) (_ : Countable β) (φ : ℕ → L.Formula (α ⊕ β)) (c : Y → β → M),
      GlobalDown φ ∧ ∀ i x y, Holds (φ i) x (c y) ↔ P i x y := by
  choose B hb ψ a ha using hu
  let φ := fun i => (ψ i).relabel (Sum.map (id : α → α) (Sigma.mk i))
  let c := fun y (u : Σ i, B i) => a u.1 y u.2
  have he (i x y) : Holds (φ i) x (c y) ↔ P i x y := by
    refine Formula.realize_relabel.trans ?_
    have e : Sum.elim x (c y) ∘ Sum.map id (Sigma.mk i) = Sum.elim x (a i y) :=
      funext fun j => by cases j <;> rfl
    rw [e]
    exact ha _ _ _
  refine ⟨Σ i, B i,inferInstance,cumulative φ,c,cumulative_down _,fun i x y =>
    (holds_cumulative φ i x (c y)).trans ?_⟩
  exact ⟨fun h => (he _ _ _).mp (h i le_rfl),fun h k hk => (he k _ _).mpr (hd.lower hk x y h)⟩

/-- At size m we have m positions. At each ordered pair the
witness at the later position satisfies the first m+1 levels. -/
def Frames (φ : ℕ → L.Formula (α ⊕ β)) (a : ℕ → ℕ → β → M) :=
  ∀ m i j : ℕ, i < j → j < m →
    (∀ k x, Holds (φ (k+1)) x (a m i) → Holds (φ k) x (a m j)) ∧
      ∃ x, Holds (φ m) x (a m j) ∧ ¬ Holds (φ 0) x (a m i)

theorem Stairs.frames [Nonempty M] (h : Stairs L M α) :
    ∃ (β : Type) (_ : Countable β) (φ : ℕ → L.Formula (α ⊕ β)) (a : ℕ → ℕ → β → M),
      GlobalDown φ ∧ Frames φ a := by
  obtain ⟨Y,P,hu,hd,hl⟩ := h
  obtain ⟨β,hβ,φ,c,hφ,hc⟩ := Uniform.countable_bundle hu hd
  choose b hb using fun m => hl m m
  let a := fun (m i : ℕ) => if hi : i < m then c (b m ⟨i,hi⟩) else Classical.arbitrary (β → M)
  refine ⟨β,hβ,φ,a,hφ,?_⟩
  intro m i j hij hjm
  have him := hij.trans hjm
  simp only [a,dite_eq_left him,dite_eq_left hjm,hc]
  exact hb m ⟨i,him⟩ ⟨j,hjm⟩ hij

theorem GlobalDown.lower {φ : ℕ → L.Formula (α ⊕ β)} (hd : GlobalDown φ)
    {i j : ℕ} (e : i ≤ j) (x : α → M) (y : β → M) : Holds (φ j) x y → Holds (φ i) x y := by
  induction e with
  | refl => exact id
  | step _ ih => exact fun h => ih (hd _ _ _ _ h)

end
end SimplicityViaCuts
