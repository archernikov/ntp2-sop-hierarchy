module
public import Cuts.Realize
public import Cuts.Hierarchy
public import Cuts.Fork

/-!
A family on X indexed by Y is uniform if there is one L-formula
and an assignment of finite parameter tuples to Y. We allow any
index type, including infinite sequences of points.
-/

open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {X Y Z ι : Type} {L : Language.{0,0}} {M α : Type} [L.Structure M]
  {T : L.Theory}

def Uniform (L : Language.{0,0}) {M α Y : Type} [L.Structure M]
    (P : (α → M) → Y → Prop) : Prop :=
  ∃ (β : Type) (_ : Finite β) (φ : L.Formula (α ⊕ β)) (c : Y → β → M),
    ∀ x y, Holds φ x (c y) ↔ P x y

def Test (R : X → X → Prop) (A : Set X) (P : X → (ι → X) → Prop) :=
  Over R A (fun v : Unit ⊕ ι → X => P (v (.inl ())) (v ∘ Sum.inr))

theorem Test.uniform [Finite α] [Nonempty M] {E : (α → M) → (α → M) → Prop}
    (hE : Fam L E) {A : Set (α → M)} {P : (α → M) → (ι → α → M) → Prop}
    (h : Test E A P) : Uniform L P := by
  classical
  obtain ⟨Q,hQ,hq⟩ := h
  obtain ⟨s,hs⟩ := hQ.support
  let δ := (Unit ⊕ ι) ⊕ A
  let obj : δ := .inl (.inl ())
  let f (i : δ) : Unit ⊕ s :=
    if ho : i = obj then .inl () else if hi : i ∈ s then .inr ⟨i,hi⟩ else .inl ()
  let g := fun u : (Unit ⊕ s) × α =>
    Sum.elim (fun _ => Sum.inl u.2) (fun i => Sum.inr (i,u.2)) u.1
  let t := fun (x : α → M) (y : ι → α → M) => readAt A (Sum.elim (fun _ : Unit => x) y)
  let c (y : ι → α → M) (p : s × α) :=
    t (Classical.arbitrary (α → M)) y p.1.val p.2
  obtain ⟨φ,hφ⟩ := ((hQ.comp f).translate hE).comp g
  refine ⟨s × α,inferInstance,φ,c,fun x y => (hφ (Sum.elim x (c y))).trans
    ((hs _ (t x y) ?_).trans (hq _))⟩
  intro i hi
  funext j
  change Sum.elim x (c y) (g (f i,j)) = t x y i j
  by_cases ho : i = obj
  · subst i
    simp only [f,dite_eq_left rfl]
    rfl
  · simp only [f,dite_eq_right ho,dite_eq_left hi]
    rcases i with (⟨⟩|i)|b
    · exact (ho rfl).elim
    · rfl
    · rfl

variable {P Q : (α → M) → Y → Prop}

theorem Uniform.pull (h : Uniform L P) (f : Z → Y) :
    Uniform L (fun x z => P x (f z)) := by
  obtain ⟨β,hβ,φ,c,hc⟩ := h
  exact ⟨β,hβ,φ,c ∘ f,fun x z => hc x (f z)⟩

theorem Uniform.congr (h : Uniform L P) (e : ∀ x y, P x y ↔ Q x y) :
    Uniform L Q := by
  obtain ⟨β,hβ,φ,c,hc⟩ := h
  exact ⟨β,hβ,φ,c,fun x y => (hc x y).trans (e x y)⟩

theorem Uniform.and (h : Uniform L P) (g : Uniform L Q) :
    Uniform L (fun x y => P x y ∧ Q x y) := by
  obtain ⟨β,hβ,φ,c,hc⟩ := h
  obtain ⟨γ,hγ,ψ,d,hd⟩ := g
  let R := fun (x : α → M) (z : β ⊕ γ → M) =>
    Holds φ x (z ∘ Sum.inl) ∧ Holds ψ x (z ∘ Sum.inr)
  have hr : Fam L R := Fam.mk
    (((Fam.holds φ).app Sum.inl (Sum.inr ∘ Sum.inl)).and
      ((Fam.holds ψ).app Sum.inl (Sum.inr ∘ Sum.inr)))
  obtain ⟨θ,hθ⟩ := hr
  exact ⟨_,inferInstance,θ,fun y => Sum.elim (c y) (d y),
    fun x y => (hθ _ _).trans (and_congr (hc x y) (hd x y))⟩

theorem Uniform.not (h : Uniform L P) : Uniform L (fun x y => ¬ P x y) := by
  obtain ⟨β,hβ,φ,c,hc⟩ := h
  exact ⟨β,hβ,φ.not,c,fun x y => Formula.realize_not.trans (not_congr (hc x y))⟩

theorem Uniform.triv (L : Language.{0,0}) [L.Structure M] (α Y : Type) :
    Uniform L (fun (_ : α → M) (_ : Y) => True) :=
  ⟨Empty,inferInstance,⊤,fun _ => Empty.elim,fun _ _ => Formula.realize_top⟩

theorem Uniform.list {ι : Type} (l : List ι) {P : (α → M) → Y → ι → Prop}
    (h : ∀ i ∈ l, Uniform L (fun x y => P x y i)) :
    Uniform L (fun x y => ∀ i ∈ l, P x y i) := by
  induction l with
  | nil => exact (Uniform.triv L α Y).congr fun _ _ => by simp
  | cons i l ih =>
    exact ((h i List.mem_cons_self).and
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).congr fun _ _ => by simp

theorem Uniform.all {ι : Type} [Finite ι] {P : (α → M) → Y → ι → Prop}
    (h : ∀ i, Uniform L (fun x y => P x y i)) :
    Uniform L (fun x y => ∀ i, P x y i) := by
  classical
  let _ := Fintype.ofFinite ι
  exact (Uniform.list (P := P) Finset.univ.toList (fun i _ => h i)).congr fun _ _ => by simp

variable [Finite α] [Nonempty M] [M ⊨ T]

theorem Uniform.tp₂ (h : Uniform L P) {k : ℕ} (hk : 2 ≤ k)
    (hg : ∀ n, Grid P k n) : TP₂ T := by
  obtain ⟨β,hβ,φ,c,hc⟩ := h
  apply (Fam.holds (M := M) φ).tp₂ hk
  intro n
  obtain ⟨d,hi,ht⟩ := hg n
  refine ⟨fun i j => c (d i j),?_,?_⟩
  · rintro i h' f hf hf' ⟨x,hx⟩
    exact hi i h' f hf hf' ⟨x,fun j => (hc _ _).mp (hx j)⟩
  · intro f hf
    obtain ⟨x,hx⟩ := ht f hf
    exact ⟨x,fun i h' => (hc _ _).mpr (hx _ h')⟩

theorem Uniform.strict (h : Uniform L P) (a : ℕ → Y)
    (hc : ∀ i j, i < j → (∀ x, P x (a i) → P x (a j)) ∧
      (∃ x, P x (a j) ∧ ¬ P x (a i))) : SOP T := by
  obtain ⟨β,hβ,φ,c,hφ⟩ := h
  refine ⟨.of T M,α,β,inferInstance,hβ,φ,c ∘ a,fun i j hij => ?_⟩
  obtain ⟨h₁,x,hx,hy⟩ := hc i j hij
  exact ⟨fun y h => (hφ _ _).mpr (h₁ _ ((hφ _ _).mp h)),
    x,(hφ _ _).mpr hx,fun h => hy ((hφ _ _).mp h)⟩

theorem Uniform.inp {Y : ℕ → Type} {P : ∀ i, (α → M) → Y i → Prop}
    (h : ∀ i, Uniform L (P i)) (d : ∀ i, ℕ → Y i)
    (hi : ∀ i j k, j < k → ∀ x, P i x (d i j) → P i x (d i k) → False)
    (ht : ∀ (f : ℕ → ℕ) (n : ℕ), ∃ x, ∀ i < n, P i x (d i (f i))) :
    Inp T := by
  choose β hβ φ c hc using h
  refine ⟨.of T M,α,inferInstance,β,hβ,φ,fun i j => c i (d i j),fun _ => 2,
    fun i => ⟨le_rfl,pair_inconsistent ?_⟩,?_⟩
  · exact fun j k hjk x hy hz => hi i j k hjk x ((hc i _ _).mp hy) ((hc i _ _).mp hz)
  · intro f n
    obtain ⟨x,hx⟩ := ht f n
    exact ⟨x,fun i hil => (hc _ _ _).mpr (hx _ hil)⟩

end
end SimplicityViaCuts
