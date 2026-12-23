module
public import Cuts.Hierarchy
public import Cuts.ForkChain
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod

/-!
Turning arbitrarily long finite patterns into a single first-order
witness to SOP₃. Products of tuples are encoded by disjoint unions
of the coordinate sets.
-/
open FirstOrder FirstOrder.Language Filter
namespace SimplicityViaCuts
@[expose] public section

variable {X Y Z : Type} {L : Language.{0,0}} {M α β γ δ : Type} [L.Structure M]
  {T : L.Theory}

theorem Fam.triangle [Nonempty M] [M ⊨ T] [Finite γ]
    {E : (γ → M) → (γ → M) → Prop} (h : Fam L E) (hf : TriangleFree E)
    (hc : ∀ n : ℕ, ∃ l : List (γ → M), l.length = n ∧ l.Pairwise E) : CycleSOP T 3 := by
  classical
  obtain ⟨φ,hφ⟩ := h
  have he : Holds (M := M) φ = E := funext fun a => funext fun b => propext (hφ a b)
  subst E
  choose l hl hp using hc
  let a (i n : ℕ) := if hi : i < (l n).length then (l n)[i] else Classical.arbitrary (γ → M)
  let z (i : ℕ) : γ → OmegaPower M := fun j => ((fun n => a i n j) : OmegaPower M)
  let _ : OmegaPower M ⊨ T := power_model T
  refine ⟨.of T (OmegaPower M),γ,inferInstance,φ,⟨z,?_⟩,triangle_iff.mp ?_⟩
  · intro i j hij
    apply (omega_holds φ (a i) (a j)).mpr
    refine (cofinitely j).mono fun n hn => ?_
    have hj : j < (l n).length := by rwa [hl]
    have hi := lt_trans hij hj
    simp only [a,dite_eq_left hj,dite_eq_left hi]
    exact List.pairwise_iff_getElem.mp (hp n) _ _ hi hj hij
  · intro u v w h₁ h₂ h₃
    obtain ⟨p,rfl⟩ := omega_reps u
    obtain ⟨q,rfl⟩ := omega_reps v
    obtain ⟨r,rfl⟩ := omega_reps w
    obtain ⟨_,⟨ha,hb⟩,hc⟩ := ((((omega_los φ p q).mp h₁).and
      ((omega_los φ q r).mp h₂)).and ((omega_los φ r p).mp h₃)).exists
    exact hf _ _ _ ha hb hc

def Cross (A B : Y → Z → Prop) (u : Y) (p : Z) (v : Y) (q : Z) : Prop :=
  A u q ∧ B v p ∧ ¬ ∃ w, A w p ∧ B w q

/-- The two-formula criterion for SOP₃. -/
theorem crossing [Nonempty M] [M ⊨ T] [Finite γ] [Finite δ]
    {A B : (γ → M) → (δ → M) → Prop} (hA : Fam L A) (hB : Fam L B)
    (v : Z → γ → M) (p : Z → δ → M)
    (hc : ∀ n : ℕ, ∃ l : List Z, l.length = n ∧
      l.Pairwise (fun e f => Cross A B (v e) (p e) (v f) (p f))) : CycleSOP T 3 := by
  let E := fun x y : γ ⊕ δ → M =>
    Cross A B (x ∘ Sum.inl) (x ∘ Sum.inr) (y ∘ Sum.inl) (y ∘ Sum.inr)
  have hE : Fam L E := by
    apply Fam.mk
    refine (hA.app (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr)).and
      ((hB.app (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)).and ?_)
    apply Def.not
    apply Def.ex
    exact (hA.app Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)).and
      (hB.app Sum.inr (Sum.inl ∘ Sum.inr ∘ Sum.inr))
  apply hE.triangle
  · intro x y z hx hy hz
    exact hy.2.2 ⟨x ∘ Sum.inl,hx.1,hz.2.1⟩
  · intro n
    obtain ⟨l,hl,hp⟩ := hc n
    exact ⟨l.map (fun e => Sum.elim (v e) (p e)), by simp [hl],
      List.pairwise_map.mpr hp⟩

variable {R : (α → M) → (β → M) → Prop}

theorem Fam.apart [Finite α] (h : Fam L R) : Fam L (Apart R) := by
  apply Fam.mk
  apply Def.not
  apply Def.ex
  exact (h.app Sum.inr (Sum.inl ∘ Sum.inl)).and (h.app Sum.inr (Sum.inl ∘ Sum.inr))

theorem short_three [Nonempty M] [M ⊨ T] [Finite α] [Finite β]
    (h : Fam L R) (hs : ∀ n, Fork.Short R n) : CycleSOP T 3 := by
  let A (v : β → M) (p : β ⊕ α → M) := Apart R (p ∘ Sum.inl) v
  let B (v : β → M) (p : β ⊕ α → M) := R (p ∘ Sum.inr) v
  have hA : Fam L A := Fam.mk (h.apart.app (Sum.inr ∘ Sum.inl) Sum.inl)
  have hB : Fam L B := Fam.mk (h.app (Sum.inr ∘ Sum.inr) Sum.inl)
  let Z := (β → M) × (β → M) × (α → M)
  apply crossing hA hB (fun e : Z => e.1) (fun e => Sum.elim e.2.1 e.2.2)
  intro n
  obtain ⟨l,hl,hp⟩ := hs n
  refine ⟨l,hl,hp.imp ?_⟩
  intro e f hef
  exact ⟨hef.1,hef.2.1,fun ⟨w,hw,hw'⟩ => hw ⟨f.2.2,hef.2.2,hw'⟩⟩

theorem long_three [Nonempty M] [M ⊨ T] [Finite α] [Finite β]
    (h : Fam L R) (N : ℕ) (hs : ∀ n, Fork.Long R N n) : CycleSOP T 3 := by
  let δ := (Fin N × α) ⊕ (Fin N × β)
  let A (v : β → M) (p : δ → M) := ∀ i : Fin N,
    R (fun j => p (.inl (i,j))) v
  let B (v : β → M) (p : δ → M) := ∀ i : Fin N,
    Apart R (fun j => p (.inr (i,j))) v
  have hA : Fam L A :=
    Fam.mk (Def.all (fun i => h.app (fun j => Sum.inr (Sum.inl (i,j))) Sum.inl))
  have hB : Fam L B :=
    Fam.mk (Def.all (fun i => h.apart.app (fun j => Sum.inr (Sum.inr (i,j))) Sum.inl))
  let Z := Fork.Record (α → M) (β → M)
  let p := fun e : Z => Sum.elim (Function.uncurry (pack N e.2.1))
    (Function.uncurry (pack N e.2.2))
  have hA' (e : Z) (v) (he : e.2.1.length = N) :
      A v (p e) ↔ ∀ c ∈ e.2.1, R c v := pack_iff he (fun c => R c v)
  have hB' (e : Z) (v) (he : e.2.2.length = N) :
      B v (p e) ↔ ∀ y ∈ e.2.2, Apart R y v := pack_iff he (fun y => Apart R y v)
  apply crossing hA hB Prod.fst p
  intro n
  obtain ⟨l,hl,hp,hn⟩ := hs n
  refine ⟨l,hl,hp.imp_of_mem ?_⟩
  intro e f he hf hef
  refine ⟨(hA' f _ (hn _ hf).1).mpr hef.1,(hB' e _ (hn _ he).2).mpr hef.2.1,?_⟩
  rintro ⟨v,ha,hb⟩
  exact hef.2.2 ⟨v,(hA' e _ (hn _ he).1).mp ha,(hB' f _ (hn _ hf).2).mp hb⟩

def Fork.map {R : X → Y → Prop} {P : X → Z → Prop} (F : Fork R) (f : Y → Z)
    (e : ∀ x y, P x (f y) ↔ R x y) : Fork P where
  S := F.S
  K := F.K
  B := F.B
  a := f ∘ F.a
  idem := F.idem
  stable := F.stable
  live := fun n => (F.live n).mono fun _ hs => hs.mono fun _ ⟨x,hx⟩ =>
    ⟨x,fun _ hy => (e _ _).mpr (hx _ hy)⟩
  split := F.split.mono fun _ hs => hs.mono fun _ hu => hu.mono fun _ hv =>
    fun ⟨x,hx,hy⟩ => hv ⟨x,(e _ _).mp hx,(e _ _).mp hy⟩

theorem fork_three [Nonempty M] [M ⊨ T] [Finite α] [Finite β]
    (h : Fam L R) (d : ℕ) (F : Fork (Bunch R d)) : CycleSOP T 3 := by
  let P (x : α → M) (y : Fin d × β → M) := ∀ i, R x (fun j => y (i,j))
  have hd : Fam L P := Fam.mk (Def.all (fun i => h.app Sum.inl (fun j => .inr (i,j))))
  let G : Fork P := F.map Function.uncurry (fun _ _ => Iff.rfl)
  rcases G.patterns with hs|⟨N,hN⟩
  · exact short_three hd hs
  · exact long_three hd (N+1) hN

end
end SimplicityViaCuts
