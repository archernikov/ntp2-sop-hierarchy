module
public import Cuts.Frames

/-!
Stretch the finite diagrams to any index order in an ultrapower.
An ordered draw specifies positions. A second draw chooses an ambient
size large enough for every particular finite test. The resulting
sequence is indiscernible in the full language, including when its
language is uncountable.
-/
open FirstOrder FirstOrder.Language Filter
namespace SimplicityViaCuts
@[expose] public section

variable {L : Language.{0,0}} {T : L.Theory} {M N α β I : Type}
  [L.Structure M] [L.Structure N] [LinearOrder I]

noncomputable def sectionImp [Finite α] (φ ψ : L.Formula (α ⊕ β)) :=
  Formula.iAlls α ((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))).imp
    (ψ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))))

theorem sectionImp_iff [Finite α] (φ ψ : L.Formula (α ⊕ β)) (a b : β → M) :
    (sectionImp φ ψ).Realize (Sum.elim a b) ↔
    ∀ x, Holds φ x a → Holds ψ x b := by
  refine Formula.realize_iAlls.trans (forall_congr' fun x =>
    Formula.realize_imp.trans (imp_congr (Formula.realize_relabel.trans ?_)
      (Formula.realize_relabel.trans ?_)))
  · have e : Sum.elim (Sum.elim a b) x ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inl) = Sum.elim x a :=
      funext fun i => by cases i <;> rfl
    exact iff_of_eq (congrArg (Formula.Realize φ) e)
  · have e : Sum.elim (Sum.elim a b) x ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim x b :=
      funext fun i => by cases i <;> rfl
    exact iff_of_eq (congrArg (Formula.Realize ψ) e)

theorem sectionImp_map [Finite α] {φ ψ : L.Formula (α ⊕ β)} {a b : β → M}
    (e : M ↪ₑ[L] N) (h : ∀ x, Holds φ x a → Holds ψ x b) :
    ∀ x, Holds φ x (e ∘ a) → Holds ψ x (e ∘ b) := by
  have he := (e.map_formula (sectionImp φ ψ) (Sum.elim a b)).mpr
    ((sectionImp_iff _ _ _ _).mpr h)
  rw [show e ∘ Sum.elim a b = Sum.elim (e ∘ a) (e ∘ b) from
    funext fun i => by cases i <;> rfl] at he
  exact (sectionImp_iff _ _ _ _).mp he

def Scaled (φ : ℕ → L.Formula (α ⊕ β)) (c : I → β → M) :=
  ∀ s t, s < t → (∀ i x, Holds (φ (i+1)) x (c s) → Holds (φ i) x (c t)) ∧
    ∃ x, Section φ x (c t) ∧ ¬ Holds (φ 0) x (c s)

theorem Scaled.increasing [Finite α] {φ : ℕ → L.Formula (α ⊕ β)} {c : I → β → M}
    (h : Scaled φ c) : Increasing φ c := by
  intro i j hij
  obtain ⟨he,x,hx,hn⟩ := h i j hij
  exact ⟨fun _ _ e y hy d => sectionImp_map e (he d) y (hy _),x,hx,fun h => hn (h _)⟩

namespace EM

noncomputable def stages (I : Type) [LinearOrder I] :=
  (draw I).bind fun f => (hyperfilter ℕ).map (Prod.mk f)

noncomputable def line (I : Type) [LinearOrder I] (a : ℕ → ℕ → β → M) (i : I) :
    β → Power.Model (stages I) M :=
  Power.tuple (stages I) fun z => a z.2 (z.1 i)

theorem line_ind [Nonempty M] (a : ℕ → ℕ → β → M) : IndSequence L (line I a) := by
  intro k f g hf hg ψ
  let Q := fun r : Fin k → ℕ =>
    ∀ᶠ n in (hyperfilter ℕ).toFilter, ψ.Realize (fun u => a n (r u.1) u.2)
  have he (d : Fin k → I) : ψ.Realize (fun u => line I a (d u.1) u.2) ↔
      ∀ᶠ v in (draw I).toFilter, Q (v ∘ d) :=
    Power.realize (stages I) ψ (fun z u => a z.2 (z.1 (d u.1)) u.2)
  have hs : Shape f g := fun _ _ => hf.lt_iff_lt.trans hg.lt_iff_lt.symm
  exact (he f).trans ((marginal hs Q).trans (he g).symm)

theorem pair_large {i j : I} (h : i < j) (k : ℕ) :
    ∀ᶠ z in (stages I).toFilter, z.1 i < z.1 j ∧ z.1 j < z.2 ∧ k ≤ z.2 := by
  apply ev_bind.mpr
  refine (increasing h).mono fun f e => ev_map.mpr ?_
  exact (((eventually_gt_atTop (f j)).and (eventually_ge_atTop k)).filter_mono
    Nat.hyperfilter_le_atTop).mono fun _ hm => ⟨e,hm⟩

theorem line_scaled [Nonempty M] {φ : ℕ → L.Formula (α ⊕ β)}
    {a : ℕ → ℕ → β → M} (ha : Frames φ a) (hd : GlobalDown φ) :
    Scaled φ (line I a) := by
  classical
  intro s t hst
  let d := fun i (z : (I → ℕ) × ℕ) => a z.2 (z.1 i)
  constructor
  · intro k x h
    obtain ⟨v,rfl⟩ := Power.represents _ x
    have he := (Power.holds (stages I) (φ (k+1)) v (d s)).mp h
    apply (Power.holds (stages I) (φ k) v (d t)).mpr
    exact (he.and (pair_large hst k)).mono fun z hz =>
      (ha _ _ _ hz.2.1 hz.2.2.1).1 _ _ hz.1
  · have hw (z : (I → ℕ) × ℕ) : ∃ x, z.1 s < z.1 t → z.1 t < z.2 →
        Holds (φ z.2) x (d t z) ∧ ¬ Holds (φ 0) x (d s z) := by
      by_cases h : z.1 s < z.1 t ∧ z.1 t < z.2
      · obtain ⟨x,hx⟩ := (ha _ _ _ h.1 h.2).2
        exact ⟨x,fun _ _ => hx⟩
      · exact ⟨Classical.arbitrary _,fun e g => (h ⟨e,g⟩).elim⟩
    choose v hv using hw
    refine ⟨Power.tuple (stages I) v,fun k => (Power.holds _ _ v (d t)).mpr ?_,?_⟩
    · exact (pair_large hst k).mono fun z hz =>
        hd.lower hz.2.2 _ _ (hv z hz.1 hz.2.1).1
    · intro h
      have he := (Power.holds (stages I) (φ 0) v (d s)).mp h
      obtain ⟨z,hz,h₁,h₂,_⟩ := (he.and (pair_large hst 0)).exists
      exact (hv z h₁ h₂).2 hz

end EM

theorem Stairs.stretch [Nonempty M] [M ⊨ T] (h : Stairs L M α) :
    ∃ (β : Type) (_ : Countable β) (φ : ℕ → L.Formula (α ⊕ β)), GlobalDown φ ∧
      ∀ (I : Type) [LinearOrder I], ∃ (N : T.ModelType.{0,0,0}) (c : I → β → N),
        IndSequence L c ∧ Scaled φ c := by
  obtain ⟨β,hβ,φ,a,hd,ha⟩ := h.frames
  refine ⟨β,hβ,φ,hd,?_⟩
  intro J _
  have : Power.Model (EM.stages J) M ⊨ T := Power.model _ _
  exact ⟨.of T (Power.Model (EM.stages J) M),EM.line J a,EM.line_ind a,EM.line_scaled ha hd⟩

end
end SimplicityViaCuts
