module
public import Cuts.Types
public import Cuts.OrderedProducts
public import Mathlib.Data.Fintype.Order

/-!
Order indiscernibles in the reduct. The formulation by pairs of index
maps with the same comparisons follows the one in the compact Lascar
group formalization. Finite character lets us compare infinite tuples.
-/
open Filter

namespace SimplicityViaCuts
@[expose] public section

variable {X I J ι κ : Type} {R : X → X → Prop} {A B : Set X}
  [LinearOrder I] [LinearOrder J]

def Shape (f : ι → I) (g : ι → J) : Prop :=
  ∀ i j, f i < f j ↔ g i < g j

theorem Shape.comp {f : ι → I} {g : ι → J} (h : Shape f g) (p : κ → ι) :
    Shape (f ∘ p) (g ∘ p) := fun i j => h (p i) (p j)

theorem Shape.eq {f : ι → I} {g : ι → J} (h : Shape f g) {i j : ι}
    (he : f i = f j) : g i = g j :=
  le_antisymm (le_of_not_gt fun h' => (h j i).mpr h' |>.ne he.symm)
    (le_of_not_gt fun h' => (h i j).mpr h' |>.ne he)

theorem Shape.factor [Finite ι] {f : ι → I} {g : ι → J} (h : Shape f g) :
    ∃ (n : ℕ) (e : Fin n ↪o I) (d : Fin n ↪o J) (r : ι → Fin n),
      f = e ∘ r ∧ g = d ∘ r := by
  classical
  let _ := Fintype.ofFinite (Set.range f)
  let n := Fintype.card (Set.range f)
  let a : Fin n ≃o Set.range f := Fintype.orderIsoFinOfCardEq _ rfl
  choose t ht using fun i => (a i).property
  have hf : StrictMono (f ∘ t) := by
    intro i j hij
    simpa only [Function.comp_apply,ht] using
      (show (a i).val < (a j).val from a.strictMono hij)
  have hg : StrictMono (g ∘ t) := fun _ _ hij => (h _ _).mp (hf hij)
  let r := a.symm ∘ Set.rangeFactorization f
  have hr (i) : f i = f (t (r i)) :=
    (ht _).trans (congrArg Subtype.val (a.apply_symm_apply (Set.rangeFactorization f i)))
      |>.symm
  exact ⟨n,.ofStrictMono _ hf,.ofStrictMono _ hg,r,funext hr,funext fun i => h.eq (hr i)⟩

namespace EM
noncomputable def draw (I : Type) [LinearOrder I] := product I (hyperfilter ℕ) 0

theorem marginal [Finite ι] {f : ι → I} {g : ι → J} (h : Shape f g) (P : (ι → ℕ) → Prop) :
    (∀ᶠ v in draw I, P (v ∘ f)) ↔ ∀ᶠ w in draw J, P (w ∘ g) := by
  obtain ⟨n,e,d,r,rfl,rfl⟩ := h.factor
  have he : (draw I).map (fun v => v ∘ e) = (draw J).map (fun v => v ∘ d) :=
    (product_project _ _ e).trans (product_project _ _ d).symm
  exact iff_of_eq (congrArg (fun u : Ultrafilter (Fin n → ℕ) =>
    ∀ᶠ v in u, P (v ∘ r)) he)

theorem increasing {i j : I} (h : i < j) :
    ∀ᶠ v in (draw I).toFilter, v i < v j := by
  let e : Fin 2 ↪o I :=
    OrderEmbedding.ofStrictMono (fun k => if k = 0 then i else j) (by
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b ≠ 0 := by omega
      simpa [ha,hb] using h)
  let T := fun v : Fin 2 → ℕ => v 0 < v 1
  have hh : ∀ᶠ v in (draws (hyperfilter ℕ) 0 (List.finRange 2)).toFilter, T v := by
    rw [show List.finRange 2 = [0,1] from rfl,draws,draws,draws]
    refine ev_bind.mpr (Eventually.of_forall fun a => ev_map.mpr
      (ev_bind.mpr ((cofinitely a).mono fun b hab => ?_)))
    simpa [T] using hab
  rw [← product_project _ _ e] at hh
  exact hh

theorem shape [Finite ι] (f : ι → I) :
    ∀ᶠ v in (draw I).toFilter, Shape f (v ∘ f) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · exact (increasing h).mono fun _ hv => iff_of_true h hv
  · exact Eventually.of_forall fun _ => by simp only [Function.comp_apply,h,lt_self_iff_false]
  · exact (increasing h).mono fun _ hv => iff_of_false h.not_gt hv.not_gt

end EM

def Ind (R : X → X → Prop) (A : Set X) (c : I → X) :=
  ∀ {ι : Type} (f g : ι → I), Shape f g → Same R A (c ∘ f) (c ∘ g)

variable {c : I → X}

theorem Ind.mono (h : Ind R A c) (hB : B ⊆ A) : Ind R B c :=
  fun _ _ he => (h _ _ he).mono hB

theorem Ind.replace (h : Ind R A c) {d : I → X} (e : Same R A c d) :
    Ind R A d :=
  fun f g he => (e.comp f).symm.trans ((h f g he).trans (e.comp g))

theorem Ind.reindex (h : Ind R A c) {f : J → I} (hf : StrictMono f) : Ind R A (c ∘ f) :=
  fun u v he => h (f ∘ u) (f ∘ v)
    (fun i j => hf.lt_iff_lt.trans ((he i j).trans hf.lt_iff_lt.symm))

theorem Full.ind [Countable I] (h : Full R) (A : Set X) [Countable A] (a : ℕ → X) :
    ∃ c : I → X, Ind R A c ∧
      ∀ P, Over R A P → (P c ↔ ∀ᶠ v in EM.draw I, P (a ∘ v)) := by
  obtain ⟨c,hc⟩ := h.sample A (EM.draw I) (fun v => a ∘ v)
  refine ⟨c,?_,hc⟩
  intro ι f g he
  apply Same.finite
  intro κ _ r P hp
  exact (hc _ (hp.comp (f ∘ r))).trans
    ((EM.marginal (he.comp r) (fun v => P (a ∘ v))).trans
      (hc _ (hp.comp (g ∘ r))).symm)

theorem Full.refine [Countable I] (h : Full R) (hc : Ind R A c)
    (hB : A ⊆ B) [Countable B] {e : ℕ → I} (he : StrictMono e) :
    ∃ d : I → X, Ind R B d ∧ Same R A c d := by
  obtain ⟨d,hd,h₀⟩ := h.ind (I := I) B (c ∘ e)
  refine ⟨d,hd,Same.finite ?_⟩
  intro κ _ f P hp
  have H := h₀ _ ((hp.mono hB).comp f)
  refine Iff.symm (H.trans ((eventually_congr ?_).trans eventually_const))
  exact (EM.shape f).mono fun v hv =>
    hc (e ∘ v ∘ f) f (fun i j => he.lt_iff_lt.trans (hv i j).symm) _ hp

/-- Move the parameter from a randomly reindexed tuple to a fixed one.
The random map need only respect each comparison almost surely. -/
theorem Ind.move [Countable ι] [Countable A] (hc : Ind R A c) (h : Full R)
    {Z : Type} (u : Ultrafilter Z) (g : ι → I) (f : Z → ι → I)
    (he : ∀ i j, ∀ᶠ z in u, g i < g j ↔ f z i < f z j) (b : X) :
    ∃ b', ∀ P, Test R A P →
      (P b' (c ∘ g) ↔ ∀ᶠ z in u, P b (c ∘ f z)) := by
  let B := insert b A
  have : Countable B := (Set.to_countable A).insert b
  obtain ⟨w,hw⟩ := h.sample B u (fun z => c ∘ f z)
  have hs : Same R A w (c ∘ g) := by
    apply Same.finite
    intro κ _ r P hp
    have ev : ∀ᶠ z in u, Shape (g ∘ r) (f z ∘ r) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => he (r i) (r j)
    refine (hw _ ((hp.mono (show A ⊆ B from Set.subset_insert _ _)).comp r)).trans
      ((eventually_congr ?_).trans eventually_const)
    exact ev.mono fun z hz => (hc _ _ hz _ hp).symm
  obtain ⟨b',hb⟩ := h.move hs b
  refine ⟨b',fun P hp => (hb _ hp).symm.trans ?_⟩
  exact hw _ (hp.fix b (Set.subset_insert _ _) (Set.mem_insert _ _))

end
end SimplicityViaCuts
