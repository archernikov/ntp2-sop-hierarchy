module
public import Cuts.RationalHeights

/-!
Stretch the exact height theorem to an arbitrary order. Each finite
suborder is embedded into the rationals. The index ultrafilter is
fixed independently of the requested profile. Thus all witnesses
are found in one model, with the same sequence of parameter tuples.
-/
open FirstOrder FirstOrder.Language Filter
namespace SimplicityViaCuts
@[expose] public section

variable {L : Language.{0,0}} {T : L.Theory} {M α β I J : Type}
  [L.Structure M] [LinearOrder I] [LinearOrder J]

theorem Allowed.pull {g : J → ℕ → Prop} (h : Allowed g) {f : I → J} (hf : StrictMono f) :
    Allowed (g ∘ f) :=
  ⟨fun t => h.1 (f t),fun s t e => h.2 (f s) (f t) (hf e)⟩

/-- The smallest admissible extension. A point strictly above an
assigned point must inherit its true levels shifted down by one. -/
theorem Allowed.extend {g : I → ℕ → Prop} (h : Allowed g) {f : I → J} (hf : StrictMono f) :
    ∃ u : J → ℕ → Prop, Allowed u ∧ ∀ t i, u (f t) i ↔ g t i := by
  let u := fun q i => (∃ t, f t = q ∧ g t i) ∨ ∃ t, f t < q ∧ g t (i+1)
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · rintro q i (⟨t,e,hg⟩|⟨t,e,hg⟩)
    · exact .inl ⟨t,e,h.1 _ _ hg⟩
    · exact .inr ⟨t,e,h.1 _ _ hg⟩
  · rintro q r hqr i (⟨t,rfl,hg⟩|⟨t,e,hg⟩)
    · exact .inr ⟨t,hqr,hg⟩
    · exact .inr ⟨t,e.trans hqr,h.1 _ _ hg⟩
  · intro t i
    refine ⟨?_,fun hg => .inl ⟨t,rfl,hg⟩⟩
    rintro (⟨s,e,hg⟩|⟨s,e,hg⟩)
    · exact hf.injective e ▸ hg
    · exact h.2 _ _ (hf.lt_iff_lt.mp e) _ hg

namespace HeightExtension

noncomputable def index (s : Finset I) (i : I) : ℚ := by
  classical
  exact if h : i ∈ s then place s ⟨i,h⟩ else 0

theorem agrees (s : Finset I) (i : I) (hi : i ∈ s) :
    index s i = place s ⟨i,hi⟩ := by simp [index,hi]

theorem increasing {i j : I} (e : i < j) :
    ∀ᶠ s in (Power.fine I).toFilter, index s i < index s j := by
  refine ((Power.contains i).and (Power.contains j)).mono fun s hs => ?_
  rw [agrees s i hs.1,agrees s j hs.2]
  exact (place s).strictMono e

theorem increasing_tuple {k : ℕ} {f : Fin k → I} (hf : StrictMono f) :
    ∀ᶠ s in (Power.fine I).toFilter, StrictMono (index s ∘ f) := by
  have h : ∀ᶠ s in (Power.fine I).toFilter, ∀ i, f i ∈ s :=
    eventually_all.mpr fun _ => Power.contains _
  refine h.mono fun s hs i j hij => ?_
  simp only [Function.comp_apply,agrees s _ (hs _)]
  exact (place s).strictMono (hf hij)

noncomputable def sequence (I : Type) [LinearOrder I] (c : ℚ → β → M) (i : I) :
    β → Power.Model (Power.fine I) M :=
  Power.tuple (Power.fine I) (fun s => c (index s i))

variable [Nonempty M] {φ : ℕ → L.Formula (α ⊕ β)} {c : ℚ → β → M}

theorem ind (hi : IndSequence L c) : IndSequence L (sequence I c) := by
  intro k f g hf hg ψ
  have eq (d : Fin k → I) :
      ψ.Realize (fun u => sequence I c (d u.1) u.2) ↔
      ∀ᶠ s in (Power.fine I).toFilter, ψ.Realize (fun u => c (index s (d u.1)) u.2) :=
    Power.realize (Power.fine I) ψ (fun s u => c (index s (d u.1)) u.2)
  rw [eq,eq]
  exact eventually_congr (((increasing_tuple hf).and (increasing_tuple hg)).mono fun s hs =>
    hi k _ _ hs.1 hs.2 ψ)

theorem all (hd : GlobalDown φ) (h : AllHeights φ c) : AllHeights φ (sequence I c) := by
  classical
  intro g
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := Power.represents _ x
    refine ⟨fun t i he => (hx _ _).mp (hd _ _ _ _ ((hx _ _).mpr he)),?_⟩
    intro t u e i hg
    have hp := (Power.holds (Power.fine I) (φ (i+1)) v
      (fun s => c (index s t))).mp ((hx _ _).mpr hg)
    apply (hx _ _).mp
    apply (Power.holds _ _ v (fun s => c (index s u))).mpr
    exact (hp.and (increasing e)).mono fun s hs =>
      (AllHeights.necessary h (v s)).2 _ _ hs.2 i hs.1
  · intro hg
    have hx (s : Finset I) : ∃ x, ∀ t ∈ s, ∀ i,
        Holds (φ i) x (c (index s t)) ↔ g t i := by
      have h₁ : StrictMono (Subtype.val : s → I) := fun _ _ e => e
      obtain ⟨w,hw,he⟩ := Allowed.extend (Allowed.pull hg h₁) (place s).strictMono
      obtain ⟨x,hs⟩ := (h w).mpr hw
      refine ⟨x,fun t ht i => ?_⟩
      rw [agrees s t ht]
      exact (hs _ _).trans (he ⟨t,ht⟩ i)
    choose v hv using hx
    refine ⟨Power.tuple (Power.fine I) v,fun t i =>
      (Power.holds _ _ v (fun s => c (index s t))).trans ?_⟩
    exact (eventually_congr ((Power.contains t).mono fun s ht => hv s t ht i)).trans
      eventually_const

end HeightExtension

/-- Theorem 6.1 together with its converse. -/
theorem heights (T : L.Theory) (ns : ¬ SOP T) : TypeOrder T ↔ HeightFamily T := by
  constructor
  · intro h
    obtain ⟨β,hβ,φ,hd,M,c,hi,hc⟩ := h.rational ns
    refine ⟨β,hβ,φ,hd,?_⟩
    intro I _
    have : Power.Model (Power.fine I) M ⊨ T := Power.model _ _
    exact ⟨.of T (Power.Model (Power.fine I) M),HeightExtension.sequence I c,
      HeightExtension.ind hi,HeightExtension.all hd hc⟩
  · rintro ⟨β,hβ,φ,_,h⟩
    refine ⟨Unit,β,ℕ,φ,?_⟩
    intro I _
    obtain ⟨M,c,_,hc⟩ := h I
    exact ⟨M,c,(AllHeights.scaled hc).increasing⟩

end
end SimplicityViaCuts
