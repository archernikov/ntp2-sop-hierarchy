module
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Order

/-!
A pair partition lemma with no optimal cardinal bound needed. For each
well-ordered vertex x keep the earlier vertices which agree with x
on the colors from all previously kept vertices. Predecessors of the
same color form a homogeneous set. When all such sets are finite, the
counts of colors distinguish comparable vertices in the resulting
tree. The set of pairs (incoming color, predecessor counts) then
determines x. Cantor's theorem gives the contradiction.
-/
namespace SimplicityViaCuts.PairColors
@[expose] public section
variable {I K : Type} [LinearOrder I] [WellFoundedLT I]
  (c : I → I → K)

def prev (z x : I) : Prop :=
  wellFounded_lt.fix (C := fun _ : I => Prop)
    (fun y rec => y < x ∧ ∀ w, ∀ h : w < y, rec w h → c w x = c w y) z

theorem prev_iff (z x : I) :
    prev c z x ↔ z < x ∧ ∀ w, w < z → prev c w x → c w x = c w z := by
  unfold prev
  rw [WellFounded.fix_eq]

variable {c} {x y z t : I}

theorem lt (h : prev c z x) : z < x := ((prev_iff c _ _).mp h).1

theorem color (h : prev c z x) (e : t < z) (g : prev c t x) : c t x = c t z :=
  ((prev_iff c _ _).mp h).2 t e g

theorem initial (h : prev c z x) (e : t < z) :
    prev c t x ↔ prev c t z := by
  have wf : WellFounded (fun a b : I => a < b) := wellFounded_lt
  induction t using wf.induction with
  | h t ih =>
    rw [prev_iff,prev_iff]
    refine ⟨fun ht => ⟨e,?_⟩,fun ht => ⟨e.trans (lt h),?_⟩⟩
    · intro w hw g
      have hx := (ih w hw (hw.trans e)).mpr g
      exact (color h (hw.trans e) hx).symm.trans (ht.2 w hw hx)
    · intro w hw g
      exact (color h (hw.trans e) g).trans (ht.2 w hw ((ih w hw (hw.trans e)).mp g))

variable (c)

def incoming (x : I) (k : K) := {t | prev c t x ∧ c t x = k}

noncomputable def counts (x : I) (k : K) := (incoming c x k).ncard

def code (x : I) : Set (K × (K → ℕ)) := {p | ∃ t, prev c t x ∧ (c t x,counts c t) = p}

variable {c}

theorem different (hf : ∀ x k, (incoming c x k).Finite) (h : prev c z x) :
    counts c z ≠ counts c x := by
  let k := c z x
  have hs : incoming c z k ⊆ incoming c x k := by
    rintro t ⟨ht,he⟩
    have hx := (initial h (lt ht)).mpr ht
    exact ⟨hx,(color h (lt ht) hx).trans he⟩
  have ss : incoming c z k ⊂ incoming c x k :=
    (Set.ssubset_iff_of_subset hs).mpr ⟨z,⟨h,rfl⟩,fun g => (lt g.1).false⟩
  exact fun e => (Set.ncard_lt_ncard ss (hf x k)).ne (congrFun e k)

/-- Agreement below z lets us identify the predecessor of y which
has the same code entry as z on the branch to x. -/
theorem match_prev (hf : ∀ x k, (incoming c x k).Finite)
    (he : code c x = code c y)
    (ih : ∀ w, w < z → (prev c w x ↔ prev c w y) ∧ (prev c w x → c w x = c w y))
    (h : prev c z x) : prev c z y ∧ c z x = c z y := by
  have hm : (c z x,counts c z) ∈ code c y := he ▸ (show _ ∈ code c x from ⟨z,h,rfl⟩)
  obtain ⟨q,hq,hc⟩ := hm
  obtain ⟨e,hc⟩ := Prod.mk.inj hc
  rcases lt_trichotomy q z with a|rfl|a
  · have hq' := (ih q a).1.mpr hq
    exact (different hf ((initial h a).mp hq') hc).elim
  · exact ⟨hq,e.symm⟩
  · have h' : prev c z y := (prev_iff c z y).mpr ⟨a.trans (lt hq),by
      intro w hw hw'
      have hwx := (ih w hw).1.mpr hw'
      exact ((ih w hw).2 hwx).symm.trans (color h hw hwx)⟩
    exact (different hf ((initial hq a).mp h') hc.symm).elim

theorem code_injective (hf : ∀ x k, (incoming c x k).Finite) : Function.Injective (code c) := by
  intro x y he
  have same (z : I) : (prev c z x ↔ prev c z y) ∧ (prev c z x → c z x = c z y) := by
    have wf : WellFounded (fun a b : I => a < b) := wellFounded_lt
    induction z using wf.induction with
    | h z ih =>
      have h₁ := match_prev hf he (z := z) ih
      have h₂ := match_prev hf he.symm (z := z) (fun w hw =>
        ⟨(ih w hw).1.symm,fun h => ((ih w hw).2 ((ih w hw).1.mpr h)).symm⟩)
      exact ⟨⟨fun h => (h₁ h).1,fun h => (h₂ h).1⟩,fun h => (h₁ h).2⟩
  rcases lt_trichotomy x y with h|h|h
  · have hx : prev c x y := (prev_iff c _ _).mpr
      ⟨h,fun w _ hw => ((same w).2 ((same w).1.mpr hw)).symm⟩
    exact (lt ((same x).1.mpr hx)).false.elim
  · exact h
  · have hy : prev c y x := (prev_iff c _ _).mpr ⟨h,fun w _ => (same w).2⟩
    exact (lt ((same y).1.mp hy)).false.elim

/-- A fixed order, chosen solely from the type of colors, suffices. -/
theorem partition (K : Type) :
    ∃ (I : Type) (_ : LinearOrder I), ∀ c : I → I → K,
      ∃ (f : ℕ → I) (k : K), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = k := by
  suffices aux : ∀ (J : Type) [LinearOrder J] [WellFoundedLT J] (c : J → J → K),
      (¬ Function.Injective (code c)) →
      ∃ (f : ℕ → J) (k : K), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = k by
    let J := Set (Set (K × (K → ℕ)))
    obtain ⟨o,hw⟩ := exists_wellFoundedLT J
    exact ⟨J,o,fun c => @aux J o hw c (Function.cantor_injective _)⟩
  intro J _ _ c no
  have neg : ¬ ∀ x k, (incoming c x k).Finite := fun h => no (code_injective h)
  obtain ⟨x,hx⟩ := not_forall.mp neg
  obtain ⟨k,hk⟩ := not_forall.mp hx
  have : Infinite (incoming c x k) := Set.infinite_coe_iff.mpr hk
  obtain ⟨f,hf|hf⟩ := Infinite.exists_strictMono_or_strictAnti (incoming c x k)
  · refine ⟨fun i => (f i).val,k,fun _ _ h => hf h,fun i j hij => ?_⟩
    exact (color (f j).property.1 (hf hij) (f i).property.1).symm.trans (f i).property.2
  · exact (not_strictAnti_of_wellFoundedLT (fun i => (f i).val) (fun _ _ h => hf h)).elim

end
end SimplicityViaCuts.PairColors
