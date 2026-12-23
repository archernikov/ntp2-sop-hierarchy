module
public import Cuts.Hierarchy
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic

/-!
From a triangle-free chain to a binary tree. The finite ranking lemma
is adapted from Kueker/OrderPattern.lean (Apache-2.0).
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {L : Language.{0,0}} {T : L.Theory} {M α I : Type} [L.Structure M]

theorem strict_on_finset {J : Type} [LinearOrder J] (s : Finset J) :
    ∃ f : J → ℕ, ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j ↔ i ≤ j := by
  let V := fun x => s.filter (fun u => u ≤ x)
  have hs (i j : J) (h : i ≤ j) : V i ⊆ V j := by
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,hx'.trans h⟩
  refine ⟨fun x => (V x).card,?_⟩
  intro i hi j _
  refine ⟨?_,fun h => Finset.card_le_card (hs i j h)⟩
  intro hc
  by_contra hn
  exact hc.not_gt (Finset.card_lt_card
    ⟨hs j i (le_of_not_ge hn),fun h =>
      hn (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hi,le_rfl⟩))).2⟩)

theorem CountSat.chain [LinearOrder I] [Countable I]
    (sat : CountSat L M) {R : (α → M) → (α → M) → Prop} (hR : Fam L R)
    (a : ℕ → α → M) (h : ∀ i j, i < j → R (a i) (a j)) :
    ∃ b : I → α → M, ∀ i j, i < j → R (b i) (b j) := by
  classical
  let D := {t : I × I // t.1 < t.2}
  let P (t : D) (v : I × α → M) :=
    R (fun j => v (t.val.1,j)) (fun j => v (t.val.2,j))
  have hd (t : D) : WithParams L (P t) :=
    (hR.app (Prod.mk t.val.1) (Prod.mk t.val.2)).withParams
  obtain ⟨v,hv⟩ := sat P hd (by
    intro s
    let u := s.image (fun t => t.val.1) ∪ s.image (fun t => t.val.2)
    obtain ⟨f,hf⟩ := strict_on_finset u
    refine ⟨fun z => a (f z.1) z.2,fun t ht => h (f t.val.1) (f t.val.2) ?_⟩
    have h₁ : t.val.1 ∈ u := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
    have h₂ : t.val.2 ∈ u := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
    exact lt_of_not_ge fun hn => t.property.not_ge ((hf _ h₂ _ h₁).mp hn))
  exact ⟨fun i j => v (i,j),fun i j hij => hv ⟨(i,j),hij⟩⟩

namespace Intervals
noncomputable section

structure Gap where
  lo : ℚ
  hi : ℚ
  lt : lo < hi

def nest (s t : Gap) := s.lo ≤ t.lo ∧ t.hi ≤ s.hi

theorem nest.trans {s t u : Gap} (h : nest s t) (g : nest t u) : nest s u :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem children (s : Gap) : ∃ t : Bool → Gap, (∀ b, nest s (t b)) ∧
    (t false).hi < (t true).lo := by
  obtain ⟨x,hx,hx'⟩ := exists_between s.lt
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  refine ⟨fun b => if b then ⟨y,s.hi,hy'⟩ else ⟨s.lo,x,hx⟩,?_,hy⟩
  intro b
  cases b
  · exact ⟨le_rfl,hx'.le⟩
  · exact ⟨(hx.trans hy).le,le_rfl⟩

def child (s : Gap) := (children s).choose

def descend (s : Gap) (u : List Bool) := u.foldl child s

theorem contained (s : Gap) (u : List Bool) : nest s (descend s u) := by
  induction u generalizing s with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons b l ih => exact ((children s).choose_spec.1 b).trans (ih (child s b))

theorem separated (s : Gap) (u v : List Bool) (hu : ¬ u <+: v) (hv : ¬ v <+: u) :
    (descend s u).hi < (descend s v).lo ∨ (descend s v).hi < (descend s u).lo := by
  induction u generalizing s v with
  | nil => exact (hu (List.nil_prefix)).elim
  | cons a u ih =>
    cases v with
    | nil => exact (hv (List.nil_prefix)).elim
    | cons b v =>
      by_cases hab : a = b
      · subst b
        exact ih (child s a) v (fun h => hu (List.cons_prefix_cons.mpr ⟨rfl,h⟩))
          (fun h => hv (List.cons_prefix_cons.mpr ⟨rfl,h⟩))
      have hs : (child s false).hi < (child s true).lo := (children s).choose_spec.2
      have h₁ := contained (child s a) u
      have h₂ := contained (child s b) v
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact Or.inl (lt_of_le_of_lt h₁.2 (lt_of_lt_of_le hs h₂.1))
      · exact Or.inr (lt_of_le_of_lt h₂.2 (lt_of_lt_of_le hs h₁.1))
      · exact (hab rfl).elim

theorem binary {X : Type} (R : X → X → Prop) (hf : TriangleFree R)
    (a : ℚ → X) (ha : ∀ i j, i < j → R (a i) (a j)) :
    ∃ d : List Bool → X × X,
      Branches (fun x p => R p.1 x ∧ R x p.2) d ∧
      ∀ s t, ¬ s <+: t → ¬ t <+: s → ¬ ∃ x,
        (R (d s).1 x ∧ R x (d s).2) ∧ (R (d t).1 x ∧ R x (d t).2) := by
  let g : Gap := ⟨0,1,zero_lt_one⟩
  let f := descend g
  refine ⟨fun s => (a (f s).lo,a (f s).hi),?_,?_⟩
  · intro s
    obtain ⟨q,hq,hq'⟩ := exists_between (f s).lt
    refine ⟨a q,fun t ht => ?_⟩
    have h : nest (f t) (f s) := by
      obtain ⟨u,rfl⟩ := ht
      simp only [f,descend,List.foldl_append]
      exact contained _ u
    exact ⟨ha _ _ (lt_of_le_of_lt h.1 hq),ha _ _ (lt_of_lt_of_le hq' h.2)⟩
  · rintro s t hs ht ⟨x,⟨hx,hx'⟩,hy,hy'⟩
    rcases separated g s t hs ht with h|h
    · exact hf _ _ _ hx' (ha _ _ h) hy
    · exact hf _ _ _ hy' (ha _ _ h) hx

end
end Intervals

theorem three_sop₂ : CycleSOP T 3 → SOP₂ T := by
  rintro ⟨M,α,fa,φ,h⟩
  let N := OmegaPower M
  let _ : N ⊨ T := power_model (M := M) T
  obtain ⟨⟨a,ha⟩,hf⟩ := transfer_chain h
  obtain ⟨b,hb⟩ := CountSat.chain (I := ℚ) power_sat (Fam.holds φ) a ha
  obtain ⟨d,hd,hi⟩ := Intervals.binary _ (triangle_iff.mpr hf) b hb
  let R := Holds (M := N) φ
  let P (x : α → N) (y : α ⊕ α → N) := R (y ∘ Sum.inl) x ∧ R x (y ∘ Sum.inr)
  have hP : Fam L P := by
    apply Fam.mk
    exact ((Fam.holds φ).app (Sum.inr ∘ Sum.inl) Sum.inl).and
      ((Fam.holds φ).app Sum.inl (Sum.inr ∘ Sum.inr))
  obtain ⟨ψ,hψ⟩ := hP
  refine ⟨.of T N,α,α ⊕ α,inferInstance,inferInstance,ψ,
    fun i => Sum.elim (d i).1 (d i).2,?_,?_⟩
  · intro s
    obtain ⟨x,hx⟩ := hd s
    exact ⟨x,fun t ht => (hψ _ _).mpr (hx t ht)⟩
  · rintro s t hs ht ⟨x,hx,hy⟩
    exact hi s t hs ht ⟨x,(hψ _ _).mp hx,(hψ _ _).mp hy⟩

theorem sopn_tp {n : ℕ} (hn : 3 ≤ n) (h : CycleSOP T n) : TP T :=
  sop₁_tp (sop₂_sop₁ (three_sop₂ (sop_three hn h)))

theorem strict_tp (h : SOP T) : TP T := sopn_tp le_rfl (strict_three h)

end
end SimplicityViaCuts
