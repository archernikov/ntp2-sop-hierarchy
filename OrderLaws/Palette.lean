module
public import OrderLaws.Paste
public import Mathlib.Data.Set.Card

/-!
# A finite choice of labels at each level

Use a mesh in the space of bounded functions on order patterns, so the
same palette works for every reindexing of a projection problem.
-/

@[expose] public section
noncomputable section
namespace OrderLaws
open Finset

abbrev Shape (k : ℕ) := Fin k → Fin k → Prop

structure Tag where
  level : ℕ
  ar : ℕ
  h : Shape ar → ℝ
  bd : ∀ u, |h u| ≤ 1

open scoped Classical in
def edge : Tag where
  level := 0
  ar := 2
  h := fun r => 4/5 - if r 0 1 then 1 else 0
  bd := by intro u; split <;> norm_num

theorem lower_grid (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (I → ℝ), (∀ f ∈ T, ∀ i, |f i| ≤ 1) ∧
      ∀ g : I → ℝ, (∀ i, |g i| ≤ 1) →
        ∃ f ∈ T, ∀ i, f i ≤ g i ∧ g i ≤ f i + ε := by
  classical
  let B := {g : I → ℝ | ∀ i, g i ∈ Set.Icc (-1) 1}
  have cp : IsCompact B := isCompact_pi_infinite (fun i => isCompact_Icc)
  let U (t : ↥B) := ⋂ i, {g : I → ℝ | |g i - t.1 i| < ε/2}
  have op (t : ↥B) : IsOpen (U t) :=
    isOpen_iInter_of_finite fun i => isOpen_lt
      (((continuous_apply i).sub continuous_const).abs) continuous_const
  have cov : B ⊆ ⋃ t, U t := by
    intro g hg
    apply Set.mem_iUnion.mpr
    refine ⟨⟨g,hg⟩, Set.mem_iInter.mpr ?_⟩
    intro i
    simp [hε]
  obtain ⟨S,hs⟩ := cp.elim_finite_subcover U op cov
  let cut (t : ↥B) (i : I) := max (-1 : ℝ) (t.1 i - ε/2)
  refine ⟨S.image cut,?_,?_⟩
  · intro g hg i
    obtain ⟨t,_,rfl⟩ := mem_image.mp hg
    apply abs_le.mpr
    unfold cut
    exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [(t.property i).2])⟩
  · intro g hg
    have bg : g ∈ B := fun i => abs_le.mp (hg i)
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (hs bg)
    obtain ⟨htS,hgt⟩ := Set.mem_iUnion.mp ht
    refine ⟨cut t,mem_image_of_mem _ htS,?_⟩
    intro i
    have a : |g i - t.val i| < ε/2 := Set.mem_iInter.mp hgt i
    obtain ⟨al,au⟩ := abs_lt.mp a
    unfold cut
    exact ⟨max_le (bg i).1 (by linarith),by linarith [le_max_right (-1 : ℝ) (t.1 i - ε/2)]⟩

theorem arity_palette (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset Tag, (∀ t ∈ T, t.level = n ∧ t.ar = k) ∧
      ∀ g : Shape k → ℝ, (∀ i, |g i| ≤ 1) →
        ∃ (f : Shape k → ℝ) (bd : ∀ u, |f u| ≤ 1),
          Tag.mk n k f bd ∈ T ∧ ∀ i, f i ≤ g i ∧ g i ≤ f i + ε := by
  classical
  obtain ⟨S,hs,hg⟩ := lower_grid (Shape k) hε
  let t (f : ↥S) := Tag.mk n k f.1 (hs _ f.2)
  refine ⟨S.attach.image t, ?_, ?_⟩
  · intro u hu
    obtain ⟨f,_,rfl⟩ := mem_image.mp hu
    exact ⟨rfl,rfl⟩
  · intro g h
    obtain ⟨f,hf,le⟩ := hg g h
    exact ⟨f,hs _ hf,mem_image_of_mem t (mem_attach S ⟨f,hf⟩),le⟩

structure Supply where
  prior : Finset Tag
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/100

namespace Supply
variable (r : Supply) (n : ℕ)

def M : ℕ := Nat.card (Σ t : ↥r.prior, Fin t.1.ar → Fin n)
def nextδ := gap r.δ (r.M n) / 1000

theorem nextδ_pos : 0 < r.nextδ n := div_pos (gap_pos r.pos _) (by norm_num)

theorem nextδ_bound : r.nextδ n ≤ r.δ / 2000 := by
  unfold nextδ
  linarith [gap_le r.pos (show r.δ ≤ 1 by linarith [r.small]) (r.M n)]

def step : Step where
  δ := r.δ
  M := r.M n
  tail := 4 * r.nextδ n
  pos := r.pos
  small := by linarith [r.small]
  tail_nonneg := by linarith [r.nextδ_pos n]
  tiny := by unfold nextδ; linarith [gap_pos r.pos (r.M n)]

open scoped Classical in
def fresh : Finset Tag :=
  if n = 0 then {edge} else
    (Finset.range (n+1)).biUnion (fun k =>
      Classical.choose (arity_palette n k (r.nextδ_pos n)))

theorem fresh_level {t : Tag} (ht : t ∈ r.fresh n) : t.level = n := by
  classical
  unfold fresh at ht
  split at ht
  · subst n; rw [mem_singleton] at ht; subst t; rfl
  · obtain ⟨k,_,hk⟩ := mem_biUnion.mp ht
    exact ((Classical.choose_spec (arity_palette n k (r.nextδ_pos n))).1 t hk).1

theorem approx {k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (g : Shape k → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    ∃ (f : Shape k → ℝ) (bd : ∀ u, |f u| ≤ 1),
      Tag.mk n k f bd ∈ r.fresh n ∧ ∀ i, f i ≤ g i ∧ g i ≤ f i + r.nextδ n := by
  classical
  obtain ⟨f,hf,mem,near⟩ := (Classical.choose_spec
    (arity_palette n k (r.nextδ_pos n))).2 g hg
  refine ⟨f,hf,?_,near⟩
  rw [fresh, ite_eq_right hn.ne']
  exact mem_biUnion.mpr ⟨k, mem_range.mpr (by omega),mem⟩

open scoped Classical in
def advance : Supply where
  prior := r.prior ∪ r.fresh n
  δ := r.nextδ n
  pos := r.nextδ_pos n
  small := by linarith [r.nextδ_bound n,r.small]

end Supply

def supply : ℕ → Supply
  | 0 => ⟨∅,1/100,by norm_num,le_rfl⟩
  | n+1 => (supply n).advance n

abbrev funds (n : ℕ) := (supply n).δ
abbrev level (n : ℕ) := (supply n).step n

theorem funds_pos (n : ℕ) : 0 < funds n := (supply n).pos

theorem funds_next (n : ℕ) : funds (n+1) ≤ funds n / 2000 :=
  (supply n).nextδ_bound n

theorem funds_anti : Antitone funds := by
  apply antitone_nat_of_succ_le
  intro n
  linarith [funds_pos n,funds_next n]

def Tag.valid (t : Tag) := t ∈ (supply t.level).fresh t.level

theorem edge_valid : edge.valid := by
  classical
  change edge ∈ (supply 0).fresh 0
  simp [Supply.fresh]

theorem prior_iff (t : Tag) (n : ℕ) :
    t ∈ (supply n).prior ↔ t.valid ∧ t.level < n := by
  classical
  induction n with
  | zero => simp [supply]
  | succ n ih =>
    change t ∈ (supply n).prior ∪ (supply n).fresh n ↔ _
    rw [mem_union,ih]
    constructor
    · rintro (⟨h,h'⟩|h)
      · exact ⟨h,by omega⟩
      · have e := (supply n).fresh_level n h
        exact ⟨by unfold Tag.valid; rw [e]; exact h,by omega⟩
    · rintro ⟨h,h'⟩
      by_cases eq : t.level = n
      · subst n; exact Or.inr h
      · exact Or.inl ⟨h,by omega⟩

end OrderLaws
end
end
