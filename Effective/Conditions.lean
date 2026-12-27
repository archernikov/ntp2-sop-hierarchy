module
public import Effective.Costs

/-!
# Deciding the simultaneous inequalities in the universal axioms
-/
@[expose] public section
namespace OrderLaws.Effective.Table
open FiniteTest

variable (T : Table)

def current (n : ℕ) (a : Fact ℕ) : Row Rank :=
  fun r => T.cost a r - eps (n+1)

def previous (n k : ℕ) (a : Fact ℕ) : Row Rank :=
  fun r => T.cost a r - T.before a n - (eps n - margin n k)

def tests (s l : List ℕ) (n : ℕ) : List (Row Rank) :=
  ((instances l n).map (T.current n)) ++
    ((below s n).filter (fun a => !(contained a l))).map (T.previous n s.toFinset.card)

theorem mean_current (ν : Law Rank) (n : ℕ) (a : Fact ℕ) :
    mean ν (T.current n a) ≤ 0 ↔ (ν.map order).ev (T.diagram.cost a.atom) ≤ funds (n+1) := by
  simp only [mean,current,Rat.cast_sub,cast_cost,cast_eps,Law.ev_shift,sub_nonpos,Law.map_ev]

theorem mean_previous (ν : Law Rank) (n k : ℕ) (a : Fact ℕ) :
    mean ν (T.previous n k a) ≤ 0 ↔
      (ν.map order).ev (T.diagram.delta a.atom n) ≤ funds n - gap (funds n) k := by
  simp only [mean,previous,Rat.cast_sub,cast_cost,cast_before,cast_eps,cast_margin,
    Law.ev_shift,sub_nonpos,Law.map_ev,Diagram.delta]

def bounds (S A : Set ℕ) (n : ℕ) (μ : Law World) :=
  T.diagram.Fresh A n μ ∧
    ∀ a ∈ pool S n, ¬ a.span ⊆ A →
      μ.ev (T.diagram.delta a n) ≤ funds n - gap (funds n) S.ncard

theorem tests_iff (ν : Law Rank) (s l : List ℕ) (n : ℕ) :
    Satisfies ν (T.tests s l n) ↔ T.bounds (elements s) (elements l) n (ν.map order) := by
  constructor
  · intro h
    constructor
    · intro a hv hr hs
      obtain ⟨b,rfl⟩ := Fact.onto hv
      apply (mean_current T ν n b).mp
      exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨b,mem_instances.mpr ⟨hr,hs⟩,rfl⟩))
    · rintro a ⟨hv,hr,hs⟩ ha
      obtain ⟨b,rfl⟩ := Fact.onto hv
      rw [elements_size]
      apply (mean_previous T ν n _ b).mp
      refine h _ (List.mem_append_right _ (List.mem_map.mpr ⟨b,List.mem_filter.mpr
        ⟨mem_below.mpr ⟨hr,hs⟩,?_⟩,rfl⟩))
      simpa using (mt (contained_iff b l).mp ha)
  · intro h p hp
    rcases List.mem_append.mp hp with a|b
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp a
      obtain ⟨hr,hs⟩ := mem_instances.mp hc
      exact (mean_current T ν n c).mpr (h.1 _ c.valid hr hs)
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp b
      obtain ⟨hb,hn⟩ := List.mem_filter.mp hc
      apply (mean_previous T ν n _ c).mpr
      rw [← elements_size]
      exact h.2 _ ⟨c.valid,mem_below.mp hb⟩ (fun e => by simp [(contained_iff c l).mpr e] at hn)

def possible (s l : List ℕ) (n : ℕ) : Bool :=
  feasible (rankings s) (T.tests s l n)

theorem possible_iff {s l : List ℕ} (sub : elements l ⊆ elements s) (n : ℕ) :
    T.possible s l n = true ↔ ∃ μ, T.bounds (elements s) (elements l) n μ := by
  rw [possible,feasible_iff]
  constructor
  · rintro ⟨ν,_,h⟩
    exact ⟨ν.map order,(tests_iff T ν s l n).mp h⟩
  · rintro ⟨μ,h⟩
    obtain ⟨ν,hs,e⟩ := supported_law s μ
    refine ⟨ν,hs,(tests_iff T ν s l n).mpr ⟨?_,?_⟩⟩
    · intro a hv hr ha
      rw [Obs.same_mono (ha.trans sub) e _ (T.diagram.loc_cost a)]
      exact h.1 _ hv hr ha
    · intro a ha hn
      rw [Obs.same_mono ha.2.2 e _ (T.diagram.loc_delta a n)]
      exact h.2 a ha hn

end OrderLaws.Effective.Table
end
