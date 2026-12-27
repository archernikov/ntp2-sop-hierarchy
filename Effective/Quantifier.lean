module
public import Effective.Witness
public import OrderLaws.Truth

/-!
# Deciding one universal quantifier

A program reads a table up to a specified depth. To test a universal
formula, search for a table witnessing the failure of its matrix.
-/

@[expose] public section
namespace OrderLaws.Effective
open FirstOrder FirstOrder.Language Diagram

structure Program (r : ℕ) where
  depth : ℕ
  run : Table → (Fin r → ℕ) → Bool

namespace Program
variable {r n : ℕ} {u v : Fin r → ℕ} {D : Diagram} {T U : Table}

def Correct (P : Program r) (φ : LStar.BoundedFormula Empty r) :=
  ∀ (T : Table) (D : Diagram) (v : Fin r → ℕ),
    D.Rich → T.diagram.Near D P.depth (Set.range v) →
      (P.run T v = true ↔ D.sat φ Empty.elim v)

def failure (P : Program (r+1)) (n : ℕ) (T : Table) (u : Fin r → ℕ) : Bool :=
  (tables n).any fun U =>
    (vectors (List.range n) r).any fun v =>
      T.permitted U n u v && (List.range n).any fun y =>
        let w := Fin.snoc v y
        (U.values P.depth P.depth w).all (fun z => decide (z < n)) && !P.run U w

def universal (P : Program (r+1)) : Program r :=
  let n := bound P.depth r
  ⟨n+1,fun T u => !(P.failure n T u)⟩

theorem failure_iff (P : Program (r+1)) :
    P.failure n T u = true ↔
      ∃ U ∈ tables n, ∃ (v : Fin r → ℕ) (y : ℕ),
        Candidate T U P.depth n u v y ∧ P.run U (Fin.snoc v y) = false := by
  have near (V : Table) (w : Fin (r+1) → ℕ) :
      (V.values P.depth P.depth w).all (fun z => decide (z < n)) = true ↔
      V.diagram.ball P.depth P.depth (Set.range w) ⊆ domain n := by
    rw [← Table.values_eq]
    simp only [List.all_eq_true,decide_eq_true_eq,Set.subset_def,mem_elements,mem_domain]
  simp only [failure,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',near,Table.permitted_iff]
  constructor
  · rintro ⟨V,hV,w,_,e,y,_,b,h⟩
    exact ⟨V,hV,w,y,⟨e,b⟩,h⟩
  · rintro ⟨V,hV,w,y,⟨e,b⟩,h⟩
    have sub := (V.diagram.into_ball _ _).trans b
    rw [Fin.range_snoc] at sub
    exact ⟨V,hV,w,mem_vectors.mpr (fun i => sub (Or.inr ⟨i,rfl⟩)),e,
      y,sub (Set.mem_insert _ _),b,h⟩

theorem universal_correct {φ : LStar.BoundedFormula Empty (r+1)} {P : Program (r+1)}
    (hp : P.Correct φ) : P.universal.Correct (.all φ) := by
  intro T D u hd h
  let n := bound P.depth r
  have hn : P.depth ≤ n := (lt_bound _ _).le
  change (!P.failure n T u) = true ↔ _
  rw [Bool.not_eq_true',← Bool.not_eq_true, failure_iff, sat_all]
  have move (V : Table) (v : Fin r → ℕ) (y) (p : Perm) (e : p ∘ v = u)
      (a : V.diagram.Near (D.pull p) P.depth (Set.range (Fin.snoc v y))) :
      P.run V (Fin.snoc v y) = true ↔ D.sat φ Empty.elim (Fin.snoc u (p y)) := by
    rw [hp V _ _ (hd.pull p) a, sat_pull, Fin.comp_snoc, e]
    rw [show p ∘ (Empty.elim : Empty → ℕ) = Empty.elim from funext (fun j => j.elim)]
  constructor
  · intro ok x
    obtain ⟨V,hV,v,y,p,c,e,py,near⟩ := represent hd h hn le_rfl x
    rw [← py,← move _ _ _ _ e near]
    exact Bool.eq_true_of_not_eq_false (fun fail => ok ⟨V,hV,v,y,c,fail⟩)
  · rintro all ⟨V,_,v,y,c,f⟩
    obtain ⟨p,e,near⟩ := realize hd h hn c
    have yes := (move V v y p e near).mpr (all _)
    simp [yes] at f

end Program
end OrderLaws.Effective
end
