module
public import Effective.Parameters

/-!
# Witnesses for one existential quantifier

Use n names, where n exceeds the number of values of the terms needed
at the next step. Extra names can always be filled in the model on ℕ.
All names of the base can be interpreted by terms of depth at most n
on the parameters.
-/
@[expose] public section
namespace OrderLaws.Effective
open Diagram

variable {r k n : ℕ} {x : ℕ} {u v : Fin r → ℕ} {T U : Table} {D : Diagram}

def Candidate (T U : Table) (k n : ℕ) (u v : Fin r → ℕ) (x : ℕ) :=
  T.Extension U n u v ∧
    U.diagram.ball k k (Set.range (Fin.snoc v x)) ⊆ domain n

theorem realize (hd : D.Rich) (h : T.diagram.Near D (n+1) (Set.range u))
    (hk : k ≤ n) (e : Candidate T U k n u v x) :
    ∃ p : Perm, p ∘ v = u ∧
      U.diagram.Near (D.pull p) k (Set.range (Fin.snoc v x)) := by
  obtain ⟨⟨A,p,ha,req,sub,eq,agree⟩,size⟩ := e
  have base (i) (hi : i ≤ n) : U.diagram.Alike (D.pull p) A i :=
    (agree i hi).trans ((h.alike sub hi).pull p)
  obtain ⟨q,hq,copy⟩ := (hd.pull p).2 _ _ _ _ req base
  refine ⟨q.trans p,?_,?_⟩
  · ext i
    exact (congrArg p (hq _ (ha ⟨i,rfl⟩))).trans (congrFun eq i)
  · rw [← pull_trans]
    exact near_of_trace fun i hi => (copy i (hi.trans_le hk)).restrict size

theorem represent (hd : D.Rich) (h : T.diagram.Near D (n+1) (Set.range u))
    (hk : k ≤ n) (hn : bound k r ≤ n) (x : ℕ) :
    ∃ U ∈ tables n, ∃ (v : Fin r → ℕ) (y : ℕ) (p : Perm),
      Candidate T U k n u v y ∧ p ∘ v = u ∧ p y = x ∧
        U.diagram.Near (D.pull p) k (Set.range (Fin.snoc v y)) := by
  obtain ⟨p,sub⟩ := within_domain (D.ball_finite k k (Set.finite_range (Fin.snoc u x)))
    ((size_le D (Fin.snoc u x) k).trans hn)
  let v := p.symm ∘ u
  let y := p.symm x
  let W := Set.range (Fin.snoc v y)
  have eq : p ∘ v = u := funext fun i => p.apply_symm_apply _
  have py : p y = x := p.apply_symm_apply _
  have size : (D.pull p).ball k k W ⊆ domain n := by
    have hs : p '' (D.pull p).ball k k W ⊆ p '' domain n := by
      unfold W
      rw [transport_ball,Fin.comp_snoc,eq,py]
      exact sub
    exact (Set.image_subset_image_iff p.injective).mp hs
  have hv : Set.range v ⊆ domain n := by
    have h' : Set.range v ⊆ W := by
      unfold W
      rw [Fin.range_snoc]
      exact Set.subset_insert ..
    exact h'.trans (((D.pull p).into_ball k k).trans size)
  have hf : (domain n).Finite := elements_finite _
  obtain ⟨A,ha,hA,hw,free⟩ := (D.pull p).reach (n+1) hf hv (size_domain n).le
  obtain ⟨U,hu,agree⟩ := tables_complete (D.pull p) n
  have copy : (D.pull p).Near U.diagram k W :=
    near_of_trace fun i hi => (agree i (hi.le.trans hk)).1.restrict size
  have pa : p '' A ⊆ D.ball (n+1) n (Set.range u) := by
    have e := Set.image_mono (f := p) hw
    rwa [transport_ball,eq] at e
  have pt : p '' A ⊆ T.diagram.ball (n+1) n (Set.range u) := by
    rw [← Table.values_eq,Table.shorter h (Nat.le_succ n)]
    exact pa
  refine ⟨U,hu,v,y,p,⟨⟨A,p,ha,?_,pt,eq,?_⟩,copy.ball_eq ▸ size⟩,eq,py,copy.symm⟩
  · refine ⟨hf,(size_domain n).le,hA,?_,?_⟩
    · intro i hi
      exact (((hd.pull p).1 _ hf).rule i).copy fun j hj => (agree j (hj.trans hi)).weak
    · intro i hi a haa b hb name
      exact free i (Nat.lt_succ_of_le hi) a haa b hb ((agree i hi).2.inc a (hA haa) b hb name)
  · intro i hi
    exact ((agree i hi).symm.restrict hA).trans ((h.alike pt hi).symm.pull p)

end OrderLaws.Effective
end
