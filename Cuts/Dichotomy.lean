module
public import Cuts.Blocking
public import Cuts.Crossing
public import Cuts.Intervals

/-!
A direct proof of the dichotomy used at the start of Corollary 1.1.
It also gives the reductions for the first two binary tree properties.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
public section
variable {L : Language.{0,0}} {T : L.Theory}

theorem tp_three (h : ¬ TP₂ T) (ht : TP T) : CycleSOP T 3 := by
  obtain ⟨M,α,β,fa,fb,φ,a,k,hk,hb,hi⟩ := ht
  have hφ := Fam.holds (M := M) φ
  have ng : ¬ ∀ n, Grid (Holds (M := M) φ) k n :=
    fun hg => h (hφ.tp₂ hk hg)
  obtain ⟨n,hn⟩ := not_forall.mp ng
  obtain ⟨D⟩ := Tree.motion_exists
  obtain ⟨_,s,_,hs⟩ := Tree.stopping hb hi hn D
  obtain ⟨r,⟨F⟩⟩ := Tree.fork_of_stop s hs
  exact fork_three hφ r F

theorem tree_dichotomy (T : L.Theory) : TP T ↔ TP₂ T ∨ CycleSOP T 3 := by
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun hn => tp_three hn h
  · rintro (⟨M,α,β,fa,fb,φ,d,k,hk,hi,ht⟩|h)
    · let a (s : List ℕ) := d s.length (s.getLast?.getD 0)
      refine ⟨M,α,β,fa,fb,φ,a,k,hk,?_,?_⟩
      · intro s
        let f (i : ℕ) := ((s.take i).getLast?).getD 0
        obtain ⟨x,hx⟩ := ht f (s.length+1)
        refine ⟨x,fun t h => ?_⟩
        have e := hx t.length (Nat.lt_succ_of_le h.length_le)
        simpa only [f,← List.prefix_iff_eq_take.mp h] using e
      · intro s
        simpa [a] using hi (s.length+1)
    · exact sopn_tp le_rfl h

theorem low_collapse (T : L.Theory) (h : ¬ TP₂ T) :
    (¬ TP T ↔ ¬ SOP₁ T) ∧ (¬ TP T ↔ ¬ SOP₂ T) :=
  ⟨not_congr ⟨fun ht => sop₂_sop₁ (three_sop₂ (tp_three h ht)),sop₁_tp⟩,
    not_congr ⟨fun ht => three_sop₂ (tp_three h ht),fun hs => sop₁_tp (sop₂_sop₁ hs)⟩⟩

end
end SimplicityViaCuts
