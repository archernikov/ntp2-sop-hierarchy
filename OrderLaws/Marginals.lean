module
public import OrderLaws.Thresholds

/-!
# Extending an exact marginal

A diagram satisfying the universal scheme has a distribution which
agrees exactly with a prescribed distribution on the closed subset,
at the expense of at most half the margin for the earlier atoms.
The prescribed distribution may be given on a larger set of points.
-/

@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open scoped Classical
variable {D : Diagram} {S A B : Set ℕ} {μ ν : Law World} {n : ℕ}

theorem adjust (hn : 0 < n) (hf : S.Finite) (hs : S.ncard ≤ n)
    (f : D.Fresh (B ∩ S) n μ) (g : D.Fresh (B ∩ S) n ν) :
    ∃ ρ, Obs.SameLaw B μ ρ ∧ ∀ a : Atom, a.span ⊆ S →
      ρ.ev (D.delta a n) ≤ ν.ev (D.delta a n) + gap (funds n) S.ncard / 2 := by
  let A := B ∩ S
  let := (hf.subset (Set.inter_subset_right (s := B))).fintype
  have ha : A.ncard ≤ n := (Set.ncard_le_ncard Set.inter_subset_right hf).trans hs
  have hm (k : Arrangement.Orders A) :
      |μ.mass (Arrangement.restrict A) k - ν.mass (Arrangement.restrict A) k| ≤ 6 * funds (n+1) :=
    abs_le.mpr ⟨by linarith [compare_mass hn ha f g k],by linarith [compare_mass hn ha g f k]⟩
  obtain ⟨ρ,eq,bd⟩ := Obs.glue (Arrangement.pastes ℕ) B S (Arrangement.restrict A)
    (Arrangement.restrict_eq A) hm
  have hc : (Fintype.card (Arrangement.Orders A) : ℝ) ≤ n.factorial := by
    exact Nat.cast_le.mpr ((Arrangement.order_count A).trans (Nat.factorial_le ha))
  have h₁ := mul_le_mul_of_nonneg_right hc (funds_pos (n+1)).le
  have h₂ := gap_decreases n hs
  rw [← mesh_eq hn] at h₂
  refine ⟨ρ,eq,?_⟩
  intro a hs'
  have loc : Obs.Local S (D.cost a) := fun _ _ e => D.loc_cost a (Obs.mono hs' e)
  have l := bd (D.cost a) loc (D.cost_bd a)
  rw [ev_delta,ev_delta]
  linarith [gap_pos (funds_pos n) S.ncard]

theorem Rule.improve (rule : D.Rule S n) (hf : S.Finite) (hs : S.ncard ≤ n)
    (free : D.FreeAt n (B ∩ S) S) (fresh : D.Fresh (B ∩ S) n μ) :
    ∃ ρ, Obs.SameLaw B μ ρ ∧
      ∀ a ∈ pool S n, ¬a.span ⊆ B →
        ρ.ev (D.delta a n) ≤ funds n - gap (funds n) S.ncard / 2 := by
  by_cases small : S ⊆ B
  · exact ⟨μ,fun _ _ => rfl, fun _ ha h => (h (ha.2.2.trans small)).elim⟩
  have sub : B ∩ S ⊂ S := ⟨Set.inter_subset_right,fun e => small (e.trans Set.inter_subset_left)⟩
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) ((Set.ncard_lt_ncard sub hf).trans_le hs)
  obtain ⟨ν,g,b⟩ := rule S (B ∩ S) hf Set.Subset.rfl hs sub free
  obtain ⟨ρ,hρ,bd⟩ := adjust hn hf hs fresh g
  refine ⟨ρ,hρ,?_⟩
  intro a ha hm
  have t := b a ha (fun e => hm (e.trans Set.inter_subset_left))
  linarith [bd a ha.2.2]

end OrderLaws.Diagram
end
end
