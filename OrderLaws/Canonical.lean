module
public import OrderLaws.Piece
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Compatible distributions on finite sets

Compactness is needed only for the simplex on a finite set of orders.
In particular, the universal axiom schemes need not quantify over
distributions on all levels simultaneously.
-/

@[expose] public section
noncomputable section
namespace OrderLaws
open Filter Topology
open scoped Classical

namespace Law
variable {Ω K : Type} [Fintype K] (x : K → Ω)

def weighted (p : K → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ := ∑ k, p k • LinearMap.proj (x k)

theorem weighted_ev (p : K → ℝ) (f : Ω → ℝ) :
    weighted x p f = ∑ k, p k * f (x k) := by
  simp [weighted, LinearMap.sum_apply]

variable (q : Ω → K) [DecidableEq K]

theorem expect (μ : Law Ω) (f : Ω → ℝ) (h : ∀ o, f (x (q o)) = f o) :
    μ.ev f = weighted x (μ.mass q) f := by
  rw [weighted_ev, ← μ.parts q f]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, ← μ.part_const]
  apply μ.part_congr
  intro o ho
  exact ho ▸ (h o).symm

theorem subseq (ν : ℕ → Law Ω) :
    ∃ (μ : Law Ω) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ f : Ω → ℝ, (∀ o, f (x (q o)) = f o) →
        Tendsto (fun i => (ν (σ i)).ev f) atTop (𝓝 (μ.ev f)) := by
  let P (m : ℕ) := (ν m).mass q
  have hc : IsCompact {p : K → ℝ | ∀ k, p k ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hm (m : ℕ) : P m ∈ {p : K → ℝ | ∀ k, p k ∈ Set.Icc 0 1} := by
    intro k
    refine ⟨(ν m).mass_nonneg q k,?_⟩
    change (ν m).ev (fun o => if q o = k then 1 else 0) ≤ 1
    exact (ν m).le_of_forall fun o => by split <;> norm_num
  obtain ⟨p,hp,σ,hσ,hlim⟩ := hc.tendsto_subseq hm
  have lim (f : Ω → ℝ) (h : ∀ o, f (x (q o)) = f o) :
      Tendsto (fun i => (ν (σ i)).ev f) atTop (𝓝 (weighted x p f)) := by
    simp only [expect x q _ f h, weighted_ev]
    exact tendsto_finsetSum _ fun k _ =>
      (tendsto_pi_nhds.mp hlim k).mul tendsto_const_nhds
  refine ⟨⟨weighted x p,?_,?_⟩,σ,hσ,lim⟩
  · intro f g h
    rw [weighted_ev, weighted_ev]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h (x k)) (hp k).1
  · intro t
    have h := lim (fun _ => t) (fun _ => rfl)
    simp only [Law.const] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

end Law

namespace Diagram
variable {D : Diagram} {S : Set ℕ}

/-- An empty base suffices to obtain one distribution for all the
inequalities with a common upper bound on the level. -/
theorem approx (hf : S.Finite) (h : ∀ n, D.Rule S n) (m : ℕ) :
    ∃ μ : Law World, ∀ a ∈ pool S m, μ.ev (D.cost a) ≤ D.limitAt a m := by
  by_cases hs : S.Nonempty
  · let n := m + S.ncard
    obtain ⟨μ,_,hu⟩ := h n S ∅ hf (Set.Subset.refl _) (Nat.le_add_left _ _)
      (Set.empty_ssubset.mpr hs) (by intro x hx; cases hx)
    refine ⟨μ,fun a ha => ?_⟩
    have he : ¬ a.span ⊆ (∅ : Set ℕ) :=
      fun l => Set.not_nonempty_empty (Set.Nonempty.mono l (Atom.supported ha.1))
    have b := hu a ⟨ha.1,ha.2.1.trans_le (Nat.le_add_right _ _),ha.2.2⟩ he
    apply le_trans _ (D.limit_anti a (show m ≤ n from Nat.le_add_right _ _))
    rw [D.ev_delta] at b
    rw [limitAt]
    linarith [gap_pos (funds_pos n) S.ncard]
  · exact ⟨Law.pure natOrder, fun _ ha =>
      (hs (Set.Nonempty.mono ha.2.2 (Atom.supported ha.1))).elim⟩

theorem viable_of_rules (hf : S.Finite) (h : ∀ n, D.Rule S n) : D.Viable S := by
  let := hf.fintype
  have rep (k : Arrangement.Orders S) : ∃ o, Arrangement.restrict S o = k := by
    obtain ⟨o,ho⟩ := k.property
    exact ⟨o,Subtype.ext ho⟩
  choose x hx using rep
  choose ν hν using approx hf h
  obtain ⟨μ,σ,hσ,lim⟩ := Law.subseq x (Arrangement.restrict S) ν
  refine ⟨μ,?_,h⟩
  intro a ha hs n
  apply le_of_tendsto (lim (D.cost a) fun o =>
    D.loc_cost a (Obs.mono hs ((Arrangement.restrict_eq S _ _).mpr (hx _))))
  filter_upwards [eventually_ge_atTop (max n (a.rank+1))] with i hi
  have hm := hi.trans (hσ.id_le i)
  exact (hν (σ i) a ⟨ha, (le_max_right _ _).trans hm, hs⟩).trans
    (D.limit_anti a ((le_max_left _ _).trans hm))

/-- The bounds at level n+1 tend to zero. -/
theorem funds_bound (n : ℕ) : (n : ℝ) * funds (n+1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    have h := mul_le_mul_of_nonneg_left (funds_next (Nat.succ_pos n))
      (Nat.cast_nonneg (α := ℝ) n)
    linarith [funds_small (n+2)]

theorem mass_le {μ ν : Law World} (h : D.Paid S μ) (g : D.Paid S ν)
    [Fintype ↥S] (k : Arrangement.Orders S) :
    μ.mass (Arrangement.restrict S) k ≤ ν.mass (Arrangement.restrict S) k := by
  by_contra! bad
  let d := μ.mass (Arrangement.restrict S) k - ν.mass (Arrangement.restrict S) k
  have hd : 0 < d := sub_pos.mpr bad
  obtain ⟨m,hm⟩ := exists_nat_gt (6 / d)
  let n := m + S.ncard + 1
  have b : 6 / d < (n : ℝ) := hm.trans_le (Nat.cast_le.mpr (by omega))
  have e : d ≤ 6 * funds (n+1) := by
    have h' := compare_mass (show 0 < n by omega) (show S.ncard ≤ n by omega)
      (D.funded g n).fresh (D.funded h n).fresh k
    unfold d
    linarith
  have l := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)
  linarith [(div_lt_iff₀ hd).mp b,funds_bound n]

/-- Uniqueness as a distribution on the orders of S. -/
theorem paid_unique {μ ν : Law World} (hf : S.Finite)
    (h : D.Paid S μ) (g : D.Paid S ν) : Obs.SameLaw S μ ν := by
  let := hf.fintype
  have eq : μ.mass (Arrangement.restrict S) = ν.mass (Arrangement.restrict S) :=
    funext fun k => le_antisymm (mass_le h g k) (mass_le g h k)
  let x (k : Arrangement.Orders S) := k.property.choose
  intro f loc
  have fix (o : World) : f (x (Arrangement.restrict S o)) = f o :=
    loc ((Arrangement.restrict_eq _ _ _).mpr
      (Subtype.ext (Arrangement.restrict S o).property.choose_spec))
  rw [Law.expect x _ ν f fix, Law.expect x _ μ f fix,eq]

end Diagram
end OrderLaws
end
end
