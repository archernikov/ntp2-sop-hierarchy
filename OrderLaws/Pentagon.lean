module
public import OrderLaws.Canonical
public import OrderLaws.Graph

/-! # An actual directed five-cycle -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram Atom
open scoped Classical

namespace Pentagon

def key (j : Fin 5) (x : ℕ) : ℕ ×ₗ ℕ := toLex (if x < j then 1 else 0, x)

/-- On {0, 1, 2, 3, 4} this is the order starting at j and wrapping around. -/
def rotation (j : Fin 5) : World where
  lt x y := key j x < key j y
  irr _ := lt_irrefl _
  tr := lt_trans
  tot h := lt_or_gt_of_ne fun e => h (congrArg Prod.snd (toLex.injective e))

theorem forward (i j : Fin 5) :
    (rotation j).lt i (i+1 : Fin 5) ↔ j ≠ i+1 := by
  change key j _ < key j _ ↔ _
  rw [key,key,Prod.Lex.toLex_lt_toLex]
  revert i j
  decide

def uniform : Law World where
  ev := Law.weighted rotation (fun _ => 1/5)
  mono := by
    intro f g h
    rw [Law.weighted_ev,Law.weighted_ev]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (by norm_num)
  const t := by
    rw [Law.weighted_ev,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

theorem arrow (i : Fin 5) : ordinary uniform (atPair i (i+1 : Fin 5)) := by
  unfold ordinary uniform
  rw [Law.weighted_ev]
  have eq (j : Fin 5) : 1/5 * (atPair i (i+1 : Fin 5)).pay (rotation j) =
      (if j = i+1 then (1:ℝ)/5 else 0) - 1/25 := by
    rw [pair_pay,if_congr (forward i j) rfl rfl]
    by_cases h : j = i+1 <;> norm_num [h]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib]
  norm_num

end Pentagon

/-- Each of the five cyclic comparisons holds in exactly four rotations.
The extension axiom over the empty set keeps all five edges. -/
theorem Diagram.Rich.pentagon {D : Diagram} (h : D.Rich) :
    ∃ f : Fin 5 ↪ ℕ, ∀ i, D.R (f i) (f (i+1)) := by
  let S := Set.range (Fin.val : Fin 5 → ℕ)
  let Q : Diagram := ⟨fun _ _ x => x,ordinary Pentagon.uniform⟩
  have size : S.ncard = 5 := by
    rw [Set.ncard_range_of_injective Fin.val_injective,Nat.card_fin]
  have req : Q.Request S ∅ 5 := ⟨Set.finite_range _,size.le,Set.empty_subset _,
    fun i _ => (ordinary_valid _ _).2 i,fun _ _ _ hx => hx.elim⟩
  obtain ⟨p,_,e⟩ := h.2 Q S ∅ 5 req (fun i _ => alike_empty Q D i)
  refine ⟨⟨p ∘ Fin.val,p.injective.comp Fin.val_injective⟩,fun i => ?_⟩
  let a := atPair i (i+1 : Fin 5)
  have hs : a.span ⊆ S := by
    rw [pair_span]
    exact Set.insert_subset ⟨i,rfl⟩ (Set.singleton_subset_iff.mpr ⟨i+1,rfl⟩)
  have hp := ((e 0 (by decide)).1 a edge_valid rfl hs).mp (Pentagon.arrow i)
  change D.yes (a.go p) at hp
  have ha : a.go p = atPair (p i) (p (i+1 : Fin 5)) := by
    unfold a Atom.go Atom.atPair
    congr 1
    ext
    simp only [Function.comp_apply]
    split <;> rfl
  rw [ha] at hp
  exact hp

end OrderLaws
end
end
