module
public import OrderLaws.Generic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Rat

/-!
# An oriented graph with a dense forward chain and no directed cycle of length below five
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
open Diagram Atom

def Diagram.R (D : Diagram) (x y : ℕ) := D.yes (atPair x y)

open Finset

def backward (x y : ℕ) (o : World) : ℝ := if o.lt x y then 0 else 1

theorem Diagram.Rich.backward_bound {D : Diagram} (h : D.Rich) (S : Set ℕ) (hf : S.Finite) :
    ∃ μ : Law World, ∀ x ∈ S, ∀ y ∈ S, D.R x y → μ.ev (backward x y) ≤ 21/100 := by
  obtain ⟨μ,legal⟩ := h.1 S hf
  refine ⟨μ,?_⟩
  intro x hx y hy hr
  have sub : (atPair x y).span ⊆ S := by
    rw [pair_span]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have he := (legal.1 _ edge_valid sub 0).trans (D.limit_le _ _)
  have eq : D.cost (atPair x y) = fun o => backward x y o - 1/5 := by
    rw [D.cost_of_yes hr]
    ext o
    rw [pair_pay,backward]
    split <;> norm_num
  rw [eq,Law.ev_shift] at he
  linarith

/-- In each order at least one comparison around a cycle fails. -/
theorem Diagram.Rich.cycle_length {D : Diagram} (h : D.Rich) {k : ℕ} (hk : 0 < k)
    (x : ℕ → ℕ) (eq : x k = x 0) (r : ∀ i < k, D.R (x i) (x (i+1))) :
    5 ≤ k := by
  let S := x '' (↑(range (k+1)) : Set ℕ)
  obtain ⟨μ,b⟩ := h.backward_bound S (((range (k+1)).finite_toSet).image x)
  have lo : 1 ≤ μ.ev (∑ i ∈ range k, backward (x i) (x (i+1))) := by
    apply μ.ge_of_forall
    intro o
    have miss : ∃ i < k, ¬o.lt (x i) (x (i+1)) := by
      by_contra! all
      have path (j : ℕ) (hj : j < k) : o.lt (x 0) (x (j+1)) := by
        induction j with
        | zero => exact all 0 hk
        | succ j ih => exact o.tr (ih (by omega)) (all _ hj)
      have bad := path (k-1) (by omega)
      rw [Nat.sub_add_cancel hk,eq] at bad
      exact o.irr _ bad
    obtain ⟨i,hi,fail⟩ := miss
    rw [Finset.sum_apply]
    apply le_trans _ (single_le_sum (f := fun j => backward (x j) (x (j+1)) o)
      (fun j _ => by unfold backward; split <;> simp) (mem_range.mpr hi))
    exact (ite_eq_right fail).symm.le
  rw [map_sum] at lo
  have hi := lo.trans (sum_le_sum (g := fun _ => (21:ℝ)/100)
    fun i hi => b _ ⟨i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),rfl⟩
      _ ⟨i+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)),rfl⟩
      (r i (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul] at hi
  by_contra! bad
  have : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
  linarith

theorem Diagram.Rich.asymmetric {D : Diagram} (h : D.Rich) {x y : ℕ}
    (a : D.R x y) (b : D.R y x) : False := by
  have := h.cycle_length (k := 2) (by decide) (fun i => if i = 1 then y else x) rfl
    (by rintro (_|_|i) hi; exact a; exact b; omega)
  omega

theorem Diagram.Rich.noTriangle {D : Diagram} (h : D.Rich) {x y z : ℕ}
    (a : D.R x y) (b : D.R y z) (c : D.R z x) : False := by
  have := h.cycle_length (k := 3) (by decide)
    (fun i => if i = 1 then y else if i = 2 then z else x) rfl
    (by rintro (_|_|_|i) hi; exact a; exact b; exact c; omega)
  omega

theorem Diagram.Rich.noSquare {D : Diagram} (h : D.Rich) {x y z w : ℕ}
    (a : D.R x y) (b : D.R y z) (c : D.R z w) (d : D.R w x) : False := by
  have := h.cycle_length (k := 4) (by decide)
    (fun i => if i = 1 then y else if i = 2 then z else if i = 3 then w else x) rfl
    (by rintro (_|_|_|_|i) hi; exact a; exact b; exact c; exact d; omega)
  omega

def ratIndex (q : ℚ) := 2 * Encodable.encode q

theorem rat_injective : Function.Injective ratIndex := by
  intro x y h
  unfold ratIndex at h
  exact Encodable.encode_injective (by omega)

def placement (x : ℕ) : ℚ ×ₗ ℕ := toLex (Function.invFun ratIndex x,x)

theorem placement_injective : Function.Injective placement := by
  intro x y h
  exact congrArg Prod.snd (toLex.injective h)

def denseOrder : World where
  lt x y := placement x < placement y
  irr _ := lt_irrefl _
  tr := lt_trans
  tot h := lt_or_gt_of_ne (placement_injective.ne h)

theorem dense_lt {x y : ℚ} (h : x < y) : denseOrder.lt (ratIndex x) (ratIndex y) := by
  change placement _ < placement _
  unfold placement
  rw [Prod.Lex.toLex_lt_toLex]
  left
  simpa only [Function.leftInverse_invFun rat_injective x, Function.leftInverse_invFun rat_injective y]

def seed : Piece where
  S := Set.range ratIndex
  D := ⟨fun _ _ x => x,ordinary (Law.pure denseOrder)⟩
  room := ⟨0,fun i _ => by rintro ⟨q,hq⟩; unfold ratIndex at hq; omega⟩
  closed := fun _ _ _ hx => hx
  legal := ⟨_,ordinary_valid _ _⟩

end OrderLaws
end
end
