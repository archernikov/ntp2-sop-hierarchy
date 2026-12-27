module
public import OrderLaws.Generic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Rat

/-!
# An oriented graph with a dense forward chain and no directed triangles
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
open Diagram Atom

def Diagram.R (D : Diagram) (x y : ℕ) := D.yes (atPair x y)

theorem Diagram.Rich.noTriangle {D : Diagram} (h : D.Rich) {x y z : ℕ}
    (hxy : D.R x y) (hyz : D.R y z) (hzx : D.R z x) : False := by
  let S : Set ℕ := {x,y,z}
  obtain ⟨μ,legal⟩ := h.1 S (by unfold S; simp)
  have low (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hr : D.R a b) :
      μ.ev (atPair a b).pay ≤ 1 / 50 := by
    rw [← D.cost_of_yes hr]
    have sub : (atPair a b).span ⊆ S := by
      rw [pair_span]
      exact Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
    exact (legal.1 _ edge_valid sub 0).trans (D.limit_le _ _)
  have high : 2/5 ≤ μ.ev ((atPair x y).pay + (atPair y z).pay + (atPair z x).pay) := by
    apply μ.ge_of_forall
    intro o
    simp only [Pi.add_apply, pair_pay]
    split_ifs <;> norm_num
    exact (o.asym (o.tr (by assumption : o.lt x y) (by assumption : o.lt y z))
      (by assumption : o.lt z x)).elim
  rw [map_add,map_add] at high
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have hz : z ∈ S := by simp [S]
  linarith [low _ _ hx hy hxy,low _ _ hy hz hyz,low _ _ hz hx hzx]

theorem Diagram.Rich.asymmetric {D : Diagram} (h : D.Rich) {x y : ℕ}
    (hxy : D.R x y) (hyx : D.R y x) : False := by
  let S : Set ℕ := {x,y}
  obtain ⟨μ,legal⟩ := h.1 S (by unfold S; simp)
  have low (a b : ℕ) (hr : D.R a b) (hs : (atPair a b).span ⊆ S) :
      μ.ev (atPair a b).pay ≤ 1/50 := by
    rw [← D.cost_of_yes hr]
    exact (legal.1 _ edge_valid hs 0).trans (D.limit_le _ _)
  have high : 3/5 ≤ μ.ev ((atPair x y).pay + (atPair y x).pay) := by
    apply μ.ge_of_forall
    intro o
    simp only [Pi.add_apply, pair_pay]
    split_ifs <;> norm_num
    exact (o.asym (by assumption : o.lt x y) (by assumption : o.lt y x)).elim
  rw [map_add] at high
  have a := low _ _ hxy (by simp [pair_span,S])
  have b := low _ _ hyx (by rw [pair_span,Set.pair_comm])
  linarith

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
