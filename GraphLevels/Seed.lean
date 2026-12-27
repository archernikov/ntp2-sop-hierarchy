module
public import OrderLaws

/-!
# Comparisons on an initial rational chain

By uniqueness the distribution on each pair of points of the original
chain is concentrated on the given order.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open Diagram Atom
open scoped Classical

variable {D : Diagram} {S : Set ℕ} {μ : Law World} {n : ℕ}

abbrev Based (D : Diagram) := D.Extends seed.D seed.S

theorem Based.self (h : Based D) {x : ℕ} (hx : x ∈ seed.S) (i : ℕ) (j : Fin i) :
    D.f i j x = x := h.2 i j x hx

theorem Based.arrow (h : Based D) {x y : ℕ} (hx : x ∈ seed.S)
    (hy : y ∈ seed.S) (lt : denseOrder.lt x y) : D.R x y := by
  have sub : (atPair x y).span ⊆ seed.S := by
    rw [pair_span]; exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  apply (h.1 0 (atPair x y) edge_valid rfl sub).mp
  change (atPair x y).pay denseOrder ≤ 0
  rw [pair_pay,ite_eq_left lt]
  norm_num

theorem Based.chain (h : Based D) {x y : ℚ} (lt : x < y) :
    D.R (ratIndex x) (ratIndex y) := h.arrow ⟨x,rfl⟩ ⟨y,rfl⟩ (dense_lt lt)

theorem Based.backward_zero (h : Based D)
    (paid : D.Paid S μ) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (bx : x ∈ seed.S) (by' : y ∈ seed.S) (lt : denseOrder.lt x y) :
    μ.ev (backward x y) = 0 := by
  have sub : ({x,y} : Set ℕ) ⊆ seed.S := Set.insert_subset bx (Set.singleton_subset_iff.mpr by')
  have sub' : ({x,y} : Set ℕ) ⊆ S := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have pure : D.Paid {x,y} (Law.pure denseOrder) := by
    intro a hv hs i
    rw [← cost_eq (h.1 a.rank a hv rfl (hs.trans sub))]
    exact (sign_ordinary (Law.pure denseOrder) a).trans (add_nonneg
      (D.before_nonneg a i) (funds_pos i).le)
  have local' : Obs.Local {x,y} (backward x y) := by
    intro o p e
    simp only [backward,e x (by simp) y (by simp)]
  have same := paid_unique (by simp) pure
    (fun a hv hs => paid a hv (hs.trans sub')) (backward x y) local'
  exact same.trans (ite_eq_left lt)

theorem Based.forward_cost (h : Based D) (hd : D.Rich) (hn : 2 ≤ n)
    (paid : D.Paid S μ) {v y z : ℕ} (hv : v ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (by' : y ∈ seed.S) (bz : z ∈ seed.S) (lt : denseOrder.lt y z)
    (arrow : D.R v y) (free : ∀ i ≤ n, ¬D.names i v y) :
    μ.ev (atPair v z).pay ≤ funds n / 2 := by
  have ne : v ≠ y := by
    rintro rfl
    exact hd.asymmetric arrow arrow
  have zero : D.before (atPair v y) (n+1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have nc : ¬D.covers i (atPair v y) := by
      rw [covers,pair_span]
      rintro ⟨a,ha,g⟩
      rcases Set.mem_insert_iff.mp ha with rfl|hh
      · exact free i hi' (g y (by simp) ne)
      · obtain rfl := Set.mem_singleton_iff.mp hh
        obtain ⟨_,j,hj⟩ := g v (by simp) ne.symm
        exact ne.symm ((h.self by' i j).symm.trans hj)
    simp [credit,nc]
  have sub : (atPair v y).span ⊆ S := by
    rw [pair_span]; exact Set.insert_subset hv (Set.singleton_subset_iff.mpr hy)
  have p := paid (atPair v y) edge_valid sub (n+1)
  rw [D.cost_of_yes arrow,limitAt,zero,zero_add] at p
  have b : μ.ev (atPair v z).pay ≤ μ.ev ((atPair v y).pay + backward y z) := by
    apply μ.mono
    intro o
    simp only [Pi.add_apply,pair_pay,backward]
    split_ifs <;> norm_num
    exact (show ¬o.lt v z from by assumption) (o.tr (by assumption : o.lt v y) (by assumption))
  rw [map_add] at b
  linarith [h.backward_zero paid hy hz by' bz lt, funds_next (by omega : 0 < n), funds_pos n]

end OrderLaws.GraphLevels
end
end
