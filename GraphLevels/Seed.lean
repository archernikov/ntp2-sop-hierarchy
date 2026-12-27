module
public import OrderLaws

/-!
# Comparisons on an initial rational chain

At a high level one can approximate the indicator of a backward
comparison. Its value on the initial order is zero, so the sign
copied to the rich diagram bounds its expectation under any legal
law. Here one finite level suffices.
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
  apply (h.1 0 (atPair x y) edge_valid rfl (by rw [pair_span]; exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))).mp
  change (atPair x y).pay denseOrder ≤ 0
  rw [pair_pay,ite_eq_left lt]
  norm_num

theorem Based.chain (h : Based D) {x y : ℚ} (lt : x < y) :
    D.R (ratIndex x) (ratIndex y) := h.arrow ⟨x,rfl⟩ ⟨y,rfl⟩ (dense_lt lt)

def miss (x y : ℕ) (o : World) : ℝ := if o.lt x y then 0 else 1

theorem Based.miss_bound (h : Based D) (hn : 2 ≤ n)
    (paid : D.Paid S μ) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (bx : x ∈ seed.S) (by' : y ∈ seed.S) (lt : denseOrder.lt x y) :
    μ.ev (miss x y) ≤ 3 * funds (n+1) := by
  have hf : ({x,y} : Set ℕ).Finite := by simp
  have hc : ({x,y} : Set ℕ).ncard ≤ n := by
    have ne : x ≠ y := by rintro rfl; exact denseOrder.irr _ lt
    rw [Set.ncard_pair ne]
    exact hn
  have hl : Obs.Local {x,y} (miss x y) := by
    intro u v e
    simp only [miss,e x (by simp) y (by simp)]
  have hb : ∀ o, |miss x y o| ≤ 1 := by
    intro o
    unfold miss
    split <;> norm_num
  obtain ⟨a,hv,hr,hs,ha⟩ := approximate hf (by omega : 0 < n) hc hl hb
  have yes : D.yes a := by
    apply (h.1 n a hv hr (hs.trans (Set.insert_subset bx (Set.singleton_subset_iff.mpr by')))).mp
    change a.pay denseOrder ≤ 0
    simpa [miss,lt] using (ha denseOrder).1
  have bound := D.label_bound paid hv (hs.trans (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)))
  rw [D.cost_of_yes yes,hr] at bound
  have b : μ.ev (miss x y) ≤ μ.ev (a.pay + fun _ => funds (n+1)) :=
    μ.mono (fun o => (ha o).2)
  rw [map_add,μ.const] at b
  linarith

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
  have p := paid (atPair v y) edge_valid (by rw [pair_span]; exact Set.insert_subset hv (Set.singleton_subset_iff.mpr hy)) (n+1)
  rw [D.cost_of_yes arrow,limitAt,zero,zero_add] at p
  have b : μ.ev (atPair v z).pay ≤ μ.ev ((atPair v y).pay + miss y z) := by
    apply μ.mono
    intro o
    simp only [Pi.add_apply,pair_pay,miss]
    split_ifs <;> norm_num
    exact (show ¬o.lt v z from by assumption) (o.tr (by assumption : o.lt v y) (by assumption))
  rw [map_add] at b
  linarith [h.miss_bound hn paid hy hz by' bz lt, funds_next n, funds_pos n]

end OrderLaws.GraphLevels
end
end
