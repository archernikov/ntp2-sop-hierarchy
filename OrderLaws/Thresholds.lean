module
public import OrderLaws.Rules

/-!
# Reading the mass of an individual order

List its points in increasing order and pad the list with copies of its
last term. The event tested by this tuple is the singleton consisting of
the given order. Equal truth values therefore give a bound on each mass.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open Arrangement
open scoped Classical

variable {n : ℕ} {A : Set ℕ}

theorem order_tuple [Fintype ↥A] (h : A.Nonempty) (ha : A.ncard ≤ n)
    (k : Orders A) :
    ∃ u : Fin n → ℕ, Set.range u ⊆ A ∧
      ∀ o : World, (∀ i j, i < j → ¬o.lt (u j) (u i)) ↔ restrict A o = k := by
  obtain ⟨e,he⟩ := enumeration k
  let m := Fintype.card ↥A
  have hpos : 0 < m := Fintype.card_pos_iff.mpr h.to_subtype
  have hm : m ≤ n := (card_set (S := A)).trans_le ha
  let pad (i : Fin n) : Fin m := ⟨min i.val (m-1),by omega⟩
  have fix (i : Fin m) : pad (Fin.castLE hm i) = i := by
    ext
    change min i.val (m-1) = i.val
    omega
  let u (i : Fin n) := (e (pad i)).val
  refine ⟨u, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (e (pad i)).2
  intro o
  constructor
  · intro sorted
    have forward (i j : Fin m) (lt : i < j) : o.lt (e i).val (e j).val := by
      have ne : (e i).val ≠ (e j).val := fun h => lt.ne (e.injective (Subtype.ext h))
      have g := sorted (Fin.castLE hm i) (Fin.castLE hm j) lt
      simp only [u,fix] at g
      exact (o.tot ne).resolve_right g
    apply Subtype.ext
    ext x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [he]
    change o.lt (e i).val (e j).val ↔ _
    refine ⟨fun l => ?_, forward i j⟩
    rcases lt_trichotomy i j with lt|rfl|lt
    · exact lt
    · exact (o.irr _ l).elim
    · exact (o.asym l (forward _ _ lt)).elim
  · rintro rfl i j hij hbad
    have le : pad i ≤ pad j := min_le_min_right _ (Fin.le_iff_val_le_val.mp hij.le)
    exact (not_lt_of_ge le) ((he _ _).mp hbad)

theorem separating_threshold {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : x + 6 * funds (n+1) < y) :
    ∃ j : Fin (mesh n), x + funds (n+1) < threshold j ∧ threshold j < y - funds (n+1) := by
  have hn : (0 : ℝ) < mesh n := by exact_mod_cast mesh_pos n
  let z := (x + funds (n+1)) * (mesh n : ℝ)
  have hz : 0 ≤ z := mul_nonneg (add_nonneg hx (funds_pos _).le) hn.le
  have low : x + funds (n+1) < (↑⌊z⌋₊ + 1 : ℝ) / (mesh n : ℝ) :=
    (lt_div_iff₀ hn).mpr (Nat.lt_floor_add_one z)
  have step : (1:ℝ) / mesh n = 4 * funds (n+1) := by
    rw [funds]
    field_simp
  have high : (↑⌊z⌋₊ + 1 : ℝ) / (mesh n : ℝ) < y - funds (n+1) := by
    have l : (⌊z⌋₊ : ℝ) / (mesh n : ℝ) ≤ x + funds (n+1) := (div_le_iff₀ hn).mpr (Nat.floor_le hz)
    rw [add_div, step]
    linarith
  have b : (↑⌊z⌋₊ + 1 : ℝ) / (mesh n : ℝ) < 1 := by linarith [funds_pos (n+1)]
  have lt : (⌊z⌋₊ : ℝ) < mesh n := by linarith [(div_lt_one hn).mp b]
  exact ⟨⟨⌊z⌋₊,by exact_mod_cast lt⟩,low,high⟩

namespace Diagram
variable {D : Diagram} {μ ν : Law World} [Fintype ↥A]

theorem compare_mass (hn : 0 < n) (ha : A.ncard ≤ n)
    (f : D.Fresh A n μ) (g : D.Fresh A n ν) (k : Orders A) :
    ν.mass (Arrangement.restrict A) k ≤ μ.mass (Arrangement.restrict A) k + 6 * funds (n+1) := by
  let q := Arrangement.restrict A
  let χ (o : World) : ℝ := if q o = k then 1 else 0
  change ν.ev χ ≤ μ.ev χ + _
  rcases A.eq_empty_or_nonempty with rfl | h
  · have eq : χ = fun _ => 1 := by
      ext o
      have e : q o = k := Subtype.ext (funext fun x => x.property.elim)
      simp [χ,e]
    rw [eq,ν.const,μ.const]
    linarith [funds_pos (n+1)]
  by_contra! bad
  obtain ⟨j,low,high⟩ := separating_threshold (μ.mass_nonneg q k)
    (ν.le_of_forall (f := χ) (by intro o; unfold χ; split <;> simp)) bad
  obtain ⟨u,hs,ok⟩ := order_tuple h ha k
  let a : Atom := ⟨predicate n j,u⟩
  have mean (ρ : Law World) : ρ.ev a.pay = threshold j - ρ.ev χ := by
    have e : a.pay = (fun _ => threshold j) - χ := by
      ext o
      have et : a.tag.test (a.pattern o) ↔ q o = k := ok o
      simp only [Atom.pay, Tag.h, et, χ, Pi.sub_apply]
      rfl
    rw [e,map_sub,ρ.const]
  change μ.ev χ + _ < _ at low
  by_cases yes : D.yes a
  · have l := f a (predicate_valid hn j) rfl hs
    rw [D.cost_of_yes yes,mean] at l
    linarith
  · have l := g a (predicate_valid hn j) rfl hs
    rw [D.cost_of_no yes,Law.ev_neg,mean] at l
    linarith

end Diagram
end OrderLaws
end
end
