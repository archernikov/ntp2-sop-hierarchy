module
public import Cuts.Geometry

/-!
Finite Ramsey for triples with a coloring that can vary with the size
of the ambient interval. Ordered products give a short proof. The first
draw chooses a tuple of natural numbers. The second chooses a large
enough ambient interval containing the tuple.
-/
open Filter
namespace SimplicityViaCuts.EM
@[expose] public section

private def three {I : Type} (i j k : I) (t : Fin 3) : I :=
  if t = 0 then i else if t = 1 then j else k

private theorem three_mono {I : Type} [LinearOrder I] {i j k : I}
    (h : i < j) (g : j < k) : StrictMono (three i j k) := by
  intro a b e
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 1 ∨ b = 2 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact h
  · exact h.trans g
  · exact (lt_irrefl _ e).elim
  · exact g

theorem triple_color (P : ℕ → ℕ → ℕ → Prop) (n : ℕ) :
    ∃ c : Prop, ∀ᶠ f in (draw (Fin n)).toFilter,
      ∀ i j k, i < j → j < k → (P (f i) (f j) (f k) ↔ c) := by
  let Q := fun f : Fin 3 → ℕ => P (f 0) (f 1) (f 2)
  let c := ∀ᶠ f in (draw (Fin 3)).toFilter, Q f
  refine ⟨c,eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => ?_⟩
  by_cases h : i < j ∧ j < k
  · have hs : Shape (three i j k) (id : Fin 3 → Fin 3) :=
      fun _ _ => (three_mono h.1 h.2).lt_iff_lt
    have e : (∀ᶠ f in (draw (Fin n)).toFilter, P (f i) (f j) (f k)) ↔ c := marginal hs Q
    by_cases hc : c
    · exact (e.mpr hc).mono fun _ hf _ _ => iff_of_true hf hc
    · exact (Ultrafilter.eventually_not.mpr (mt e.mp hc)).mono fun _ hf _ _ => iff_of_false hf hc
  · exact Eventually.of_forall fun _ hij hjk => (h ⟨hij,hjk⟩).elim

theorem ramsey_three (P : ∀ m : ℕ, Fin m → Fin m → Fin m → Prop) (n : ℕ) :
    ∃ (m : ℕ) (f : Fin n → Fin m) (c : Prop), StrictMono f ∧
      ∀ i j k, i < j → j < k → (P m (f i) (f j) (f k) ↔ c) := by
  let U := (hyperfilter ℕ).toFilter
  let B := fun (i j k m : ℕ) => ∀ (hi : i < m) (hj : j < m) (hk : k < m),
    P m ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  obtain ⟨c,hc⟩ := triple_color (fun i j k => ∀ᶠ m in U, B i j k m) n
  obtain ⟨f,hf,he⟩ := (hc.and (shape (id : Fin n → Fin n))).exists
  have hh : ∀ᶠ m in U, ∀ i j k, i < j → j < k → (B (f i) (f j) (f k) m ↔ c) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : i < j ∧ j < k
    · have e := hf i j k h.1 h.2
      by_cases u : c
      · exact (e.mpr u).mono fun _ hg _ _ => iff_of_true hg u
      · exact (Ultrafilter.eventually_not.mpr (mt e.mp u)).mono fun _ hg _ _ => iff_of_false hg u
    · exact Eventually.of_forall fun _ hij hjk => (h ⟨hij,hjk⟩).elim
  have hm : ∀ᶠ m in U, ∀ i, f i < m := eventually_all.mpr fun i =>
    (eventually_gt_atTop (f i)).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨m,hb,hg⟩ := (hm.and hh).exists
  refine ⟨m,fun i => ⟨f i,hb i⟩,c,fun i j h => (he i j).mp h,fun i j k hij hjk => ?_⟩
  exact ⟨fun hp => (hg i j k hij hjk).mp (fun _ _ _ => hp),
    fun h => (hg i j k hij hjk).mpr h _ _ _⟩

end
end SimplicityViaCuts.EM
