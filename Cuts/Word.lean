module
public import Cuts.Insertion

/-!
Maximality of the exterior word. Any defect to the right of a
positive block could be inserted at every stage scheduled for that
defect. Reading the resulting pairs in reverse order contradicts
the array bound.
-/
namespace SimplicityViaCuts.Scheme
@[expose] public section
open Layout
variable {X : Type} {R : X → X → Prop} {S : Scheme R}
  {D : ℕ → S.Fault} {w : ℕ → Prop}

theorem bounded_pairs {d : S.Fault} {b : X} {v : ℕ → ℕ}
    (hv : StrictMono v) (hp : ∀ n, Pair d (v n) b) : False := by
  obtain ⟨δ,f,g,hf,hg,hfg,hd⟩ := d.property
  apply S.bound δ
  intro n
  let j := fun i : Fin n => v (n-i.val)
  let k := fun i : Fin n => v (n-1-i.val)
  have before (i : Fin n) : F (j i) < E (k i) :=
    fe (hv (by have := i.isLt; omega))
  have after (i l : Fin n) (hil : i < l) : E (k i) < F (j l) := by
    have he : j l ≤ k i := hv.monotone (by omega)
    rcases he.eq_or_lt with e|e
    · rw [e]
      exact ef _
    · exact (ef _).trans ((fe e).trans (ef _))
  choose u hu hG using fun i : Fin n => (hp (n-1-i.val)).1.extract δ
  let x := fun i => slot (F (j i)) ∘ f
  let z := fun i => slot (F (j i)) ∘ g
  let y := fun i => slot (E (k i)) ∘ u i
  refine ⟨b,x,z,y,fun i =>
    ⟨(slot_mono _).comp hf,(slot_mono _).comp hg,(slot_mono _).comp (hu i),
      fun a c => slot_mono _ (hfg a c),fun _ _ => slot_early (before i)⟩,
    fun i l hil _ _ => slot_early (after i l hil),fun i => ⟨?_,hG i⟩⟩
  have hn := (hp (n-i.val)).2
  rw [hd] at hn
  exact hn

theorem Greedy.insertable (h : Greedy D w) {b : X}
    (hw : OutsideWord D w b) {i j : ℚ} (hij : i < j)
    (hi : S.Plus b (S.s.block (M i))) {n : ℕ}
    (hj : (D n).val b (S.s.block (M j))) : w n := by
  obtain ⟨b',hl,hm,hf,hr⟩ := S.s.transfer S.sat b
    (three (before i) (middle hij)) (three (before 0) (after 0 (2*n)))
    (Set.Ioi (F n))
    (fun _ ht _ _ => slot_early ((after j (2*n)).trans ht))
    (fun _ ht _ _ => slot_early ht)
  refine (h n).mpr ⟨b',⟨hl.minus (S := S) hw.1,hm.plus hi,?_⟩,hf.fault hj⟩
  intro k hk wk
  exact pair_move (hw.2 k wk) (hr _ (fe hk)) (hr _ ((fe hk).trans (ef k)))

theorem Greedy.up (h : Greedy D w)
    (hd : ∀ d, ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ n, D (v n) = d)
    {b : X} (hw : OutsideWord D w b) {i j : ℚ} (hij : i < j)
    (hi : S.Plus b (S.s.block (M i))) : S.Plus b (S.s.block (M j)) := by
  intro d hbad
  obtain ⟨v,hv,he⟩ := hd d
  exact bounded_pairs (d := d) (b := b) hv fun n => by
    have wn : w (v n) := h.insertable hw hij hi (by rw [he]; exact hbad)
    rw [← he n]
    exact hw.2 _ wn

theorem Greedy.gap (h : Greedy D w) {i j : ℚ} (hij : i < j) :
    ∃ b, OutsideWord D w b ∧ S.Plus b (S.s.block (M j)) ∧
      (S.standard basicCheck).val b (S.s.block (M i)) := by
  obtain ⟨b,⟨hl,hr⟩,hv⟩ := h.limit
  obtain ⟨b',hl',hu',hv',he⟩ := S.s.transfer S.sat b (split_first (before 0))
    (three (before i) (middle hij)) (Set.range right)
    (by rintro _ ⟨n,rfl⟩ _ _; exact slot_early (after 0 n))
    (by rintro _ ⟨n,rfl⟩ _ _; exact slot_early (after j n))
  refine ⟨b',⟨hl'.minus (S := S) (hl.sub (slot (0 : ℕ))),?_⟩,hv'.plus hv,
    S.minus_fault (hu'.minus (S := S) (hl.sub (slot (1 : ℕ))))⟩
  intro n hn
  exact pair_move (hr n hn) (he _ ⟨2*n+1,rfl⟩) (he _ ⟨2*n,rfl⟩)

end
end SimplicityViaCuts.Scheme
