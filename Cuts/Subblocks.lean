module
public import Cuts.Triples

/-!
Indiscernibilization inside a rational block. Each individual
first-order assertion on the resulting sequence already holds on
a rational subblock of the original sequence. The extension of a
finite increasing map uses the partial isomorphisms in Mathlib's
proof of Cantor's theorem.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section
variable {X I J : Type} {R : X → X → Prop} {A : Set X} {s : Data R}

open Order Order.PartialIso in
theorem extend_finite (s : Finset ℚ) (f : ℚ → ℚ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y) :
    ∃ g : ℚ → ℚ, StrictMono g ∧ ∀ x ∈ s, f x = g x := by
  classical
  let p : PartialIso ℚ ℚ :=
    ⟨s.image (fun x => (x,f x)),by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      change cmp x y = cmp (f x) (f y)
      rcases lt_trichotomy x y with e|rfl|e
      · exact ((cmp_eq_lt_iff _ _).mpr e).trans ((cmp_eq_lt_iff _ _).mpr (h x hx y hy e)).symm
      · simp
      · exact ((cmp_eq_gt_iff _ _).mpr e).trans ((cmp_eq_gt_iff _ _).mpr (h y hy x hx e)).symm⟩
  let _ := Classical.choice (nonempty_encodable ℚ)
  let D := idealOfCofinals p (definedAtLeft ℚ)
  let g (x : ℚ) := funOfIdeal x D (cofinal_meets_idealOfCofinals p (definedAtLeft ℚ) x)
  refine ⟨fun x => (g x).val,?_,?_⟩
  · intro x y hxy
    obtain ⟨a,ha,hx⟩ := (g x).property
    obtain ⟨b,hb,hy⟩ := (g y).property
    obtain ⟨c,_,ac,bc⟩ := D.directed _ ha _ hb
    exact (lt_iff_lt_of_cmp_eq_cmp (c.property _ (ac hx) _ (bc hy))).mp hxy
  · intro x hx
    have hp : p ∈ D := mem_idealOfCofinals p (definedAtLeft ℚ)
    have hs : (x,f x) ∈ p.val := Finset.mem_image_of_mem _ hx
    obtain ⟨a,ha,he⟩ := (g x).property
    obtain ⟨c,_,pc,ac⟩ := D.directed _ hp _ ha
    exact (cmp_eq_eq_iff _ _).mp ((c.property _ (pc hs) _ (ac he)).symm.trans (cmp_self_eq_eq _))

theorem Full.subblock (sat : Full R) (A : Set X) [Countable A] (Y : ℚ → X) :
    ∃ Z : ℚ → X, Ind R A Z ∧ ∀ P, Over R A P → P Z →
      ∃ f : ℚ → ℚ, StrictMono f ∧ P (Y ∘ f) := by
  obtain ⟨Z,hz,h⟩ := sat.ind (I := ℚ) A (Y ∘ place ℕ)
  refine ⟨Z,hz,?_⟩
  intro P hp hP
  obtain ⟨s,hs⟩ := hp.support
  have h₁ : ∀ᶠ v in (EM.draw ℚ).toFilter, P ((Y ∘ place ℕ) ∘ v) := (h _ hp).mp hP
  obtain ⟨v,hv,hg⟩ := (h₁.and (EM.shape (Subtype.val : s → ℚ))).exists
  obtain ⟨f,hf,e⟩ := extend_finite s (place ℕ ∘ v) (fun x hx y hy hxy =>
    (place ℕ).strictMono ((hg ⟨x,hx⟩ ⟨y,hy⟩).mp hxy))
  exact ⟨f,hf,(hs _ _ (fun i hi => congrArg Y (e i hi))).mp hv⟩

theorem Data.Pass.word (hs : s.Ready) {Y : ℚ → X} {b : X}
    (h : Ind R (insert b s.A) Y) (p : Pick) {l r u v : List ℚ}
    (a : Inc (l ++ r)) (c : Inc (u ++ v))
    (el : l.length = u.length) (er : r.length = v.length) :
    s.Pass p b Y l r ↔ s.Pass p b Y u v := by
  let P := fun w : List X => s.Pass p b id (w.take l.length) (w.drop l.length)
  have hp (ι : Type) (w : List ι) : Over R (insert b s.A) (fun f => P (w.map f)) := by
    refine ((hs.pass_test p (w.take l.length) (w.drop l.length)).fix b
      (Set.subset_insert _ _) (Set.mem_insert _ _)).congr fun f => ?_
    unfold P
    rw [← List.map_take,← List.map_drop]
    exact (pass_map s p b id f _ _).symm
  have split (x y : List ℚ) (e : l.length = x.length) :
      P ((x ++ y).map Y) ↔ s.Pass p b Y x y := by
    have he : l.length = (x.map Y).length := by simpa using e
    unfold P
    rw [List.map_append,he,List.take_left,List.drop_left]
    exact pass_map _ _ _ _ _ _ _
  exact (split l r rfl).symm.trans ((h.word a c (by simp [el,er]) P hp).trans (split u v el))

/-- Convert the two-list encoding into tests on one ambient block. -/
theorem fail_iff {δ : Check} (t : Outside δ) (b : X) (Y : I → X) (f g : ℕ → I) :
    s.fail δ t b (Y ∘ f) (Y ∘ g) ↔
    ¬ s.Pass δ.1 b Y (t.val.1.map f) (t.val.2.map g) := by
  apply not_congr
  apply pass_images
  · rw [List.map_map,List.map_map]
    rfl
  · rw [List.map_map,List.map_map]
    rfl

theorem outside_inc {δ : Check} (t : Outside δ) {f g : ℕ → ℚ} (hf : StrictMono f)
    (hg : StrictMono g) (he : Ahead f g) :
    Inc (t.val.1.map f ++ t.val.2.map g) := by
  refine inc_append.mpr ⟨inc_map t.property.1 hf,inc_map t.property.2.1 hg,?_⟩
  intro i hi j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hj
  exact he a c

end
end SimplicityViaCuts
