module
public import Cuts.Extension

/-!
Finite separation (Lemma 3.1). We store exactly the finite lists of
tests supplied by compactness. Padding each of the three blocks to a
common length is unnecessary because the defining formula uses only
these finitely many coordinates.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section
variable {X I J : Type} {R : X → X → Prop} {s : Data R}

/-- Extract finite incompatible subfamilies of two countable partial types. -/
theorem Full.conflict [Countable I] [Countable J] (sat : Full R)
    (P : I → X → Prop) (Q : J → X → Prop)
    (hp : ∀ i, Unary R Set.univ (P i)) (hq : ∀ i, Unary R Set.univ (Q i))
    (hn : ∀ b, (∀ i, P i b) → (∀ j, Q j b) → False) :
    ∃ (u : Finset I) (v : Finset J), ∀ b, (∀ i ∈ u, P i b) → (∀ j ∈ v, Q j b) → False := by
  classical
  by_contra no
  have hd : ∀ d, Unary R Set.univ (Sum.elim P Q d) := by
    rintro (i|j)
    · exact hp i
    · exact hq j
  have hf (w : Finset (I ⊕ J)) : ∃ b, ∀ d ∈ w, Sum.elim P Q d b := by
    apply Classical.byContradiction
    intro h
    refine no ⟨w.preimage Sum.inl Sum.inl_injective.injOn,
      w.preimage Sum.inr Sum.inr_injective.injOn,fun b hu hv => h ⟨b,?_⟩⟩
    rintro (i|j) hd
    · exact hu i (Finset.mem_preimage.mpr hd)
    · exact hv j (Finset.mem_preimage.mpr hd)
  obtain ⟨b,hb⟩ := sat.one (Sum.elim P Q) hd hf
  exact hn b (fun i => hb (.inl i)) (fun j => hb (.inr j))

theorem Test.unary {A : Set X} {P : X → (I → X) → Prop}
    (h : Test R A P) (a : I → X) : Unary R Set.univ (fun b => P b a) :=
  h.specialize a (Set.subset_univ _) (fun _ => Set.mem_univ _)

abbrev Trial := {t : Pick × List ℕ × List ℕ // Inc (t.2.1 ++ t.2.2)}
abbrev Outside (δ : Check) := {t : List ℕ × List ℕ //
  Inc t.1 ∧ Inc t.2 ∧ t.1.length = δ.2.1 ∧ t.2.length = δ.2.2}

def Data.hit (s : Data R) (t : Trial) (b : X) (y : ℕ → X) :=
  s.Pass t.val.1 b y t.val.2.1 t.val.2.2

def Data.fail (s : Data R) (δ : Check) (t : Outside δ) (b : X) (x z : ℕ → X) :=
  ¬ s.Pass δ.1 b (Sum.elim x z) (t.val.1.map Sum.inl) (t.val.2.map Sum.inr)

theorem Data.Ready.hit_test (h : s.Ready) (t : Trial) : Test R s.A (s.hit t) :=
  h.pass_test _ _ _

theorem Data.Ready.fail_test (h : s.Ready) (δ : Check) (t : Outside δ)
    (f g : ℕ → I) :
    Test R s.A (fun b a => s.fail δ t b (a ∘ f) (a ∘ g)) := by
  have h' := (h.pass_test δ.1 (t.val.1.map Sum.inl) (t.val.2.map Sum.inr)).comp
    (Sum.elim f g)
  apply Over.not
  refine Over.congr h' fun a => ?_
  have e : (a ∘ Sum.inr) ∘ Sum.elim f g =
      Sum.elim ((a ∘ Sum.inr) ∘ f) ((a ∘ Sum.inr) ∘ g) :=
    funext fun i => by cases i <;> rfl
  rw [← e]

/-- The negative part N uses two exterior sequences, the positive
part G uses just the middle one. -/
structure Fence (s : Data R) (δ : Check) where
  neg : Finset (Outside δ)
  pos : Finset Trial
  some_neg : neg.Nonempty
  blocks : ∀ b, (∀ t ∈ neg, s.fail δ t b (s.rows 0) (s.rows 2)) →
    (∀ t ∈ pos, s.hit t b (s.rows 1)) → False

namespace Fence
variable {δ : Check}

def N (F : Fence s δ) (b : X) (x z : ℕ → X) := ∀ t ∈ F.neg, s.fail δ t b x z
def G (F : Fence s δ) (b : X) (y : ℕ → X) := ∀ t ∈ F.pos, s.hit t b y

theorem test_N (F : Fence s δ) (hs : s.Ready) (f g : ℕ → I) :
    Test R s.A (fun b a => F.N b (a ∘ f) (a ∘ g)) := by
  refine (Over.list (S := fun (a : Unit ⊕ I → X) t => s.fail δ t (a (.inl ()))
    ((a ∘ Sum.inr) ∘ f) ((a ∘ Sum.inr) ∘ g)) F.neg.toList
    (fun t _ => hs.fail_test δ t f g)).congr fun a => ?_
  simp [N]

theorem test_G (F : Fence s δ) (hs : s.Ready) : Test R s.A F.G := by
  refine (Over.list (S := fun (a : Unit ⊕ ℕ → X) t => s.hit t (a (.inl ())) (a ∘ Sum.inr))
    F.pos.toList (fun t _ => hs.hit_test t)).congr fun a => ?_
  simp [G]

theorem exists_of_maximal (sat : Full R) (hs : s.Maximal) (δ : Check) :
    Nonempty (Fence s δ) := by
  let P (t : Outside δ) (b : X) := s.fail δ t b (s.rows 0) (s.rows 2)
  let Q (t : Trial) (b : X) := s.hit t b (s.rows 1)
  have hp (t : Outside δ) : Unary R Set.univ (P t) :=
    (hs.1.fail_test δ t Sum.inl Sum.inr).unary (Sum.elim (s.rows 0) (s.rows 2))
  have hq (t : Trial) : Unary R Set.univ (Q t) := (hs.1.hit_test t).unary _
  obtain ⟨u,v,h⟩ := sat.conflict P Q hp hq (by
    intro b hn hg
    have he : s.Good b (s.rows 1) := fun p l r hl => hg ⟨(p,l,r),hl⟩
    apply Palette.no_miss sat hs he δ
    intro l r hl hr len len' hy
    apply hn ⟨(l,r),hl,hr,len,len'⟩
    apply (pass_images s δ.1 b (Function.uncurry s.rows) _
      (l := l.map (Prod.mk 0)) (r := r.map (Prod.mk 2)) ?_ ?_).mp hy
    · rw [List.map_map,List.map_map]
      rfl
    · rw [List.map_map,List.map_map]
      rfl)
  classical
  let t : Outside δ := ⟨(List.range δ.2.1,List.range δ.2.2),
    List.pairwise_lt_range,List.pairwise_lt_range,List.length_range,List.length_range⟩
  exact ⟨insert t u,v,Finset.insert_nonempty _ _,
    fun b hu => h b (fun i hi => hu _ (Finset.mem_insert_of_mem hi))⟩

end Fence
end
end SimplicityViaCuts
