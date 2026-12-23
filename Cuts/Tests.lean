module
public import Cuts.Maximal

/-!
The tests used in the collapse. Here the extra type is the single
formula R(b,x). The choice p records a finite transversal of the
maximal family. Empty lists and the empty transversal are allowed.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section

variable {X I J : Type} {R : X → X → Prop} {s : Data R}

abbrev Check := Pick × ℕ × ℕ

def basicCheck : Check := (emptyPick,0,1)

def Data.Pass (s : Data R) (p : Pick) (b : X)
    (a : I → X) (l r : List I) :=
  ∃ x, Select R s.H p x ∧ R b x ∧ Cut R a l r x

theorem Data.Ready.pass_test (h : s.Ready) (p : Pick) (l r : List I) :
    Test R s.A (fun b v => s.Pass p b v l r) := by
  unfold Test Data.Pass
  apply Over.ex
  refine ((h.unary p).atCoord (Sum.inr ())).and
    ((Over.atom R (Coord.var _ (Sum.inl (Sum.inl ()))) (Coord.var _ (Sum.inr ()))).and ?_)
  exact cut_def R l r (fun i => Coord.var _ (Sum.inl (Sum.inr i))) (Coord.var _ (Sum.inr ()))

theorem pass_map (s : Data R) (p : Pick) (b : X) (a : J → X) (f : I → J)
    (l r : List I) :
    s.Pass p b a (l.map f) (r.map f) ↔ s.Pass p b (a ∘ f) l r :=
  exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => cut_map _ _ _ _ _ _

theorem pass_images (s : Data R) (p : Pick) (b : X) (a : I → X) (e : J → X)
    {l r : List I} {u v : List J} (hl : l.map a = u.map e) (hr : r.map a = v.map e) :
    s.Pass p b a l r ↔ s.Pass p b e u v := by
  have h₁ := pass_map s p b id a l r
  have h₂ := pass_map s p b id e u v
  rw [hl,hr] at h₁
  exact h₁.symm.trans h₂

/-- All positions passing all tests of the given set. -/
def Data.Good [LT I] (s : Data R) (b : X) (a : I → X) :=
  ∀ (p : Pick) (l r : List I), Inc (l ++ r) → s.Pass p b a l r

/-- Uniform failure of a test between two infinite outside blocks. -/
def Data.Miss (s : Data R) (δ : Check) (b : X) (a : ℕ → ℕ → X) :=
  ∀ l r : List ℕ, Inc l → Inc r → l.length = δ.2.1 → r.length = δ.2.2 →
    ¬ s.Pass δ.1 b (Function.uncurry a) (l.map (Prod.mk 0)) (r.map (Prod.mk 2))

/-- Each color labels a successive ω-block in the original sequence. -/
noncomputable def Data.rows (s : Data R) (i j : ℕ) := s.c (slot i j)

namespace Palette

abbrev Index := ℕ ×ₗ ℚ
instance countIndex : Countable Index := count_lex

noncomputable def colorMap (s : Data R) (k : Index → ℕ) (t : Index → ℕ) (i : Index) :=
  s.rows (k i) (t i)

noncomputable def vertex (s : Data R) (i : Index) := s.c (place Index i)

def Coloring (s : Data R) (b : X) (k : Index → ℕ) (b' : X) :=
  ∀ p l r, s.Pass p b' (vertex s) l r ↔
    ∀ᶠ t in (EM.draw Index).toFilter, s.Pass p b (colorMap s k t) l r

theorem colors (sat : Full R) (h : s.Ready) (b : X)
    {k : Index → ℕ} (hk : Monotone k) : ∃ b', Coloring s b k b' := by
  have : Countable s.A := s.count
  let f (t : Index → ℕ) (i : Index) := slot (k i) (t i)
  have lt (i j : Index) (hij : i < j) :
      ∀ᶠ t in (EM.draw Index).toFilter, f t i < f t j := by
    rcases (hk hij.le).eq_or_lt with he|he
    · exact (EM.increasing hij).mono fun _ h' => slot_lt.mpr (.inr ⟨he,h'⟩)
    · exact Eventually.of_forall fun _ => slot_early he
  have he (i j : Index) : ∀ᶠ t in (EM.draw Index).toFilter,
      place Index i < place Index j ↔ f t i < f t j := by
    rw [OrderEmbedding.lt_iff_lt]
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact (lt i j hij).mono fun _ h' => iff_of_true hij h'
    · exact Eventually.of_forall fun _ => by simp
    · exact (lt j i hij).mono fun _ h' => iff_of_false hij.not_gt h'.not_gt
  obtain ⟨b',hb⟩ := Ind.move s.ind sat (EM.draw Index) (place Index) f he b
  exact ⟨b',fun p l r => hb _ (h.pass_test p l r)⟩

theorem transfer {b x y : X} {k k' : Index → ℕ} {l r u v : List Index}
    (h : Coloring s b k x) (h' : Coloring s b k' y)
    (hl : Inc (l ++ r)) (hu : Inc (u ++ v))
    (he : l.map k = u.map k') (hf : r.map k = v.map k') (p : Pick) :
    s.Pass p x (vertex s) l r ↔ s.Pass p y (vertex s) u v := by
  rw [h,h']
  let P := fun w : List (ℕ × ℕ) =>
    s.Pass p b (Function.uncurry s.rows) (w.take l.length) (w.drop l.length)
  have hc := ev_colored (p := k) (q := k') hl hu
    (by simp only [List.map_append,he,hf]) P
  have len : l.length = u.length := by simpa using congrArg List.length he
  have split (a z : List Index) (t : Index → ℕ) (e : l.length = a.length)
      (m : Index → ℕ) :
      P ((a ++ z).map (fun i => (m i,t i))) ↔
        s.Pass p b (colorMap s m t) a z := by
    let g := fun i => (m i,t i)
    have he : l.length = (a.map g).length := by simpa using e
    unfold P
    rw [List.map_append,he,List.take_left,List.drop_left]
    exact pass_map _ _ _ _ _ _ _
  exact (eventually_congr (Eventually.of_forall fun t => (split l r t rfl k).symm)).trans
    (hc.trans (eventually_congr (Eventually.of_forall fun t => split u v t len k')))

end Palette
end
end SimplicityViaCuts
