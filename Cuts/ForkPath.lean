module
public import Cuts.Fork

/-!
A finite fork argument. Its last dichotomy follows the two formulas
in Chernikov, *SOP₂ = SOP₃*, Theorem 3.2. The conditional ultrafilter
calculation replaces the use of indiscernible trees.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section
variable {X Y : Type} {R : X → Y → Prop}

namespace Fork
variable (F : Fork R)

/-- The cut is witnessed by v. All the earlier realizations satisfy v,
and v is incompatible with all the later instances. -/
def Gap (R : X → Y → Prop) (C : List X) (D : List Y) : Prop :=
  ∃ v, (∀ c ∈ C, R c v) ∧ ∀ y ∈ D, Apart R y v

def Bad (s : F.S) (C : List X) (N : ℕ) : Prop :=
  ∀ᶠ p in (walk F.K N s).toFilter, ¬ Gap R C (p.1.map F.a)

def Rich (s : F.S) (p : List Y) (n : ℕ) : Prop :=
  ∀ᶠ q in (walk F.K n s).toFilter,
    ∃ x, (∀ y ∈ p, R x y) ∧ ∀ u ∈ q.1, R x (F.a u)

def First (R : X → Y → Prop) (e f : Y × Y × X) :=
  Apart R f.2.1 e.1 ∧ R e.2.2 f.1 ∧ R f.2.2 e.2.1

def Thread (p : List Y) (C : List X) (l : List F.S) : Prop :=
  ∃ v : List (Y × Y × X), v.map (fun t => t.2.1) = l.map F.a ∧
    v.Pairwise (First R) ∧
    ∀ t ∈ v, (∀ y ∈ p, R t.2.2 y) ∧ (∀ c ∈ C, R c t.1)

variable {F} {s : F.S} {p : List Y} {C : List X} {m n N : ℕ}

theorem Bad.advance (h : F.Bad s C (N+1)) :
    ∀ᶠ t in (F.K s).toFilter, F.Bad t C (N+1) :=
  F.idem.skip.mpr h

theorem good_cut (h : ¬ F.Bad s C N) (le : n ≤ N) :
    ∀ᶠ q in (walk F.K n s).toFilter, Gap R C (q.1.map F.a) := by
  have hh : ∀ᶠ q in (walk F.K N s).toFilter, Gap R C (q.1.map F.a) :=
    Classical.byContradiction fun he => h (Ultrafilter.eventually_not.mpr he)
  refine walk_trunc (P := fun z => Gap R C (z.map F.a)) ?_ hh le
  rintro u v ⟨x,hx,hy⟩
  rw [List.map_append] at hy
  exact ⟨x,hx,fun y h' => hy y (List.mem_append_left _ h')⟩

theorem Rich.advance (h : F.Rich s p (n+1)) :
    ∀ᶠ t in (F.K s).toFilter, F.Rich t (F.a t :: p) n := by
  refine (walk_succ.mp h).mono fun t ht => ht.mono ?_
  rintro q ⟨x,hx,hy⟩
  refine ⟨x,fun y he => ?_,fun u hu => hy u (List.mem_cons_of_mem _ hu)⟩
  rcases List.mem_cons.mp he with rfl|he
  · exact hy t List.mem_cons_self
  · exact hx _ he

theorem Rich.realize (h : F.Rich s p n) : ∃ x, ∀ y ∈ p, R x y := by
  obtain ⟨_,x,hx,_⟩ := h.exists
  exact ⟨x,hx⟩

theorem Rich.drop {y : Y} (h : F.Rich s (y :: p) n) (le : m ≤ n) :
    F.Rich s p m := by
  refine walk_trunc (P := fun z => ∃ x, (∀ y ∈ p, R x y) ∧
    ∀ u ∈ z, R x (F.a u)) ?_ ?_ le
  · rintro l r ⟨x,hx,hy⟩
    exact ⟨x,hx,fun u hu => hy _ (List.mem_append_left _ hu)⟩
  · exact h.mono fun q ⟨x,hx,hy⟩ =>
      ⟨x,fun z hz => hx _ (List.mem_cons_of_mem _ hz),hy⟩

theorem Thread.prepend {t : F.S} {l : List F.S} {c : X}
    (hc : ∀ y ∈ F.a t :: p, R c y)
    (h : F.Thread (F.a t :: p) (c :: C) l)
    (g : Gap R (c :: C) (l.map F.a)) :
    F.Thread p C (t :: l) := by
  obtain ⟨v,hv,hpw,hall⟩ := h
  obtain ⟨z,hz,hi⟩ := g
  refine ⟨(z,F.a t,c) :: v,by simp only [List.map_cons,hv],
    List.pairwise_cons.mpr ⟨?_,hpw⟩,?_⟩
  · intro e he
    have hm : e.2.1 ∈ l.map F.a := hv ▸ List.mem_map_of_mem (f := fun t => t.2.1) he
    exact ⟨hi _ hm,(hall e he).2 _ List.mem_cons_self,(hall e he).1 _ List.mem_cons_self⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨fun y hy => hc _ (List.mem_cons_of_mem _ hy),
        fun x hx => hz _ (List.mem_cons_of_mem _ hx)⟩
    · exact ⟨fun y hy => (hall e he).1 _ (List.mem_cons_of_mem _ hy),
        fun x hx => (hall e he).2 _ (List.mem_cons_of_mem _ hx)⟩

/-- We can keep cutting after each of n new points, or a finite
collection of at most n realizations obstructs a later cut. Q retains
any additional conditions on the state that persist along the walk. -/
theorem alternative (Q : F.S → Prop)
    (move : ∀ s, Q s → ∀ᶠ t in (F.K s).toFilter, Q t)
    (hs : Q s) (hr : F.Rich s p (m+n)) (le : n ≤ N) (C : List X) :
    (∃ (t : F.S) (L : List X), Q t ∧ F.Rich t p m ∧
       L ≠ [] ∧ L.length ≤ n ∧ (∀ c ∈ L, ∀ y ∈ p, R c y) ∧ F.Bad t (L ++ C) N) ∨
    (∀ᶠ q in (walk F.K n s).toFilter, F.Thread p C q.1) := by
  induction n generalizing s p C with
  | zero => exact Or.inr (walk_zero.mpr ⟨[],rfl,by simp,by simp⟩)
  | succ n ih =>
    apply or_iff_not_imp_left.mpr
    intro no
    rw [Nat.add_succ] at hr
    refine walk_succ.mpr ((hr.advance.and (move s hs)).mono fun t ht => ?_)
    obtain ⟨c,hc⟩ := ht.1.realize
    have hg : ¬ F.Bad t (c :: C) N := by
      intro bad
      exact no ⟨t,[c],ht.2,ht.1.drop (Nat.le_add_right _ _),by simp,by simp,
        by simpa using (fun y hy => hc y (List.mem_cons_of_mem _ hy) :
          ∀ y ∈ p, R c y),bad⟩
    rcases ih ht.2 ht.1 (by omega) (c :: C) with ⟨u,L,hu,hp,_,hL,hc',hb⟩|thread
    · refine (no ⟨u,L ++ [c],hu,hp.drop le_rfl,by simp,by simp [hL],?_,?_⟩).elim
      · intro x hx y hy
        rcases List.mem_append.mp hx with he|he
        · exact hc' x he y (List.mem_cons_of_mem _ hy)
        · have : x = c := List.mem_singleton.mp he
          exact this.symm ▸ hc y (List.mem_cons_of_mem _ hy)
      · simpa only [List.append_assoc,List.singleton_append] using hb
    · exact (thread.and (good_cut hg (by omega : n ≤ N))).mono fun _ h =>
        h.1.prepend hc h.2

end Fork
end
end SimplicityViaCuts
