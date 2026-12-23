module
public import Cuts.TreeWalk
public import Cuts.Arrays
public import Mathlib.Data.Fintype.Pi

/-!
A state consists of a finite list of accumulated parameters and a
current node. An extension samples an auxiliary branch, stores its
parameters, then makes an independent move in the original tree.

A rectangle is retained at a common node for all choices of columns.
This uniformity permits one more row to be added at each extension.
-/

open Filter
namespace SimplicityViaCuts.Tree
@[expose] public section
variable {X Y : Type} {R : X → Y → Prop} {a : Node → Y} {D : Motion}
  {n k m : ℕ}

abbrev Base (Y : Type) := List Y × Node

def Con (R : X → Y → Prop) (b : List Y) : Prop :=
  ∃ x, ∀ y ∈ b, R x y

def Live (D : Motion) (a : Node → Y) (R : X → Y → Prop)
    (V : Ultrafilter (Base Y)) : Prop :=
  ∀ n : ℕ, ∀ᶠ b in V.toFilter, ∀ᶠ p in (walk D.K (n+1) b.2).toFilter,
    Con R (b.1 ++ p.1.map a)

def Stable (D : Motion) (V : Ultrafilter (Base Y)) : Prop :=
  ∀ P : Base Y → Prop, (∀ᶠ b in V.toFilter, ∀ᶠ t in D.K b.2, P (b.1,t)) ↔
    ∀ᶠ b in V, P b

def Room (R : X → Y → Prop) (k n : ℕ) (V : Ultrafilter (Base Y)) : Prop :=
  ∀ (w : ℕ) (P : Base Y → Prop), (∀ᶠ b in V, P b) →
    ∃ (d : Fin n → ℕ → Y) (s : Node),
      (∀ i, Inconsistent R k (d i)) ∧
      ∀ f : Fin n → Fin w, ∃ b : List Y, P (b,s) ∧ ∀ i, d i (f i) ∈ b

structure Stage (D : Motion) (a : Node → Y) (R : X → Y → Prop) (k n : ℕ) where
  V : Ultrafilter (Base Y)
  width : ℕ
  len : ∀ᶠ b in V.toFilter, b.1.length = width
  stable : Stable D V
  live : Live D a R V
  room : Room R k n V

theorem start (D : Motion) (hb : Branches R a) (k : ℕ) :
    Nonempty (Stage D a R k 0) := by
  let V : Ultrafilter (Base Y) := (D.K []).map fun s => ([],s)
  refine ⟨V,0,ev_map.mpr (Eventually.of_forall ?_),?_,?_,?_⟩
  · intro b
    rfl
  · intro P
    exact D.idem [] (fun t => P ([],t))
  · intro n
    apply ev_map.mpr
    refine Eventually.of_forall fun s => (D.above (n+1) s).mono ?_
    intro p hp
    obtain ⟨x,hx⟩ := hb p.2
    refine ⟨x,fun y hy => ?_⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (show y ∈ p.1.map a from hy)
    exact hx _ (hp.2 _ ht)
  · intro w P hP
    obtain ⟨b,hb⟩ := hP.exists
    exact ⟨Fin.elim0,b.2,fun i => i.elim0,fun _ => ⟨b.1,hb,fun i => i.elim0⟩⟩

noncomputable def adjoin (D : Motion) (a : Node → Y) (m : ℕ)
    (V : Ultrafilter (Base Y)) : Ultrafilter (Base Y) :=
  V.bind fun b => (walk D.K (m+1) b.2).bind fun p =>
    (D.K b.2).map fun t => (b.1 ++ p.1.map a,t)

variable {V : Ultrafilter (Base Y)}

theorem adjoin_iff {P : Base Y → Prop} :
    (∀ᶠ b in adjoin D a m V, P b) ↔
    ∀ᶠ b in V.toFilter, ∀ᶠ p in (walk D.K (m+1) b.2).toFilter,
      ∀ᶠ t in D.K b.2, P (b.1 ++ p.1.map a,t) := Iff.rfl

theorem adjoin_stable : Stable D (adjoin D a m V) := by
  intro P
  rw [adjoin_iff,adjoin_iff]
  exact eventually_congr (Eventually.of_forall fun b =>
    eventually_congr (Eventually.of_forall fun p =>
      D.idem b.2 (fun t => P (b.1 ++ p.1.map a,t))))

theorem many_indices {P : ℕ → Prop} (h : ∀ᶠ i in (hyperfilter ℕ).toFilter, P i) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, P (f j) := by
  have e (i : ℕ) := ((cofinitely i).and h).exists
  choose g hg using e
  let f : ℕ → ℕ := Nat.rec (g 0) fun _ z => g z
  refine ⟨f,strictMono_nat_of_lt_succ (fun i => (hg (f i)).1),?_⟩
  rintro (_|i)
  · exact (hg 0).2
  · exact (hg (f i)).2

/-- Repeating the last letter produces a row of siblings. The finite
number of old transversals lets us use the very same siblings for each. -/
theorem Room.grow
    (hi : ∀ s, Inconsistent R k (fun i => a (s ++ [i])))
    (h : Room R k n V) (D : Motion) (m : ℕ) :
    Room R k (n+1) (adjoin D a m V) := by
  intro w P hP
  obtain ⟨d,s,hd,hf⟩ := h w _ (adjoin_iff.mp hP)
  choose b hb hmem using hf
  let F (t : Node) (p : List Node × Node) (u : Node) :=
    ∀ f : Fin n → Fin w, P (b f ++ a t :: p.1.map a,u)
  have large : ∀ᶠ t in (D.K s).toFilter, ∀ᶠ p in (walk D.K m t).toFilter,
      ∀ᶠ u in D.K s, F t p u := by
    have E (f : Fin n → Fin w) := walk_succ.mp (hb f)
    simp only [F,eventually_all]
    exact E
  obtain ⟨v,_,hv⟩ := D.children s _ large
  obtain ⟨j,hj,hj'⟩ := many_indices hv
  let t := fun l => v ++ [j l]
  choose p hp using fun l : Fin w => (hj' l.val).exists
  obtain ⟨u,hu⟩ := (eventually_all.mpr hp).exists
  let row := fun l => a (t l)
  have hr : Inconsistent R k row := fun f hmono => hi v (j ∘ f) (hj.comp hmono)
  refine ⟨Fin.cons row d,u,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hr
    | succ i => exact hd i
  · intro f
    let g : Fin n → Fin w := fun i => f i.succ
    refine ⟨b g ++ row (f 0) :: (p (f 0)).1.map a,hu (f 0) g,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact List.mem_append_right _ List.mem_cons_self
    | succ i => exact List.mem_append_left _ (hmem g i)

theorem Stage.grow (s : Stage D a R k n)
    (hi : ∀ t, Inconsistent R k (fun i => a (t ++ [i])))
    (h : Live D a R (adjoin D a m s.V)) : Nonempty (Stage D a R k (n+1)) := by
  refine ⟨adjoin D a m s.V,s.width + (m+1),?_,adjoin_stable,h,s.room.grow hi D m⟩
  refine adjoin_iff.mpr (s.len.mono fun b hb =>
    (walk_length D.K b.2 (m+1)).mono fun p hp => Eventually.of_forall fun _ => ?_)
  simp only [List.length_append,List.length_map,hb,hp]

theorem Stage.square [Nonempty Y] (s : Stage D a R k n) : Grid R k n := by
  classical
  have hl : ∀ᶠ b in s.V.toFilter, Con R b.1 := (s.live 0).mono fun b hb => by
    obtain ⟨p,x,hp⟩ := hb.exists
    exact ⟨x,fun y hy => hp y (List.mem_append_left _ hy)⟩
  obtain ⟨d,_,hd,hf⟩ := s.room n _ hl
  let e (i j : ℕ) := if h : i < n then d ⟨i,h⟩ j else Classical.arbitrary Y
  refine ⟨e,?_,?_⟩
  · intro i hi f hmono _
    simpa only [e,dite_eq_left hi] using hd ⟨i,hi⟩ f hmono
  · intro f h
    let g : Fin n → Fin n := fun i => ⟨f i,h i i.isLt⟩
    obtain ⟨b,⟨x,hx⟩,hb⟩ := hf g
    exact ⟨x,fun i hi => by simpa only [e,dite_eq_left hi] using hx _ (hb ⟨i,hi⟩)⟩

/-- Failure of a finite grid stops the iteration. -/
theorem stopping [Nonempty Y] (hb : Branches R a)
    (hi : ∀ t, Inconsistent R k (fun i => a (t ++ [i])))
    (h : ¬ Grid R k n) (D : Motion) :
    ∃ (l : ℕ) (s : Stage D a R k l) (m : ℕ), ¬ Live D a R (adjoin D a m s.V) := by
  by_contra hn
  have ex : ∀ l, Nonempty (Stage D a R k l) := by
    intro l
    induction l with
    | zero => exact start D hb k
    | succ l ih =>
      obtain ⟨s⟩ := ih
      exact s.grow (m := 0) hi (Classical.byContradiction fun he => hn ⟨l,s,0,he⟩)
  exact h (Classical.choice (ex n)).square

end
end SimplicityViaCuts.Tree
