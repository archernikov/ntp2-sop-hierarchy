module
public import Cuts.Construction

/-!
A limit of the finite stages, and the TP₂ contradiction for a job that
could still be carried out at the limit.
-/
open Filter FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {X : Type} {R : X → X → Prop} {n : ℕ} {s t : Data R}

def Data.Ready (s : Data R) := ∀ n, s.Valid n

theorem Data.Ready.unary (h : s.Ready) (p : Pick) :
    Unary R s.A (Select R s.H p) :=
  select_unary R (fun i => (h p.1).1 _ i.isLt _)

theorem Data.Ready.fills (h : s.Ready) (p : Pick) :
    Fills R s.c (Select R s.H p) := (h p.1).2 p le_rfl

theorem Data.Extends.select (h : s.Extends t n) {p : Pick} (hp : p.1 ≤ n) :
    Select R s.H p = Select R t.H p :=
  select_eq (fun i hi => h.2.2 i (lt_of_lt_of_le hi hp))

/-- Every finite parameter set and every finite choice of rows have
already appeared at some stage. -/
theorem limit_data (sat : Full R) (s : ℕ → Data R) (hs : ∀ n, (s n).Valid n)
    (he : ∀ n m, n ≤ m → (s n).Extends (s m) n) :
    ∃ t : Data R, t.Ready ∧ ∀ n, (s n).Extends t n := by
  let A := ⋃ n, (s n).A
  have ha : A.Countable := Set.countable_iUnion fun n => (s n).count
  have : Countable A := ha
  have sub (n) : (s n).A ⊆ A := Set.subset_iUnion (fun i => (s i).A) n
  obtain ⟨c,hc⟩ := sat.limit A (fun n => (s n).c)
  have hsame (n) : Same R (s n).A (s n).c c := by
    intro P hp
    constructor
    · intro h
      exact hc _ (hp.mono (sub n)) ((eventually_ge_atTop n).mono fun m hm =>
        ((he n m hm).2.1 _ hp).mp h)
    · intro h
      by_contra hn
      exact hc _ (hp.not.mono (sub n)) ((eventually_ge_atTop n).mono fun m hm =>
        fun H => hn (((he n m hm).2.1 _ hp).mpr H)) h
  have hind : Ind R A c := by
    intro ι f g hg P hp
    obtain ⟨B,hB,hs',hp'⟩ := hp.finite
    have ev : ∀ᶠ n in atTop, ∀ x ∈ B, x ∈ (s n).A := by
      refine hB.eventually_all.mpr fun x hx => ?_
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hs' hx)
      exact (eventually_ge_atTop n).mono fun m hm => (he n m hm).1 hn
    obtain ⟨n,hn⟩ := ev.exists
    exact (Ind.replace (s n).ind (hsame n)) f g hg _ (hp'.mono (fun {_} h => hn _ h))
  let t : Data R := ⟨A,ha,c,hind,chain_same (s 0).chain (hsame 0),fun i => (s (i+1)).H i⟩
  have ext (n) : (s n).Extends t n :=
    ⟨sub n,hsame n,fun i hi => ((he (i+1) n hi).2.2 i (Nat.lt_succ_self i)).symm⟩
  refine ⟨t,fun n => ⟨?_,?_⟩,ext⟩
  · intro i hi j
    rw [← (ext n).2.2 _ hi]
    exact ((hs n).1 i hi j).trans (sub _)
  · intro p hp
    rw [← (ext n).select hp]
    exact ((hs n).2 p hp).move (hsame n)
      (select_unary _ (fun i => (hs n).1 _ (lt_of_lt_of_le i.isLt hp) _))

def Data.Attempt (s : Data R) (j : Job) :=
  ∃ (u : ℕ → Box X) (d : ℚ → X), RowSpec R s.H j u ∧ Same R s.A s.c d ∧
    ∀ p k, Fills R d (fun x => Select R s.H p x ∧ Box.sat R (u k) x)

def Data.Maximal (s : Data R) := s.Ready ∧ ∀ j, ¬ s.Attempt j

theorem old_attempt (h : s.Extends t n) {j : Job} (hj : j.1.1 ≤ n)
    (ha : t.Attempt j) : s.Possible n j := by
  obtain ⟨u,d,⟨hu,hi⟩,he,hf⟩ := ha
  refine ⟨hj,u,d,⟨hu,?_⟩,h.2.1.trans (he.mono h.1),?_⟩
  · rw [h.select hj]
    exact hi
  · intro p hp k
    rw [h.select hp]
    exact hf p k

/-- All scheduled rows can be used simultaneously, since their indices
are distinct and lie beyond the fixed initial choice. -/
theorem transversals {s : Data R} (h : s.Ready) (p : Pick)
    {v : ℕ → ℕ} (hv : StrictMono v) (hp : ∀ i, p.1 ≤ v i) (f : ℕ → ℕ) (n : ℕ) :
    ∃ x, Select R s.H p x ∧ ∀ i < n, Box.sat R (s.H (v i) (f i)) x := by
  classical
  let g (i : ℕ) := if h : i < p.1 then p.2 ⟨i,h⟩ else 0
  let a := Function.extend v f g
  let q : Pick := ⟨v n,fun i => a i⟩
  obtain ⟨x,hx⟩ := (h.fills q).nonempty
  refine ⟨x,fun i => ?_,fun i hi => ?_⟩
  · have hq : i.val < q.1 := lt_of_lt_of_le i.isLt (hp n)
    have hg : a i = p.2 i := by
      have hn : ¬ ∃ j, v j = i := by
        rintro ⟨j,hj⟩
        exact i.isLt.not_ge (hj ▸ hp j)
      rw [show a i = g i from Function.extend_apply' f g _ hn]
      simp only [g,dite_eq_left i.isLt]
    rw [← hg]
    exact hx ⟨i,hq⟩
  · have hg : a (v i) = f i := hv.injective.extend_apply _ _ _
    rw [← hg]
    exact hx ⟨v i,hv hi⟩

/-- The only obstruction to maximality is a 2-inconsistent array
whose entries are conjunctions of incidences. -/
def BoxGrid (R : X → X → Prop) :=
  ∃ (t : Data R) (p : Pick) (box : ℕ × ℕ → Box X) (l r : ℕ),
    t.Ready ∧ (∀ i, (box i).left.length = l ∧ (box i).right.length = r) ∧
      ∀ n, Grid (fun x i => Select R t.H p x ∧ Box.sat R (box i) x) 2 n

theorem maximal_or_grid {E : X → X → Prop} (sat : Full E)
    (c : ℚ → X) (hi : Ind E ∅ c) (hc : Chain E c) :
    (∃ t : Data E, t.Maximal) ∨ BoxGrid E := by
  have : Nonempty Job := ⟨emptyPick,0,0⟩
  obtain ⟨job,hjob⟩ := schedule Job
  obtain ⟨s,hs,he,hr⟩ := stages sat c hi hc job
  obtain ⟨t,ht,ext⟩ := limit_data sat s hs he
  by_cases hm : ∀ j, ¬ t.Attempt j
  · exact .inl ⟨t,ht,hm⟩
  right
  push Not at hm
  obtain ⟨j,ha⟩ := hm
  obtain ⟨v,hv,hj⟩ := hjob j j.1.1
  have spec (i) : RowSpec E t.H j (t.H (v i)) := by
    have hstep := hr (v i)
    rw [(hj i).2] at hstep
    obtain ⟨hu,hinc⟩ := hstep (old_attempt (ext _) (hj i).1 ha)
    rw [← (ext (v i+1)).2.2 (v i) (Nat.lt_succ_self _)]
    refine ⟨hu,?_⟩
    rw [← (ext (v i)).select (hj i).1]
    exact hinc
  let box (p : ℕ × ℕ) := t.H (v p.1) p.2
  refine ⟨t,j.1,box,j.2.1,j.2.2,ht,fun p => (spec p.1).1 p.2,?_⟩
  intro n
  refine Grid.ofPairs n (fun i k => (i,k)) ?_ ?_
  · exact fun i _ u w huw x ha hb => (spec i).2 _ _ huw x ha.1 ha.2 hb.2
  · intro f
    obtain ⟨x,hx,hx'⟩ := transversals ht j.1 hv (fun i => (hj i).1) f n
    exact ⟨x,fun i hi => ⟨hx,hx' i hi⟩⟩

theorem maximal_family {L : Language.{0,0}} {M α : Type} [L.Structure M] [Nonempty M]
    [Finite α] {T : L.Theory} [M ⊨ T] {E : (α → M) → (α → M) → Prop}
    (hE : Fam L E) (nt : ¬ TP₂ T) (sat : Full E)
    (c : ℚ → α → M) (hi : Ind E ∅ c) (hc : Chain E c) :
    ∃ t : Data E, t.Maximal := by
  rcases maximal_or_grid sat c hi hc with h|⟨t,p,box,l,r,ht,hlen,hg⟩
  · exact h
  have hu : Uniform L (fun x i => Select E t.H p x ∧ Box.sat E (box i) x) :=
    ((ht.unary p).uniform hE (ℕ × ℕ)).and (Box.uniform hE hlen)
  exact (nt (hu.tp₂ le_rfl hg)).elim

end
end SimplicityViaCuts
