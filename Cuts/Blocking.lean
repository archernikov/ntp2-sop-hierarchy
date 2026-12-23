module
public import Cuts.TreeRows
public import Cuts.Fork

/-!
At a stopping stage, two walks from the same node are incompatible
modulo the accumulated parameters. Padding to equal lengths and
grouping adjacent steps give one fixed conjunction and an idempotent
transition satisfying the hypotheses of the fork argument.
-/
open Filter
namespace SimplicityViaCuts.Tree
@[expose] public section
variable {X Y : Type} {R : X → Y → Prop} {a : Node → Y} {D : Motion}
  {n k m w : ℕ} {V : Ultrafilter (Base Y)}

theorem walk_pad {S : Type} {K : S → Ultrafilter S} {s : S} {P : List S → Prop}
    (up : ∀ a b, P a → P (a ++ b)) (h : ∀ᶠ p in (walk K m s).toFilter, P p.1)
    (le : m ≤ n) : ∀ᶠ p in (walk K n s).toFilter, P p.1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  exact walk_add.mpr (h.mono fun p hp => Eventually.of_forall fun q => up _ _ hp)

set_option maxHeartbeats 800000 in
/-- Failure to extend by one more auxiliary branch. -/
theorem split_of_stop (h : ¬ Live D a R (adjoin D a m V)) :
    ∃ d, ∀ᶠ b in V.toFilter, ∀ᶠ p in (walk D.K (d+1) b.2).toFilter,
      ∀ᶠ q in (walk D.K (d+1) b.2).toFilter,
        ¬ Con R (b.1 ++ p.1.map a ++ q.1.map a) := by
  obtain ⟨l,hl⟩ := not_forall.mp h
  refine ⟨m+l,?_⟩
  rw [adjoin_iff] at hl
  refine (Ultrafilter.eventually_not.mpr hl).mono fun b hb => ?_
  have he := Ultrafilter.eventually_not.mpr hb
  have hf : ∀ᶠ p in (walk D.K (m+1) b.2).toFilter,
      ∀ᶠ q in (walk D.K (l+1) b.2).toFilter,
        ¬ Con R (b.1 ++ p.1.map a ++ q.1.map a) := by
    exact he.mono fun p hp => Ultrafilter.eventually_not.mpr
      (fun hq => hp (D.idem.skip.mpr hq))
  have hg : ∀ᶠ p in (walk D.K (m+1) b.2).toFilter,
      ∀ᶠ q in (walk D.K (m+l+1) b.2).toFilter,
        ¬ Con R (b.1 ++ p.1.map a ++ q.1.map a) := by
    refine hf.mono fun p hp =>
      walk_pad (P := fun z => ¬ Con R (b.1 ++ p.1.map a ++ z.map a)) ?_ hp (by omega)
    rintro u v h ⟨x,hx⟩
    rw [List.map_append,← List.append_assoc] at hx
    exact h ⟨x,fun y hy => hx y (List.mem_append_left _ hy)⟩
  refine walk_pad (n := m+l+1) (m := m+1) (K := D.K) (s := b.2) (P := fun z => ∀ᶠ q in (walk D.K (m+l+1) b.2).toFilter,
    ¬ Con R (b.1 ++ z.map a ++ q.1.map a)) ?_ hg (by omega)
  intro u v hu
  refine hu.mono ?_
  rintro q h ⟨x,hx⟩
  rw [List.map_append,← List.append_assoc] at hx
  refine h ⟨x,fun y hy => hx y ?_⟩
  rcases List.mem_append.mp hy with hy|hy
  · exact List.mem_append_left _ (List.mem_append_left _ hy)
  · exact List.mem_append_right _ hy

abbrev Stack (Y : Type) := Base Y × List Y

def store (a : Node → Y) (b : Base Y) (p : List Node × Node) : Stack Y :=
  ((b.1,p.2),b.1 ++ p.1.map a)

noncomputable def block (D : Motion) (a : Node → Y) (d : ℕ) (s : Stack Y) :=
  (walk D.K (d+1) s.1.2).map (store a s.1)

theorem block_idem (D : Motion) (a : Node → Y) (d : ℕ) : Idem (block D a d) := by
  intro s P
  let H := fun t => ∀ᶠ q in (walk D.K (d+1) t).toFilter, P (store a s.1 q)
  exact (D.idem.last (P := H) (s := s.1.2) (n := d)).trans
    (D.idem.skip (Q := fun q => P (store a s.1 q)))

/-- The first component of the stationary distribution of blocks
keeps its original law. -/
noncomputable def station (D : Motion) (a : Node → Y) (d : ℕ)
    (V : Ultrafilter (Base Y)) : Ultrafilter (Stack Y) :=
  V.bind fun b => block D a d (b,[])

theorem station_stable (D : Motion) (a : Node → Y) (d : ℕ)
    (V : Ultrafilter (Base Y)) : Stationary (block D a d) (station D a d V) := by
  intro P
  exact eventually_congr (f := V.toFilter)
    (Eventually.of_forall fun b => block_idem D a d (b,[]) P)

theorem station_first (h : Stable D V) (a : Node → Y) (d : ℕ) {P : Base Y → Prop}
    (hP : ∀ᶠ b in V, P b) : ∀ᶠ s in (station D a d V).toFilter, P s.1 := by
  exact ev_bind.mpr ((h P |>.mpr hP).mono fun b hb =>
    ev_map.mpr (D.idem.last (P := fun t => P (b.1,t)) (n := d) |>.mpr hb))

variable [Nonempty Y] {d : ℕ}

noncomputable def label (w d : ℕ) (s : Stack Y) := pack (w + (d+1)) s.2

theorem label_ok {p : List Node × Node} {b : Base Y}
    (hw : b.1.length = w) (hd : p.1.length = d+1) (x : X) :
    Bunch R (w + (d+1)) x (label w d (store a b p)) ↔
      ∀ y ∈ b.1 ++ p.1.map a, R x y :=
  pack_iff (b := b.1 ++ p.1.map a) (d := w + (d+1))
    (by simp only [List.length_append,List.length_map,hw,hd]) (R x)

theorem group_live {s : Stack Y} (hw : s.1.1.length = w) (P : X → Prop)
    (h : ∀ᶠ p in (walk D.K ((d+1)*n) s.1.2).toFilter,
      ∃ x, P x ∧ ∀ y ∈ s.1.1 ++ p.1.map a, R x y) :
    ∀ᶠ p in (walk (block D a d) n s).toFilter, ∃ x, P x ∧
      ∀ t ∈ p.1, Bunch R (w + (d+1)) x (label w d t) := by
  induction n generalizing s P with
  | zero =>
    obtain ⟨_,x,hx,_⟩ := h.exists
    exact walk_zero.mpr ⟨x,hx,by simp⟩
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm] at h
    refine walk_succ.mpr (ev_map.mpr
      (((walk_add.mp h).and (walk_length D.K s.1.2 (d+1))).mono fun p hp => ?_))
    let t := store a s.1 p
    let Q := fun x => P x ∧ Bunch R (w+(d+1)) x (label w d t)
    have ht : ∀ᶠ q in (walk D.K ((d+1)*n) t.1.2).toFilter,
        ∃ x, Q x ∧ ∀ y ∈ t.1.1 ++ q.1.map a, R x y := by
      refine hp.1.mono ?_
      rintro q ⟨x,hx,hy⟩
      simp only [List.map_append,← List.append_assoc] at hy
      refine ⟨x,⟨hx,(label_ok hw hp.2 x).mpr
        (fun y h' => hy y (List.mem_append_left _ h'))⟩,fun y h' => hy y ?_⟩
      rcases List.mem_append.mp h' with hu|hu
      · exact List.mem_append_left _ (List.mem_append_left _ hu)
      · exact List.mem_append_right _ hu
    refine (ih (s := t) hw Q ht).mono ?_
    rintro q ⟨x,⟨hx,ht⟩,hq⟩
    refine ⟨x,hx,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ht
    · exact hq _ hz

theorem fork_of_stop (s : Stage D a R k n)
    (h : ¬ Live D a R (adjoin D a m s.V)) :
    ∃ r, Nonempty (Fork (Bunch R r)) := by
  obtain ⟨d,hd⟩ := split_of_stop h
  refine ⟨s.width + (d+1),⟨Stack Y,block D a d,station D a d s.V,label s.width d,
    block_idem _ _ _,station_stable _ _ _ _,?_,?_⟩⟩
  · intro l
    refine (station_first s.stable a d (s.len.and (s.live ((d+1)*l)))).mono fun t ht => ?_
    have h' := walk_trunc (P := fun z => Con R (t.1.1 ++ z.map a))
      (fun u v hu => by
        obtain ⟨x,hx⟩ := hu
        rw [List.map_append,← List.append_assoc] at hx
        exact ⟨x,fun y hy => hx _ (List.mem_append_left _ hy)⟩)
      ht.2 (Nat.le_succ _)
    refine (group_live (D := D) (s := t) (d := d) (n := l) (a := a)
      (R := R) ht.1 (fun _ => True) ?_).mono ?_
    · exact h'.mono fun _ ⟨x,hx⟩ => ⟨x,trivial,hx⟩
    · exact fun _ ⟨x,_,hx⟩ => ⟨x,hx⟩
  · refine (station_first s.stable a d (s.len.and hd)).mono fun t ht =>
      ev_map.mpr ((ht.2.and (walk_length _ _ _)).mono fun p hp =>
        ev_map.mpr ((hp.1.and (walk_length _ _ _)).mono ?_))
    rintro q hq ⟨x,hx,hy⟩
    have h₁ := (label_ok (a := a) (R := R) ht.1 hp.2 x).mp hx
    have h₂ := (label_ok (a := a) (R := R) ht.1 hq.2 x).mp hy
    refine hq.1 ⟨x,fun y h' => ?_⟩
    rcases List.mem_append.mp h' with hu|hu
    · exact h₁ y hu
    · exact h₂ y (List.mem_append_right _ hu)

end
end SimplicityViaCuts.Tree
