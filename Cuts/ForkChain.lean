module
public import Cuts.ForkPath

/-!
When the first pattern has bounded length, store each failed cut
and its incompatible list. Each new list must witness every old
failure. There are only finitely many at a given stage.
-/
open Filter
namespace SimplicityViaCuts.Fork
@[expose] public section
variable {X Y : Type} {R : X → Y → Prop}

abbrev Record (X Y : Type) := Y × List X × List Y

def Second (R : X → Y → Prop) (e f : Record X Y) : Prop :=
  (∀ c ∈ f.2.1, R c e.1) ∧ (∀ y ∈ e.2.2, Apart R y f.1) ∧ ¬ Gap R e.2.1 f.2.2

def Long (R : X → Y → Prop) (N n : ℕ) : Prop :=
  ∃ l : List (Record X Y), l.length = n ∧ l.Pairwise (Second R) ∧
    ∀ e ∈ l, e.2.1.length = N ∧ e.2.2.length = N

def Short (R : X → Y → Prop) (n : ℕ) : Prop :=
  ∃ l : List (Y × Y × X), l.length = n ∧ l.Pairwise (First R)

variable (F : Fork R)

def Far (s : F.S) (D : List Y) : Prop :=
  ∀ y ∈ D, ∀ᶠ t in F.K s, Apart R y (F.a t)

def Split (s : F.S) : Prop :=
  ∀ᶠ u in F.K s, ∀ᶠ v in F.K s, Apart R (F.a u) (F.a v)

/-- Both the current split and all earlier failures remain available. -/
def Retain (N : ℕ) (l : List (Record X Y)) (s : F.S) : Prop :=
  F.Split s ∧ (∀ᶠ t in F.K s, F.Split t) ∧
    ∀ e ∈ l, F.Bad s e.2.1 N ∧ F.Far s e.2.2

variable {F} {s : F.S} {l : List (Record X Y)} {m n N : ℕ}

theorem Retain.advance (h : F.Retain (N+1) l s) :
    ∀ᶠ t in F.K s, F.Retain (N+1) l t := by
  refine h.2.1.and (((F.idem s F.Split).mpr h.2.1).and (ev_list l fun e he => ?_))
  obtain ⟨hb,hf⟩ := h.2.2 e he
  exact hb.advance.and (ev_list e.2.2 fun y hy => (F.idem s _).mpr (hf y hy))

theorem Retain.apart (h : F.Retain N l s) :
    ∀ᶠ t in F.K s, ∀ e ∈ l, ∀ y ∈ e.2.2, Apart R y (F.a t) :=
  ev_list l fun e he => ev_list e.2.2 fun y hy => (h.2.2 e he).2 y hy

theorem Retain.choose (h : F.Retain N l s) :
    ∃ D : List Y, D.length = N ∧ F.Far s D ∧ ∀ e ∈ l, ¬ Gap R e.2.1 D := by
  have ha := F.idem.every h.1 N
  have hb : ∀ᶠ p in (walk F.K N s).toFilter, ∀ e ∈ l, ¬ Gap R e.2.1 (p.1.map F.a) :=
    ev_list l fun e he => (h.2.2 e he).1
  obtain ⟨p,⟨hp,he⟩,hn⟩ := ((ha.and hb).and (walk_length F.K s N)).exists
  refine ⟨p.1.map F.a,by simp [hn],?_,he⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
  exact hp u hu

theorem failure (no : ¬ Short R (N+1))
    (h : F.Retain (N+1) l s) {p : List Y} (hr : F.Rich s p (m+(N+1))) :
    ∃ (t : F.S) (C : List X), F.Retain (N+1) l t ∧ F.Rich t p m ∧
       C.length = N+1 ∧ (∀ c ∈ C, ∀ y ∈ p, R c y) ∧ F.Bad t C (N+1) := by
  rcases alternative (F.Retain (N+1) l) (fun _ he => he.advance) h hr le_rfl []
    with ⟨t,C,ht,hr',hne,hlen,hC,hb⟩|h'
  · obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil C hne
    let D := List.replicate (N+1-C.length) c
    refine ⟨t,C ++ D,ht,hr',by simp only [D,List.length_append,List.length_replicate]; omega,
      ?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with he|he
      · exact hC _ he
      · obtain rfl := List.eq_of_mem_replicate he
        exact hC _ hc
    · rw [List.append_nil] at hb
      refine hb.mono ?_
      rintro q hq ⟨v,hv,hy⟩
      exact hq ⟨v,fun x hx => hv x (List.mem_append_left _ hx),hy⟩
  · obtain ⟨q,⟨v,hv,hv',_⟩,hq⟩ := (h'.and (walk_length _ _ _)).exists
    exact (no ⟨v,by simpa [hq] using congrArg List.length hv,hv'⟩).elim

theorem build_long (F : Fork R) (no : ¬ Short R (N+1)) (n m : ℕ) :
    ∃ (s : F.S) (l : List (Record X Y)), F.Retain (N+1) l s ∧
      F.Rich s (l.map Prod.fst) m ∧ l.length = n ∧ l.Pairwise (Second R) ∧
      ∀ e ∈ l, e.2.1.length = N+1 ∧ e.2.2.length = N+1 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨s,⟨hs,ht⟩,hr⟩ := ((F.split.and ((F.stable F.Split).mpr F.split)).and
      (F.live m)).exists
    refine ⟨s,[],⟨hs,ht,by simp⟩,?_,rfl,by simp,by simp⟩
    exact hr.mono fun p ⟨x,hx⟩ => ⟨x,by simp,hx⟩
  | succ n ih =>
    obtain ⟨s,L,hs,hr,hl,hpw,hsize⟩ := ih (m+(N+1)+1)
    obtain ⟨u,⟨hu,ha⟩,hr'⟩ := ((hs.advance.and hs.apart).and hr.advance).exists
    obtain ⟨t,C,ht,hr'',hc,hC,hbad⟩ := failure no hu hr'
    obtain ⟨D,hd,hD,hg⟩ := ht.choose
    let e := (F.a u,C,D)
    refine ⟨t,L ++ [e],⟨ht.1,ht.2.1,?_⟩,?_,by simp [hl],?_,?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact ht.2.2 _ h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hbad,hD⟩
    · refine hr''.mono ?_
      rintro q ⟨x,hx,hq⟩
      refine ⟨x,fun y hy => hx y ?_,hq⟩
      simpa only [List.map_append,List.map_cons,List.map_nil,List.mem_append,
        List.mem_singleton,List.mem_cons,List.not_mem_nil,false_or,or_false,e,or_comm] using hy
    · refine List.pairwise_append.mpr ⟨hpw,by simp,?_⟩
      intro f hf g hgg
      obtain rfl := List.mem_singleton.mp hgg
      exact ⟨fun c hm => hC c hm _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)),
        ha _ hf,hg _ hf⟩
    · intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact hsize _ h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hc,hd⟩

theorem patterns (F : Fork R) :
    (∀ n, Short R n) ∨ ∃ N, ∀ n, Long R (N+1) n := by
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨n,hn⟩ := not_forall.mp h
  cases n with
  | zero => exact (hn ⟨[],rfl,by simp⟩).elim
  | succ n =>
    refine ⟨n,fun l => ?_⟩
    obtain ⟨_,v,_,_,hv,hpw,hs⟩ := build_long F hn l 0
    exact ⟨v,hv,hpw,hs⟩

end
end SimplicityViaCuts.Fork
