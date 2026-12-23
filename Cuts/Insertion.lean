module
public import Cuts.Layout

/-!
Choose a maximal list of exterior conditions by scheduling each
fault cofinally often. An occurrence is retained exactly when it can
be inserted. One positive block can always be split into two.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section

variable {X : Type} {R : X → X → Prop}

theorem choose_steps (P : ∀ n : ℕ, (∀ i, i < n → Prop) → Prop) :
    ∃ w : ℕ → Prop, ∀ n, w n ↔ P n (fun i _ => w i) :=
  ⟨Nat.lt_wfRel.wf.fix P,fun n => iff_of_eq (WellFounded.fix_eq _ _ n)⟩

namespace Scheme
open Layout
variable {S : Scheme R}

def Pair (d : S.Fault) (i : ℕ) (b : X) :=
  S.Plus b (S.s.block (E i)) ∧ d.val b (S.s.block (F i))

def Live (D : ℕ → S.Fault) (w : ℕ → Prop) (n : ℕ) (b : X) :=
  Minus R b (S.s.block L) ∧ S.Plus b (S.s.block V) ∧
    ∀ i, i < n → w i → Pair (D i) i b

def Greedy (D : ℕ → S.Fault) (w : ℕ → Prop) :=
  ∀ n, w n ↔ ∃ b, Live D w n b ∧ (D n).val b (S.s.block (F n))

theorem greedy (D : ℕ → S.Fault) : ∃ w, Greedy D w := by
  obtain ⟨w,hw⟩ := choose_steps (fun n p => ∃ b,
    (Minus R b (S.s.block L) ∧ S.Plus b (S.s.block V) ∧
      ∀ i, ∀ h : i < n, p i h → Pair (D i) i b) ∧ (D n).val b (S.s.block (F n)))
  exact ⟨w,hw⟩

theorem pair_move {d : S.Fault} {b b' : X} {i : ℕ} (h : Pair d i b)
    (he : Replay S.s b b' (S.s.block (E i)) (S.s.block (E i)))
    (hf : Replay S.s b b' (S.s.block (F i)) (S.s.block (F i))) :
    Pair d i b' := ⟨he.plus h.1,hf.fault h.2⟩

variable {D : ℕ → S.Fault} {w : ℕ → Prop}

theorem Greedy.live (h : Greedy D w) (n : ℕ) : ∃ b, Live D w n b := by
  induction n with
  | zero =>
    let t := slot (M (-1)) (0 : ℚ)
    have hl : L < M (-1) := before _
    have hr : M (-1) < V := middle (by simp)
    exact ⟨S.s.c t,fun _ => S.s.chain _ _ (slot_early hl),
      S.plus_tail (slot_mono _) (fun _ => slot_early hr),fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    by_cases hw : w n
    · obtain ⟨b,⟨hl,hv,hp⟩,hd⟩ := (h n).mp hw
      obtain ⟨b',hl',hv',he',hr⟩ := S.s.transfer S.sat b
        (split_last (before 0)) (three (before 0) (after 0 (2*n+1))) (Set.Ici (F n))
        (fun _ ht _ _ => slot_early ((after 0 (2*n)).trans_le ht))
        (fun _ ht _ _ => slot_early ((ef n).trans_le ht))
      refine ⟨b',hl'.minus (S := S) hl,hv'.plus (hv.sub (slot_mono (0 : ℕ))),?_⟩
      intro i hi wi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi'
      · exact ⟨he'.plus (hv.sub (slot_mono (1 : ℕ))),
          (hr _ Set.self_mem_Ici).fault (d := D i) hd⟩
      · exact pair_move (hp i hi' wi) (hr _ (fe hi').le) (hr _ ((fe hi').trans (ef i)).le)
    · obtain ⟨b,hl,hv,hp⟩ := ih
      exact ⟨b,hl,hv,fun i hi wi => hp i (by
        have : i ≠ n := fun e => hw (e ▸ wi)
        omega) wi⟩

def OutsideWord (D : ℕ → S.Fault) (w : ℕ → Prop) (b : X) :=
  Minus R b (S.s.block L) ∧ ∀ i, w i → Pair (D i) i b

/-- The infinite list still occurs. The relevant parameter set is
countable even for an uncountable ambient language. -/
theorem Greedy.limit (h : Greedy D w) :
    ∃ b, OutsideWord D w b ∧ S.Plus b (S.s.block V) := by
  let B := S.s.A ∪ Set.range S.s.c
  have : Countable B := S.s.count.union (Set.countable_range _)
  have sub : S.s.A ⊆ B := Set.subset_union_left
  have mem (t q) : S.s.block t q ∈ B := .inr ⟨slot t q,rfl⟩
  choose b hb using h.live
  obtain ⟨v,hv⟩ := Full.limit S.sat B (fun n (_ : Unit) => b n)
  have lim (P : X → (ℚ → X) → Prop) (hp : Test R S.s.A P) (t : ℚ)
      (he : ∀ᶠ n in atTop, P (b n) (S.s.block t)) : P (v ()) (S.s.block t) :=
    hv _ (hp.specialize _ sub (mem t)) he
  refine ⟨v (),⟨fun q => lim _ (minus_test R _ q) L (Eventually.of_forall fun n =>
    (hb n).1 q),?_⟩,fun d => lim _ (fault_test d).not V (Eventually.of_forall fun n =>
      (hb n).2.1 d)⟩
  intro i wi
  have ev : ∀ᶠ n in atTop, Pair (D i) i (b n) :=
    (eventually_gt_atTop i).mono fun n hn => (hb n).2.2 i hn wi
  exact ⟨fun d => lim _ (fault_test d).not _ (ev.mono fun _ p => p.1 d),
    lim _ (fault_test (D i)) _ (ev.mono fun _ p => p.2)⟩

end Scheme
end
end SimplicityViaCuts
