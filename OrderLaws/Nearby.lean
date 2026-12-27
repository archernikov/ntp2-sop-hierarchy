module
public import OrderLaws.Reach

/-! # Agreement of bounded diagrams and extension of an assignment -/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
variable {D E F : Diagram} {S A : Set ℕ} {k n i m : ℕ}

/-- Agreement includes the values of all indicated terms in the common
carrier. For comparison up to isomorphism we pull back by a permutation. -/
structure Near (D E : Diagram) (k : ℕ) (S : Set ℕ) : Prop where
  terms : ∀ x ∈ S, ∀ w ∈ words k k, E.eval x w = D.eval x w
  signs : ∀ i < k, D.Signs E (D.ball k k S) i

theorem Near.refl (D : Diagram) (k S) : D.Near D k S :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem Near.ball_eq (h : D.Near E k S) : D.ball k k S = E.ball k k S := by
  ext y
  constructor
  · rintro ⟨x,hx,w,hw,rfl⟩
    exact ⟨x,hx,w,hw,h.terms x hx w hw⟩
  · rintro ⟨x,hx,w,hw,rfl⟩
    exact ⟨x,hx,w,hw,(h.terms x hx w hw).symm⟩

theorem Near.symm (h : D.Near E k S) : E.Near D k S := by
  refine ⟨fun x hx w hw => (h.terms _ hx _ hw).symm,?_⟩
  rw [← h.ball_eq]
  exact fun i hi a ha hr hs => (h.signs _ hi a ha hr hs).symm

theorem Near.trans (h : D.Near E k S) (g : E.Near F k S) : D.Near F k S := by
  refine ⟨fun x hx w hw => (g.terms _ hx _ hw).trans (h.terms _ hx _ hw),?_⟩
  intro i hi a ha hr hs
  exact (h.signs i hi a ha hr hs).trans (g.signs i hi a ha hr (h.ball_eq ▸ hs))

theorem Near.mono (h : D.Near E k S) (hk : i ≤ k) (hs : A ⊆ S) : D.Near E i A :=
  ⟨fun x hx w hw => h.terms x (hs hx) w (words_mono hk hk hw),
    fun j hj a ha hr ht => h.signs j (hj.trans_le hk) a ha hr
      (ht.trans (D.ball_mono hk hk hs))⟩

theorem Near.alike (h : D.Near E (n+1) S) (sub : A ⊆ D.ball (n+1) n S)
    (hi : i ≤ n) : D.Alike E A i := by
  have eq (j : Fin i) (x) (hx : x ∈ A) : E.f i j x = D.f i j x := by
    obtain ⟨b,hb,w,hw,rfl⟩ := sub hx
    have e := h.terms b hb (⟨i,j⟩ :: w) (cons_word (Nat.lt_succ_of_le hi) hw)
    rw [eval_cons,eval_cons,h.terms b hb w (words_mono le_rfl (Nat.le_succ _) hw)] at e
    exact e
  have sig : D.Signs E A i := fun a ha hr hs => h.signs i (Nat.lt_succ_of_le hi) a ha hr
    ((hs.trans sub).trans (D.ball_mono le_rfl (Nat.le_succ _) Set.Subset.rfl))
  exact ⟨⟨sig,fun j x hx _ => eq j x hx⟩,⟨fun a ha hr hs => (sig a ha hr hs).symm,
    fun j x hx _ => (eq j x hx).symm⟩⟩

theorem near_of_trace (h : ∀ i < k, D.Trace E (D.ball k k S) i) :
    D.Near E k S := by
  refine ⟨?_,fun i hi => (h i hi).1⟩
  intro x hx w hw
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hw' := tail_word hw
    have hi := hw.2 a (List.mem_cons_self ..)
    rw [eval_cons,eval_cons,ih hw']
    exact (h _ hi).2 a.2 _ ⟨x,hx,w,hw',rfl⟩ ⟨x,hx,a::w,hw,rfl⟩

def extensionSize (k s : ℕ) := k + (s+1) * (words k k).ncard

/-- One step of the bounded back-and-forth argument. -/
theorem extend_near (hd : D.Rich) (he : E.Rich) (hs : S.Finite) (hb : S.ncard ≤ m)
    (h : D.Near E (extensionSize k m + 1) S) (x : ℕ) :
    ∃ p : Perm, Fixes p S ∧ D.Near (E.pull p) k (insert x S) := by
  let n := extensionSize k m
  let C := D.ball k k (insert x S)
  have hf : C.Finite := D.ball_finite k k (hs.insert _)
  have hsize : C.ncard ≤ n := by
    apply (D.ball_size k k (hs.insert _)).trans
    exact (Nat.mul_le_mul_right _ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ hb))).trans
      (Nat.le_add_left _ _)
  have sub : S ⊆ C := (Set.subset_insert _ _).trans (D.into_ball k k)
  obtain ⟨A,ha,hc,hw,hf'⟩ := D.reach (n+1) hf sub hsize
  have req : D.Request C A n :=
    ⟨hf,hsize,hc,fun i _ => (hd.1 C hf).rule i,fun i hi => hf' i (Nat.lt_succ_of_le hi)⟩
  obtain ⟨p,hp,eye⟩ := he.2 D C A n req (fun _ hi => h.alike hw hi)
  refine ⟨p,hp.sub ha,near_of_trace ?_⟩
  exact fun i hi => eye i (hi.trans_le (Nat.le_add_right _ _))

end OrderLaws.Diagram
end
end
