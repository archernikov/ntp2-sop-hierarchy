module
public import OrderLaws.Perturb

/-!
# Attaching a finite diagram to a base

The base and the template need to agree only up to one finite level.
A statement about a partial trace of a function records its values
that stay inside the studied set, including fixed points.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open Finset
open scoped Classical
variable {D Q E : Diagram} {S A B C : Set ℕ} {μ ν : Law World} {n : ℕ} {a : Atom}

def Trace (D E : Diagram) (S : Set ℕ) (n : ℕ) :=
  D.Signs E S n ∧ ∀ j x, x ∈ S → D.f n j x ∈ S → E.f n j x = D.f n j x

def Alike (D E : Diagram) (S : Set ℕ) (n : ℕ) := D.Trace E S n ∧ E.Trace D S n

def Extends (E D : Diagram) (S : Set ℕ) :=
  (∀ i, D.Signs E S i) ∧ (∀ i j x, x ∈ S → E.f i j x = D.f i j x)

theorem Trace.inc (h : D.Trace E S n) : D.Inc E S n := by
  rintro x hx y hy ⟨ne,j,hj⟩
  exact ⟨ne,j,(h.2 j x hx (hj.symm ▸ hy)).trans hj⟩

theorem Alike.weak (h : D.Alike E S n) : D.Match E S n :=
  ⟨fun x hx y hy => ⟨h.1.inc x hx y hy,h.2.inc x hx y hy⟩, h.1.1⟩

theorem Extends.alike (h : E.Extends D S) (i : ℕ) : D.Alike E S i :=
  ⟨⟨h.1 i,fun j x hx _ => h.2 i j x hx⟩,
    ⟨fun a ha hi hs => (h.1 i a ha hi hs).symm,fun j x hx _ => (h.2 i j x hx).symm⟩⟩

theorem Extends.closed (h : E.Extends D S) (hc : D.Closed S) : E.Closed S := by
  intro i j x hx
  rw [h.2 i j x hx]
  exact hc i j x hx

theorem Closed.free (h : D.Closed B) (i : ℕ) (S : Set ℕ) : D.FreeAt i B S := by
  rintro x hx _ _ ⟨_,j,rfl⟩
  exact h i j x hx

/-- The local type required on the attachment. -/
structure Request (Q : Diagram) (C A : Set ℕ) (n : ℕ) : Prop where
  finite : C.Finite
  size : C.ncard ≤ n
  inside : A ⊆ C
  rules : ∀ i ≤ n, Q.Rule C i
  free : ∀ i ≤ n, Q.FreeAt i A C

theorem project (h : Q.Request C (B ∩ C) n) (hp : D.Paid B μ)
    (agree : Q.Signs D (B ∩ C) n) :
    ∃ ν, Obs.SameLaw B μ ν ∧
      ∀ a ∈ pool C n, ¬a.span ⊆ B → ν.ev (Q.cost a) ≤ Q.before a n + funds n := by
  let P := {a ∈ pool C n | ¬a.span ⊆ B}
  have finite : P.Finite := (finite_pool h.finite n).subset fun _ ha => ha.1
  let L := finite.toFinset
  have iffL (a) : a ∈ L ↔ a ∈ pool C n ∧ ¬a.span ⊆ B := finite.mem_toFinset
  have sub : unionSpan L ⊆ C := by
    rintro _ ⟨a,ha,hx⟩
    exact ((iffL a).mp ha).1.2.2 hx
  have ho : Admissible n C L := ⟨fun a ha => ((iffL a).mp ha).1,
    (Set.ncard_le_ncard sub h.finite).trans h.size⟩
  by_cases ne : L.Nonempty
  · have act : Q.Active n L B := by
      refine ⟨fun a ha => Set.not_subset.mp ((iffL a).mp ha).2,?_⟩
      intro x hx hb y hy he
      exact (h.free n le_rfl x ⟨hb,sub hx⟩ y (sub hy) he).1
    have hQ := h.rules n le_rfl
    have b (p : Atom) (hv : p.valid) (hr : p.rank = n) (hs : p.span ⊆ B ∩ C)
        (yes : Q.yes p) : μ.ev p.pay ≤ 2 * funds (n+1) := by
      have h' := D.label_bound hp hv (hs.trans Set.inter_subset_left)
      rwa [D.cost_of_yes ((agree p hv hr hs).mp yes),hr] at h'
    obtain ⟨ν,hν,hpay⟩ := Q.partial_sound b ho ne (hQ _ _ ho ne act)
    refine ⟨ν,hν,?_⟩
    intro a ha hm
    have hd : ν.ev ((Q.costs C n μ).d a) ≤ funds n - gap (funds n) L.card :=
      hpay a ((iffL a).mpr ⟨ha,hm⟩)
    rw [Q.costs_in ha,ev_delta] at hd
    linarith [gap_pos (funds_pos n) L.card]
  · exact ⟨μ,fun _ _ => rfl,fun a ha hm => (ne ⟨a,(iffL a).mpr ⟨ha,hm⟩⟩).elim⟩

structure Attachment (D Q E : Diagram) (B C : Set ℕ) (n : ℕ) (ν : Law World) : Prop where
  base : E.Extends D B
  copied : ∀ i < n, Q.Trace E C i
  similar : ∀ i < n, Q.Match E C i
  full : E.Full n B C
  newVals : ∀ i j x, x ∈ C → x ∉ B → E.f i j x ∈ C
  ord : ∀ a : Atom, ¬a.span ⊆ B → ¬(a.rank < n ∧ a.span ⊆ C) → ν.ev (E.cost a) ≤ 0

theorem attachData (h : Q.Request C (B ∩ C) n) (hc : D.Closed B)
    (matchA : ∀ i ≤ n, Q.Alike D (B ∩ C) i) (ν : Law World) :
    ∃ E : Diagram, Attachment D Q E B C n ν := by
  obtain ⟨g,hg,hg'⟩ := menu h.finite h.size
  let F (i : ℕ) (j : Fin i) (x : ℕ) :=
    if x ∈ B then D.f i j x
    else if i < n then (if Q.f i j x ∈ C then Q.f i j x else x)
    else if hi : i = n then g (Fin.cast hi j) x else x
  let E : Diagram := ⟨F,fun a =>
    if a.span ⊆ B then D.yes a
    else if a.rank < n ∧ a.span ⊆ C then Q.yes a else ordinary ν a⟩
  have base : E.Extends D B :=
    ⟨fun _ _ _ _ hs => by simp only [E,ite_eq_left hs],
      fun _ _ _ hb => ite_eq_left hb⟩
  have atB (i) (hi : i ≤ n) (j x) (hb : x ∈ B) (hx : x ∈ C)
      (ht : Q.f i j x ∈ C) : E.f i j x = Q.f i j x := by
    have hb' : Q.f i j x ∈ B := by
      by_cases eq : x = Q.f i j x
      · exact eq ▸ hb
      · exact (h.free i hi x ⟨hb,hx⟩ _ ht ⟨eq,j,rfl⟩).1
    exact (base.2 i j x hb).trans ((matchA i hi).1.2 j x ⟨hb,hx⟩ ⟨hb',ht⟩)
  have copy (i) (hi : i < n) : Q.Trace E C i := by
    constructor
    · intro a hv hr hs
      by_cases hb : a.span ⊆ B
      · rw [show E.yes a = D.yes a from ite_eq_left hb]
        exact (matchA _ hi.le).1.1 a hv hr (Set.subset_inter hb hs)
      · simp [E,hb,hr,hi,hs]
    · intro j x hx hy
      by_cases hb : x ∈ B
      · exact atB i hi.le j x hb hx hy
      · simp [E,F,hb,hi,hy]
  refine ⟨E,base,copy,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨fun x hx y hy => ⟨(copy _ hi).inc _ hx _ hy,?_⟩,(copy i hi).1⟩
    rintro ⟨ne,j,hj⟩
    refine ⟨ne,j,?_⟩
    by_cases hb : x ∈ B
    · rw [base.2 _ _ _ hb] at hj
      have hby : y ∈ B := hj ▸ hc i j x hb
      have eq := (matchA _ hi.le).2.2 j x ⟨hb,hx⟩ (hj.symm ▸ (show y ∈ B ∩ C from ⟨hby,hy⟩))
      exact eq.trans hj
    · by_cases hy' : Q.f i j x ∈ C
      · simpa [E,F,hb,hi,hy'] using hj
      · exact (ne (by simpa [E,F,hb,hi,hy'] using hj)).elim
  · intro x _ hb y hy ne
    obtain ⟨j,hj⟩ := hg' y hy x
    exact ⟨ne,j,by simpa [E,F,hb] using hj⟩
  · intro i j x hx hb
    change F i j x ∈ C
    unfold F
    rw [ite_eq_right hb]
    split
    · split
      · assumption
      · exact hx
    · split
      · exact hg x hx _
      · exact hx
  · intro a hb hr
    have eq : E.yes a = ordinary ν a := by simp [E,hb,hr]
    have ec : E.cost a = signCost (ordinary ν a) a := by ext; simp only [cost,eq,signCost]
    rw [ec]
    exact sign_ordinary _ _

end OrderLaws.Diagram
end
end
