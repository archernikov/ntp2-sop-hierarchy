module
public import OrderLaws.Derivation

/-!
# Invariance and enlarging the sets of names

The enlargement may be made at any collection of levels simultaneously.
If the credit increases at an earlier level then the atom cannot be
large now. Thus every test involving only large atoms was valid before.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open Finset
open scoped Classical

variable {D E : Diagram} {S A : Set ℕ} {μ ν : Law World} {n : ℕ} {a : Atom}

def Inc (D E : Diagram) (S : Set ℕ) (n : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, D.names n x y → E.names n x y

def EqualNames (D E : Diagram) (S : Set ℕ) (n : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, D.names n x y ↔ E.names n x y

def Signs (D E : Diagram) (S : Set ℕ) (n : ℕ) : Prop :=
  ∀ a : Atom, a.valid → a.rank = n → a.span ⊆ S → (D.yes a ↔ E.yes a)

def Match (D E : Diagram) (S : Set ℕ) (n : ℕ) : Prop :=
  D.EqualNames E S n ∧ D.Signs E S n

theorem Match.symm (h : D.Match E S n) : E.Match D S n :=
  ⟨fun x hx y hy => (h.1 x hx y hy).symm,fun a ha hn hs => (h.2 a ha hn hs).symm⟩

theorem Match.restrict (h : D.Match E S n) (ha : A ⊆ S) : D.Match E A n :=
  ⟨fun x hx y hy => h.1 x (ha hx) y (ha hy),fun a hv hn hs => h.2 a hv hn (hs.trans ha)⟩

theorem Match.trans {F} (h : D.Match E S n) (h' : E.Match F S n) : D.Match F S n :=
  ⟨fun x hx y hy => (h.1 x hx y hy).trans (h'.1 x hx y hy),
   fun a hv hn hs => (h.2 a hv hn hs).trans (h'.2 a hv hn hs)⟩

theorem EqualNames.inc (h : D.EqualNames E S n) : D.Inc E S n :=
  fun x hx y hy => (h x hx y hy).mp

theorem Inc.covers (h : D.Inc E S n) (hs : a.span ⊆ S) (hc : D.covers n a) :
    E.covers n a := by
  obtain ⟨x,hx,hn⟩ := hc
  exact ⟨x,hx, fun y hy ne => h x (hs hx) y (hs hy) (hn y hy ne)⟩

theorem Inc.credit (h : D.Inc E S n) (hs : a.span ⊆ S) :
    D.credit a n ≤ E.credit a n := by
  by_cases hc : a.rank < n ∧ D.covers n a
  · rw [Diagram.credit,ite_eq_left hc, Diagram.credit, ite_eq_left ⟨hc.1,h.covers hs hc.2⟩]
  · rw [Diagram.credit,ite_eq_right hc]
    exact E.credit_nonneg a n

theorem before_inc (h : ∀ i < n, D.Inc E S i) (hs : a.span ⊆ S) :
    D.before a n ≤ E.before a n :=
  sum_le_sum fun i hi => (h i (mem_range.mp hi)).credit hs

theorem before_eq (h : ∀ i < n, D.EqualNames E S i) (hs : a.span ⊆ S) :
    D.before a n = E.before a n :=
  le_antisymm (before_inc (fun i hi => (h i hi).inc) hs)
    (before_inc (fun i hi x hx y hy => (h i hi x hx y hy).mpr) hs)

theorem cost_eq (h : D.yes a ↔ E.yes a) : D.cost a = E.cost a := by
  ext
  simp only [cost,h]

theorem delta_eq (h : ∀ i < n, D.Match E S i) (ha : a ∈ pool S n) :
    D.delta a n = E.delta a n := by
  have he := (h _ ha.2.1).2 a ha.1 rfl ha.2.2
  ext
  simp only [delta,cost_eq he,before_eq (fun i hi => (h i hi).1) ha.2.2]

theorem pass_from {L} (hd : D.Rule S n) (ho : Admissible n S L) (ne : L.Nonempty)
    (act : E.Active n L A) (hn : D.Inc E S n)
    (de : ∀ a ∈ L, D.delta a n = E.delta a n)
    (sign : ∀ p : Atom, p.valid → p.rank = n → p.span ⊆ A ∩ unionSpan L →
      D.yes p → E.yes p) : E.Pass n L A := by
  have ha : D.Active n L A :=
    ⟨act.1, fun x hx hxa y hy hn' => act.2 x hx hxa y hy (hn x (ho.sub hx) y (ho.sub hy) hn')⟩
  intro p hp r hs cert
  apply sign p hp r hs
  apply hd L A ho ne ha p hp r hs
  intro ν
  obtain ⟨a,ha,hb⟩ := cert ν
  exact ⟨a,ha,by rw [de a ha]; exact hb⟩

theorem Rule.copy (hd : D.Rule S n) (h : ∀ i ≤ n, D.Match E S i) : E.Rule S n := by
  intro L A ho ne act
  apply pass_from hd ho ne act (h n le_rfl).1.inc
  · exact fun a ha => delta_eq (fun i hi => h i hi.le) (ho.1 a ha)
  · exact fun p hp r hs => ((h n le_rfl).2 p hp r
      (hs.trans (Set.inter_subset_right.trans ho.sub))).mp

theorem Legal.copy (hd : D.Legal S μ) (h : ∀ n, D.Match E S n) (same : Obs.SameLaw S μ ν) :
    E.Legal S ν := by
  refine ⟨?_,fun n => (hd.2 n).copy fun i _ => h i⟩
  intro a hv hs n
  have eq := cost_eq ((h _).2 a hv rfl hs)
  rw [← eq,Obs.same_mono hs same _ (D.loc_cost a),limitAt,
    ← before_eq (n := n) (fun i _ => (h i).1) hs]
  exact hd.1 a hv hs n

theorem spent (hp : D.Paid S μ) (h : ∀ i, D.Inc E S i) (ha : a.valid) (hs : a.span ⊆ S)
    (sig : D.yes a ↔ E.yes a) {i j : ℕ} (hi : i < j)
    (hc : D.credit a i ≠ E.credit a i) : ¬ E.Large μ j a := by
  have h₁ : ¬(a.rank < i ∧ D.covers i a) := by
    intro hu
    apply hc
    rw [credit,ite_eq_left hu, credit, ite_eq_left ⟨hu.1,(h i).covers hs hu.2⟩]
  have h₂ : a.rank < i ∧ E.covers i a := by
    by_contra hh
    exact hc (by rw [credit, ite_eq_right h₁, credit, ite_eq_right hh])
  have hd := D.excess hp ha hs i
  rw [ev_delta, credit, ite_eq_right h₁] at hd
  apply E.small_later _ hi
  rw [← cost_eq sig,E.before_next,credit,ite_eq_left h₂]
  linarith [funds_next i, funds_pos i,before_inc (n := i) (fun i _ => h i) hs]

theorem grow_delta (hp : D.Paid S μ) (h : ∀ i, D.Inc E S i) (ha : a.valid)
    (hs : a.span ⊆ S) (sig : D.yes a ↔ E.yes a) (hl : E.Large μ n a) :
    D.delta a n = E.delta a n := by
  have eq : D.before a n = E.before a n := by
    apply sum_congr rfl
    intro i hi
    by_contra hc
    exact spent hp h ha hs sig (mem_range.mp hi) hc hl
  ext
  simp only [delta,cost_eq sig,eq]

theorem Legal.grow (hd : D.Legal S μ) (h : ∀ i, D.Inc E S i) (sig : ∀ i, D.Signs E S i) :
    E.Legal S μ := by
  have paid : E.Paid S μ := by
    intro a hv hs n
    rw [← cost_eq (sig _ a hv rfl hs)]
    exact (hd.1 a hv hs n).trans (add_le_add_left (before_inc (fun i _ => h i) hs) _)
  refine ⟨paid,?_⟩
  intro n
  apply E.check paid
  intro L A ho ne act hl
  apply pass_from (hd.2 n) ho ne act (h n)
  · intro a ha
    have hh := ho.1 a ha
    exact grow_delta hd.1 h hh.1 hh.2.2 (sig _ a hh.1 rfl hh.2.2) (hl a ha)
  · exact fun p hp r hs => (sig n p hp r (hs.trans (Set.inter_subset_right.trans ho.sub))).mp

end OrderLaws.Diagram
end
end
