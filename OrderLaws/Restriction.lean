module
public import OrderLaws.Amalgam

/-! # Invariance under agreement of the relational and function data -/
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

theorem pass_from (hd : D.Rule S n) (h : ∀ i < n, D.Match E S i) (inc : D.Inc E S n)
    (sign : ∀ T A, T ⊆ S → A ⊂ T → E.FreeAt n A T → D.Signs E A n) :
    E.Rule S n := by
  intro T A hf ht hn ha free
  have f : D.FreeAt n A T :=
    fun x hx y hy he => free x hx y hy (inc x (ht (ha.1 hx)) y (ht hy) he)
  obtain ⟨ν,g,b⟩ := hd T A hf ht hn ha f
  refine ⟨ν,?_,?_⟩
  · intro a hv hr hs
    rw [← cost_eq (sign T A ht ha free a hv hr hs)]
    exact g a hv hr hs
  · intro a hv hm
    rw [← delta_eq h ⟨hv.1,hv.2.1,hv.2.2.trans ht⟩]
    exact b a hv hm

theorem Rule.copy (hd : D.Rule S n) (h : ∀ i ≤ n, D.Match E S i) : E.Rule S n :=
  pass_from hd (fun i hi => h i hi.le) (h n le_rfl).1.inc
    fun _ _ ht ha _ => ((h n le_rfl).restrict (ha.1.trans ht)).2

theorem Legal.copy (hd : D.Legal S μ) (h : ∀ n, D.Match E S n) (same : Obs.SameLaw S μ ν) :
    E.Legal S ν := by
  refine ⟨?_,fun n => (hd.2 n).copy fun i _ => h i⟩
  intro a hv hs n
  have eq := cost_eq ((h _).2 a hv rfl hs)
  rw [← eq,Obs.same_mono hs same _ (D.loc_cost a),limitAt,
    ← before_eq (n := n) (fun i _ => (h i).1) hs]
  exact hd.1 a hv hs n

end OrderLaws.Diagram
end
end
