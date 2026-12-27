module
public import OrderLaws.Budget

/-!
# Intrinsic form of the rules

A label is a test if its unsigned payoff supplies a lower bound on
the maximum excess for every law. A net approximating the conditional
minima from below suffices to obtain all the required bounds. This
avoids choosing an ordering of a list in the definition of legality.
-/

@[expose] public section
noncomputable section
namespace OrderLaws
open Finset
open scoped Classical

def Admissible (n : ℕ) (S : Set ℕ) (L : Finset Atom) :=
  (∀ a ∈ L, a ∈ pool S n) ∧ (unionSpan L).ncard ≤ n

theorem Admissible.mono {n S L} (h : Admissible n S L)
    {K : Finset Atom} (s : K ⊆ L) : Admissible n S K :=
  ⟨fun a ha => h.1 a (s ha),
    (Set.ncard_le_ncard (unionSpan_mono s) (unionSpan_finite L)).trans h.2⟩

theorem Admissible.sub {n S L} (h : Admissible n S L) : unionSpan L ⊆ S := by
  rintro _ ⟨a,ha,hx⟩
  exact (h.1 _ ha).2.2 hx

theorem Admissible.cap {n S L} (h : Admissible n S L) : L.card ≤ (level n).M :=
  cap_pool (unionSpan_finite L) h.2
    (fun _ ha => ⟨(h.1 _ ha).1,(h.1 _ ha).2.1,span_le ha⟩)

theorem Admissible.npos {n S L} (h : Admissible n S L) (he : L.Nonempty) : 0 < n := by
  obtain ⟨a,ha⟩ := he
  exact (Nat.zero_le _).trans_lt (h.1 a ha).2.1

theorem Admissible.change {n S L} (h : Admissible n S L) {B : Set ℕ}
    (hb : unionSpan L ⊆ B) : Admissible n B L :=
  ⟨fun _ ha => ⟨(h.1 _ ha).1,(h.1 _ ha).2.1,(span_le ha).trans hb⟩,h.2⟩

namespace Diagram
variable (D : Diagram)

def Active (n : ℕ) (L : Finset Atom) (A : Set ℕ) :=
  (∀ i ∈ L, ∃ x ∈ i.span, x ∉ A) ∧
  (∀ x ∈ unionSpan L, x ∈ A → ∀ y ∈ unionSpan L, D.names n x y → y ∈ A)

def Cert (n : ℕ) (L : Finset Atom) (p : Atom) :=
  ∀ ν : Law World, ∃ i ∈ L, funds n - 2 * gap (funds n) L.card + 4 * ν.ev p.pay ≤
    ν.ev (D.delta i n)

def Pass (n : ℕ) (L : Finset Atom) (A : Set ℕ) :=
  ∀ p : Atom, p.valid → p.rank = n → p.span ⊆ A ∩ unionSpan L → D.Cert n L p → D.yes p

def Rule (S : Set ℕ) (n : ℕ) :=
  ∀ L A, Admissible n S L → L.Nonempty → D.Active n L A → D.Pass n L A

def Legal (S : Set ℕ) (μ : Law World) :=
  D.Paid S μ ∧ ∀ n, D.Rule S n

def Viable (S : Set ℕ) := ∃ μ, D.Legal S μ

variable {S : Set ℕ} {μ : Law World} {n : ℕ} {L : Finset Atom} {A : Set ℕ}

theorem Legal.restrict {D : Diagram} (h : D.Legal S μ) {B : Set ℕ} (hb : B ⊆ S) :
    D.Legal B μ := by
  refine ⟨fun a ha hs => h.1 a ha (hs.trans hb),?_⟩
  intro n L A ho
  exact h.2 n L A (ho.change (ho.sub.trans hb))

theorem Viable.restrict {D : Diagram} (h : D.Viable S) {B : Set ℕ} (hb : B ⊆ S) :
    D.Viable B := by
  obtain ⟨μ,h⟩ := h
  exact ⟨μ,h.restrict hb⟩

def costs (S : Set ℕ) (n : ℕ) (μ : Law World) : Costs ℕ Atom World where
  view := Obs
  μ := μ
  supp := Atom.span
  d := fun a => if a ∈ pool S n then D.delta a n else 0
  loc := by
    intro i
    split
    · exact D.loc_delta _ _
    · exact fun _ _ _ => rfl
  finite := by
    intro i
    apply Arrangement.finite_sampling i.finite
    split
    · exact D.loc_delta _ _
    · exact fun _ _ _ => rfl
  bounded := by
    intro a o
    split
    · exact D.delta_bd _ _ _
    · simp
  osc := by
    intro a o r
    split
    · exact D.delta_osc _ _ _ _
    · simp

theorem costs_in {a} (h : a ∈ pool S n) :
    (D.costs S n μ).d a = D.delta a n := by simp [costs,h]

theorem costs_out {a} (h : a ∉ pool S n) :
    (D.costs S n μ).d a = 0 := by simp [costs,h]

theorem cert_of_test (ho : Admissible n S L) {w : ↥L → ℝ}
    (hw : w ∈ Weights ↥L) {p : Atom}
    (hle : ∀ o, p.pay o ≤ (D.costs S n μ).test (level n) L A w o) :
    D.Cert n L p := by
  intro ν
  let c := D.costs S n μ
  let threshold := funds n - 2 * gap (funds n) L.card
  have h₁ : ν.ev p.pay ≤ (ν.ev (c.H L A w) - threshold)/4 := by
    rw [← ν.ev_test]
    exact ν.mono hle
  have h₂ : ν.ev (c.H L A w) ≤ avg w (fun i : ↥L => ν.ev (c.d i)) := by
    rw [← ν.ev_avg w (fun i : ↥L => c.d i)]
    exact ν.mono (c.view.envelope_le A (smallRange_avg (d := fun i : ↥L => c.d i)
      (fun i => c.finite i) w))
  have ne : Nonempty ↥L := by
    by_contra he
    have : IsEmpty ↥L := not_nonempty_iff.mp he
    have e := hw.2
    simp at e
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun a : ↥L => ν.ev (c.d a))
    Finset.univ_nonempty
  have hm := avg_le (a := fun j : ↥L => ν.ev (c.d j)) hw (fun j => hi j (mem_univ _))
  refine ⟨i,i.2,?_⟩
  have eq : c.d i = D.delta i n := D.costs_in (ho.1 _ i.2)
  rw [← eq]
  change threshold + 4 * ν.ev p.pay ≤ _
  linarith

end Diagram
end OrderLaws
end
end
