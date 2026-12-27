module
public import OrderLaws.Atoms

/-! # Diagrams and their allowances -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Finset
open scoped Classical

structure Diagram where
  f : (n : ℕ) → Fin n → ℕ → ℕ
  yes : Atom → Prop

namespace Diagram
variable (D : Diagram)

def Closed (S : Set ℕ) := ∀ n i x, x ∈ S → D.f n i x ∈ S

def names (n x y : ℕ) := x ≠ y ∧ ∃ i, D.f n i x = y

def covers (n : ℕ) (a : Atom) :=
  ∃ x ∈ a.span, ∀ y ∈ a.span, x ≠ y → D.names n x y

def credit (a : Atom) (i : ℕ) :=
  if a.rank < i ∧ D.covers i a then funds i - funds (i+1) else 0

def before (a : Atom) (n : ℕ) := ∑ i ∈ Finset.range n, D.credit a i

def limitAt (a : Atom) (n : ℕ) := D.before a n + funds n

def cost (a : Atom) (o : World) := if D.yes a then a.pay o else -a.pay o

def delta (a : Atom) (n : ℕ) (o : World) := D.cost a o - D.before a n

def Paid (S : Set ℕ) (μ : Law World) :=
  ∀ a : Atom, a.valid → a.span ⊆ S → ∀ n, μ.ev (D.cost a) ≤ D.limitAt a n

def Large (μ : Law World) (n : ℕ) (a : Atom) :=
  funds n / 2 < μ.ev (D.delta a n)

variable {S : Set ℕ} {μ : Law World} {n : ℕ} {a : Atom}

theorem ev_delta : μ.ev (D.delta a n) = μ.ev (D.cost a) - D.before a n :=
  μ.ev_shift _ _

theorem cost_of_yes (h : D.yes a) : D.cost a = a.pay := by
  ext x; simp [cost,h]

theorem cost_of_no (h : ¬ D.yes a) : D.cost a = fun x => -a.pay x := by
  ext x; simp [cost,h]

theorem cost_bd (a : Atom) (o : World) : |D.cost a o| ≤ 1 := by
  unfold cost
  split <;> simpa using a.bd o

theorem loc_cost (a : Atom) : Obs.Local a.span (D.cost a) := by
  intro x y h
  simp only [cost,a.local_pay h]

theorem loc_delta (a : Atom) (n : ℕ) : Obs.Local a.span (D.delta a n) :=
  fun _ _ h => congrArg (fun x => x - D.before a n) (D.loc_cost a h)

theorem credit_nonneg (a : Atom) (i : ℕ) : 0 ≤ D.credit a i := by
  unfold credit
  split
  · exact sub_nonneg.mpr (funds_anti (Nat.le_succ _))
  · exact le_rfl

theorem credit_le (a : Atom) (i : ℕ) : D.credit a i ≤ funds i - funds (i+1) := by
  unfold credit
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (funds_anti (Nat.le_succ _))

theorem before_next (a : Atom) (i : ℕ) :
    D.before a (i+1) = D.before a i + D.credit a i :=
  Finset.sum_range_succ _ _

theorem before_zero (h : n ≤ a.rank + 1) : D.before a n = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have il := Finset.mem_range.mp hi
  simp [credit,show ¬ a.rank < i by omega]

theorem before_nonneg (a : Atom) (i : ℕ) : 0 ≤ D.before a i :=
  Finset.sum_nonneg fun _ _ => D.credit_nonneg _ _

theorem before_mono (a : Atom) : Monotone (D.before a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [before_next]
  exact le_add_of_nonneg_right (D.credit_nonneg _ _)

theorem limit_anti (a : Atom) : Antitone (D.limitAt a) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold limitAt
  rw [before_next]
  linarith [D.credit_le a n]

theorem limit_le (a : Atom) (i : ℕ) : D.limitAt a i ≤ 1/100 := by
  apply (D.limit_anti a (Nat.zero_le i)).trans
  rw [limitAt, D.before_zero (by omega)]
  change 0 + ((1:ℝ)/100) ≤ _
  norm_num

theorem delta_osc (a : Atom) (n : ℕ) (μ ν : Law World) :
    μ.ev (D.delta a n) ≤ ν.ev (D.delta a n) + 1 := by
  apply μ.le_of_forall
  intro o
  rw [← sub_le_iff_le_add]
  apply ν.ge_of_forall
  intro r
  unfold delta cost Atom.pay
  split <;> linarith [a.tag.osc (a.pattern o) (a.pattern r),
    a.tag.osc (a.pattern r) (a.pattern o)]

theorem paid_of_before (h : μ.ev (D.cost a) ≤ D.before a n) (i : ℕ) :
    μ.ev (D.cost a) ≤ D.limitAt a i := by
  have b (k) : D.before a k ≤ D.limitAt a k := by
    unfold limitAt; linarith [funds_pos k]
  rcases le_total i n with hi | hi
  · exact (h.trans (b n)).trans (D.limit_anti a hi)
  · exact (h.trans (D.before_mono a hi)).trans (b i)

theorem pay_covered (hr : a.rank < n) (hc : D.covers n a)
    (h : μ.ev (D.cost a) ≤ D.before a n + funds n - funds (n+1)) :
    μ.ev (D.cost a) ≤ D.before a (n+1) := by
  rwa [before_next,credit,ite_eq_left ⟨hr,hc⟩,← add_sub_assoc]

theorem not_large (h : μ.ev (D.cost a) ≤ D.before a n) : ¬D.Large μ n a := by
  rw [Large,ev_delta]
  linarith [funds_pos n]

theorem small_later (h : μ.ev (D.cost a) ≤ D.before a n) {j : ℕ}
    (hj : n ≤ j) : ¬D.Large μ j a :=
  D.not_large (h.trans (D.before_mono a hj))

theorem excess (hp : D.Paid S μ) (ha : a.valid) (hs : a.span ⊆ S) (n : ℕ) :
    μ.ev (D.delta a n) ≤ D.credit a n + funds (n+1) := by
  have h := hp a ha hs (n+1)
  rw [limitAt,before_next] at h
  rw [ev_delta]
  linarith

theorem label_bound (hp : D.Paid S μ) (ha : a.valid) (hs : a.span ⊆ S) :
    μ.ev (D.cost a) ≤ funds (a.rank+1) := by
  have h := hp a ha hs (a.rank+1)
  rwa [limitAt,before_zero _ le_rfl,zero_add] at h

end Diagram
end OrderLaws
end
end
