module
public import OrderLaws.Coupling
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-!
# Fourier–Motzkin elimination for probability measures

Each row is a rational-valued function on the finite list of outcomes.
We ask for a probability measure under which all row means are
nonpositive. Eliminate the first outcome x. Unless the point mass at
x works, normalize the restriction to the remaining outcomes to have
mass one. The additional mass t at x then satisfies ordinary upper
and lower bounds. The new rows compare each lower bound to each upper
bound, including the lower bound zero.
-/
@[expose] public section
namespace OrderLaws.FiniteTest

variable {α : Type}

abbrev Row (α : Type) := α → ℚ

def combine (x : α) (p q : Row α) : Row α :=
  fun y => q x * p y - p x * q y

def reduce (x : α) (C : List (Row α)) : List (Row α) :=
  C.flatMap fun p =>
    if 0 ≤ p x then [p] else
    (C.filter fun q => decide (0 < q x)).map (combine x p)

def feasible : List α → List (Row α) → Bool
  | [], _ => false
  | x :: s, C => C.all (fun p => decide (p x ≤ 0)) || feasible s (reduce x C)

noncomputable section
open scoped Classical

def mean (μ : Law α) (p : Row α) := μ.ev fun y => (p y : ℝ)

def Satisfies (μ : Law α) (C : List (Row α)) :=
  ∀ p ∈ C, mean μ p ≤ 0

def Supported (μ : Law α) (s : List α) :=
  ∀ f g, (∀ y ∈ s, f y = g y) → μ.ev f = μ.ev g

def Possible (s : List α) (C : List (Row α)) :=
  ∃ μ : Law α, Supported μ s ∧ Satisfies μ C

variable {μ : Law α} {C : List (Row α)} {x : α} {s : List α}

theorem mean_combine (μ : Law α) (x : α) (p q : Row α) :
    mean μ (combine x p q) = (q x : ℝ) * mean μ p - (p x : ℝ) * mean μ q := by
  have e : (fun y => (combine x p q y : ℝ)) =
      (q x : ℝ) • (fun y => (p y : ℝ)) - (p x : ℝ) • (fun y => (q y : ℝ)) := by
    ext y
    simp [combine]
  rw [mean, e, map_sub, map_smul, map_smul]
  rfl

theorem reduced_iff :
    Satisfies μ (reduce x C) ↔
    (∀ p ∈ C, (0:ℝ) ≤ p x → mean μ p ≤ 0) ∧
    (∀ p ∈ C, (p x : ℝ) < 0 → ∀ q ∈ C, (0:ℝ) < q x →
      (q x : ℝ) * mean μ p - (p x : ℝ) * mean μ q ≤ 0) := by
  constructor
  · intro h
    constructor
    · intro p hp hx
      apply h
      exact List.mem_flatMap.mpr ⟨p,hp,by simp [show 0 ≤ p x by exact_mod_cast hx]⟩
    · intro p hp hx q hq hy
      rw [← mean_combine]
      apply h
      refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
      rw [ite_eq_right (not_le.mpr (show p x < 0 by exact_mod_cast hx))]
      exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true (by exact_mod_cast hy)⟩,rfl⟩
  · rintro ⟨a,b⟩ r hr
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hr
    split at h
    next hn =>
      obtain rfl := List.mem_singleton.mp h
      exact a _ hp (by exact_mod_cast hn)
    next hn =>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      obtain ⟨hqc,hy⟩ := List.mem_filter.mp hq
      rw [mean_combine]
      exact b p hp (by exact_mod_cast lt_of_not_ge hn) q hqc
        (by exact_mod_cast of_decide_eq_true hy)

theorem reduce_correct (bad : ∃ p ∈ C, (0:ℝ) < p x) :
    Satisfies μ (reduce x C) ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∀ p ∈ C, mean μ p + t * p x ≤ 0 := by
  rw [reduced_iff]
  constructor
  · rintro ⟨a,b⟩
    let U := C.toFinset.filter fun p => (0:ℝ) < p x
    let bound (p : Row α) := -mean μ p / (p x : ℝ)
    have hu : U.Nonempty := by simpa [U,Finset.Nonempty] using bad
    obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image U bound hu
    obtain ⟨hq',hqpos⟩ := Finset.mem_filter.mp hq
    have hqc := List.mem_toFinset.mp hq'
    have tpos : 0 ≤ bound q := div_nonneg (neg_nonneg.mpr (a _ hqc hqpos.le)) hqpos.le
    refine ⟨bound q,tpos,?_⟩
    intro p hp
    rcases lt_trichotomy (p x : ℝ) 0 with hn|hz|hpos
    · have h := b p hp hn q hqc hqpos
      have e : bound q * (q x : ℝ) = -mean μ q := div_mul_cancel₀ _ hqpos.ne'
      apply le_of_mul_le_mul_left _ hqpos
      rw [mul_zero]
      linarith only [h,congrArg (fun z => (p x : ℝ) * z) e]
    · have m := a p hp hz.ge
      rwa [hz,mul_zero,add_zero]
    · have h := (le_div_iff₀ hpos).mp (hmin p (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hp,hpos⟩))
      linarith
  · rintro ⟨t,ht,h⟩
    constructor
    · intro p hp hn
      linarith [h p hp,mul_nonneg ht hn]
    · intro p hp hn q hq hqpos
      linarith only [mul_le_mul_of_nonneg_left (h p hp) hqpos.le,
        mul_le_mul_of_nonneg_left (h q hq) (neg_nonneg.mpr hn.le)]

theorem split_mass (hs : Supported μ (x :: s)) (hc : Satisfies μ C)
    (bad : ∃ p ∈ C, (0:ℝ) < p x) :
    Possible s (reduce x C) := by
  let q (y : α) := decide (y = x)
  let a := μ.mass q true
  let b := μ.mass q false
  let ν := μ.cond q false x
  have ha : 0 ≤ a := μ.mass_nonneg _ _
  have hb : 0 ≤ b := μ.mass_nonneg _ _
  have formula (f : α → ℝ) : μ.ev f = a * f x + b * ν.ev f := by
    have eq : μ.part q true f = μ.part q true (fun _ => f x) :=
      μ.part_congr q fun y h => congrArg f (of_decide_eq_true h)
    change _ = a * f x + μ.mass q false * (μ.cond q false x).ev f
    rw [μ.weighted_cond,← μ.parts q,Fintype.sum_bool,eq,μ.part_const,mul_comm]
  have pos : 0 < b := by
    by_contra! hn
    have bz := le_antisymm hn hb
    have e := formula (fun _ => 1)
    rw [μ.const,bz,zero_mul,add_zero,mul_one] at e
    obtain ⟨p,hp,px⟩ := bad
    have fail := hc p hp
    rw [mean,formula,bz,zero_mul,add_zero,← e,one_mul] at fail
    exact px.not_ge fail
  refine ⟨ν,?_,(reduce_correct bad).mpr ⟨a/b,div_nonneg ha hb,?_⟩⟩
  · intro f g h
    apply mul_left_cancel₀ pos.ne'
    change μ.mass q false * (μ.cond q false x).ev f =
      μ.mass q false * (μ.cond q false x).ev g
    rw [μ.weighted_cond,μ.weighted_cond]
    apply hs
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp [q]
    · rw [h _ hy]
  · intro p hp
    have le := hc p hp
    rw [mean,formula] at le
    apply le_of_mul_le_mul_left _ pos
    rw [mul_zero,mul_add,← mul_assoc,mul_div_cancel₀ _ pos.ne',add_comm]
    exact le

theorem add_mass (hs : Supported μ s) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ p ∈ C, mean μ p + t * p x ≤ 0) : Possible (x :: s) C := by
  have pos : 0 < 1 + t := by linarith
  have lo : 0 ≤ t / (1+t) := div_nonneg ht pos.le
  have hi : t / (1+t) ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  refine ⟨μ.mix (.pure x) _ lo hi,?_,?_⟩
  · intro f g e
    rw [Law.mix_ev,Law.mix_ev,hs _ _ (fun y hy => e y (List.mem_cons_of_mem _ hy))]
    show _ + _ * f x = _ + _ * g x
    rw [e x (List.mem_cons_self ..)]
  · intro p hp
    rw [mean,Law.mix_ev]
    change (1-t/(1+t)) * mean μ p + t/(1+t) * (p x : ℝ) ≤ 0
    rw [show (1-t/(1+t)) * mean μ p + t/(1+t) * (p x : ℝ) =
        (mean μ p + t * (p x : ℝ)) / (1+t) by field_simp; ring]
    exact div_nonpos_of_nonpos_of_nonneg (h p hp) pos.le

theorem feasible_iff (s : List α) (C : List (Row α)) :
    feasible s C = true ↔ Possible s C := by
  induction s generalizing C with
  | nil =>
    constructor
    · simp [feasible]
    · rintro ⟨μ,h,_⟩
      have contra := h (fun _ => 0) (fun _ => 1) (by simp)
      rw [μ.const,μ.const] at contra
      exact (zero_ne_one contra).elim
  | cons x s ih =>
    by_cases ok : ∀ p ∈ C, p x ≤ 0
    · have passes : C.all (fun p => decide (p x ≤ 0)) = true := by simpa
      rw [feasible,passes,Bool.true_or]
      refine iff_of_true rfl ⟨Law.pure x,fun f g e => e x (List.mem_cons_self ..),?_⟩
      intro p hp
      change (p x : ℝ) ≤ 0
      exact_mod_cast ok p hp
    · push Not at ok
      have fails : C.all (fun p => decide (p x ≤ 0)) = false := by simpa
      have bad : ∃ p ∈ C, (0 : ℝ) < p x := by simpa using ok
      rw [feasible,fails,Bool.false_or,ih]
      constructor
      · rintro ⟨μ,hs,hc⟩
        obtain ⟨t,ht,h⟩ := (reduce_correct bad).mp hc
        exact add_mass hs ht h
      · rintro ⟨μ,hs,hc⟩
        exact split_mass hs hc bad

end
end OrderLaws.FiniteTest
end
