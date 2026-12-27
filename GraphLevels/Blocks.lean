module
public import GraphLevels.Shift

/-! # An explicit chain of blocks and strict differences -/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels

/-- Recursively defined sizes, starting with 1, 7, 127 and 32767. -/
def width : ℕ → ℕ
  | 0 => 1
  | i+1 => nextWidth (width i)

theorem width_pos (i : ℕ) : 0 < width i := by
  cases i
  · exact Nat.zero_lt_one
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (width_gt _)

theorem width_mono : StrictMono width := strictMono_nat_of_lt_succ (fun i => width_gt (width i))

/-- For the t-th block take an increasing sequence in [t+1/2,t+1). -/
def place (t k : ℕ) : ℚ := t + 1 - 1 / ((k:ℚ)+2)
def mid (t k : ℕ) : ℚ := t + 1 / ((k:ℚ)+3)
def block (t k : ℕ) := ratIndex (place t k)

theorem place_lower (t k : ℕ) : (t:ℚ) + 1/2 ≤ place t k := by
  have h := one_div_le_one_div_of_le (show 0 < (2:ℚ) by norm_num)
    (show 2 ≤ (k:ℚ)+2 by simp)
  unfold place
  linarith

theorem place_upper {s t : ℕ} (h : s < t) (k : ℕ) : place s k < t := by
  have e : (s:ℚ) + 1 ≤ t := by exact_mod_cast h
  unfold place
  exact (sub_lt_self _ (by positivity)).trans_le e

theorem block_ok (t : ℕ) : Block (block t) := by
  refine ⟨?_,fun i => ⟨place t i,rfl⟩⟩
  intro i j h
  have he : place t i = place t j := rat_injective h
  unfold place at he
  simp only [sub_right_inj,one_div,inv_inj,add_left_inj,Nat.cast_inj] at he
  exact he

theorem block_earlier {s t : ℕ} (h : s < t) : Earlier (block s) (block t) := by
  intro i j
  apply dense_lt
  linarith [place_upper h i,place_lower t j]

def Level (R : ℕ → ℕ → Prop) (i x : ℕ) (y : ℕ → ℕ) := Paths R (width i) x y

variable {D : Diagram} {s t : ℕ}

theorem holds_later (base : Based D) (t i : ℕ) :
    Level D.R i (ratIndex t) (block t) := by
  refine ⟨fun j => ratIndex (mid t j),?_,?_⟩
  · intro a b h
    have e : mid t a = mid t b := rat_injective h
    simp only [mid,add_right_inj,one_div,inv_inj,add_left_inj,Nat.cast_inj] at e
    exact Fin.ext e
  intro k
  refine ⟨base.chain (by unfold mid; exact lt_add_of_pos_right _ (by positivity)),?_⟩
  intro j
  apply base.chain
  have h := one_div_le_one_div_of_le (show 0 < (3:ℚ) by norm_num)
    (show 3 ≤ (k.val:ℚ)+3 by simp)
  unfold mid
  linarith [place_lower t j]

theorem fails_earlier (hd : D.Rich) (base : Based D) (h : s < t) :
    ¬ Level D.R 0 (ratIndex t) (block s) := by
  rintro ⟨v,_,e⟩
  exact hd.noTriangle (e ⟨0,width_pos 0⟩).1 ((e ⟨0,width_pos 0⟩).2 ⟨0,width_pos 0⟩)
    (base.chain (place_upper h 0))

/-- An individual section is an intersection of a fixed decreasing
sequence of formulas. -/
def Section (R : ℕ → ℕ → Prop) (x : ℕ) (y : ℕ → ℕ) := ∀ i, Level R i x y

theorem push (hd : D.Rich) (base : Based D) (h : s < t) (i x : ℕ) :
    Level D.R (i+1) x (block s) → Level D.R i x (block t) :=
  shift hd base (block_ok _) (block_ok _) (block_earlier h) (width_pos i) le_rfl

theorem strict_section (hd : D.Rich) (base : Based D) (h : s < t) :
    (∀ x, Section D.R x (block s) → Section D.R x (block t)) ∧
    ∃ x, Section D.R x (block t) ∧ ¬ Section D.R x (block s) :=
  ⟨fun x hx i => push hd base h i x (hx (i+1)),
    ratIndex t,holds_later base t,fun H => fails_earlier hd base h (H 0)⟩

end OrderLaws.GraphLevels
end
end
