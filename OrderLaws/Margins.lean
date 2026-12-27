module
public import OrderLaws.Law
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The mesh sizes and the error bounds

For n positive, the number of n-ary relation symbols is N(n),
and the error bound at n+1 is 1/(4 N(n)). The initial value N(0)
is only a device to implement the recursion with error 1/100 at n=1.
-/
@[expose] public section
noncomputable section
namespace OrderLaws

def gap (δ : ℝ) (m : ℕ) := δ ^ (4^m : ℕ)

theorem gap_succ (δ : ℝ) (m : ℕ) : gap δ (m+1) = gap δ m ^ 4 := by
  rw [gap, gap, pow_succ 4, pow_mul]

theorem gap_pos {δ : ℝ} (d : 0 < δ) (m : ℕ) : 0 < gap δ m := pow_pos d _

theorem gap_anti {δ : ℝ} (d : 0 < δ) (u : δ ≤ 1) : Antitone (gap δ) := by
  intro m n h
  exact pow_le_pow_of_le_one d.le u (Nat.pow_le_pow_right (by decide) h)

theorem gap_le {δ : ℝ} (d : 0 < δ) (u : δ ≤ 1) (m : ℕ) : gap δ m ≤ δ := by
  simpa [gap] using gap_anti d u (Nat.zero_le m)

def mesh : ℕ → ℕ
  | 0 => 25
  | n+1 => 4 * (n+1).factorial * (4 * mesh n) ^ (4^(n+1))

def funds : ℕ → ℝ
  | 0 => 1/100
  | n+1 => 1 / (4 * (mesh n : ℝ))

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [mesh]
    have := Nat.factorial_pos (n+1)
    positivity

theorem funds_pos (n : ℕ) : 0 < funds n := by
  cases n with
  | zero => rw [funds]; norm_num
  | succ n => rw [funds]; have := mesh_pos n; positivity

theorem mesh_eq {n : ℕ} (h : 0 < n) :
    16 * (n.factorial : ℝ) * funds (n+1) = gap (funds n) n := by
  cases n with
  | zero => omega
  | succ n =>
    have hN : (0:ℝ) < mesh n := by exact_mod_cast mesh_pos n
    have hf : (0:ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [funds, mesh, gap, funds, div_pow, one_pow]
    push_cast
    field_simp
    ring

theorem funds_gap {n : ℕ} (hn : 0 < n) :
    16 * funds (n+1) ≤ gap (funds n) n := by
  rw [← mesh_eq hn]
  have h : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos _
  nlinarith [funds_pos (n+1)]

theorem funds_small (n : ℕ) : funds n ≤ 1/100 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases e : n = 0
    · subst n; norm_num [funds, mesh]
    · linarith [funds_gap (Nat.pos_of_ne_zero e),
        gap_le (funds_pos n) (show funds n ≤ 1 by linarith) n]

theorem gap_decreases (n : ℕ) : Antitone (gap (funds n)) :=
  gap_anti (funds_pos n) (by linarith [funds_small n])

theorem gap_small (n k : ℕ) : gap (funds n) k ≤ funds n :=
  gap_le (funds_pos n) (by linarith [funds_small n]) k

theorem funds_next {n : ℕ} (h : 0 < n) : 16 * funds (n+1) ≤ funds n :=
  (funds_gap h).trans (gap_small n n)

theorem funds_anti : Antitone funds := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases h : 0 < n
  · linarith [funds_next h, funds_pos n]
  · have e : n = 0 := by omega
    rw [e, funds, funds, mesh]
    norm_num

end OrderLaws
end
end
