module
public import OrderLaws.Placement

/-! # The order statistics do not admit arbitrarily large separated arrays -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Signs
variable {I J : Type} {n r : ℕ}

/-- The selected test at each parameter has a fixed threshold. Each
binary pattern must be realized with a specified margin. -/
def Splits (μ : Law World) (n : ℕ) (ε : ℝ) (t : Fin r → TestOn (I ⊕ J) n)
    (m : Fin r → ℝ) (y : Fin r → J → ℕ) (x : Choices r → I → ℕ) :=
  ∀ (s : Choices r) i,
    let v := stats μ n (Sum.elim (x s) (y i)) (t i)
    if s i then m i + ε ≤ v else v + ε ≤ m i

theorem no_split (I J : Type) [Finite I] [Finite J] (n : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hu : ε ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ (μ : Law World) (t : Fin r → TestOn (I ⊕ J) n)
      (m : Fin r → ℝ) (y : Fin r → J → ℕ) (x : Choices r → I → ℕ),
      (∀ i, |m i| ≤ 1) → ¬Splits μ n ε t m y x := by
  obtain ⟨r,hr,h⟩ := impossible (Ω := World) (ε/2) (by linarith) (by linarith)
    (Placement.coefficient I J) (Placement.degree I)
  refine ⟨r,hr,?_⟩
  intro μ t m y x bm sep
  let a (s) (i) := (t i).atTuple (Sum.elim (x s) (y i))
  let V (o : World) (s : Choices r) (i : Fin r) := (1/2:ℝ) * ((a s i).pay o - m i)
  apply h μ V
  · intro o s i
    obtain ⟨lo,hi⟩ := abs_le.mp ((a s i).bd o)
    obtain ⟨ml,mh⟩ := abs_le.mp (bm i)
    unfold V
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro s i
    have e : μ.ev (fun o => V o s i) = (1/2:ℝ) * (μ.ev (a s i).pay - m i) := by
      unfold V
      rw [μ.ev_mul,μ.ev_shift]
    rw [e]
    have b := sep s i
    change (if s i then m i + ε ≤ μ.ev (a s i).pay else μ.ev (a s i).pay + ε ≤ m i) at b
    unfold spin
    cases hb : s i <;> simp [hb] at b ⊢ <;> linarith
  · exact fun o => Placement.range_bound hr o x y t (fun i b => (1/2:ℝ) * (b - m i))

end OrderLaws
end
end
