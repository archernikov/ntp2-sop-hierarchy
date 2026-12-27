module
public import OrderLaws.Choose

/-! # Finite chains and the cut in their middle -/
@[expose] public section
noncomputable section
namespace OrderLaws

def Increasing {X Y I : Type} [LT I] (R : X → Y → Prop) (u : I → Y) :=
  ∀ i j, i < j → (∀ x, R x (u i) → R x (u j)) ∧ (∃ x, R x (u j) ∧ ¬R x (u i))

theorem Increasing.select {X Y I J : Type} [Preorder I] [Preorder J]
    {R : X → Y → Prop} {u : I → Y} (h : Increasing R u)
    {s : J → I} (hs : StrictMono s) : Increasing R (u ∘ s) :=
  fun _ _ hi => h _ _ (hs hi)

theorem Increasing.cut {X Y : Type} {m : ℕ} (hm : 0 < m)
    {R : X → Y → Prop} {u : Fin (m+m) → Y} (h : Increasing R u) :
    ∃ x, (∀ i : Fin (m+m), i.val < m → ¬R x (u i)) ∧ ∀ i, m ≤ i.val → R x (u i) := by
  let a : Fin (m+m) := ⟨m-1,by omega⟩
  let b : Fin (m+m) := ⟨m,by omega⟩
  have hab : a < b := by change m - 1 < m; omega
  obtain ⟨x,yes,no⟩ := (h _ _ hab).2
  refine ⟨x,?_,?_⟩
  · intro i hi hy
    have hl : i ≤ a := by change i.val ≤ m-1; omega
    rcases hl.eq_or_lt with rfl|lt
    · exact no hy
    · exact no ((h _ _ lt).1 _ hy)
  · intro i hi
    have hl : b ≤ i := hi
    rcases hl.eq_or_lt with rfl|lt
    · exact yes
    · exact (h _ _ lt).1 _ yes

def watchSize (J : Type) (n : ℕ) := Nat.card J * (words (n+1) 1).ncard

theorem watch_size {J : Type} [Finite J] (D : Diagram) (n : ℕ) (X : J → ℕ) :
    (watch D n X).ncard ≤ watchSize J n :=
  (D.ball_size _ _ (Set.finite_range _)).trans (Nat.mul_le_mul_right _ (range_bound X))

theorem find_four {D : Diagram} {J K L : Type} [Finite J] [Finite L] {m n : ℕ}
    (size : Nat.card L + watchSize J n < m)
    (X : J → ℕ) (U : Fin (m+m) → K → ℕ) (sep : Separate U)
    (col : Fin (m+m) → L) :
    ∃ a b c d : Fin (m+m), a < b ∧ b.val < m ∧ m ≤ c.val ∧ c < d ∧
      col a = col b ∧ col c = col d ∧ Avoids (U ∘ quad a b c d) (watch D n X) := by
  let W := watch D n X
  have bound : Nat.card L + W.ncard < m :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (watch_size D n X) _) size
  have fin : W.Finite := D.ball_finite _ _ (Set.finite_range X)
  obtain ⟨a,b,_,hb,hab,eq,sa,sb⟩ :=
    safe_pair sep fin (Fin.castAdd m : Fin m → _) (Fin.strictMono_castAdd _).injective col bound
  obtain ⟨c,d,hc,_,hcd,eq',sc,sd⟩ :=
    safe_pair sep fin (Fin.natAdd m : Fin m → _) (Fin.strictMono_natAdd _).injective col bound
  refine ⟨a,b,c,d,hab,?_,?_,hcd,eq,eq',quad_avoids sa sb sc sd⟩
  · obtain ⟨i,rfl⟩ := hb
    exact i.isLt
  · obtain ⟨i,rfl⟩ := hc
    exact Nat.le_add_right m _

end OrderLaws
end
end
