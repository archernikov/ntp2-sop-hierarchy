module
public import OrderLaws.NoSplit

/-!
# Turning differing columns into separated binary choices

For each transversal we record the set of attainable vectors of
quantized statistics, ranging over a fixed list of witnesses. Equal
records let us move a vector to the reference transversal.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
open Signs

variable {I J A L : Type} {n b k r N : ℕ} {μ : Law World} {ε : ℝ}

def options (μ : Law World) (bin : Law World → (I ⊕ J → ℕ) → L) (x : A → I → ℕ)
    (y : Fin b → Fin N → J → ℕ) (f : Fin b → Fin N) : Set (Fin b → L) :=
  {v | ∃ a, ∀ i, bin μ (Sum.elim (x a) (y i (f i))) = v i}

def CanMove (μ : Law World) (n : ℕ) (ε : ℝ) (x : A → I → ℕ)
    (y : Fin b → Fin k → J → ℕ) (z : Fin k) :=
  ∀ a (f : Fin b → Fin k), ∃ a', ∀ i, Close μ n ε
    (Sum.elim (x a) (y i (f i))) (Sum.elim (x a') (y i z))

theorem canMove_of_options {bin : Law World → (I ⊕ J → ℕ) → L}
    (small : ∀ μ u v, bin μ u = bin μ v → Close μ n ε u v)
    {x : A → I → ℕ} {y : Fin b → Fin N → J → ℕ} {e : Fin b → Fin k → Fin N}
    (h : ∀ f g : Fin b → Fin k, options μ bin x y (fun i => e i (f i)) =
      options μ bin x y (fun i => e i (g i))) (z : Fin k) :
    CanMove μ n ε x (fun i => y i ∘ e i) z := by
  intro a f
  let v (i) := bin μ (Sum.elim (x a) (y i (e i (f i))))
  have hv : v ∈ options μ bin x y (fun i => e i (f i)) := ⟨a,fun _ => rfl⟩
  rw [h f (fun _ => z)] at hv
  obtain ⟨a',ha'⟩ := hv
  exact ⟨a',fun i => small _ _ _ (ha' i).symm⟩

theorem CanMove.select {x : A → I → ℕ} {y : Fin b → Fin k → J → ℕ} {z : Fin k}
    (h : CanMove μ n ε x y z) {s : Fin r → Fin b} (hs : Function.Injective s) :
    CanMove μ n ε x (y ∘ s) z := by
  intro a f
  obtain ⟨a',ha'⟩ := h a (Function.extend s f (fun _ => z))
  refine ⟨a',fun i => ?_⟩
  have hi := ha' (s i)
  rw [hs.extend_apply] at hi
  exact hi

private theorem two_options (x : I → ℕ) (y : Fin k → J → ℕ) (z : Fin k)
    (bad : ¬∀ j, Close μ n (4*ε) (Sum.elim x (y z)) (Sum.elim x (y j))) :
    ∃ (t : TestOn (I ⊕ J) n) (m : ℝ) (f : Bool → Fin k), |m| ≤ 1 ∧
      ∀ e : Bool, let v := stats μ n (Sum.elim x (y (f e))) t
                  if e then m + 2*ε ≤ v else v + 2*ε ≤ m := by
  unfold Close at bad
  push Not at bad
  obtain ⟨j,t,h⟩ := bad
  let a := stats μ n (Sum.elim x (y z)) t
  let b := stats μ n (Sum.elim x (y j)) t
  change 4*ε < |a-b| at h
  have ha : |a| ≤ 1 := stats_bd _ _ _ _
  have hb : |b| ≤ 1 := stats_bd _ _ _ _
  rw [abs_le] at ha hb
  have bound : |(a+b)/2| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rcases le_total a b with ab|ba
  · rw [abs_of_nonpos (sub_nonpos.mpr ab)] at h
    refine ⟨t,(a+b)/2,(fun e => if e then j else z),bound,?_⟩
    rintro (_|_)
    · change a + 2*ε ≤ _
      linarith
    · change _ ≤ b
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr ba)] at h
    refine ⟨t,(a+b)/2,(fun e => if e then z else j),bound,?_⟩
    rintro (_|_)
    · change b + 2*ε ≤ _
      linarith
    · change _ ≤ a
      linarith

/-- A sufficiently long regular array has a row with close statistics
relative to the chosen witness. -/
theorem close_row_size (I J : Type) [Finite I] [Finite J] (n : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hu : ε ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ (μ : Law World) (A : Type) (k : ℕ)
      (x : A → I → ℕ) (y : Fin r → Fin k → J → ℕ) (z : Fin k),
      CanMove μ n ε x y z → ∀ a, ∃ i, ∀ j,
      Close μ n (4*ε) (Sum.elim (x a) (y i z)) (Sum.elim (x a) (y i j)) := by
  obtain ⟨r,hr,h⟩ := no_split I J n ε hε hu
  refine ⟨r,hr,?_⟩
  intro μ A k x y z transfer a
  by_contra hno
  have bad (i) := two_options (μ := μ) (n := n) (ε := ε) (x a) (y i) z
    (fun ht => hno ⟨i,ht⟩)
  choose t m f hb hs using bad
  have moved (s : Choices r) := transfer a (fun i => f i (s i))
  choose which close using moved
  apply h μ t m (fun i => y i z) (x ∘ which) hb
  intro s i
  have b := hs i (s i)
  have c := abs_le.mp (close s i (t i))
  dsimp only [Function.comp_apply] at b ⊢
  by_cases hi : s i = true
  · rw [ite_eq_left hi] at b ⊢
    linarith
  · rw [ite_eq_right hi] at b ⊢
    linarith

end OrderLaws
end
end
