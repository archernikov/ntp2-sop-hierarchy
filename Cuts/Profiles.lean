module
public import Cuts.Heights

/-!
All profiles, including infinite heights. A profile g records whether
level i holds at position q. A column true at every level has height
infinity. Truncating the columns lets us apply the finite construction
and realize all columns at once by saturation.
-/

open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

abbrev Admitted (g : ℚ → ℕ → Prop) : Prop := Allowed g

theorem Admitted.lower {g : ℚ → ℕ → Prop} (h : Admitted g) (q : ℚ) {i j : ℕ}
    (e : i ≤ j) : g q j → g q i := by
  induction e with
  | refl => exact id
  | step _ ih => exact fun u => ih (h.1 _ _ u)

theorem Admitted.truncate {g : ℚ → ℕ → Prop} (h : Admitted g) (K : ℕ) :
    ∃ d : ℚ → ℕ, (∀ q i, i < K → (g q i ↔ i < d q)) ∧
      ∀ q r, q < r → d q ≤ d r + 1 := by
  classical
  have he (q : ℚ) : ∃ j, ¬ (j < K ∧ g q j) := ⟨K,fun e => (lt_irrefl _) e.1⟩
  let d q := Nat.find (he q)
  have hd (q : ℚ) : d q ≤ K := Nat.find_min' (he q) (fun e => (lt_irrefl _) e.1)
  have spec (q : ℚ) (i : ℕ) (hi : i < K) : g q i ↔ i < d q := by
    constructor
    · intro hg
      by_contra hn
      have h' := le_of_not_gt hn
      exact Nat.find_spec (he q) ⟨lt_of_le_of_lt h' hi,h.lower q h' hg⟩
    · exact fun hi' => (not_not.mp (Nat.find_min (he q) hi')).2
  refine ⟨d,spec,?_⟩
  intro q r hr
  by_contra hn
  have e : d r+1 < d q := by omega
  have ek := e.trans_le (hd q)
  have hg := h.2 q r hr (d r) ((spec _ _ ek).mpr e)
  exact (lt_irrefl _) ((spec r _ (by omega)) |>.mp hg)

namespace Scale
variable {X Y : Type} {H : Scale X Y}

def Profile (H : Scale X Y) (x : X) (q : ℚ) (i : ℕ) :=
  H.p (i+1) x (H.c q)

theorem admitted (H : Scale X Y) (x : X) : Admitted (H.Profile x) :=
  ⟨fun q i => H.down (i+1) x (H.c q),fun q r h i => H.push (i+1) q r h x⟩

theorem realize_on (rev : H.Reversible) (mv : H.Moves) (s : Finset ℚ)
    (d : ℚ → ℕ) (hd : ∀ q r, q < r → d q ≤ d r + 1) :
    ∃ y, ∀ q ∈ s, ∀ i, H.Profile y q i ↔ i < d q := by
  classical
  let n := Fintype.card s
  let e : Fin n ≃o s := Fintype.orderIsoFinOfCardEq _ rfl
  let f (i : ℕ) := if h : i < n then d (e ⟨i,h⟩) else 0
  have hf (a b : ℕ) (hab : a < b) (hb : b < n) : f a ≤ f b + 1 := by
    have ha := hab.trans hb
    simp only [f,dite_eq_left ha,dite_eq_left hb]
    exact hd _ _ (e.strictMono (show (⟨a,ha⟩ : Fin n) < ⟨b,hb⟩ from hab))
  obtain ⟨x,hx⟩ := finite_heights rev f n hf
  have he : Shape (fun i : Fin n => pos i.val) (fun i => (e i).val) :=
    fun _ _ => pos_mono.lt_iff_lt.trans e.strictMono.lt_iff_lt.symm
  obtain ⟨y,hy⟩ := mv _ _ he x
  refine ⟨y,fun q hq i => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨q,hq⟩
  have h := (hy j (i+1)).symm.trans (hx j.val j.isLt i)
  simpa only [Profile,f,dite_eq_left j.isLt,Fin.eta,hj] using h

/-- The exact criterion on the entire rational sequence. -/
theorem profiles {L : Language.{0,0}} {M α : Type} [L.Structure M]
    {H : Scale (α → M) Y} (rev : H.Reversible) (mv : H.Moves)
    (hu : ∀ i, Uniform L (H.p i)) (sat : CountSat L M) (g : ℚ → ℕ → Prop) :
    (∃ x, ∀ q i, H.Profile x q i ↔ g q i) ↔ Admitted g := by
  constructor
  · rintro ⟨x,hx⟩
    rw [← show H.Profile x = g from funext fun q => funext fun i => propext (hx q i)]
    exact H.admitted x
  intro hg
  let P (d : ℚ × ℕ) (x : α → M) := g d.1 d.2 ↔ H.Profile x d.1 d.2
  have hp (d : ℚ × ℕ) : WithParams L (P d) :=
    ((hu (d.2+1)).fixed (H.c d.1)).compare _
  obtain ⟨x,hx⟩ := sat P hp (by
    intro s
    obtain ⟨d,h₁,h₂⟩ := hg.truncate (s.sup Prod.snd + 1)
    obtain ⟨y,hy⟩ := realize_on rev mv (s.image Prod.fst) d h₂
    exact ⟨y,fun p h => (h₁ p.1 p.2 (Nat.lt_succ_of_le (Finset.le_sup h))).trans
      (hy _ (Finset.mem_image_of_mem _ h) _).symm⟩)
  exact ⟨x,fun q i => (hx (q,i)).symm⟩

end Scale
end
end SimplicityViaCuts
