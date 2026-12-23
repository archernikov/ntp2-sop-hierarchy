module
public import Cuts.Reversal

/-!
A finite construction of all admissible height lists. At each stage
we keep a consecutive run of low values followed by an infinite tail
of infinite values. If the next desired value is i+1, pass a true
instance of level i to the left through the low run by adjacent
reversals. The resulting run has height i everywhere except at its
first position, which has height i+1. This avoids block majorities.
-/

namespace SimplicityViaCuts.Scale
@[expose] public section
variable {X Y : Type} {H : Scale X Y}
  {x y z : X} {a b i t d : ℕ}

def Value (H : Scale X Y) (x : X) (t d : ℕ) :=
  ∀ i, H.TrueAt x t i ↔ i < d

theorem EqualAt.trans (h : H.EqualAt x y t) (g : H.EqualAt y z t) : H.EqualAt x z t :=
  fun i => (h i).trans (g i)

theorem Value.move (h : H.Value x t d) (e : H.EqualAt x y t) : H.Value y t d :=
  fun i => (e i).symm.trans (h i)

theorem TrueAt.weaken (h : H.TrueAt x t i) (he : d ≤ i) : H.TrueAt x t d :=
  H.lower (Nat.succ_le_succ he) h

theorem TrueAt.later (h : H.TrueAt x a (i+1)) (he : a < b) : H.TrueAt x b i :=
  H.push (i+1) _ _ (pos_mono he) x h

/-- A decrease across level i has to be from i+1 to i. -/
theorem drop (he : a < b) (hp : H.TrueAt x a i) (hn : ¬ H.TrueAt x b i) :
    H.Value x a (i+1) ∧ H.Value x b i := by
  constructor
  · intro j
    constructor
    · intro hj
      by_contra h
      exact hn ((hj.weaken (by omega : i+1 ≤ j)).later he)
    · exact fun h => hp.weaken (by omega)
  · intro j
    constructor
    · intro hj
      by_contra h
      exact hn (hj.weaken (by omega))
    · exact fun h => (hp.weaken (by omega : j+1 ≤ i)).later he

theorem pass_left (rev : H.Reversible) (hab : a ≤ b)
    (hl : ∀ t, a ≤ t → t < b → ¬ H.TrueAt x t i) (hr : H.TrueAt x b i) :
    ∃ y, H.TrueAt y a i ∧ (∀ t, a < t → t ≤ b → H.Value y t i) ∧
      ∀ t, t < a ∨ b < t → H.EqualAt x y t := by
  induction hab generalizing x with
  | refl => exact ⟨x,hr,fun _ h e => (h.not_ge e).elim,fun _ _ _ => Iff.rfl⟩
  | @step b hab ih =>
    obtain ⟨v,hv,hn,he⟩ := rev x b i (hl b hab (by omega)) hr
    have hval := (drop (Nat.lt_succ_self b) hv hn).2
    obtain ⟨y,hy,hu,hs⟩ := ih (x := v) (fun t ht e h =>
      hl t ht (by omega) ((he t (.inl e) i).mpr h)) hv
    refine ⟨y,hy,?_,fun t ht => (he t (ht.imp_left (fun h => h.trans_le hab))).trans
      (hs t (ht.imp_right (fun h => (Nat.lt_succ_self _).trans h)))⟩
    intro t ht htb
    rcases htb.eq_or_lt with rfl|h
    · exact hval.move (hs _ (.inr (by omega)))
    · exact hu _ ht (by omega)

theorem initial (H : Scale X Y) (n : ℕ) :
    ∃ x, (∀ t, t < n+1 → H.Value x t 0) ∧
      ∀ t, n+1 ≤ t → ∀ i, H.TrueAt x t i := by
  obtain ⟨u,hu,hu'⟩ := exists_between (pos_mono (Nat.lt_succ_self n))
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  obtain ⟨x,hx,hn⟩ := H.gap _ _ hv
  refine ⟨x,?_,?_⟩
  · intro t ht i
    have h : pos t < u := lt_of_le_of_lt (pos_mono.monotone (by omega : t ≤ n)) hu
    exact iff_of_false (fun he => hn (H.push 0 _ _ h x (H.lower (by omega : 1 ≤ i+1) he)))
      (Nat.not_lt_zero _)
  · intro t ht i
    exact H.push (i+1) _ _ (hv'.trans_le (pos_mono.monotone ht)) x (hx _)

/-- The first k positions have their prescribed heights. Positions
from k up to b have the common lower value d, and all remaining
positions satisfy every level. -/
def Stage (H : Scale X Y) (f : ℕ → ℕ) (n k : ℕ) :=
  ∃ (x : X) (b d : ℕ), n ≤ b ∧
    (∀ t, t < k → H.Value x t (f t)) ∧
    (∀ t, k ≤ t → t < b → H.Value x t d) ∧
    (∀ t, b ≤ t → ∀ i, H.TrueAt x t i) ∧
    ∀ t, k ≤ t → t < n → d ≤ f t

theorem build (rev : H.Reversible) (f : ℕ → ℕ) (n : ℕ)
    (had : ∀ a b, a < b → b < n → f a ≤ f b + 1) (k : ℕ) (hk : k ≤ n) :
    H.Stage f n k := by
  induction k with
  | zero =>
    obtain ⟨x,hx,hy⟩ := H.initial n
    exact ⟨x,n+1,0,by omega,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => hx _,hy,fun _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨x,b,d,hb,hx,hl,hr,hd⟩ := ih (by omega)
    have hdk := hd k le_rfl (by omega)
    rcases hdk.eq_or_lt with h|h
    · refine ⟨x,b,d,hb,?_,fun t ht => hl t (by omega),hr,fun t ht => hd t (by omega)⟩
      intro t ht
      rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with rfl|e
      · rw [← h]
        exact hl _ le_rfl (by omega)
      · exact hx _ e
    obtain ⟨i,hi⟩ : ∃ i, f k = i+1 := ⟨f k - 1,by omega⟩
    have hkb : k < b := by omega
    obtain ⟨y,hy,hs,he⟩ := pass_left rev hkb.le (fun t ht htb h' =>
      (show ¬ i < d by omega) ((hl t ht htb i).mp h')) (hr b le_rfl i)
    have hn : ¬ H.TrueAt y b i := fun h' => (lt_irrefl i) ((hs b hkb le_rfl i).mp h')
    refine ⟨y,b+1,i,by omega,?_,fun t ht htb => hs t ht (by omega),
      fun t ht j => (he t (.inr ht) j).mp (hr t (by omega) j),?_⟩
    · intro t ht
      rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with rfl|e
      · rw [hi]
        exact (drop hkb hy hn).1
      · exact (hx _ e).move (he _ (.inl e))
    · intro t ht hn'
      have := had k t ht hn'
      omega

theorem finite_heights (rev : H.Reversible) (f : ℕ → ℕ) (n : ℕ)
    (had : ∀ a b, a < b → b < n → f a ≤ f b + 1) :
    ∃ x, ∀ t < n, H.Value x t (f t) := by
  obtain ⟨x,_,_,_,h,_⟩ := build rev f n had n le_rfl
  exact ⟨x,h⟩

end
end SimplicityViaCuts.Scale
