module
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Fintype.Basic

/-!
An idempotent transition K assigns an ultrafilter to each state.
Drawing twice and retaining the second draw gives K again.
We keep the list of draws and the last state in a finite walk.
-/
open Filter

namespace SimplicityViaCuts
@[expose] public section
variable {S X Y : Type}

theorem ev_bind {u : Ultrafilter X} {f : X → Ultrafilter Y} {P : Y → Prop} :
    (∀ᶠ y in u.bind f, P y) ↔ ∀ᶠ x in u, ∀ᶠ y in f x, P y := Iff.rfl

theorem ev_map {u : Ultrafilter X} {f : X → Y} {P : Y → Prop} :
    (∀ᶠ y in u.map f, P y) ↔ ∀ᶠ x in u, P (f x) := Iff.rfl

theorem ev_list {u : Ultrafilter X} {P : Y → X → Prop} (l : List Y)
    (h : ∀ y ∈ l, ∀ᶠ x in u, P y x) : ∀ᶠ x in u, ∀ y ∈ l, P y x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ _ hy => by cases hy
  | cons y l ih =>
    refine ((h y (by simp)).and (ih (fun z hz => h z (by simp [hz])))).mono ?_
    intro x h' z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h'.1
    · exact h'.2 z hz

/-- An idempotent transition, in conditional form. -/
def Idem (K : S → Ultrafilter S) : Prop :=
  ∀ (s : S) (P : S → Prop), (∀ᶠ t in K s, ∀ᶠ u in K t, P u) ↔ ∀ᶠ t in K s, P t

def Stationary (K : S → Ultrafilter S) (B : Ultrafilter S) : Prop :=
  ∀ P : S → Prop, (∀ᶠ s in B, ∀ᶠ t in K s, P t) ↔ ∀ᶠ s in B, P s

noncomputable def walk (K : S → Ultrafilter S) : ℕ → S → Ultrafilter (List S × S)
  | 0, s => pure ([],s)
  | n+1, s => (K s).bind fun t =>
      (walk K n t).map fun p => (t :: p.1,p.2)

variable {K : S → Ultrafilter S} {s : S} {m n : ℕ}
    {Q : List S × S → Prop} {P : S → Prop}

theorem walk_zero : (∀ᶠ p in (walk K 0 s).toFilter, Q p) ↔ Q ([],s) := by
  rw [walk]
  exact Iff.rfl

theorem walk_succ : (∀ᶠ p in (walk K (n+1) s).toFilter, Q p) ↔
    ∀ᶠ t in K s, ∀ᶠ p in (walk K n t).toFilter, Q (t :: p.1,p.2) := by
  rw [walk]
  exact Iff.rfl

theorem walk_add : (∀ᶠ p in (walk K (m+n) s).toFilter, Q p) ↔
    ∀ᶠ p in (walk K m s).toFilter, ∀ᶠ q in (walk K n p.2).toFilter, Q (p.1 ++ q.1,q.2) := by
  induction m generalizing s Q with
  | zero => rw [Nat.zero_add,walk_zero]; simp
  | succ m ih =>
    rw [Nat.succ_add,walk_succ,walk_succ]
    exact eventually_congr (Eventually.of_forall fun t => ih (s := t)
      (Q := fun p => Q (t :: p.1,p.2)))

theorem walk_length (K : S → Ultrafilter S) (s : S) (n : ℕ) :
    ∀ᶠ p in (walk K n s).toFilter, p.1.length = n := by
  induction n generalizing s with
  | zero => exact walk_zero.mpr rfl
  | succ n ih =>
    exact walk_succ.mpr (Eventually.of_forall fun t =>
      (ih t).mono fun p hp => congrArg Nat.succ hp)

theorem walk_trunc {P : List S → Prop}
    (down : ∀ a b, P (a ++ b) → P a)
    (h : ∀ᶠ p in (walk K n s).toFilter, P p.1) (le : m ≤ n) :
    ∀ᶠ p in (walk K m s).toFilter, P p.1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  exact (walk_add.mp h).mono fun p hp => by
    obtain ⟨q,hq⟩ := hp.exists
    exact down _ q.1 hq

theorem walk_step {P : S → Prop} (h : P s)
    (step : ∀ t, P t → ∀ᶠ u in K t, P u) (n : ℕ) :
    ∀ᶠ p in (walk K n s).toFilter, P p.2 ∧ ∀ t ∈ p.1, P t := by
  induction n generalizing s with
  | zero => exact walk_zero.mpr ⟨h,by simp⟩
  | succ n ih =>
    refine walk_succ.mpr ((step s h).mono fun t ht =>
      (ih ht).mono fun p hp => ⟨hp.1,?_⟩)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ht
    · exact hp.2 _ hu

theorem Idem.advance (e : Idem K) (h : ∀ᶠ t in K s, P t) :
    ∀ᶠ t in K s, P t ∧ ∀ᶠ u in K t, P u :=
  h.and ((e s P).mpr h)

theorem Idem.every (e : Idem K) (h : ∀ᶠ t in K s, P t) (n : ℕ) :
    ∀ᶠ p in (walk K n s).toFilter, ∀ t ∈ p.1, P t := by
  induction n generalizing s with
  | zero => exact walk_zero.mpr (by simp)
  | succ n ih =>
    refine walk_succ.mpr ((e.advance h).mono fun t ht =>
      (ih ht.2).mono fun p hp u hu => ?_)
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ht.1
    · exact hp _ hu

theorem Idem.last (e : Idem K) : (∀ᶠ p in (walk K (n+1) s).toFilter, P p.2) ↔
    ∀ᶠ t in K s, P t := by
  induction n generalizing s with
  | zero => rw [walk_succ]; simp only [walk_zero]
  | succ n ih =>
    rw [walk_succ, ← e s P]
    exact eventually_congr (Eventually.of_forall fun t => ih (s := t))

theorem Idem.skip (e : Idem K) :
    (∀ᶠ t in K s, ∀ᶠ p in (walk K (n+1) t).toFilter, Q p) ↔
    ∀ᶠ p in (walk K (n+1) s).toFilter, Q p := by
  simp only [walk_succ]
  exact e _ _

end
end SimplicityViaCuts
