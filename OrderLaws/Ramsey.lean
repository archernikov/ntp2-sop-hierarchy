module
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Finite Ramsey theorem for increasing tuples

First stabilize the color of the last point along a free ultrafilter.
A diagonal sequence turns these eventual values into identities. A
second application of finite-color compactness gives the finite theorem.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Ramsey
open Filter
open scoped Classical
variable {K : Type} [Finite K]

private abbrev F := (hyperfilter ℕ).toFilter

private theorem constant (c : ℕ → K) : ∃ a, ∀ᶠ n in F, c n = a := by
  by_contra h
  have ev : ∀ᶠ n in F, ∀ a, c n ≠ a :=
    eventually_all.mpr fun a => Ultrafilter.eventually_not.mpr fun e => h ⟨a,e⟩
  obtain ⟨n,h'⟩ := ev.exists
  exact h' (c n) rfl

private theorem above (a : ℕ) : ∀ᶠ n in F, a < n :=
  (eventually_gt_atTop a).filter_mono Nat.hyperfilter_le_atTop

private def sequence (step : (n : ℕ) → (Fin n → ℕ) → ℕ) (n : ℕ) : ℕ :=
  step n (fun i => sequence step i.val)
termination_by n
decreasing_by exact i.isLt

theorem infinite (k : ℕ) (c : (Fin k → ℕ) → K) :
    ∃ (s : ℕ → ℕ) (a : K), StrictMono s ∧
      ∀ t : Fin k → ℕ, StrictMono t → c (s ∘ t) = a := by
  induction k with
  | zero =>
    exact ⟨id,c Fin.elim0,strictMono_id,fun _ _ => congrArg c (Subsingleton.elim _ _)⟩
  | succ k ih =>
    have last (x : Fin k → ℕ) : ∃ a, ∀ᶠ n in F, c (Fin.snoc x n) = a :=
      constant (fun n => c (Fin.snoc x n))
    choose d hd using last
    have next (n : ℕ) (u : Fin n → ℕ) : ∃ m : ℕ,
        (∀ i, u i < m) ∧ ∀ t : Fin k → Fin n, c (Fin.snoc (u ∘ t) m) = d (u ∘ t) := by
      have a : ∀ᶠ m in F, ∀ i, u i < m := eventually_all.mpr fun i => above _
      have b : ∀ᶠ m in F, ∀ t : Fin k → Fin n, c (Fin.snoc (u ∘ t) m) = d (u ∘ t) :=
        eventually_all.mpr fun t => hd _
      exact (a.and b).exists
    choose step hs using next
    let g := sequence step
    have eq (n) : g n = step n (g ∘ Fin.val) := by unfold g; rw [sequence]; rfl
    have inc : StrictMono g := by
      intro n m h
      rw [eq m]
      exact (hs m (g ∘ Fin.val)).1 ⟨n,h⟩
    obtain ⟨s,a,strict,fix⟩ := ih (fun x => d (g ∘ x))
    refine ⟨g ∘ s,a,inc.comp strict,?_⟩
    intro t ht
    let b := s ∘ t
    let m := b (Fin.last k)
    let v : Fin k → Fin m := fun i => ⟨b i.castSucc,(strict.comp ht) (Fin.castSucc_lt_last i)⟩
    have h : c (Fin.snoc (g ∘ Fin.init b) (g m)) = d (g ∘ Fin.init b) := by
      rw [eq m]
      exact (hs m (g ∘ Fin.val)).2 v
    unfold m at h
    rw [← Fin.comp_snoc,Fin.snoc_init_self] at h
    exact h.trans (fix (t ∘ Fin.castSucc) (ht.comp Fin.strictMono_castSucc))

theorem finite (K : Type) [Finite K] (k r : ℕ) :
    ∃ N : ℕ, ∀ c : (Fin k → Fin N) → K,
      ∃ (s : Fin r → Fin N) (a : K), StrictMono s ∧
        ∀ t : Fin k → Fin r, StrictMono t → c (s ∘ t) = a := by
  by_contra h
  push Not at h
  choose c hc using h
  let col (x : Fin k → ℕ) (N : ℕ) :=
    if ht : ∀ i, x i < N then c N (fun i => ⟨x i,ht i⟩) else c 1 (fun _ => 0)
  choose d hd using (fun x => constant (col x))
  obtain ⟨s,a,hs,ha⟩ := infinite k d
  have inRange : ∀ᶠ N in F, ∀ i : Fin r, s i < N := eventually_all.mpr fun i => above _
  have ev : ∀ᶠ N in F, ∀ t : Fin k → Fin r, StrictMono t →
      col (s ∘ Fin.val ∘ t) N = a := by
    apply eventually_all.mpr
    intro t
    exact (hd (s ∘ Fin.val ∘ t)).mono fun _ h' ht =>
      h'.trans (ha (Fin.val ∘ t) (Fin.val_strictMono.comp ht))
  obtain ⟨N,hN,eq⟩ := (inRange.and ev).exists
  let u : Fin r → Fin N := fun i => ⟨s i,hN i⟩
  have hu : StrictMono u := fun _ _ hij => hs (Fin.val_strictMono hij)
  obtain ⟨t,ht,bad⟩ := hc N u a hu
  have good := eq t ht
  unfold col at good
  rw [dite_eq_left (show ∀ i, (s ∘ Fin.val ∘ t) i < N from fun i => hN _)] at good
  exact bad good

def two {I : Type} (a b : I) (i : Fin 2) := if i = 0 then a else b

theorem two_inc {I : Type} [Preorder I] {a b : I} (h : a < b) :
    StrictMono (two a b) := by
  intro i j hij
  rw [show i = 0 by omega,show j = 1 by omega]
  exact h

theorem pairs (K : Type) [Finite K] (r : ℕ) :
    ∃ N : ℕ, ∀ c : Fin N → Fin N → K, ∃ (s : Fin r → Fin N) (a : K),
      StrictMono s ∧ ∀ i j, i < j → c (s i) (s j) = a := by
  obtain ⟨N,hN⟩ := finite K 2 r
  refine ⟨N,fun c => ?_⟩
  obtain ⟨s,a,hs,ha⟩ := hN (fun t => c (t 0) (t 1))
  exact ⟨s,a,hs,fun i j hij => ha (two i j) (two_inc hij)⟩

end OrderLaws.Ramsey
end
end
