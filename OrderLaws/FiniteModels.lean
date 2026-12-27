module
public import OrderLaws.Countable

/-!
# Finite diagrams in an arbitrary model of the universal theory

Give the elements of a finite set distinct natural-number names.
Represent an undefined function value by a number outside that set of
names. The universal sentences then yield admissibility at each level.
-/

@[expose] public section
noncomputable section
namespace OrderLaws.Schemes
open FirstOrder FirstOrder.Language Diagram
open scoped Classical

variable {M : Type*}

/-- The map x sends each name in S to the corresponding element of the
finite subset. The map lab sends all other elements outside S. -/
theorem names_for [Nonempty M] (F : Finset M) :
    ∃ (S : Set ℕ) (lab : M → ℕ) (x : ℕ → M),
      S.Finite ∧ (∀ a ∈ F, lab a ∈ S ∧ x (lab a) = a) ∧
        ∀ i ∈ S, ∀ a, lab a = i ↔ a = x i := by
  let e := Fintype.equivFin ↥F
  let k := Fintype.card ↥F
  let lab (a : M) := if h : a ∈ F then (e ⟨a,h⟩).val else k
  let x (i : ℕ) := if h : i < k then (e.symm ⟨i,h⟩).val else Classical.ofNonempty
  let S := Set.range (Fin.val : Fin k → ℕ)
  have inside (a : M) (h : a ∈ F) : lab a ∈ S ∧ x (lab a) = a := by
    simp only [lab,dite_eq_left h]
    refine ⟨⟨_,rfl⟩,?_⟩
    unfold x
    rw [dite_eq_left (e ⟨a,h⟩).isLt]
    simp
  refine ⟨S,lab,x,Set.finite_range _,inside,?_⟩
  rintro _ ⟨i,rfl⟩ a
  constructor
  · intro h
    have ha : a ∈ F := by
      by_contra no
      simp only [lab,dite_eq_right no] at h
      exact i.isLt.ne h.symm
    rw [← h,(inside a ha).2]
  · rintro rfl
    simp [x,lab,i.isLt]

variable [s : LStar.Structure M]

def record (lab : M → ℕ) (x : ℕ → M) : Diagram where
  f i j a := lab (s.funMap (Unary.op ⟨i,j⟩) (fun _ => x a))
  yes a := if h : a.valid then s.RelMap (Predicate.tag a.tag h) (x ∘ a.arg) else False

variable {S C : Set ℕ} {lab : M → ℕ} {x : ℕ → M}

theorem record_iff (i : ℕ) (j : Fin i) (a b : ℕ)
    (hx : ∀ m ∈ S, ∀ z, lab z = m ↔ z = x m) (hb : b ∈ S) :
    (record lab x).f i j a = b ↔
      s.funMap (Unary.op ⟨i,j⟩) (fun _ => x a) = x b :=
  hx b hb _

theorem record_realize [Finite ↥C] (n : ℕ)
    (hx : ∀ i ∈ S, ∀ a, lab a = i ↔ a = x i) (hc : C ⊆ S) :
    (diagram (record lab x) C n).Realize (x ∘ Subtype.val) := by
  rw [diagram,Formula.realize_inf,reduced,Formula.realize_inf,distinct_iff,
    Formula.realize_inf]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j h
    apply Subtype.ext
    exact ((hx i (hc i.2) _).mpr rfl).symm.trans ((hx j (hc j.2) _).mpr h)
  · simp only [relations,Formula.realize_iInf,Transfer.literal_iff]
    intro t
    dsimp only [record]
    rw [dite_eq_left (t.mem Subtype.val).1]
    rfl
  all_goals
    simp only [equations,Formula.realize_iInf]
    intro i j a b
    have eq :
        (equation i j a b).Realize (x ∘ Subtype.val) ↔ (record lab x).f i j a = b := by
      rw [equation,Formula.realize_equal]
      exact (record_iff _ _ _ _ hx (hc b.property)).symm
    by_cases h : (record lab x).f _ j a = b <;> simp [eq,h]

theorem record_rule (h : M ⊨ universal)
    (hx : ∀ i ∈ S, ∀ a, lab a = i ↔ a = x i) (n : ℕ) :
    (record lab x).Rule S n := by
  intro C A hf hc size ha
  let := Set.finite_coe_iff.mpr hf
  have pos : 0 < n := ((Set.ncard_pos hf).mpr (Set.nonempty_of_ssubset' ha)).trans_le size
  have ok : condition (record lab x) C n := by
    by_contra fail
    have bad : M ⊨ forbid (record lab x) C n :=
      h.realize_of_mem _ ⟨_,C,n,inferInstance,pos,size,fail,rfl⟩
    exact (forbid_iff _ _ _).mp bad _ (record_realize n hx hc)
  exact ok A ha

variable {N : Type*} [t : LStar.Structure N]

/-- Agreement on relations and defined function values below a finite level. -/
structure Agrees (F : Finset M) (n : ℕ) (g : M → N) : Prop where
  inj : Set.InjOn g F
  func : ∀ (a : Op), a.1 < n → ∀ u : Fin 1 → M, u 0 ∈ F →
    s.funMap (Unary.op a) u ∈ F →
    g (s.funMap (Unary.op a) u) = t.funMap (Unary.op a) (g ∘ u)
  rel : ∀ r : Tag, ∀ h : r.valid, r.level < n → ∀ u : Fin r.ar → M, (∀ j, u j ∈ F) →
    (t.RelMap (Predicate.tag r h) (g ∘ u) ↔ s.RelMap (Predicate.tag r h) u)

theorem finite_copy [Nonempty M] (h : M ⊨ universal) {D : Diagram} (hd : D.Rich)
    (F : Finset M) (n : ℕ) :
    letI := D.expansion
    ∃ g : M → ℕ, Agrees F n g := by
  let := D.expansion
  obtain ⟨B,φ,w,fin,inB,hx⟩ := names_for F
  let Q := record φ w
  let m := n + B.ncard
  have req : Q.Request B ∅ m := ⟨fin,Nat.le_add_left _ _,Set.empty_subset _,
    fun i _ => record_rule h hx i,fun _ _ _ ha => ha.elim⟩
  obtain ⟨p,_,tr⟩ := hd.2 Q B ∅ m req (fun i _ => alike_empty _ _ i)
  refine ⟨p ∘ φ,?_,?_,?_⟩
  · intro a ha b hb eq
    have he : φ a = φ b := p.injective eq
    exact (inB a ha).2.symm.trans ((congrArg w he).trans (inB b hb).2)
  · intro a ha u hu hy
    let y := s.funMap (Unary.op a) u
    have e : Q.f _ a.2 (φ (u 0)) = φ y := by
      apply (record_iff _ _ _ _ hx (inB y hy).1).mpr
      rw [(inB y hy).2,(inB _ hu).2]
      exact congrArg _ (funext fun i => congrArg u (Subsingleton.elim 0 i))
    have hf := (tr a.1 (ha.trans_le (Nat.le_add_right _ _))).2 a.2 _ (inB _ hu).1
      (e.symm ▸ (inB _ hy).1)
    exact (congrArg p (hf.trans e)).symm.trans (D.pull_f _ _ _ _)
  · intro r hr hn u hu
    let b : Atom := ⟨r,φ ∘ u⟩
    have hs : b.span ⊆ B := by
      rintro _ ⟨i,rfl⟩
      exact (inB _ (hu i)).1
    have he := ((tr _ (hn.trans_le (Nat.le_add_right _ _))).1 b hr rfl hs).symm
    have eq : w ∘ φ ∘ u = u := funext fun i => (inB _ (hu i)).2
    apply he.trans
    change (if hr' : r.valid then s.RelMap (Predicate.tag r hr') (w ∘ φ ∘ u) else False) ↔ _
    rw [dite_eq_left hr,eq]

end OrderLaws.Schemes
end
end
