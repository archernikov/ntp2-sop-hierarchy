module
public import Cuts.Scales

/-!
Transport between two neighboring positions and any two positions in
the interval they span. The other positions retain their complete
profiles. This lets us use singletons in place of the majority test
in the height argument.
-/
namespace SimplicityViaCuts
@[expose] public section

noncomputable def pos (i : ℕ) : ℚ := place ℕ i
theorem pos_mono : StrictMono pos := (place ℕ).strictMono

def Away (r i : ℕ) := i < r ∨ r+1 < i

noncomputable def changePair (r : ℕ) (u v : ℚ) (i : ℕ) :=
  if i = r then u else if i = r+1 then v else pos i

@[simp] theorem changePair_fst (r : ℕ) (u v : ℚ) : changePair r u v r = u := by
  simp [changePair]

@[simp] theorem changePair_snd (r : ℕ) (u v : ℚ) : changePair r u v (r+1) = v := by
  simp [changePair]

theorem changePair_same {r i : ℕ} (hi : Away r i) (u v : ℚ) :
    changePair r u v i = pos i := by
  unfold Away at hi
  simp [changePair,show i ≠ r by omega,show i ≠ r+1 by omega]

structure Inside (r : ℕ) (u v : ℚ) : Prop where
  left : pos r ≤ u
  lt : u < v
  right : v ≤ pos (r+1)

theorem Inside.mono {r : ℕ} {u v : ℚ} (h : Inside r u v) :
    StrictMono (changePair r u v) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases a : i = r
  · subst i
    simpa using h.lt
  by_cases b : i+1 = r
  · rw [b,changePair_fst,changePair_same (by unfold Away; omega)]
    exact (pos_mono (by omega : i < r)).trans_le h.left
  by_cases c : i = r+1
  · subst i
    rw [changePair_snd,changePair_same (by unfold Away; omega)]
    exact lt_of_le_of_lt h.right (pos_mono (by omega))
  rw [changePair_same (by unfold Away; omega),changePair_same (by unfold Away; omega)]
  exact pos_mono (Nat.lt_succ_self i)

theorem inside_sequence (r : ℕ) : ∃ f : ℕ → ℚ, ∀ i j, i < j → Inside r (f i) (f j) := by
  let I := Set.Ioo (pos r) (pos (r+1))
  obtain ⟨a,ha,hb⟩ := exists_between (pos_mono (Nat.lt_succ_self r))
  obtain ⟨b,hb',hc⟩ := exists_between hb
  have : Nontrivial I := ⟨⟨⟨a,ha,hb⟩,⟨b,ha.trans hb',hc⟩,fun e =>
    hb'.ne (congrArg Subtype.val e)⟩⟩
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense ℕ I
  exact ⟨fun i => (f i).val,fun i j hij =>
    ⟨(f i).property.1.le,f.strictMono hij,(f j).property.2.le⟩⟩

variable {X Y : Type} {H : Scale X Y}

theorem Scale.neighbors (mv : H.Moves)
    {r : ℕ} {u v u' v' : ℚ} (h : Inside r u v) (g : Inside r u' v') (x : X) :
    ∃ y, (∀ j, H.p j x (H.c u) ↔ H.p j y (H.c u')) ∧
      (∀ j, H.p j x (H.c v) ↔ H.p j y (H.c v')) ∧
      ∀ i, Away r i → ∀ j, H.p j x (H.c (pos i)) ↔ H.p j y (H.c (pos i)) := by
  have e : Shape (changePair r u v) (changePair r u' v') :=
    fun _ _ => h.mono.lt_iff_lt.trans g.mono.lt_iff_lt.symm
  obtain ⟨y,hy⟩ := mv _ _ e x
  refine ⟨y,by simpa using hy r,by simpa using hy (r+1),fun i hi' => ?_⟩
  simpa only [changePair_same hi'] using hy i

end
end SimplicityViaCuts
