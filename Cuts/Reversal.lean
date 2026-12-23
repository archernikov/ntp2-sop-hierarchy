module
public import Cuts.Neighbors

/-!
The local consequence of NSOP. A rise across one threshold can be
reversed, keeping every other position unchanged. If a finite part
of the exterior profile forbids the reversal, conjoin it to the
threshold formula. This gives strictly increasing definable sections
as the index ranges between the two neighbors.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {X Y : Type} {L : Language.{0,0}} {T : L.Theory}
  {M α : Type} [L.Structure M]

theorem Uniform.compare {P : (α → M) → Y → Prop} (h : Uniform L P) (p : Prop) :
    Uniform L (fun x y => (p ↔ P x y)) := by
  by_cases hp : p
  · exact h.congr fun _ _ => by simp [hp]
  · exact h.not.congr fun _ _ => by simp [hp]

namespace Scale

/-- Start at level one. The gap at level zero then gives a whole
initial interval on which the height is zero. -/
def TrueAt (H : Scale X Y) (x : X) (t i : ℕ) := H.p (i+1) x (H.c (pos t))

def EqualAt (H : Scale X Y) (x y : X) (t : ℕ) :=
  ∀ i, H.TrueAt x t i ↔ H.TrueAt y t i

def Reversible (H : Scale X Y) :=
  ∀ (x : X) (r i : ℕ), ¬ H.TrueAt x r i → H.TrueAt x (r+1) i →
    ∃ y, H.TrueAt y r i ∧ ¬ H.TrueAt y (r+1) i ∧ ∀ t, Away r t → H.EqualAt x y t

abbrev Other (r : ℕ) := {t : ℕ // Away r t} × ℕ

def Record (H : Scale X Y) (x : X) {r : ℕ} (d : Other r) (y : X) :=
  H.TrueAt x d.1 d.2 ↔ H.TrueAt y d.1 d.2

theorem record_move (H : Scale X Y) {r : ℕ} {x y : X}
    (h : ∀ t, Away r t → ∀ j, H.p j x (H.c (pos t)) ↔ H.p j y (H.c (pos t)))
    (a : X) (d : Other r) : H.Record a d x ↔ H.Record a d y :=
  iff_congr Iff.rfl (h _ d.1.property _)

variable [Finite α] [Nonempty M] [M ⊨ T]

theorem reverse_finite (H : Scale (α → M) Y) (hu : ∀ i, Uniform L (H.p i))
    (mv : H.Moves) (ns : ¬ SOP T)
    (x : α → M) (r i : ℕ) (hx : ¬ H.TrueAt x r i) (gx : H.TrueAt x (r+1) i)
    (s : Finset (Other r)) :
    ∃ y, H.TrueAt y r i ∧ ¬ H.TrueAt y (r+1) i ∧ ∀ d ∈ s, H.Record x d y := by
  have e : Inside r (pos r) (pos (r+1)) :=
    ⟨le_rfl,pos_mono (Nat.lt_succ_self _),le_rfl⟩
  let P := fun y t => H.p (i+1) y (H.c t)
  let Q := fun (y : α → M) (_ : ℚ) (d : s) => H.Record x d.val y
  have hp : Uniform L P := (hu _).pull H.c
  have hq : Uniform L (fun y t => ∀ d : s, Q y t d) := by
    apply Uniform.all
    intro d
    exact ((hu (d.val.2+1)).pull
      (fun _ : ℚ => H.c (pos d.val.1))).compare _
  obtain ⟨f,hf⟩ := inside_sequence r
  by_contra no
  apply ns
  apply (hq.and hp).strict f
  intro a b hab
  constructor
  · rintro y ⟨hy,py⟩
    refine ⟨hy,?_⟩
    by_contra np
    obtain ⟨z,ha,hb,hm⟩ := neighbors mv (hf a b hab) e y
    exact no ⟨z,(ha _).mp py,fun hz => np ((hb _).mpr hz),
      fun d hd => (H.record_move hm x d).mp (hy ⟨d,hd⟩)⟩
  · obtain ⟨y,ha,hb,hm⟩ := neighbors mv e (hf a b hab) x
    exact ⟨y,⟨fun d => (H.record_move hm x d.val).mp Iff.rfl,(hb _).mp gx⟩,
      fun h => hx ((ha _).mpr h.2)⟩

theorem reversible (H : Scale (α → M) Y) (hu : ∀ i, Uniform L (H.p i))
    (mv : H.Moves) (sat : CountSat L M) (ns : ¬ SOP T) : H.Reversible := by
  intro x r i hx gx
  let P := H.Record x (r := r)
  have hp (d : Other r) : WithParams L (P d) :=
    ((hu (d.2+1)).fixed (H.c (pos d.1))).compare _
  have hq := ((hu (i+1)).fixed (H.c (pos r))).and
    ((hu (i+1)).fixed (H.c (pos (r+1)))).not
  obtain ⟨y,⟨hy,gy⟩,he⟩ := sat.with_fixed hq P hp (by
    intro s
    obtain ⟨z,hz,gz,e⟩ := H.reverse_finite hu mv ns x r i hx gx s
    exact ⟨z,⟨hz,gz⟩,e⟩)
  exact ⟨y,hy,gy,fun t ht j => he (⟨t,ht⟩,j)⟩

end Scale
end
end SimplicityViaCuts
