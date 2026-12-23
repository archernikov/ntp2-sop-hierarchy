module
public import Cuts.Tests

/-!
A common copy is divided into successive intervals. For each i the
moving parameter sees the point i of both boundary intervals as a
middle point. Earlier left points and later right points are outside.
-/
open Filter
namespace SimplicityViaCuts.Palette
@[expose] public section
noncomputable section
variable {X : Type} {R : X → X → Prop} {s : Data R} {b : X}

def line (i : ℕ) (t : ℚ) : Index := toLex (i,t)
def tick (i j : ℕ) : Index := line i (place ℕ j)
def tape (i n : ℕ) : List Index := (List.range n).map (tick i)
def level (x : Index) : ℕ := (ofLex x).1

theorem line_mono (i : ℕ) : StrictMono (line i) :=
  fun _ _ h => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩)

theorem tick_mono (i : ℕ) : StrictMono (tick i) :=
  (line_mono i).comp (place ℕ).strictMono

theorem by_level {x y : Index} (h : level x < level y) : x < y :=
  Prod.Lex.lt_iff.mpr (.inl h)

@[simp] theorem tick_level (i j) : level (tick i j) = i := rfl
@[simp] theorem line_level (i t) : level (line i t) = i := rfl
@[simp] theorem tape_length (i n) : (tape i n).length = n := by simp [tape]

def Band (l : List Index) (i j : ℕ) :=
  Inc l ∧ ∀ x ∈ l, i ≤ level x ∧ level x ≤ j

theorem Band.join {l r : List Index} {i j k m : ℕ}
    (h : Band l i j) (g : Band r k m) (hi : i ≤ j) (hk : j < k) (hm : k ≤ m) :
    Band (l ++ r) i m := by
  refine ⟨inc_append.mpr ⟨h.1,g.1,fun x hx y hy => by_level
    (lt_of_le_of_lt (h.2 _ hx).2 (lt_of_lt_of_le hk (g.2 _ hy).1))⟩,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · have := h.2 x hx
    omega
  · have := g.2 x hx
    omega

theorem Band.next {l r : List Index} {i j k : ℕ}
    (h : Band l i j) (g : Band r k k) (hi : i ≤ j) (hk : j < k) : Band (l ++ r) i k :=
  h.join g hi hk le_rfl

theorem tape_band (i n) : Band (tape i n) i i := by
  refine ⟨inc_map List.pairwise_lt_range (tick_mono i),fun x hx => ?_⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨le_rfl,le_rfl⟩

theorem tick_band (i j) : Band [tick i j] i i :=
  ⟨by simp,by simp⟩

theorem line_band (i) (l : List ℚ) (h : Inc l) : Band (l.map (line i)) i i :=
  ⟨inc_map h (line_mono i),by simp⟩

def paint (i : ℕ) (x : Index) :=
  if x < tick 1 i then 0 else if tick 5 i < x then 2 else 1

theorem paint_mono (i) : Monotone (paint i) := by
  intro x y h
  unfold paint
  by_cases a : x < tick 1 i
  · rw [ite_eq_left a]
    exact Nat.zero_le _
  have b : ¬ y < tick 1 i := fun h' => a (lt_of_le_of_lt h h')
  rw [ite_eq_right a,ite_eq_right b]
  by_cases e : tick 5 i < x
  · rw [ite_eq_left e,ite_eq_left (lt_of_lt_of_le e h)]
  · rw [ite_eq_right e]
    split <;> decide

theorem paint_early (i j : ℕ) (hj : j < i) : paint i (tick 1 j) = 0 := by
  simp [paint,tick_mono 1 hj]

theorem paint_late (i j : ℕ) (hj : i < j) : paint i (tick 5 j) = 2 := by
  have h : tick 1 i < tick 5 j := by_level (by simp)
  simp [paint,h.not_gt,tick_mono 5 hj]

@[simp] theorem paint_own1 (i : ℕ) : paint i (tick 1 i) = 1 := by
  have h : tick 1 i < tick 5 i := by_level (by simp)
  simp [paint,h.not_gt]

@[simp] theorem paint_own5 (i : ℕ) : paint i (tick 5 i) = 1 := by
  have h : tick 1 i < tick 5 i := by_level (by simp)
  simp [paint,h.not_gt]

theorem painted {l : List Index} {a : ℕ} {k : Index → ℕ} (h : ∀ x ∈ l, k x = a) :
    l.map k = List.replicate l.length a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ,h x List.mem_cons_self,
      ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))]

@[simp] theorem paint_zero (i n) : (tape 0 n).map (paint i) = List.replicate n 0 := by
  have h : ∀ x ∈ tape 0 n, paint i x = 0 := by
    intro x hx
    have e := (tape_band 0 n).2 _ hx
    have f : x < tick 1 i := by_level (by rw [tick_level]; omega)
    simp [paint,f]
  simpa using painted h

@[simp] theorem paint_six (i n) : (tape 6 n).map (paint i) = List.replicate n 2 := by
  have h : ∀ x ∈ tape 6 n, paint i x = 2 := by
    intro x hx
    have e := (tape_band 6 n).2 _ hx
    have f : tick 1 i < x := by_level (by rw [tick_level]; omega)
    have g : tick 5 i < x := by_level (by rw [tick_level]; omega)
    simp [paint,f.not_gt,g]
  simpa using painted h

theorem paint_mid {x : Index} (h : 1 < level x) (h' : level x < 5) (i : ℕ) :
    paint i x = 1 := by
  have f : tick 1 i < x := by_level h
  have g : x < tick 5 i := by_level h'
  simp [paint,f.not_gt,g.not_gt]

theorem paint_inside (i n k) (h : 1 < k) (h' : k < 5) :
    (tape k n).map (paint i) = List.replicate n 1 := by
  have he : ∀ x ∈ tape k n, paint i x = 1 := by
    intro x hx
    have := (tape_band k n).2 _ hx
    exact paint_mid (by omega) (by omega) i
  simpa using painted he

@[simp] theorem paint_two (i n) : (tape 2 n).map (paint i) = List.replicate n 1 :=
  paint_inside i n 2 (by decide) (by decide)
@[simp] theorem paint_four (i n) : (tape 4 n).map (paint i) = List.replicate n 1 :=
  paint_inside i n 4 (by decide) (by decide)

@[simp] theorem paint_line (i) (l : List ℚ) :
    (l.map (line 3)).map (paint i) = List.replicate l.length 1 := by
  have h : ∀ x ∈ l.map (line 3), paint i x = 1 := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact paint_mid (by simp) (by simp) i
  simpa using painted h

def Left (a l : ℕ) := List.replicate a 0 ++ List.replicate l 1
def Right (m z : ℕ) := List.replicate m 1 ++ List.replicate z 2

/-- The numbers a and z count outside points. There is no bound on
the number of middle points. -/
def Extend (s : Data R) (b : X) (a z : ℕ) :=
  ∀ (k : Index → ℕ) (b' : X), Coloring s b k b' →
    ∀ (p : Pick) (u v : List Index) (l m : ℕ), Inc (u ++ v) →
      u.map k = Left a l → v.map k = Right m z → s.Pass p b' (vertex s) u v

theorem only_color {I : Type} {k : I → ℕ} {l : List I} {n a : ℕ}
    (h : l.map k = List.replicate n a) (i : I) (hi : i ∈ l) : k i = a :=
  List.eq_of_mem_replicate (h ▸ List.mem_map_of_mem (f := k) hi)

theorem start (h : s.Good b (s.rows 1)) : Extend s b 0 0 := by
  intro k x hx p u v l m hi hu hv
  simp only [Left,Right,List.replicate_zero,List.nil_append,List.append_nil] at hu hv
  apply (hx p u v).mpr
  refine (ev_inc hi).mono fun t ht => ?_
  rw [List.map_append] at ht
  refine (pass_images s p b (colorMap s k t) (s.rows 1)
    (u := u.map t) (v := v.map t) ?_ ?_).mpr (h p _ _ ht)
  · rw [List.map_map]
    exact List.map_inj_left.mpr fun i h' => by
      simp only [colorMap,only_color hu i h',Function.comp_apply]
  · rw [List.map_map]
    exact List.map_inj_left.mpr fun i h' => by
      simp only [colorMap,only_color hv i h',Function.comp_apply]

end
end
end SimplicityViaCuts.Palette
