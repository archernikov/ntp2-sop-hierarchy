module
public import Cuts.Palette

/-!
The moving-point argument. Induction on the two outside lengths is
equivalent to choosing a failure with the fewest outside points.
At an induction step the extra point belongs to the middle for its
own parameter and is outside for the other parameter in the pair.
-/
open Filter
namespace SimplicityViaCuts.Palette
@[expose] public section
noncomputable section
variable {X : Type} {R : X → X → Prop} {s : Data R} {b : X} {a z : ℕ}

def entry (s : Data R) (x : X) (u v : List Index) : Box X :=
  ⟨x :: u.map (vertex s),v.map (vertex s)⟩

theorem entry_iff (s : Data R) (x y : X) (u v : List Index) :
    Box.sat R (entry s x u v) y ↔ R x y ∧ Cut R (vertex s) u v y := by
  simp only [entry,Box.sat,Cut,List.forall_mem_cons,List.forall_mem_map,id_eq,and_assoc]

theorem insert_gap {l r : List ℚ} {u v : List Index}
    (hu : Band u 0 2) (hv : Band v 4 6) (hl : Inc (l ++ r)) :
    Inc ((u ++ l.map (line 3)) ++ (r.map (line 3) ++ v)) := by
  have h := (hu.next (line_band 3 _ hl) (by decide) (by decide)).join hv
    (by decide) (by decide) (by decide)
  simpa only [List.map_append,List.append_assoc] using h.1

theorem core_inc {u v : List Index} (hu : Band u 0 2) (hv : Band v 4 6) :
    Inc (u ++ v) := (hu.join hv (by decide) (by decide) (by decide)).1

theorem entry_fill {u v : List Index} {x : X}
    (h : ∀ (p : Pick) (l r : List ℚ), Inc (l ++ r) →
        s.Pass p x (vertex s) (u ++ l.map (line 3)) (r.map (line 3) ++ v)) (p : Pick) :
    Fills R (vertex s ∘ line 3)
      (fun y => Select R s.H p y ∧ Box.sat R (entry s x u v) y) := by
  intro l r hl
  obtain ⟨y,hy,hxy,hu,hv⟩ := h p l r hl
  refine ⟨y,⟨hy,(entry_iff s _ _ _ _).mpr ⟨hxy,?_,?_⟩⟩,?_,?_⟩
  · exact fun _ h' => hu _ (List.mem_append_left _ h')
  · exact fun _ h' => hv _ (List.mem_append_right _ h')
  · exact fun _ h' => hu _ (List.mem_append_right _ (List.mem_map_of_mem h'))
  · exact fun _ h' => hv _ (List.mem_append_left _ (List.mem_map_of_mem h'))

theorem common_copy (s : Data R) : Same R s.A s.c (vertex s ∘ line 3) := by
  have h := (place Index).strictMono.comp (line_mono 3)
  exact s.ind id (place Index ∘ line 3) (fun _ _ => h.lt_iff_lt.symm)

/-- Two columns contribute the parameter of one and all point
incidences of the other. -/
theorem inconsistent {u v w t : List Index} {x y q : X} {p : Pick}
    (hn : ¬ s.Pass p x (vertex s) u v)
    (hq : Select R s.H p q) (hx : Box.sat R (entry s x w t) q)
    (hy : Box.sat R (entry s y u v) q) : False :=
  hn ⟨q,hq,((entry_iff _ _ _ _ _).mp hx).1,((entry_iff _ _ _ _ _).mp hy).2⟩

theorem Extend.left (sat : Full R) (hs : s.Maximal) (h : Extend s b a z) :
    Extend s b (a+1) z := by
  intro k x hx p u v l m hi hu hv
  by_contra hn
  choose y hy using fun i => colors sat hs.1 b (paint_mono i)
  let U (i) := (tape 0 a ++ [tick 1 i]) ++ tape 2 l
  let V := tape 4 m ++ tape 6 z
  have hU (i) : Band (U i) 0 2 :=
    ((tape_band 0 a).next (tick_band 1 i) le_rfl (by decide)).next
      (tape_band 2 l) (by decide) (by decide)
  have hV : Band V 4 6 := (tape_band 4 m).next (tape_band 6 z) le_rfl (by decide)
  let w i := entry s (y i) (U i) V
  refine hs.2 (p,(a+1+l)+1,m+z) ⟨w,vertex s ∘ line 3,
    ⟨?_,?_⟩,common_copy s,?_⟩
  · intro i
    simp [w,entry,U,V]
    omega
  · intro i j hij q hq h₁ h₂
    have hbad : ¬ s.Pass p (y j) (vertex s) (U i) V := by
      apply mt (transfer hx (hy j) hi (core_inc (hU i) hV) ?_ ?_ p).mpr hn
      · rw [hu]
        simp only [U,Left,List.map_append,List.map_cons,List.map_nil,paint_zero,
          paint_two,paint_early j i hij,List.replicate_add,List.replicate_one]
      · rw [hv]
        simp [Right,V]
    exact inconsistent hbad hq h₂ h₁
  · intro p' i
    apply entry_fill
    intro q D E hDE
    refine h _ _ (hy i) q _ _ (1+l+D.length) (E.length+m)
      (insert_gap (hU i) hV hDE) ?_ ?_
    · simp only [U,Left,List.map_append,List.map_cons,List.map_nil,paint_zero,
        paint_two,paint_own1,paint_line,List.replicate_add,List.replicate_one,
        List.append_assoc]
    · simp only [V,Right,List.map_append,paint_four,paint_six,paint_line,
        List.replicate_add,List.append_assoc]

theorem Extend.right (sat : Full R) (hs : s.Maximal) (h : Extend s b a z) :
    Extend s b a (z+1) := by
  intro k x hx p u v l m hi hu hv
  by_contra hn
  choose y hy using fun i => colors sat hs.1 b (paint_mono i)
  let U := tape 0 a ++ tape 2 l
  let V (i) := tape 4 m ++ ([tick 5 i] ++ tape 6 z)
  have hU : Band U 0 2 := (tape_band 0 a).next (tape_band 2 l) le_rfl (by decide)
  have hV (i) : Band (V i) 4 6 :=
    (tape_band 4 m).join ((tick_band 5 i).next (tape_band 6 z) le_rfl (by decide))
      le_rfl (by decide) (by decide)
  let w i := entry s (y i) U (V i)
  refine hs.2 (p,a+l+1,m+(1+z)) ⟨w,vertex s ∘ line 3,
    ⟨?_,?_⟩,common_copy s,?_⟩
  · intro i
    simp [w,entry,U,V]
    omega
  · intro i j hij q hq h₁ h₂
    have hbad : ¬ s.Pass p (y i) (vertex s) U (V j) := by
      apply mt (transfer hx (hy i) hi (core_inc hU (hV j)) ?_ ?_ p).mpr hn
      · rw [hu]
        simp [Left,U]
      · rw [hv]
        simp only [V,Right,List.map_append,List.map_cons,
          paint_four,paint_six,paint_late i j hij,List.replicate_succ,
          List.singleton_append]
    exact inconsistent hbad hq h₁ h₂
  · intro p' i
    apply entry_fill
    intro q D E hDE
    refine h _ _ (hy i) q _ _ (l+D.length) (E.length+m+1)
      (insert_gap hU (hV i) hDE) ?_ ?_
    · simp only [U,Left,List.map_append,paint_zero,paint_two,paint_line,
        List.replicate_add,List.append_assoc]
    · simp only [V,Right,List.map_append,List.map_cons,List.map_nil,paint_four,
        paint_six,paint_own5,paint_line,List.replicate_add,List.replicate_one,
        List.append_assoc]

theorem extend (sat : Full R) (hs : s.Maximal) (h : s.Good b (s.rows 1)) (a z) :
    Extend s b a z := by
  induction z with
  | zero =>
    induction a with
    | zero => exact start h
    | succ a ih => exact ih.left sat hs
  | succ z ih => exact ih.right sat hs

/-- The part of cut extension used in the finite separation argument.
No indiscernibility over the moving parameter is assumed here. -/
theorem no_miss (sat : Full R) (hs : s.Maximal) (h : s.Good b (s.rows 1)) (δ : Check) :
    ¬ s.Miss δ b s.rows := by
  intro hm
  obtain ⟨x,hx⟩ := colors sat hs.1 b (paint_mono 0)
  let u := tape 0 δ.2.1
  let v := tape 6 δ.2.2
  have hi := ((tape_band 0 δ.2.1).next (tape_band 6 δ.2.2) le_rfl (by decide)).1
  have hp := extend sat hs h δ.2.1 δ.2.2 _ _ hx δ.1 u v 0 0 hi
    (by simp [u,Left]) (by simp [v,Right])
  obtain ⟨t,ht,hi'⟩ := ((hx _ _ _).mp hp |>.and (ev_inc hi)).exists
  rw [List.map_append] at hi'
  obtain ⟨hl,hr,_⟩ := inc_append.mp hi'
  apply hm (u.map t) (v.map t) hl hr (by simp [u]) (by simp [v])
  refine (pass_images s _ _ (colorMap s (paint 0) t) _ ?_ ?_).mp ht
  · rw [List.map_map,List.map_map]
    exact List.map_inj_left.mpr fun i hi => by
      simp only [Function.comp_apply,colorMap,only_color (paint_zero 0 δ.2.1) i hi]
      rfl
  · rw [List.map_map,List.map_map]
    exact List.map_inj_left.mpr fun i hi => by
      simp only [Function.comp_apply,colorMap,only_color (paint_six 0 δ.2.2) i hi]
      rfl

end
end
end SimplicityViaCuts.Palette
