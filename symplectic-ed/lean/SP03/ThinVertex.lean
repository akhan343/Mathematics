module
public import SP03.ThinRow

/-! Three partial blocks force the entire vertex to vanish. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


structure Pattern (Y : ComplexMat m) (i j k l : Fin m) : Prop where
  diagonal : Y (.inl i) (.inr j)=0 ∧ Y (.inr i) (.inl j)=0
  column : Y (.inl i) (.inr k)=0 ∧ Y (.inr i) (.inr k)=0
  row : Y (.inr i) (.inl l)=0 ∧ Y (.inr i) (.inr l)=0
  other : ∀ t, t≠j → t≠k → t≠l → ¬Edge Y i t

theorem singles (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (h : Distinct i j k l)
    (v : Pattern Y i j k l) : singleBlock Y i j ∧ singleBlock Y i k ∧ singleBlock Y i l := by
  obtain ⟨⟨q,r⟩,⟨s,t⟩,⟨u,w⟩,z⟩ := v
  have b := three_sum h (total_area g i) (fun i p a b => (off (z i p a b)).2.1)
  have c := three_sum h (total_dot g i) (fun i p a b => (off (z i p a b)).2.2)
  have f := three_sum h (total_dot g.flip i) (fun t p f b => (off
    (show ¬Edge Yᵀ i t from fun e => z t p f b (by simpa using (e.back a g.flip).flip))).2.2)
  simp [area,dot,q,r,s,t,u,w] at b c
  have e : singleBlock Y i j := by
    rcases b with h|h
    · exact ⟨false,false,r,q,h⟩
    · exact ⟨true,true,q,r,h⟩
  have o : singleBlock Y i k := by
    rcases c with h|h
    · exact ⟨false,true,t,h,s⟩
    · exact ⟨true,true,s,h,t⟩
  rw [reverse_dot a g h.ij e,reverse_dot a g h.ik o,zero_add,zero_add] at f
  exact ⟨e,o,row_single a g h.il u w f⟩

theorem vertex (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (h : Distinct i j k l)
    (v : Pattern Y i j k l) : ∀ t, ¬Edge Y i t := by
  obtain ⟨⟨b,c,r⟩,⟨p,q,s⟩,⟨u,w,t⟩⟩ := singles a g h v
  have o (n) (x : n≠j) (y : n≠k) (z : n≠l) : moment Y i n=0 := by
    have e := v.other n x y z
    have f : ¬Edge Yᵀ i n := fun a' => e (by simpa using (a'.back a g.flip).flip)
    exact Prod.ext (off e).1 (Prod.ext (off f).1 (off f).2.1)
  have e := three_sum h (total_moment g i) o
  rw [moment_eq a g h.ij r,moment_eq a g h.ik s,moment_eq a g h.il t] at e
  obtain ⟨e₁,e₂,e₃⟩ := solve (separating a h b c p q u w) e
  intro n
  by_cases x : n=j
  · subst n; exact moment_zero a h.ij r e₁
  by_cases y : n=k
  · subst n; exact moment_zero a h.ik s e₂
  by_cases z : n=l
  · subst n; exact moment_zero a h.il t e₃
  exact v.other n x y z

end SP03.Series.Gauge.Plane.Pole.Thin
