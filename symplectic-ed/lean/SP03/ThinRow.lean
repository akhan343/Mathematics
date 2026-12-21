module
public import SP03.ThinMoment

/-! The reverse Gram constraint separates the two entries in the last row. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


theorem reverse_dot (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (n : i≠j)
    (e : singleBlock Y i j) : dot Yᵀ i j=0 := by
  obtain ⟨u,v,t⟩ := e
  have w : signIndex i u ≠ signIndex j v :=
    fun h => n ((hh i u).1.symm.trans ((congrArg halfIdx h).trans (hh j v).1))
  obtain ⟨_,_,b,c⟩ := opposite a g w t
  cases u <;> cases v <;> simp [signIndex] at b c <;> simp [dot,b,c]

theorem row_single (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (n : i≠j)
    (u : Y (.inr i) (.inl j)=0) (w : Y (.inr i) (.inr j)=0)
    (h : dot Yᵀ i j=0) : singleBlock Y i j := by
  obtain ⟨p,q⟩ := opposite_pair a g (s:=.inl i) (t:=.inl j) (by simp [n]) w
  obtain ⟨x,y⟩ := opposite_pair a g (s:=.inl i) (t:=.inr j) (by simp) u
  simp only [Sum.swap_inl,Sum.swap_inr,sign,Sum.elim_inl,Sum.elim_inr] at p q x y
  have s : d (.inl i)*d (.inr i)-d (.inl j)*d (.inr j) ≠ 0 :=
    sub_ne_zero.mpr ((distinct_data a).2.2.ne n)
  have t : d (.inl j)^2-d (.inr j)^2 ≠ 0 := by
    rw [sq,sq]
    exact sub_ne_zero.mpr ((distinct_data a).2.1.ne (by simp))
  have v : (d (.inl i)*d (.inr i)-d (.inl j)*d (.inr j)) *
      (d (.inl j)^2-d (.inr j)^2) *
      (scale d Y (.inl i) (.inl j)*scale d Y (.inl i) (.inr j))=0 := by
    simp only [dot,transpose_apply,p,q,x,y] at h
    linear_combination h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (mul_ne_zero s t)) with z|z
  · have t := scaled (s:=.inl i) (t:=.inl j) (Y:=Y) a (by simp [n])
    rw [z,mul_zero] at t
    exact ⟨true,false,t,w,u⟩
  · have t := scaled (s:=.inl i) (t:=.inr j) (Y:=Y) a (by simp)
    rw [z,mul_zero] at t
    exact ⟨true,true,t,u,w⟩

end SP03.Series.Gauge.Plane.Pole.Thin
