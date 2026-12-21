module
public import SP03.PlaneLeading

/-! The diagonal two-by-two blocks vanish. Opposite off-diagonal blocks have the same support. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


variable {d : Idx m → ℂ} {Y : ComplexMat m}

def sign : Idx m → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem relation (h : Orth (diagonal d) Y) (i j : Idx m) :
    sign j * (d i*Y i j - d j*Y j i) =
      sign i * (d j.swap*Y j.swap i.swap - d i.swap*Y i.swap j.swap) := by
  have t := congrArg (fun G : ComplexMat m => G i j.swap) h
  have l (G : ComplexMat m) :
      (G * std m ℂ) i j.swap= sign j*G i j := by
    cases j <;> simp [std_blocks,sign,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  have r (G : ComplexMat m) :
      (std m ℂ * G) i j.swap= sign i*G i.swap j.swap := by
    cases i <;> simp [std_blocks,sign,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  simpa only [l,r,transpose_apply,Matrix.sub_apply,diagonal_transpose,
    Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm] using t

theorem other_ne (i : Idx m) : i ≠ i.swap := by cases i <;> simp

theorem zero_mate (a : AlgebraicIndependent ℚ d)
    (h : Orth (diagonal d) Y) (g : Orth (diagonal d) Yᵀ) (i : Idx m) :
    Y i i.swap=0 := by
  have e : sign i.swap= -sign i := by cases i <;> simp [sign]
  have p : sign i≠0 := by cases i <;> simp [sign]
  have u {X : ComplexMat m} (b : Orth (diagonal d) X) :
      d i*X i i.swap - d i.swap*X i.swap i=0 := by
    have z := relation b i i.swap
    rw [e,neg_mul,Sum.swap_swap] at z
    exact (mul_eq_zero.mp (add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp z))).resolve_left p
  have n := u g
  simp only [transpose_apply] at n
  apply (mul_eq_zero.mp (show (d i*d i-d i.swap*d i.swap)*Y i i.swap=0 by
    linear_combination d i * (u h)+d i.swap * n)).resolve_left
  exact sub_ne_zero.mpr (fun t => other_ne i ((distinct_data a).2.1 t))

theorem ratio_ne (a : AlgebraicIndependent ℚ d) {i j : Idx m} (n : i≠j) :
    d i*d j.swap ≠ d j*d i.swap := by
  open MvPolynomial in
    intro e
    have t : MvPolynomial.X i * MvPolynomial.X j.swap =
        (MvPolynomial.X j * MvPolynomial.X i.swap : MvPolynomial (Idx m) ℚ) :=
      a (by simpa using e)
    have r := congrArg (MvPolynomial.eval (fun k => if k=j then (0:ℚ) else 1)) t
    simp [n,(other_ne j).symm] at r

theorem reverse_hit (a : AlgebraicIndependent ℚ d)
    (h : Orth (diagonal d) Y) (g : Orth (diagonal d) Yᵀ)
    {i j : Idx m} (e : Y i j ≠ 0) :
    Y j i ≠ 0 ∨ Y j.swap i.swap ≠ 0 := by
  by_contra! bad
  have n : i≠j := by rintro rfl; exact e bad.1
  have u := relation h i j
  have v := relation g i j
  simp only [transpose_apply,bad.1,bad.2,mul_zero,zero_sub,sub_zero] at u v
  have p : sign j≠0 := by cases j <;> simp [sign]
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ratio_ne a n)) p) e
  linear_combination d j.swap*u+d i.swap*v

theorem two_rows (a : AlgebraicIndependent ℚ d)
    (h : Orth (diagonal d) Y) (g : Orth (diagonal d) Yᵀ)
    (b : ∀ i,Y i i=0) (n : Y≠0) : 2 ≤ Y.rank := by
  obtain ⟨i,j,t⟩ : ∃ i j, Y i j≠0 := by
    by_contra! u; exact n (ext fun i j => u i j)
  obtain ⟨k,l,v,r⟩ : ∃ k l, Y k l ≠ 0 ∧ Y i l=0 := by
    rcases reverse_hit a h g t with y|y
    · exact ⟨_,_,y,b _⟩
    exact ⟨_,_,y,zero_mate a h g _⟩
  have u : (Y.submatrix ![i,k] ![j,l]).det≠0 := by
    rw [det_fin_two]
    change Y i j*Y k l-Y i l*Y k j≠0
    simpa [r] using mul_ne_zero t v
  have w := rank_submatrix_le Y ![i,k] ![j,l]
  rwa [rank_of_det_ne_zero u,Fintype.card_fin] at w

end Pole

end SP03.Series.Gauge.Plane
end

