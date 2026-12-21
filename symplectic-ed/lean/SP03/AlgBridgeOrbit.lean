module
public import SP03.ThreeCritical

/-! The linear orbit equations at a diagonal pole whose leading columns
lie in one eigenspace of the symplectic form. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole
variable {m : ℕ} {W A : ComplexMat m} {d : Idx m → ℂ} {e : ℂ}

abbrev Block (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
def plus (d : Idx m → ℂ) (i : Fin m) := d (.inl i)
def minus (d : Idx m → ℂ) (i : Fin m) := d (.inr i)
def ratio (d : Idx m → ℂ) (i : Fin m) := plus d i / minus d i
def mass (d : Idx m → ℂ) (i : Fin m) := 1 - ratio d i * ratio d i
def corner (W : ComplexMat m) : Block m := W.toBlocks₁₁
def core (d : Idx m → ℂ) (W : ComplexMat m) := diagonal (minus d) * corner W

theorem mass_ne (a : AlgebraicIndependent ℚ d) (i : Fin m) : mass d i≠0 := by
  have t : plus d i*plus d i≠minus d i*minus d i :=
    fun t => Sum.inl_ne_inr ((distinct_data a).2.1 t)
  have n : minus d i≠0 := (distinct_data a).1 _
  rw [mass,ratio,div_mul_div_comm,sub_ne_zero,ne_eq,eq_div_iff (mul_ne_zero n n),one_mul]
  exact Ne.symm t

theorem row_eigen (s : std m ℂ * W=e • W) (i : Fin m) (j : Idx m) :
    W (.inr i) j=e*W (.inl i) j := by
  have u := congrArg (fun R => R (.inl i) j) s
  simpa [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply] using u

theorem orbit_eigen (n : e*e= -1) (s : std m ℂ * A=e • A)
    (t : Balance (Aᵀ-A)) : A*std m ℂ = -(e • A) := by
  have v : Aᵀ*std m ℂ= -(e • Aᵀ) := by
    have h := congrArg Matrix.transpose s
    rwa [transpose_mul,std_transpose,Matrix.mul_neg,transpose_smul,neg_eq_iff_eq_neg] at h
  rw [Balance,Matrix.sub_mul,transpose_sub,transpose_transpose,Matrix.mul_sub,s,v] at t
  let B := A*std m ℂ + e • A
  have h : B=std m ℂ*Aᵀ-e • Aᵀ := by
    unfold B
    linear_combination (norm:=abel) -t
  have p : std m ℂ * B=e • B := by
    unfold B
    rw [Matrix.mul_add,← Matrix.mul_assoc,Matrix.mul_smul,s,Matrix.smul_mul,smul_add]
  have q : std m ℂ * B= -(e • B) := by
    rw [h,Matrix.mul_sub,← Matrix.mul_assoc,std_square,Matrix.neg_mul,Matrix.one_mul,
      Matrix.mul_smul,smul_sub,smul_smul,n,neg_one_smul]
    abel
  have z : B=0 := by
    have g : e≠0 := left_ne_zero_of_mul (n.trans_ne (neg_ne_zero.mpr one_ne_zero))
    apply (smul_eq_zero.mp (show e • B=0 from ?_)).resolve_left g
    ext i j
    exact add_self_eq_zero.mp (congrArg (fun A => A i j)
      (eq_neg_iff_add_eq_zero.mp (p.symm.trans q)))
  exact eq_neg_of_add_eq_zero_left z

theorem col_eigen (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : std m ℂ * W=e • W) (t : Orth (diagonal d) Wᵀ) (i : Idx m) (j : Fin m) :
    W i (.inr j)=e * W i (.inl j) * ratio d j := by
  have h : Balance ((W*diagonal d)ᵀ-W*diagonal d) := by
    rw [transpose_mul,diagonal_transpose]
    rwa [Orth,transpose_transpose,diagonal_transpose] at t
  have k := orbit_eigen n (A:=W*diagonal d) (by rw [← Matrix.mul_assoc,s,Matrix.smul_mul]) h
  have u := congrArg (fun R => R i (.inl j)) k
  have w : W i (.inr j) * minus d j = e * (W i (.inl j) * plus d j) := by
    simpa [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,
      diagonal_apply,plus,minus] using u
  rw [ratio,← mul_div_assoc,eq_div_iff (show minus d j≠0 from (distinct_data a).1 _),w,mul_assoc]

theorem paired_rows (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : std m ℂ * W=e • W) (t : Orth (diagonal d) Wᵀ) (i j : Fin m) :
    W (.inr i) (.inr j)= -(W (.inl i) (.inl j)*ratio d j) := by
  rw [row_eigen s,col_eigen a n s t,← mul_assoc,← mul_assoc,n]
  ring

theorem skew_core (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : std m ℂ * W=e • W) (h : Direction d W) : (core d W)ᵀ = -(core d W) := by
  ext i j
  simp only [core,transpose_apply,Matrix.diagonal_mul,Matrix.neg_apply]
  change minus d j * W (.inl j) (.inl i) = -(minus d i * W (.inl i) (.inl j))
  by_cases k : i=j
  · subst j; simp [h.diag]
  have u : plus d i*minus d j ≠ plus d j*minus d i :=
    ratio_ne a (show Sum.inl i≠(Sum.inl j : Idx m) by simpa)
  have v := relation h.right (.inl i) (.inl j)
  simp only [sign,Sum.elim_inl,Sum.swap_inl,one_mul,paired_rows a n s h.left] at v
  change plus d i * W (.inl i) (.inl j) - plus d j * W (.inl j) (.inl i) =
    minus d j * -(W (.inl j) (.inl i)*ratio d i) -
      minus d i * -(W (.inl i) (.inl j)*ratio d j) at v
  have b : minus d i ≠ 0 := (distinct_data a).1 _
  have c : minus d j ≠ 0 := (distinct_data a).1 _
  unfold ratio at v
  field_simp at v
  apply mul_left_cancel₀ (sub_ne_zero.mpr u)
  linear_combination v

end SP03.Series.AlgBridge
end


