module
public import SP03.SparseRanks
public import SP03.SymmetryBound

/-! Linear orbit equations hold in the quadratic algebra, including its nilpotent part. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber
variable {m : ℕ} {R : Type} [CommRing R]

def J₀ (m : ℕ) (R : Type) [CommRing R] := -Matrix.J (Fin m) R
@[simp] theorem jtr : (J₀ m R)ᵀ= -J₀ m R := by simp [J₀]
@[simp] theorem jsq : J₀ m R*J₀ m R= -1 := by simp [J₀,Matrix.J_squared]

theorem halve (two : IsUnit (2:R)) {x : R} (e : x+x=0) : x=0 :=
  two.mul_left_cancel (by rw [two_mul,e,mul_zero])

variable {U Y A B : Mat m R}

theorem tr_cancel (two : IsUnit (2:R)) (a : Aᵀ= -A) (b : Bᵀ=B) :
    (A*B).trace=0 := by
  have t := trace_transpose_mul A B
  rw [a,b,neg_mul,trace_neg] at t
  exact halve two (eq_neg_iff_add_eq_zero.mp t.symm)

theorem split (two : IsUnit (2:R)) (h : eqs U Y=0) :
    Yᵀ*J₀ m R*Y=J₀ m R ∧ ((U-Y)ᵀ*Y*J₀ m R)ᵀ= -((U-Y)ᵀ*Y*J₀ m R) := by
  let A := Yᵀ*J₀ m R*Y-J₀ m R
  let B := (U-Y)ᵀ*Y*J₀ m R
  change A+(B+Bᵀ)=0 at h
  have t : Aᵀ= -A := by
    simp [A,Matrix.mul_assoc]
    abel
  have v := congrArg Matrix.transpose h
  rw [transpose_zero,transpose_add,transpose_add,t,transpose_transpose,add_comm Bᵀ] at v
  have z : A+A=0 := by rw [show A+A=A- -A by abel]; exact sub_eq_zero.mpr (add_right_cancel (h.trans v.symm))
  have n : A=0 := by
    ext i j
    exact halve two (congrArg (fun M : Mat m R => M i j) z)
  rw [n,zero_add,add_comm] at h
  exact ⟨sub_eq_zero.mp n,eq_neg_of_add_eq_zero_left h⟩

theorem back (s : Yᵀ*J₀ m R*Y=J₀ m R) : Y*J₀ m R*Yᵀ=J₀ m R := by
  have t : (-(J₀ m R * Yᵀ)) * (J₀ m R * Y) = 1 := by
    simp only [neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ,s,jsq,neg_neg]
  have r := mul_eq_one_comm.mp t
  have e := congrArg (fun M => -(J₀ m R) * M) r
  simpa [← Matrix.mul_assoc] using e

theorem tangent (two : IsUnit (2:R)) (h : eqs U Y=0) (s : Aᵀ=A) :
    ((U-Y)ᵀ*(Y*J₀ m R*A)).trace=0 := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact tr_cancel two (split two h).2 s

theorem normal_pair (two : IsUnit (2:R)) (h : eqs U Y=0) (a : Aᵀ= -A)
    (b : J₀ m R*A=A*J₀ m R) :
    (Yᵀ*(A*U)).trace=0 ∧ (Yᵀ*(U*A)).trace=0 := by
  have s : (-(J₀ m R*A))ᵀ= -(J₀ m R*A) := by simp [a,b]
  have p := tangent two h s
  have q := tangent two h (A:=Yᵀ*(-(J₀ m R*A))*Y) (by rw [transpose_mul,transpose_mul,s,transpose_transpose,Matrix.mul_assoc])
  have u : Y*J₀ m R*(-(J₀ m R*A))=Y*A := by
    rw [Matrix.mul_neg,← Matrix.mul_assoc,Matrix.mul_assoc Y,jsq]; simp
  have v : Y*J₀ m R*(Yᵀ*(-(J₀ m R*A))*Y)=A*Y := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,back (split two h).1,
      Matrix.mul_neg,← Matrix.mul_assoc,jsq]; simp
  rw [u,transpose_sub,Matrix.sub_mul,trace_sub] at p
  rw [v,transpose_sub,Matrix.sub_mul,trace_sub] at q
  have w := tr_cancel two a (B:=Yᵀ*Y) (by simp)
  have t := tr_cancel two a (B:=Y*Yᵀ) (by simp)
  rw [trace_mul_comm,Matrix.mul_assoc] at w
  rw [← Matrix.mul_assoc,trace_mul_comm] at t
  have k : (Uᵀ*(A*Y)).trace=0 := (sub_eq_zero.mp q).trans t
  have l : (Uᵀ*(Y*A)).trace=0 := (sub_eq_zero.mp p).trans w
  rw [← trace_transpose,transpose_mul,transpose_mul,a,transpose_transpose,Matrix.mul_neg,neg_mul,
    Matrix.mul_assoc,trace_neg,neg_eq_zero] at k
  rw [← trace_transpose,transpose_mul,transpose_mul,a,transpose_transpose,neg_mul,neg_mul,
    Matrix.mul_assoc,trace_neg,neg_eq_zero,trace_mul_comm,Matrix.mul_assoc] at l
  exact ⟨k,l⟩

end SP03.Series.Gauge.Plane.Pole.Compress
end
