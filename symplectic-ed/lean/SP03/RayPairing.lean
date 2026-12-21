module
public import SP03.RayGrading

/-! Pairing a homogeneous zero-data critical matrix with a direction orthogonal to both linear orbit actions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

variable {m : ℕ} {W D : ComplexMat m}
abbrev Doubled (m : ℕ) := Big (Idx m ⊕ Idx m)
def twoJ (m : ℕ) : Doubled m := fromBlocks (std m ℂ) 0 0 (std m ℂ)
def double (W : ComplexMat m) : Doubled m := fromBlocks 0 Wᵀ W 0

theorem gram_side (w : side 0 W) :
    (Wᵀ*W)*std m ℂ=std m ℂ*(Wᵀ*W) := by
  have v := (bal_skew _).mp (side_skew w)
  simpa [Balance,transpose_mul] using v

theorem doubled_zero (c : central 0 W) :
    double W * twoJ m * double W = 0 ∧
      (double W * double W)*twoJ m = twoJ m*(double W * double W) := by
  have b : side 0 Wᵀ := by simpa only [transpose_zero] using c.2
  have g := gram_side b
  rw [transpose_transpose] at g
  have h := b.1
  rw [transpose_transpose] at h
  simp [double,twoJ,fromBlocks_multiply,c.1.1,h,fromBlocks_zero,g,gram_side c.1]

theorem anti_orbit (o : Orth D W) :
    (Wᵀ*D-Dᵀ*W)*std m ℂ= -(std m ℂ*(Wᵀ*D-Dᵀ*W)) := by
  rw [Orth,Balance,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,
    transpose_transpose] at o
  rw [← o,← Matrix.neg_mul,neg_sub]

theorem doubled_orth (x : Orth D W) (y : Orth Dᵀ Wᵀ) :
    (double W * double D - double D * double W)*twoJ m =
      -(twoJ m*(double W * double D - double D * double W)) := by
  have e := anti_orbit y
  rw [transpose_transpose,transpose_transpose] at e
  have sub (A B G H : ComplexMat m) :
      (fromBlocks A 0 0 B : Doubled m) - fromBlocks G 0 0 H =
        fromBlocks (A-G) 0 0 (B-H) := by
    simp [sub_eq_add_neg,fromBlocks_add,fromBlocks_neg]
  simp only [double,twoJ,fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,sub]
  rw [anti_orbit x,e,fromBlocks_neg]
  simp

theorem perpendicular {W D : ComplexMat m} (c : central 0 W) (x : Orth D W) (y : Orth Dᵀ Wᵀ) :
    pairing W D = 0 := by
  have j : twoJ m*twoJ m= -1 := by
    rw [twoJ,fromBlocks_multiply]
    conv_rhs => rw [← Matrix.fromBlocks_one,fromBlocks_neg]
    simp
  have a := doubled_zero c
  have z := weight_zero j a.1 a.2 (doubled_orth x y)
  simp only [double,fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,trace_fromBlocks] at z
  have v : (W*Dᵀ).trace = (Wᵀ*D).trace := by
    rw [← trace_transpose (W*Dᵀ),transpose_mul,transpose_transpose,trace_mul_comm]
  rw [v] at z
  exact add_self_eq_zero.mp z

end SP03.Series.Ray
end
