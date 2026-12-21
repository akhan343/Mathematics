module
public import SP03.SplitPencil
public import SP03.RegularOpen

/-! The transverse problem over the complex numbers at generic data,
without a supplied eigenbasis or spectral hypotheses. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix
variable {m : ℕ}

theorem Pencil.count_of_split {U : ComplexMat m} (s : Pencil.Split U) :
    Nonempty ({X // linearCrit U X} ≃ Fin (2^m)) := by
  obtain ⟨R,d,⟨inj,nz⟩,sp,g⟩ := s
  let T := -(std m ℂ * R * std m ℂ)
  have inv : T * Rᵀ = 1 := by
    simp only [T,neg_mul,Matrix.mul_assoc,sp_reverse sp,std_square,neg_neg]
  have st : Sp T := by
    have h := congrArg (fun A => Tᵀ * A * T) (sp_reverse sp)
    have tr : Tᵀ*R = 1 := by simpa using congrArg Matrix.transpose (mul_eq_one_comm.mp inv)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,tr,one_mul,Matrix.mul_assoc,
      mul_eq_one_comm.mp inv,mul_one] at h
    exact h.symm
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (d i) (n:=2) (by decide)
  have vd : (fun i => v i ^ 2) = d := funext hv
  have unit : IsUnit (U*R).det := by
    have j : IsUnit (std m ℂ).det := by
      rw [std,det_neg]; exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)
    have r : IsUnit (gram (U*R)).det := by
      rw [g,Pencil.jd,det_mul,Pencil.paired_diag,det_diagonal]
      exact j.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => nz _))
    rw [gram,det_mul] at r
    exact isUnit_of_mul_isUnit_right r
  apply transverse_count v (vd.symm ▸ inj : Function.Injective fun i => v i ^ 2) _ st inv unit
  · rw [g,Pencil.jd,← Matrix.mul_assoc,std_square,neg_mul,one_mul,neg_neg,squareData,vd]
  · intro i n
    exact nz i (by rw [← hv,n]; norm_num)

theorem generic_linear_count (m : ℕ) : OnOpen fun u : Coords m =>
    Nonempty ({X // linearCrit (matrixOf u) X} ≃ Fin (2^m)) :=
  (Pencil.generic_split m).mono fun _ => Pencil.count_of_split

def linearSystem (U X : ComplexMat m) :=
  gram X - std m ℂ + symPart (Uᵀ * X * std m ℂ)

theorem linear_system_iff (U X : ComplexMat m) :
    linearSystem U X = 0 ↔ linearCrit U X := by
  have e := full_zero (flat (X+U)) (flat X)
  have h : fullSystem (flat (X+U)) (flat X) = flat (linearSystem U X) := by
    simp only [fullSystem,residual,matrix_flat,add_sub_cancel_left]
    rfl
  rw [h] at e
  have b : flat (linearSystem U X) = 0 ↔ linearSystem U X = 0 :=
    ⟨fun t => congrArg matrixOf t,fun t => by rw [t]; rfl⟩
  rw [b] at e
  simpa [critical,linearCrit] using e

def linearJac (U X : ComplexMat m) : Module.End ℂ (ComplexMat m) where
  toFun H := altPart X H + symPart (Uᵀ * H * std m ℂ)
  map_add' H K := by
    simp only [altPart,symPart,transpose_add,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' c H := by
    simp only [altPart,symPart,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_add]
    rfl

theorem linear_deriv (U X H : ComplexMat m) :
    HasDerivAt (fun t : ℂ => flat (linearSystem U (X+t • H))) (flat (linearJac U X H)) 0 := by
  have e (t : ℂ) : linearSystem U (X+t • H) =
      linearSystem U X + t • linearJac U X H + t^2 • gram H := by
    simp only [linearSystem,gram,linearJac,LinearMap.coe_mk,AddHom.coe_mk,altPart,symPart,
      transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      smul_add,smul_smul,pow_two]
    abel
  simp only [e,flat_add,flat_smul]
  simpa only [Nat.reduceSub,pow_one,mul_zero,zero_smul,add_zero] using!
    (line_deriv (flat (linearSystem U X)) (flat (linearJac U X H))).add
      ((hasDerivAt_pow 2 (0:ℂ)).smul_const (flat (gram H)))

end SP03
end
