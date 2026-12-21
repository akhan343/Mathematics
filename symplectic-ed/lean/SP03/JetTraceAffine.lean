module
public import SP03.JetTraceDefs

/-! Affine dependence on the last displacement at the trace boundary. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {K : Type} [Field K]

theorem tLeft_add (P V X : M K) : tLeft P (V+X) = tLeft P V + tLeft P X := by
  simp [tLeft,tGap,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem tLeft_add_left (P V X : M K) : tLeft (V+X) P = tLeft V P + tLeft X P := by
  simp [tLeft,tGap,Matrix.add_mul]
  abel

theorem tLeft_zero (P : M K) : tLeft P 0 = 0 := by
  simpa using (tLeft_add P 0 0).symm

theorem tLeft_zero_left (P : M K) : tLeft 0 P = 0 := by simp [tLeft,tGap]

theorem tA_add (P T V X : M K) : tA P T (V+X) = tA P T V + (tA P T X - tA P T 0) := by
  simp only [tA,tAlpha,tLeft_add,tLeft_add_left,tLeft_zero,tLeft_zero_left,← sub_smul,← add_smul]
  congr 1
  ring

theorem tA'_add (P T V W X : M K) : tA' P T V (W+X) = tA' P T V W + (tA P T X - tA P T 0) := by
  simp only [tA',tA,tAlpha',tAlpha,tLeft_add,tLeft_add_left,tLeft_zero,tLeft_zero_left,← sub_smul,← add_smul]
  congr 1
  ring

theorem tS'_add (P T V X : M K) : tS' P T (V+X) = tS' P T V + (tS' P T X - tS' P T 0) := by
  simp only [tS',tA_add,Matrix.add_mul,Matrix.sub_mul]
  abel

theorem tS''_add (P T V W X : M K) :
    tS'' P T V (W+X) = tS'' P T V W + (tS' P T X - tS' P T 0) := by
  simp only [tS'',tS',tA'_add,Matrix.add_mul,Matrix.sub_mul]
  abel

theorem tBeta'_add (P T V X : M K) :
    tBeta' P T (V+X) = tBeta' P T V + (tBeta' P T X - tBeta' P T 0) := by
  simp only [tBeta',Matrix.add_apply,Matrix.trace_add,Matrix.zero_apply,trace_zero]
  ring

theorem tBeta''_add (P T V W X : M K) :
    tBeta'' P T V (W+X) = tBeta'' P T V W + (tBeta' P T X - tBeta' P T 0) := by
  simp only [tBeta'',tBeta',Matrix.add_apply,Matrix.trace_add,Matrix.zero_apply,trace_zero]
  ring

theorem tZ'_add (P T V X : M K) : tZ' P T (V+X) = tZ' P T V + (tZ' P T X - tZ' P T 0) := by
  simp only [tZ',tBeta'_add,add_smul,sub_smul,Matrix.mul_add,Matrix.mul_sub]
  abel

theorem tZ''_add (P T V W X : M K) :
    tZ'' P T V (W+X) = tZ'' P T V W + (tZ' P T X - tZ' P T 0) := by
  simp only [tZ'',tZ',tBeta''_add,add_smul,sub_smul,Matrix.mul_add,Matrix.mul_sub]
  abel

#print axioms tS''_add
#print axioms tZ''_add

end SP03.Series.JetFrame
end
