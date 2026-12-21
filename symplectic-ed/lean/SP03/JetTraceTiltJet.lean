module
public import SP03.JetTraceTiltLinear
public import SP03.JetTraceSolve

/-! A quadratic Taylor formula for the regularized tilt at trace zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

def accelTilt (P T V : M K) (S z a S₁ z₁ a₁ S₂ z₂ : B K) : M K :=
  let O := regO P S z a
  let O₁ := halfNeg (T 2 2 + (T 1 1 - (z₁*a + z*a₁))ᵀ + (S₁*P 1 2 + S*T 1 2))
  let U := -(k*P 0 1)
  let U₁ := -(k*T 0 1)
  let U₂ := -(k*V 0 1)
  let B₀ := -(k*P 0 2)
  let B₁ := -(k*T 0 2)
  let C := -(k*P 0 3)
  let C₁ := -(k*T 0 3)
  let H := S₁*z + S*z₁
  let H₂ := S₂*z + S₁*z₁ + S*z₂
  let L := (T 2 3+(S₁*P 1 3+S*T 1 3)) - (H₂+H₂)
  let Q := T 1 3 - (z₂+z₂) - (z₂*(P 2 3+S*P 1 3)+z₁*(T 2 3+(S₁*P 1 3+S*T 1 3))+
    z*(V 2 3+(S₂*P 1 3+S₁*T 1 3+S*V 1 3)))
  !![0,0,0,0;
     -(z₂*Uᵀ+z₁*U₁ᵀ+z*U₂ᵀ)-B₁ᵀ,0,0,0;
     ((H₂*Uᵀ+(H-1)*U₁ᵀ+S*z*U₂ᵀ)+(S₁*B₀ᵀ+S*B₁ᵀ)),-(O₁*U+O*U₁),-(O₁*B₀+O*B₁),-(O₁*C+O*C₁);
     0,k*(-(O₁ᵀ*P 1 1+Oᵀ*T 1 1)+Lᵀ),k*(Qᵀ-(O₁ᵀ*P 1 2+Oᵀ*T 1 2)),0]

def traceX (P : M K) (q : B K) (V W : M K) : M K :=
  let T := spinDir P q
  accelTilt P T V (tS P) (tZ P T) (tA P T V) (tS' P T V) (tZ' P T V)
    (tA' P T V W) (tS'' P T V W) (tZ'' P T V W)

theorem traceX_30 (P : M K) (q : B K) (V W : M K) : traceX P q V W 3 0 = 0 := rfl

theorem accel_shift (P T V : M K) (S z a S₁ z₁ a₁ S₂ z₂ u v w l m n : B K) :
    accelTilt P T V S z a S₁ z₁ (a₁+(u-l)) (S₂+(v-m)) (z₂+(w-n)) =
    accelTilt P T V S z a S₁ z₁ a₁ S₂ z₂ +
      (slopeTilt P T S z u v w - slopeTilt P T S z l m n) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [accelTilt,slopeTilt,regO,halfNeg,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      smul_add,smul_sub] <;> abel

theorem traceX_add_smul (P : M K) (q : B K) (V W T : M K) (x : K) :
    traceX P q V (W + x • T) = traceX P q V W + x • traceN P q T := by
  have w : traceK P q (x • T) - traceK P q 0 = x • traceN P q T := by
    have e := traceK_add_smul P q 0 T x
    rw [zero_add] at e
    rw [e,add_sub_cancel_left]
  rw [← w]
  simp only [traceX,tA'_add,tS''_add,tZ''_add]
  exact accel_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end SP03.Series.JetFrame
end
