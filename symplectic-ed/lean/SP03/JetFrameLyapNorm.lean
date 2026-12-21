module
public import SP03.JetFrameColumns

/-! A normalized two-column isotropic factor and a dual isotropic complement. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

open AlgBridge
variable {d : Idx 4 → ℂ} {x y z : ℂ}

def aD (d : Idx 4 → ℂ) : Four := diagonal (plus d)
def bD (d : Idx 4 → ℂ) : Four := diagonal (minus d)
def delta (d : Idx 4 → ℂ) := bD d * bD d - aD d * aD d

def normalN (x y z : ℂ) : Tall := !![1,0;0,-x;-z/x,-y;y/x,-z]
def normalV (x y z : ℂ) : Tall :=
  !![1/2,0;0,-1/(2*x);z/(2*x),y/(2*x*x);-y/(2*x),z/(2*x*x)]

theorem normal_blade (h : x ≠ 0) (c : x^2+y^2+z^2=0) :
    normalN x y z * k * (normalN x y z)ᵀ=blade 1 x y z := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [normalN,k,blade,six] <;>
    field_simp <;> first | ring1 | linear_combination c | linear_combination -c

theorem normal_null (h : x ≠ 0) (c : x^2+y^2+z^2=0) :
    (normalN x y z)ᵀ * normalN x y z=0 := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [normalN] <;>
    field_simp <;> first | ring1 | linear_combination c

theorem normal_unit (h : x ≠ 0) (c : x^2+y^2+z^2=0) :
    (normalN x y z)ᵀ * normalV x y z=1 := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [normalN,normalV] <;>
    field_simp <;> first | ring1 | linear_combination c | linear_combination -c

theorem normal_dual (h : x ≠ 0) (c : x^2+y^2+z^2=0) :
    (normalV x y z)ᵀ * normalV x y z=0 := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [normalV] <;>
    field_simp <;> first | ring1 | linear_combination c

end SP03.Series.JetFrame
end
