module
public import SP03.JetFrameLyapSweep

/-! A linear solve modulo the nine unrestricted blocks of the frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

def actA (a b c d : B ℂ) : M ℂ :=
  !![a,b,0,0;c,d,0,0;0,0,-dᵀ,-bᵀ;0,0,-cᵀ,-aᵀ]

def actB (f jj : B ℂ) : M ℂ :=
  !![0,-f,0,0;f,0,0,0;0,jj,0,fᵀ;jj,0,-fᵀ,0]

def actC (ss : B ℂ) : M ℂ :=
  !![0,0,0,0;0,0,0,0;0,0,0,0;ss,0,0,0]

def anchor : M ℂ :=
  !![0,0,-k,0;0,0,0,0;0,0,0,0;0,0,0,0]

theorem anchor_eq : anchor = Plan.lead * g := by
  ext i l : 1
  fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply,Plan.lead,g,anchor,Fin.sum_univ_succ]

theorem skew_axis (X : B ℂ) (h : X.trace = 0) : (X * k)ᵀ = X * k := by
  rw [Matrix.trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,k,Fin.sum_univ_two] <;> first | linear_combination h | linear_combination -h

end SP03.Series.JetFrame
end
