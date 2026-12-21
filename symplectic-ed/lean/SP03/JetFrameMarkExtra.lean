module
public import SP03.JetFrameMark

/-! Terms invisible to the cubic radial obstruction. The second
stretch contributes a symmetric block since its partner is skew. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3200000
variable {P T N : M ℂ} {v' u : B ℂ}

theorem skew_multiple (hu : uᵀ = -u) : u = u 1 0 • k := by
  have y (i j : Fin 2) : u j i = -u i j := congrArg (fun A : B ℂ => A i j) hu
  have z (i : Fin 2) : u i i = 0 := by linear_combination (y i i)/2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z,k,y 1 0]

theorem markExtra_sym (s : Shape P) (t : FreeBlocks T) (hv : v'ᵀ = v') (hu : uᵀ = -u)
    (hn : N 3 0 = 0) (A : M ℂ) (f v : B ℂ) :
    let H := markExtra P T A (spinB f u) (actC v) (actC v') N
    (H 3 0)ᵀ = H 3 0 := by
  have x : (canonical P).linear 0 0 = 0 := rfl
  have y (i : Fin 4) : (canonical P).middle 0 i = 0 := by fin_cases i <;> rfl
  have z (i : Fin 4) : (canonical P).last 0 i = 0 := by fin_cases i <;> rfl
  dsimp only
  rw [skew_multiple hu]
  simp only [markExtra,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply]
  simp [hn,actC,spinB,anchor,Fin.sum_univ_succ,s.col,t.col,middleDeriv_row,x,y,z,
    k_square,transpose_smul,hv]

theorem mark_middle_zero (P : M ℂ) (v : B ℂ) :
    actC v * ((canonical P).middle * g) = 0 := by
  have y (i : Fin 4) : (canonical P).middle 0 i = 0 := by fin_cases i <;> rfl
  rw [← Matrix.mul_assoc]
  suffices actC v * (canonical P).middle = 0 by rw [this,Matrix.zero_mul]
  ext i j : 1
  simp only [Matrix.mul_apply]
  fin_cases i <;> simp [actC,Fin.sum_univ_succ,y]

#print axioms markExtra_sym
end SP03.Series.JetFrame
end
