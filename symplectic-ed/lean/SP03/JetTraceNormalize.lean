module
public import SP03.JetTraceTilt
public import SP03.JetTraceShearScale

/-! Exact normalization of the lower right block by the lift of an invertible two by two matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

def topAdjust (P : M K) (G : B K) : M K := of fun i j =>
  if i=0 then Gᵀ * P 0 j else P i j

def liftBoth (H G : B K) : M K :=
  !![Hᵀ,0,0,0;0,1,0,0;0,0,1,0;0,0,0,G]

def corner (C : B K) : M K := !![0,0,0,0;0,0,0,0;0,0,0,0;0,0,0,C]

def tCorner (P : M K) (S z a : B K) (s : K) : B K :=
  k*((regO P S z a)ᵀ*(z+z-s • P 1 3))

def tZero (P : M K) (S z a : B K) (s : K) (G : B K) : M K :=
  let O := regO P S z a
  let U := k*(Gᵀ*P 0 1)
  let B₀ := k*(Gᵀ*P 0 2)
  let C := k*(Gᵀ*P 0 3)
  !![0,0,0,0;
     -(z*Uᵀ)-s • B₀ᵀ,0,0,0;
     (S*z-s • (1:B K))*Uᵀ+s • (S*B₀ᵀ),-(s • (O*U)),-(s • (O*B₀)),-(s • (O*C));
     0,0,0,0]

def tRem (P : M K) (S z a : B K) (s : K) (H G : B K) : M K :=
  let W := G * tCorner P S z a s
  tZero P S z a s W - corner W * normTilt P S z a s +
    liftBoth H G * regBend (topAdjust P G) S z a s

theorem top_shape {P : M K} (y : Shape P) (G : B K) : Shape (topAdjust P G) := by
  refine ⟨?_,fun i => y.row i⟩
  intro i
  fin_cases i <;> simp [topAdjust,y.col]

theorem top_solve {P : M K} {S z a : B K} {s : K} (v : RegSolve P S z a s) (G : B K) :
    RegSolve (topAdjust P G) S z a s := ⟨v.symS,v.symZ,v.skewA,v.first,v.second⟩

theorem adjust_tilt (P : M K) (S z a : B K) (s β : K) (D : B K) :
    regTilt (topAdjust P (1-β • D)) S z a s =
      normTilt P S z a s + corner (tCorner P S z a s) + β • tZero P S z a s D := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [regTilt,topAdjust,normTilt,corner,tCorner,tZero,regO,
      Matrix.sub_mul,Matrix.mul_sub,smul_sub,smul_add,smul_smul,mul_comm β] <;> abel

theorem lift_top {P : M K} (y : Shape P) {H G C : B K} {β : K}
    (e : G*H = 1) (d : H = 1+β • C) :
    liftBoth H G * (topAdjust P G + β • corner C) = P := by
  ext i j : 1
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [liftBoth,topAdjust,corner,Fin.sum_univ_succ,y.row,← Matrix.mul_assoc,← transpose_mul,e]
  rw [← d,e]

theorem lift_tilt (P : M K) (S z a : B K) (s β : K) (H D : B K) :
    liftBoth H (1-β • D) * normTilt P S z a s =
      normTilt P S z a s - β • (corner D * normTilt P S z a s) := by
  ext i j : 1
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [liftBoth,normTilt,corner,Fin.sum_univ_succ,Matrix.sub_mul]

theorem lift_zero (P : M K) (S z a : B K) (s : K) (H G D : B K) :
    liftBoth H G * tZero P S z a s D = tZero P S z a s D := by
  ext i j : 1
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [liftBoth,tZero,Fin.sum_univ_succ]


theorem normalize_input {P : M K} (y : Shape P) (S z a : B K) (s r : K) {H G : B K}
    (e : G*H=1) (d : H=1+(r*s^2) • tCorner P S z a s) :
    liftBoth H G * regScaled (topAdjust P G) S z a s r =
      P + (r*s^2) • normTilt P S z a s + (r^2*s^4) • tRem P S z a s H G := by
  let β := r*s^2
  let D := G * tCorner P S z a s
  have g : G=1-β • D := by
    have l := e
    rw [d,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at l
    exact eq_sub_of_add_eq l
  have x : regTilt (topAdjust P G) S z a s =
      normTilt P S z a s + corner (tCorner P S z a s) + β • tZero P S z a s D := by
    conv_lhs => rw [g]
    exact adjust_tilt _ _ _ _ _ _ _
  have t : liftBoth H G * normTilt P S z a s =
      normTilt P S z a s - β • (corner D * normTilt P S z a s) := by
    conv_lhs => rw [g]
    exact lift_tilt _ _ _ _ _ _ _ _
  have y' := lift_top y e d
  rw [Matrix.mul_add,Matrix.mul_smul] at y'
  rw [regScaled,x]
  unfold tRem
  dsimp only
  simp only [Matrix.mul_add,Matrix.mul_smul,t,lift_zero,smul_add,smul_sub,smul_smul,
    show r*s^2*β=r^2*s^4 by unfold β;ring]
  linear_combination (norm := abel) y'

end SP03.Series.JetFrame
end
