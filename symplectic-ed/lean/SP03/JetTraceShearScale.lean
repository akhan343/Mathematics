module
public import SP03.JetTraceShearModel

/-! Identification of the regular coordinates with the exact sheared pair. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

def regScaled (P : M K) (S z a : B K) (s r : K) : M K :=
  P + (r*s^2) • regTilt P S z a s + (r^2*s^4) • regBend P S z a s

def regRest (P : M K) (S z a : B K) (s r : K) : M K :=
  let O := regO P S z a
  !![0,0,0,0;0,z,s • (1:B K),0;
     s • O,S*z-s • (1:B K),s • S,0;
     (r*s^2) • (k*z*S*z),(r*s^3) • (k*Oᵀ*z),(r*s^4) • (k*Oᵀ),(r*s^4) • k]

variable {P : M K} {S z a Z : B K} {s : K}

theorem RegSolve.stationary (v : RegSolve P S z a s) (u : s ≠ 0) (w : s • Z=z) :
    Stationary P S Z := by
  have e := v.symZ
  have f := v.second
  rw [← w,transpose_smul] at e
  rw [← w,Matrix.mul_smul,← smul_add,transpose_smul,← smul_neg] at f
  refine ⟨v.symS,smul_right_injective _ u e,?_,smul_right_injective _ u f⟩
  rw [v.first,transpose_smul,v.skewA,smul_neg]

theorem RegSolve.O (v : RegSolve P S z a s) (w : s • Z=z) :
    regO P S z a = (solve P S Z).O := by
  unfold regO solve
  dsimp only
  rw [v.first,Matrix.mul_smul,← w,Matrix.smul_mul]

theorem RegSolve.bend (v : RegSolve P S z a s) (w : s • Z=z) :
    regBend P S z a s = s^2 • (solve P S Z).bend := by
  unfold regBend
  rw [v.O w]
  subst z
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Plan.bend,solve,smul_smul,sq,smul_add,Matrix.mul_add]

theorem RegSolve.tilt (v : RegSolve P S z a s) (u : s ≠ 0) (w : s • Z=z) :
    regTilt P S z a s = s • (solve P S Z).tilt := by
  have zz := (v.stationary u w).symZ
  unfold regTilt
  rw [v.O w]
  subst z
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Plan.tilt,solve,zz,v.symS,smul_add,smul_sub,
      transpose_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add] <;> abel


theorem RegSolve.rest (v : RegSolve P S z a s) (w : s • Z=z) (r : K) :
    regRest P S z a s r = s • (solve P S Z).middle + (r*s^4) •
      ((solve P S Z).last +
       !![0,0,0,0;0,0,0,0;0,0,0,0;k*Z*S*Z,0,0,0]) := by
  unfold regRest
  rw [v.O w]
  subst z
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Plan.middle,Plan.last,solve,smul_smul,smul_sub] <;> congr 1 <;> ring

theorem RegSolve.critical [CharZero K] {L R : Mat 4 K} {e : K}
    (v : RegSolve P S z a s) (u : s ≠ 0) (r : K) (hr : r ≠ 0)
    (y : Shape P) (f : DiagPole.Frame L R e) (ne : e ≠ 0) :
    SP03.critical (data L R (regScaled P S z a s r))
      (basis L R ((r*s^3)⁻¹ • Plan.lead + s⁻¹ • regRest P S z a s r)) := by
  let Z := s⁻¹ • z
  have w : s • Z = z := smul_inv_smul₀ u _
  have b := (solve P S Z).shifted_critical f (solve_valid (v.stationary u w))
    (mul_ne_zero hr (pow_ne_zero 3 u)) ne
  have j : (solve P S Z).shifted (r*s^3) =
      (r*s^3)⁻¹ • Plan.lead + s⁻¹ • regRest P S z a s r := by
    rw [v.rest w,smul_add,inv_smul_smul₀ u,smul_smul,
      show s⁻¹ * (r*s^4) = r*s^3 by field_simp]
    ext i l : 1
    fin_cases i <;> fin_cases l <;> simp [Plan.shifted,Plan.lead,Plan.middle,Plan.last]; rfl
  rw [j,solved y] at b
  rw [regScaled,v.tilt u w,v.bend w,smul_smul,smul_smul,show r*s^2*s=r*s^3 by ring,
    show r^2*s^4*s^2=(r*s^3)^2 by ring]
  exact b

end SP03.Series.JetFrame
end
