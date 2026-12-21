module
public import SP03.FlowPoleCount

/-! Paired coordinate signs, mirror and transpose act on the critical
equations and on leading coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge Triple
set_option maxHeartbeats 2400000
abbrev Mask := Bool × Bool × Bool
variable {U X : HF} {d : I → ℂ} {q : ℚ}

def factor (g : Mask) := signBit g.1 * signBit g.2.1 * signBit g.2.2
def mask (g : Mask) : Fin 4 → ℂ :=
  ![1, factor g, signBit g.1 * signBit g.2.2, signBit g.1 * signBit g.2.1]
def pair (g : Mask) : I → ℂ := Sum.elim (mask g) (mask g)
def D (g : Mask) : M := diagonal (pair g)
def signs (g : Mask) (X : M) : M := D g * X * D g
def signsF (g : Mask) (X : HF) : HF := datum (D g) * X * datum (D g)

theorem mask_sq (g : Mask) (i : Fin 4) : mask g i * mask g i=1 := by
  rw [← sq]
  fin_cases i <;> simp [mask,factor,mul_pow,sq_sign]

theorem factor_ne (g : Mask) : factor g ≠ 0 := by
  intro h
  have k : factor g * factor g=1 := mask_sq g 1
  simp [h] at k

theorem D_sq (g : Mask) : D g * D g = 1 := by
  rw [D,diagonal_mul_diagonal]
  have m (i : I) : pair g i * pair g i=1 := by cases i <;> exact mask_sq _ _
  simp [m]

theorem D_form (g : Mask) : D g * std 4 ℂ * D g = std 4 ℂ := by
  ext i j
  cases i <;> cases j <;>
    simp [D,std,Matrix.J,pair,Matrix.one_apply,ite_mul,mul_ite] <;>
    split <;> simp_all [mask_sq]

theorem signsF_twice (g : Mask) (U : HF) : signsF g (signsF g U) = U := by
  have b : datum (D g) * datum (D g) = (1:HF) := by rw [← put_mul,D_sq,put_id]
  rw [signsF,signsF,← Matrix.mul_assoc,← Matrix.mul_assoc,b,Matrix.one_mul,
    Matrix.mul_assoc,b,Matrix.mul_one]

theorem tr_critical (h : critical U X) : critical Uᵀ Xᵀ := by
  obtain ⟨g⟩ := complex_model
  exact (Series.transport g _ _).mpr (Projective.transpose_critical ((Series.transport g _ _).mp h))

theorem left_critical (g : Mask) (h : critical U X) :
    critical (datum (D g) * U) (datum (D g) * X) := by
  obtain ⟨a⟩ := complex_model
  have eq (V Y : HF) : critical V Y ↔ PrimeLift.eqs V Y=0 := by
    rw [Series.transport a V Y,Gauge.Plane.Pole.complex_equations]
    change PrimeLift.eqs (a.toRingHom.mapMatrix V) (a.toRingHom.mapMatrix Y)=0 ↔ _
    rw [← PrimeLift.eqs_map,← map_zero a.toRingHom.mapMatrix]
    exact a.mapMatrix.injective.eq_iff
  let A := datum (D g)
  have t : Aᵀ = A := congrArg datum (diagonal_transpose _)
  have r : Aᵀ * A = 1 := by rw [t,show A=datum (D g) from rfl,← put_mul,D_sq,put_id]
  have s : Aᵀ * (-Matrix.J (Fin 4) F) * A = -Matrix.J (Fin 4) F := by
    change Aᵀ * std 4 F * A = std 4 F
    rw [t,show A=datum (D g) from rfl,std_const,← put_mul,← put_mul,D_form]
  have k (B : HF) : (A * B)ᵀ * (A * X)=Bᵀ*X := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,r,Matrix.one_mul]
  rw [eq] at h ⊢
  change PrimeLift.eqs (A * U) (A * X) = 0
  rw [← h]
  unfold PrimeLift.eqs
  rw [← Matrix.mul_sub,k]
  simp only [transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (-Matrix.J (Fin 4) F),← Matrix.mul_assoc Aᵀ,
    ← Matrix.mul_assoc Aᵀ,s]

theorem signsF_critical (g : Mask) (h : critical U X) : critical (signsF g U) (signsF g X) := by
  have t : (datum (D g))ᵀ = datum (D g) := congrArg datum (diagonal_transpose _)
  have m := tr_critical (left_critical g (tr_critical (left_critical g h)))
  simp only [transpose_mul,transpose_transpose,t] at m
  exact m

theorem signsF_low (g : Mask) (h : low q X) : low q (signsF g X) :=
  ((datum_low _).left h).right (datum_low _)

theorem signsF_part (g : Mask) (h : low q X) : part q (signsF g X)=signs g (part q X) := by
  rw [signsF,right_part ((datum_low _).left h) (datum_low _),
    left_part (datum_low _) h,part_data]
  rfl

theorem mirror_part (X : HF) (q : ℚ) : part q (mirror X) = mirror (part q X) := by
  have lm {K : Type} [Field K] (x : K) : -1*x = -x := neg_one_mul x
  have rm {K : Type} [Field K] (x : K) : x* -1 = -x := mul_neg_one x
  ext i j
  cases i <;> cases j <;> simp [part,mirror,parity,lm,rm]

theorem mirror_low (h : low q X) : low q (mirror X) := by
  apply low_iff.mpr
  intro r l
  rw [mirror_part, low_iff.mp h _ l]
  simp [mirror]

theorem mirror_twice {R : Type} [CommRing R] (X : Mat 4 R) : mirror (mirror X)=X := by
  ext i j
  cases i <;> cases j <;> simp [mirror,parity]

end SP03.Series.DiagPhase.FlowPole
end
