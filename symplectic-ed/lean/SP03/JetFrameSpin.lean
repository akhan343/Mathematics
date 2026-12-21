module
public import SP03.JetActionFrame
public import SP03.JetFrameCurveFormula

/-! Right rotations of the isotropic plane, including its angle velocity.
The three scalar tests are defined over any field for specialization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2200000
variable {K : Type} [Field K]

def spinA (a b c d : B K) : M K :=
  !![a,b,0,0;c,d,0,0;0,0,-dᵀ,-bᵀ;0,0,-cᵀ,-aᵀ]

def spinB (f u : B K) : M K :=
  !![0,-f,0,0;f,0,0,0;u,0,0,fᵀ;0,-u,-fᵀ,0]

def spinLeft (P : M K) (q : B K) : M K :=
  spinA (k*q*P 2 3)ᵀ ((2:K)⁻¹ • (P 0 2*k)) (-(k*q))ᵀ ((2:K)⁻¹ • (P 1 2*k))

def spinDir (P : M K) (q : B K) : M K := -(spinLeft P q*P) - P*spinB 0 k

def spinSkew (P : M K) (q : B K) : K :=
  let L := (canonical P).linear
  let X := (canonical P).quadratic 3 0 - L 3 1 * q * L 2 0
  X 0 1 - X 1 0

def spinSlope (P : M K) (q : B K) : K :=
  let T := spinDir P q
  let H := linearDeriv P T
  (H 3 2 + q * (H 2 0 - T 2 1 * q * (canonical P).linear 2 0)).trace

theorem spinB_act {L R : ComplexMat 4} {e : ℂ} (v : DiagPole.Frame L R e)
    (f u : B ℂ) (hu : uᵀ = -u) :
    lie (data R R (spinB f u)) ∧ skew (data R R (spinB f u)) := by
  constructor
  · apply data_lie v.right
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, spinB, j, tr, hu, Fin.sum_univ_succ]
  have t : tr (spinB f u) * g + g * spinB f u = 0 := by
    ext i m : 1
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, spinB, g, tr, hu, Fin.sum_univ_succ]
  have s : Rᵀ * (1 : ComplexMat 4) * R = join g := by
    rw [Matrix.mul_one, v.metric, join_g]
  have w := data_pull v.right s t
  rw [Matrix.mul_one, Matrix.one_mul] at w
  exact eq_neg_of_add_eq_zero_left w

#print axioms spinB_act

end SP03.Series.JetFrame
end
