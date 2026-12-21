module
public import SP03.JetFrameAdapt
public import SP03.JetFrameLyapBlade
public import SP03.DiagPhaseTest

/-! Compression determinants and the middle trace, using only two-by-two
determinants and the six Plücker coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3800000
variable {d : Idx 4 → ℂ} {x y z : ℂ}

def evaluate (p : DiagPhase.Form ℂ) (x y : ℂ) := p.1*x^2 + p.2*y^2

theorem minors (n : Tall) (p : Fin 4 → ℂ) :
    let A := n*k*nᵀ
    (nᵀ * diagonal p * n).det =
      p 0*p 1*(A 0 1)^2 + p 0*p 2*(A 0 2)^2 + p 0*p 3*(A 0 3)^2 +
      p 1*p 2*(A 1 2)^2 + p 1*p 3*(A 1 3)^2 + p 2*p 3*(A 2 3)^2 := by
  simp [det_fin_two,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_two,k]
  ring

theorem blade_det (h : x≠0) (c : x^2+y^2+z^2=0) (p : Fin 4 → ℂ) :
    ((normalN x y z)ᵀ * diagonal p * normalN x y z).det =
      evaluate (DiagPhase.disc p) x y := by
  rw [minors]
  have e : z^2 = -x^2-y^2 := by linear_combination c
  simp [normal_blade h c,AlgBridge.blade,AlgBridge.six,e,evaluate,DiagPhase.disc]
  ring

def columnsN (d : Idx 4 → ℂ) (x y z : ℂ) := normalizeDelta d * normalN x y z
def columnsV (d : Idx 4 → ℂ) (x y z : ℂ) := normalizeDelta d * normalV x y z

theorem commute (p : Fin 4 → ℂ) (d : Idx 4 → ℂ) :
    diagonal p * normalizeDelta d = normalizeDelta d * diagonal p := by
  simp only [normalizeDelta,AlgBridge.invB,AlgBridge.undoMat,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem determinant (a : AlgebraicIndependent ℚ d) (h : x≠0) (c : x^2+y^2+z^2=0)
    (p : Fin 4 → ℂ) :
    (compress (aD d) (bD d) (columnsN d x y z) (diagonal p)).det =
      evaluate (DiagPhase.disc p) x y := by
  rw [compress,columnsN,← Matrix.mul_assoc (diagonal p),commute,Matrix.mul_assoc (normalizeDelta d)]
  rw [← delta,normalized_pair a,← Matrix.mul_assoc,blade_det h c]

def pD (d : Idx 4 → ℂ) (i : Fin 4) := d (.inl i)*d (.inr i)
def qD (d : Idx 4 → ℂ) (i : Fin 4) := d (.inl i)^2+d (.inr i)^2

theorem product_eq (d : Idx 4 → ℂ) : aD d * bD d=diagonal (pD d) := by
  rw [aD,bD,diagonal_mul_diagonal]
  rfl

theorem sum_eq (d : Idx 4 → ℂ) : aD d*aD d + bD d*bD d=diagonal (qD d) := by
  rw [aD,bD,diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_add]
  simp [qD,sq,AlgBridge.plus,AlgBridge.minus]

theorem det_F (a : AlgebraicIndependent ℚ d) (h : x≠0) (c : x^2+y^2+z^2=0) :
    (Fmat (aD d) (bD d) (columnsN d x y z)).det = evaluate (DiagPhase.data d).f x y := by
  rw [Fmat,product_eq,determinant a h c]
  rfl

theorem det_T (a : AlgebraicIndependent ℚ d) (h : x≠0) (c : x^2+y^2+z^2=0) :
    (Tmat (aD d) (bD d) (columnsN d x y z)).det = evaluate (DiagPhase.data d).q x y := by
  rw [Tmat,sum_eq,determinant a h c]
  rfl

theorem det_mixed (a : AlgebraicIndependent ℚ d) (h : x≠0) (c : x^2+y^2+z^2=0) :
    let X := Fmat (aD d) (bD d) (columnsN d x y z)
    let Y := Tmat (aD d) (bD d) (columnsN d x y z)
    (X+Y).det-X.det-Y.det = evaluate (DiagPhase.data d).m x y := by
  dsimp only
  rw [det_F a h c,det_T a h c,Fmat,Tmat,product_eq,sum_eq,compress,compress,
    ← Matrix.mul_add,← Matrix.add_mul,diagonal_add]
  change (compress (aD d) (bD d) (columnsN d x y z) (diagonal (pD d+qD d))).det - _ - _ = _
  rw [determinant a h c]
  change evaluate (DiagPhase.disc (pD d+qD d)) x y - evaluate (DiagPhase.disc (pD d)) x y -
    evaluate (DiagPhase.disc (qD d)) x y = evaluate (DiagPhase.mix (pD d) (qD d)) x y
  simp [evaluate,DiagPhase.mix]
  ring

end SP03.Series.JetFrame
end
