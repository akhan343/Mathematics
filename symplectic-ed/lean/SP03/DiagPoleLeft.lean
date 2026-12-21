module
public import SP03.DiagPoleRight

/-! A dual frame in the two eigenspaces of the complex structure. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

namespace Pair
variable (p : Pair)
def x := p.a * p.b
def y := p.c * p.d
def r := (p.y - p.x)⁻¹
def u := p.n⁻¹
def v := p.m⁻¹
theorem units : p.n*p.u=1 ∧ p.m*p.v=1 ∧ (p.y-p.x)*p.r=1 := by
  have a : p.n≠0 := by intro h; have k := p.n2; simp [h] at k
  have b : p.m≠0 := by intro h; have k := p.m2; simp [h] at k
  exact ⟨mul_inv_cancel₀ a,mul_inv_cancel₀ b,mul_inv_cancel₀ p.cross⟩

def L : Bl ℂ :=
  let a := p.n
  let b := p.m
  let c := -p.x*p.n/2
  let d := -p.y*p.m/2
  let f := e*p.u*p.r
  let g := -e*p.v*p.r
  let k := p.y*f/2
  let l := p.x*g/2
  !![a,c,f,k;
     b,d,g,l;
     e*a,e*c,-e*f,-e*k;
     e*b,e*d,-e*g,-e*l]
theorem eig : j * p.L = p.L * h e := by
  have z := e2
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [L,j,h,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply] <;> grind only

theorem lag : p.Lᵀ * j * p.L = form := by
  have z := e2
  obtain ⟨a,b,c⟩ := p.units
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [L,j,form,Matrix.mul_apply,Fin.sum_univ_succ] <;> grind only

theorem invL : (-form * p.Lᵀ * j) * p.L=1 := by
  have a : (form : Bl ℂ)*form= -1 := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [form,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc p.Lᵀ,p.lag,Matrix.neg_mul,a,neg_neg]

def data := -form * p.Lᵀ * j * p.D * p.R
theorem model : p.D * p.R = p.L * p.data := by
  rw [data,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp p.invL,Matrix.one_mul]

theorem first (i : Fin 4) : p.data i 0 = ![0,-2,0,0] i := by
  have h : ∀ k : Fin 4, (p.D * p.R) k 0 = -2 * p.L k 1 := by
    intro k
    fin_cases k <;> simp [D,R,L,x,y,diagonal_mul] <;> ring
  have f := congrArg (fun T : Bl ℂ => T i 1) p.invL
  rw [Matrix.mul_apply,Matrix.one_apply] at f
  rw [data,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [h, mul_left_comm _ (-2 : ℂ),← Finset.mul_sum,f]
  fin_cases i <;> simp

theorem last (k : Fin 4) : p.data 3 k = ![0,0,0,1] k := by
  have z := e2
  have a := p.n2
  have b := p.m2
  rw [data,Matrix.mul_apply,D]
  simp only [mul_diagonal]
  simp only [Matrix.mul_apply,transpose_apply]
  fin_cases k <;> simp [form,L,j,R,Fin.sum_univ_succ] <;> grind only

theorem v_entry : p.data 1 1 = -e * p.r * (p.a^2+p.b^2-(p.c^2+p.d^2)) := by
  have z := e2
  obtain ⟨a,b,c⟩ := p.units
  rw [data,Matrix.mul_apply,D]
  simp only [mul_diagonal]
  simp only [Matrix.mul_apply,transpose_apply]
  simp [form,L,j,R,Fin.sum_univ_succ]
  grind only
end Pair

end SP03.Series.DiagPole
end
