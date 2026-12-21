module
public import SP03.DiagPoleForms

/-! A right frame whose metric and alternating Gram matrices are both constant. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

abbrev e := Complex.I
theorem e2 : e^2 = -1 := Complex.I_sq
structure Pair where
  a : ℂ
  c : ℂ
  b : ℂ
  d : ℂ
  n : ℂ
  m : ℂ
  n2 : (b^2-a^2)*n^2=1
  m2 : (d^2-c^2)*m^2= -1
  cross : c*d-a*b ≠ 0
  trace : a^2+b^2-(c^2+d^2) ≠ 0

namespace Pair
variable (p : Pair)
def D := diagonal ![p.a,p.c,p.b,p.d]
def R : Bl ℂ :=
  let x := p.b*p.n
  let y := p.d*p.m
  let u := e*p.a*p.n
  let v := e*p.c*p.m
  !![x,-u,-x/2,-u/2;
     y,-v,y/2,v/2;
     u,x,-u/2,x/2;
     v,y,v/2,-y/2]

theorem metric : p.Rᵀ * p.R = gram := by
  have k := e2
  have g := p.n2
  have f := p.m2
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [R,gram,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    grind only

theorem alt : p.Rᵀ * j * p.R = form := by
  let z : Bl ℂ := !![0,1,0,0;-1,0,0,0;0,0,0,-1;0,0,1,0]
  have h : j*p.R=p.R*z := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [R,j,z,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,metric]
  ext i l
  fin_cases i <;> fin_cases l <;> simp [gram,form,z,Matrix.mul_apply,Fin.sum_univ_succ]
end Pair

end SP03.Series.DiagPole
end
