from itertools import product
import sympy as sy
from math import gcd,lcm
from pathlib import Path
import argparse
Q=sy.Rational
x0,x1,x2,x3,x4,x5,x6,x7,x8=coord=sy.symbols('x0:9')
u0,u1,u3,u4,u5=dev=sy.symbols('u0,u1,u3,u4,u5')
b=sy.Matrix([[u0,u3,u4],[u3,u1,u5],[u4,u5,-u0-u1]])
d=sy.symbols('d')
k,s=sy.symbols('k s')
w=sy.Matrix.diag(1,1,1,2,2,2)
A=sy.Matrix([[-x0-x1,x0,x1,x3,x4,-x7-x8],[x0,-x0-x2,x2,x5,-x4-x6,x7],
 [x1,x2,-x1-x2,-x3-x5,x6,x8],[x3,x5,-x3-x5,x0,-x7-x8,-x4-x6],
 [x4,-x4-x6,x6,-x7-x8,x1,-x3-x5],[-x7-x8,x7,x8,-x4-x6,-x3-x5,x2]])
pairs=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
def flat(M):return sy.Matrix([M[i,j] for i,j in pairs])
def jord(M):
 I=sy.eye(3)
 return sy.Matrix([[(I[i,r]*M[j,l]+I[i,l]*M[j,r]+I[j,r]*M[i,l]+I[j,l]*M[i,r])/4-
    (I[i,j]*M[r,l]+I[r,l]*M[i,j])/3 for i,j in pairs]for r,l in pairs])
def ip(M,N):return sy.expand((M*w*N*w).trace())
def basis(vectors):
 out=[]
 for v in vectors:
  for y in out:v=v-y*(ip(y,v)/ip(y,y))
  v=v*lcm(*(int(a.q) for a in v));v=v/gcd(*(int(a) for a in v))
  out.append(v)
 return out
def tensors():
 H=basis([A.diff(x) for x in coord]);J=basis([jord(b.diff(x)) for x in dev])
 U=(b*b).trace()
 G=d*b+2*(b*b-U*sy.eye(3)/3)
 D=flat(b)*flat(b).T
 F=A*w*A
 V=ip(A,A)
 xx=[];yy=[];coeff=[]
 for i,o in enumerate(H+J):
  q=ip(o,F)
  t=ip(o,A)-k*s*ip(o,D) if i<9 else 15*s*(3*ip(o,jord(G))-k*ip(o,D))
  z=ip(o,o)*(1 if i<9 else 15)
  f=gcd(*(int(c.p) for c in sy.Poly(q,coord).coeffs()))
  g=gcd(*(int(c.p) for c in sy.Poly(t,*coord,*dev,d,k,s).coeffs()))
  a=gcd(abs(f),abs(g)) or 1
  xx.append(sy.factor(q/a));yy.append(sy.factor(t/a));coeff.append(a*a/z)
 def dot(r,t):return sum(x*y*z for x,y,z in zip(r,t,coeff))
 assert sy.expand(dot(xx,xx)-V*V/30)==0
 assert sy.expand(dot(xx,yy)-ip(A,F)-3*s*ip(F,jord(G))+k*s*(ip(D,F)-U*V/5))==0
 assert sy.expand(dot(yy,yy)-V+2*k*s*ip(A,D)-Q(18,35)*(k*s*U)**2-Q(315,4)*s*s*(d*d*U+(2-Q(4,7)*k)**2*U*U/6+2*(2-Q(4,7)*k)*d*(b**3).trace()))==0
 return xx,yy,coeff
def code():
 xx,yy,c=tensors()
 def seq(v):
  return ',\n    '.join(str(t).replace('**','^') for t in v)
 coords='\n'.join(f'  let x{i} := X {z}' for i,z in enumerate(['(0,0) (1,1) - 3/5','(0,0) (2,2) - 3/5','(1,1) (2,2) - 3/5','(0,0) (0,1)','(0,0) (0,2)','(1,1) (0,1)','(2,2) (0,2)','(1,1) (1,2)','(2,2) (1,2)']))
 return TEMPLATE.replace('XCOORD',coords).replace('XVECTOR',seq(xx)).replace('YVECTOR',seq(yy)).replace('COEFFICIENTS',', '.join(map(str,c)))

TEMPLATE=r'''module
public import RA18.MomentSquare
@[expose] public section
/-! Rational coordinates for the traceless fourth-moment calculation.
The generator in experiments/spin_coordinates.py is optional. All three
polynomial identities below are checked in the kernel. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

abbrev Coord := Fin 14 → ℝ

def coeff : Coord :=
  ![COEFFICIENTS]

private lemma coeff_pos (i : Fin 14) : 0 ≤ coeff i := by
  fin_cases i <;> norm_num [coeff]

def dot (p q : Coord) : ℝ := ∑ i, coeff i * p i * q i

lemma cs (p q : Coord) : (dot p q)^2 ≤ dot p p * dot q q := by
  let v (p : Coord) (i : Fin 14) := Real.sqrt (coeff i) * p i
  have h (p q : Coord) : dot p q = ∑ i, v p i * v q i := by
    unfold dot
    apply sum_congr rfl
    intro i _
    unfold v
    linear_combination -(p i * q i) * Real.sq_sqrt (coeff_pos i)
  rw [h,h,h]
  simpa only [pow_two] using sum_mul_sq_le_sq_mul_sq univ (v p) (v q)

def var (X : Op) := ((X - sqr E) * (X - sqr E)).trace - 36/5

def left (X : Op) : Coord :=
XCOORD
  ![XVECTOR]

def right (X : Op) (C : Mat) (s k : ℝ) : Coord :=
XCOORD
  let d := mean C
  let u0 := dev C 0 0
  let u1 := dev C 1 1
  let u3 := dev C 0 1
  let u4 := dev C 0 2
  let u5 := dev C 1 2
  ![YVECTOR]

lemma lhs_sq (X : Op) (h : Normal X) :
    dot (left X) (left X) = (var X)^2 / 30 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  simp [dot,coeff,left,var,Fintype.sum_prod_type, Fin.sum_univ_succ, XForm,ixnum,
    E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply]
  ring

private lemma dev_form (C : Mat) (hc : C.IsSymm) :
    ∃ a b d e f, dev C = CForm a b (-a-b) d e f := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := exists_cform hc
  refine ⟨a-(a+b+c)/3,b-(a+b+c)/3,d,e,f,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dev,mean,CForm,trace,Fin.sum_univ_three,Matrix.one_apply]
  ring

lemma rhs_sq (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm) (s k : ℝ) :
    let P := X - sqr E
    let u := usq C
    let z := 2-4*k/7
    dot (right X C s k) (right X C s k) =
      var X - 2*k*s*((bvec C ⬝ᵥ P *ᵥ bvec C)-6/5*u) + 18/35*(k*s*u)^2 +
      315/4*s^2*(xx C*u + z^2*u^2/6 + 2*z*mean C*(U C ⬝ᵥ bvec C)) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  obtain ⟨p,q,r,t,v,hdev⟩ := dev_form C hC
  simp [dot,coeff,right,var,Fintype.sum_prod_type, Fin.sum_univ_succ, XForm,ixnum,
    E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply,mulVec,dotProduct,
    U,bvec,usq,xx,hdev,CForm,pow_two]
  ring

lemma cross (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm) (s k : ℝ) :
    let P := X - sqr E
    let H := P *ᵥ bvec C
    dot (left X) (right X C s k) =
      (P*P*P).trace - 216/25 - 18/5*var X + 3*s*(P*P*jordan (G C)).trace -
      k*s*((H ⬝ᵥ H)-12/5*(bvec C ⬝ᵥ H)+36/25*usq C - usq C*var X/5) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  obtain ⟨p,q,r,t,v,hdev⟩ := dev_form C hC
  simp [dot,coeff,left,right,var,Fintype.sum_prod_type, Fin.sum_univ_succ, XForm,ixnum,
    E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply,mulVec,dotProduct,
    U,bvec,usq,G,jordan,hdev,CForm,pow_two]
  ring

lemma var_nonneg (X : Op) (h : Normal X) : 0 ≤ var X := by
  let R := X - XForm (3/5) (3/5) (3/5) 0 0 0 0 0 0
  have he : var X = ∑ i, ∑ j, (R i j)^2 := by
    unfold R
    obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
    simp [var,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,
      E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply]
    ring
  rw [he]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

end RA18.Fourth.Spin
'''

if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--write',action='store_true')
 dest=Path(__file__).resolve().parents[1]/'lean'/'RA18'/'SpinHarmonic.lean'
 if p.parse_args().write:dest.write_text(code())
 elif code()!=dest.read_text():raise ArithmeticError('coordinate file mismatch')
 print('Checked the quartic coordinate identities.')

