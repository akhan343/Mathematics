module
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
  ![1/8, 1/504, 2/315, 1, 1, 1/7, 1/7, 1, 1/7, 1/280, 1/840, 1/70, 1/70, 1/70]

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
  let x0 := X (0,0) (1,1) - 3/5
  let x1 := X (0,0) (2,2) - 3/5
  let x2 := X (1,1) (2,2) - 3/5
  let x3 := X (0,0) (0,1)
  let x4 := X (0,0) (0,2)
  let x5 := X (1,1) (0,1)
  let x6 := X (2,2) (0,2)
  let x7 := X (1,1) (1,2)
  let x8 := X (2,2) (1,2)
  ![-2*(2*x0*x1 + 2*x0*x2 + x1^2 - x1*x2 + x2^2 - 3*x3^2 - 6*x3*x5 - 4*x4*x6 - 3*x5^2 - 3*x6^2 - 4*x7*x8 - 3*x8^2),
    -2*(8*x0^2 + 14*x0*x1 - 10*x0*x2 - x1^2 + 17*x1*x2 + 7*x2^2 + 3*x3^2 - 26*x3*x5 - 24*x4^2 - 44*x4*x6 - 21*x5^2 - 21*x6^2 - 24*x7^2 - 28*x7*x8 + 3*x8^2),
    -8*x0^2 + 13*x0*x1 - 17*x0*x2 - 8*x1^2 - 17*x1*x2 + 2*x2^2 + 24*x3^2 + 26*x3*x5 + 24*x4^2 + 26*x4*x6 - 6*x5^2 - 6*x6^2 + 24*x7^2 + 46*x7*x8 + 24*x8^2,
    3*x0*x3 + 3*x0*x5 + 2*x1*x5 + 3*x2*x3 + 2*x2*x5 + 2*x6*x7,
    2*x0*x6 + 3*x1*x4 + 3*x1*x6 + 3*x2*x4 + 2*x2*x6 + 2*x5*x8,
    3*x0*x3 + 3*x0*x5 + 8*x1*x3 + 6*x1*x5 - x2*x3 - 6*x2*x5 + 8*x4*x8 - 6*x6*x7,
    8*x0*x4 + 6*x0*x6 + 3*x1*x4 + 3*x1*x6 - x2*x4 - 6*x2*x6 + 8*x3*x7 - 6*x5*x8,
    2*x0*x8 + 3*x1*x7 + 2*x1*x8 + 3*x2*x7 + 3*x2*x8 + 2*x3*x6,
    8*x0*x7 + 6*x0*x8 - x1*x7 - 6*x1*x8 + 3*x2*x7 + 3*x2*x8 - 6*x3*x6 + 8*x4*x5,
    8*(2*x0^2 + x0*x1 - x1*x2 - 2*x2^2 - 3*x3*x5 + x4^2 - x5^2 - x6^2 + x7^2 + 3*x7*x8),
    8*(2*x0^2 - x0*x1 + 2*x0*x2 - 4*x1^2 - x1*x2 + 2*x2^2 - 2*x3^2 - 3*x3*x5 + x4^2 + 6*x4*x6 + x5^2 + x6^2 + x7^2 - 3*x7*x8 - 2*x8^2),
    4*(2*x0*x3 + 2*x0*x5 - 4*x1*x3 - 3*x1*x5 - 3*x2*x3 - 4*x2*x5 + 3*x4*x8 + 3*x6*x7 + 7*x6*x8),
    -4*(4*x0*x4 + 3*x0*x6 - 2*x1*x4 - 2*x1*x6 + 3*x2*x4 + 4*x2*x6 - 3*x3*x7 - 7*x5*x7 - 3*x5*x8),
    -4*(4*x0*x7 + 3*x0*x8 + 3*x1*x7 + 4*x1*x8 - 2*x2*x7 - 2*x2*x8 - 7*x3*x4 - 3*x3*x6 - 3*x4*x5)]

def right (X : Op) (C : Mat) (s k : ℝ) : Coord :=
  let x0 := X (0,0) (1,1) - 3/5
  let x1 := X (0,0) (2,2) - 3/5
  let x2 := X (1,1) (2,2) - 3/5
  let x3 := X (0,0) (0,1)
  let x4 := X (0,0) (0,2)
  let x5 := X (1,1) (0,1)
  let x6 := X (2,2) (0,2)
  let x7 := X (1,1) (1,2)
  let x8 := X (2,2) (1,2)
  let d := mean C
  let u0 := dev C 0 0
  let u1 := dev C 1 1
  let u3 := dev C 0 1
  let u4 := dev C 0 2
  let u5 := dev C 1 2
  ![k*s*u0^2 - 2*k*s*u0*u1 + k*s*u1^2 - 4*k*s*u3^2 + 8*x0 + x1 + x2,
    31*k*s*u0^2 + 34*k*s*u0*u1 + 7*k*s*u1^2 + 4*k*s*u3^2 - 32*k*s*u4^2 + 63*x1 + 7*x2,
    2*k*s*u0^2 + 17*k*s*u0*u1 + 17*k*s*u1^2 + 2*k*s*u3^2 + 2*k*s*u4^2 - 18*k*s*u5^2 + 35*x2,
    -2*k*s*u0*u3 - k*s*u1*u3 + 2*k*s*u4*u5 + 4*x3 + 3*x5,
    -k*s*u0*u4 + k*s*u1*u4 + 2*k*s*u3*u5 + 4*x4 + 3*x6,
    2*k*s*u0*u3 - 5*k*s*u1*u3 + 2*k*s*u4*u5 + 7*x5,
    7*k*s*u0*u4 + 5*k*s*u1*u4 + 2*k*s*u3*u5 + 7*x6,
    k*s*u0*u5 - k*s*u1*u5 + 2*k*s*u3*u4 + 4*x7 + 3*x8,
    5*k*s*u0*u5 + 7*k*s*u1*u5 + 2*k*s*u3*u4 + 7*x8,
    15*s*(14*d*u0 + 7*d*u1 + 8*k*u0*u1 + 4*k*u1^2 - 4*k*u3^2 + 4*k*u5^2 - 28*u0*u1 - 14*u1^2 + 14*u3^2 - 14*u5^2),
    15*s*(21*d*u1 + 8*k*u0^2 + 8*k*u0*u1 - 4*k*u1^2 - 4*k*u3^2 + 8*k*u4^2 - 4*k*u5^2 - 28*u0^2 - 28*u0*u1 + 14*u1^2 + 14*u3^2 - 28*u4^2 + 14*u5^2),
    -15*s*(-7*d*u3 + 4*k*u0*u3 + 4*k*u1*u3 + 4*k*u4*u5 - 14*u0*u3 - 14*u1*u3 - 14*u4*u5),
    15*s*(7*d*u4 + 4*k*u1*u4 - 4*k*u3*u5 - 14*u1*u4 + 14*u3*u5),
    15*s*(7*d*u5 + 4*k*u0*u5 - 4*k*u3*u4 - 14*u0*u5 + 14*u3*u4)]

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
