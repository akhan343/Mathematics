module
public import RA18.FourthTensorDefs
@[expose] public section
/-! The three fourth-moment contraction identities in dimension three. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- The 36 terms corresponding to the two permutations of three coordinates.
The coefficient is the product of their signs. -/
private def alt (f : Ix → Ix → Ix → ℝ) : ℝ :=
  f (0,0) (1,1) (2,2)
  + f (0,1) (1,2) (2,0)
  + f (0,2) (1,0) (2,1)
  - f (0,0) (1,2) (2,1)
  - f (0,2) (1,1) (2,0)
  - f (0,1) (1,0) (2,2)
  + f (1,0) (2,1) (0,2)
  + f (1,1) (2,2) (0,0)
  + f (1,2) (2,0) (0,1)
  - f (1,0) (2,2) (0,1)
  - f (1,2) (2,1) (0,0)
  - f (1,1) (2,0) (0,2)
  + f (2,0) (0,1) (1,2)
  + f (2,1) (0,2) (1,0)
  + f (2,2) (0,0) (1,1)
  - f (2,0) (0,2) (1,1)
  - f (2,2) (0,1) (1,0)
  - f (2,1) (0,0) (1,2)
  - f (0,0) (2,1) (1,2)
  - f (0,1) (2,2) (1,0)
  - f (0,2) (2,0) (1,1)
  + f (0,0) (2,2) (1,1)
  + f (0,2) (2,1) (1,0)
  + f (0,1) (2,0) (1,2)
  - f (2,0) (1,1) (0,2)
  - f (2,1) (1,2) (0,0)
  - f (2,2) (1,0) (0,1)
  + f (2,0) (1,2) (0,1)
  + f (2,2) (1,1) (0,0)
  + f (2,1) (1,0) (0,2)
  - f (1,0) (0,1) (2,2)
  - f (1,1) (0,2) (2,0)
  - f (1,2) (0,0) (2,1)
  + f (1,0) (0,2) (2,1)
  + f (1,2) (0,1) (2,0)
  + f (1,1) (0,0) (2,2)

private theorem alt_eq (f : Ix → Ix → Ix → ℝ) :
    ∑ i, ∑ j, ∑ k, D i j k * f i j k = alt f := by
  simp [Fintype.sum_prod_type,D,eps,Fin.sum_univ_three,alt]
  ring

private theorem tri_alt (X Y Z : Op) :
    tri X Y Z = alt (fun i j k => alt (fun a b c => X i a * Y j b * Z k c)) := by
  simp only [← alt_eq,tri,mul_sum,mul_assoc]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

theorem moment3 (X : Op) (h : Normal X) :
    let P := X - sqr E
    tri X X X / 6 = 18 - 3/2 * (P*P).trace + 2/3 * (P*P*P).trace := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  simp only [tri_alt]
  simp [alt,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,
    E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply]
  ring

theorem moment1 (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm) :
    let P := X - sqr E
    let V := sqr (flat C)
    let W := mean C • bvec C - U C
    tri X V V / 4 = 9 * (xx C - usq C / 6)^2 + (W ⬝ᵥ P *ᵥ W) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  obtain ⟨u,v,w,x,y,z,rfl⟩ := exists_cform hC
  simp only [tri_alt]
  simp [alt,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,CForm,
    E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply,mulVec,dotProduct,
    mean,U,bvec,usq,xx,dev,pow_two]
  ring

theorem moment2 (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm) :
    let P := X - sqr E
    let H := P *ᵥ bvec C
    tri X X (sqr (flat C)) / 2 =
      (18 + (P*P).trace/2) * xx C + (6 - (P*P).trace/3) * usq C -
      3 * (bvec C ⬝ᵥ H) + 2 * (H ⬝ᵥ H) - 2 * (P*P*jordan (G C)).trace := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := h.exists_form
  obtain ⟨u,v,w,x,y,z,rfl⟩ := exists_cform hC
  simp only [tri_alt]
  simp [alt,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,CForm,
    E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply,mulVec,dotProduct,
    mean,U,G,jordan,bvec,usq,xx,dev,pow_two]
  ring

end RA18.Fourth

