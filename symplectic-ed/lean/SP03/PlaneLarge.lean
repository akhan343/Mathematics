module
public import SP03.PlaneForced
public import SP03.PlaneCompact

/-! Exact count on four or more row pairs without assuming any normalization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


open Slice
variable {d : Idx m → ℂ}

theorem normalize_frame (p : X=A*Bᵀ) (l : IsUnit (Bᵀ*B*(Aᵀ*A)).det)
    (s : (Bᵀ*B*(Aᵀ*A)).charpoly.Separable) : Four.Admissible X := by
  obtain ⟨H,d,w,i,g⟩ := Slice.spectral_basis (r:=2) (G:=Bᵀ*B*(Aᵀ*A)) s
  have a := l.mul w
  rw [← det_mul,g,det_mul] at a
  have k := isUnit_of_mul_isUnit_right a
  rw [det_mul] at l
  have z : X*Xᵀ*(A*H)=A*H*diagonal d := by
    rw [p,transpose_mul,transpose_transpose]
    simpa only [Matrix.mul_assoc] using congrArg (fun M => A*M) g
  have b : IsUnit ((A*H)ᵀ*(A*H)).det := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,det_mul,det_mul,det_transpose]
    exact w.mul ((isUnit_of_mul_isUnit_right l).mul w)
  obtain ⟨D,j,q⟩ := rescale z i b
  let Y := A*H*D
  have v : Y*Yᵀ*A=A := by
    have o : H*D*(Yᵀ*A)=1 := by
      apply mul_eq_one_comm.mp
      rw [Matrix.mul_assoc,← Matrix.mul_assoc A]
      exact j
    calc
      _ = A*(H*D*(Yᵀ*A)) := by simp only [Y,Matrix.mul_assoc]
      _ = A := by rw [o,Matrix.mul_one]
  refine ⟨Y,Xᵀ*Y,d,?_,j,?_,k,i⟩
  · rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,p,← Matrix.mul_assoc,v]
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc X,q,
      ← Matrix.mul_assoc,j,Matrix.one_mul]

theorem automatic (a : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (r : X.rank=2) (h : Four.FourRows X) : Four.Admissible X := by
  obtain ⟨P,Q,E,F,p,v,w⟩ := thin_factor X r
  have t := incident_iff.mp c
  have za : skew ((diagonal d-X)*Q*Pᵀ*std m ℂ) := by
    simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc] using t.2.2
  have zb : skew ((diagonal d-X)ᵀ*P*Qᵀ*std m ℂ) := by
    simpa only [p,Matrix.mul_assoc] using t.1.2
  obtain ⟨s,y⟩ := recover v za
  obtain ⟨l,z⟩ := recover w zb
  rw [proportional s,Matrix.sub_mul] at y
  rw [proportional l,transpose_sub,diagonal_transpose,Matrix.sub_mul] at z
  have f := (sub_eq_iff_eq_add'.mp y).symm
  have g := (sub_eq_iff_eq_add'.mp z).symm
  conv at f => lhs; lhs; rw [p,Matrix.mul_assoc]
  conv at g => lhs; lhs; rw [p,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  obtain ⟨u,v,tr,b⟩ := roots_exist (Qᵀ*Q*(Pᵀ*P))
  have q := either_sign a p h (Qᵀ*Q) (Pᵀ*P) (by simp) (by simp) tr b f g
  obtain ⟨j,k⟩ := spectral tr b q
  exact normalize_frame p j k

def Wide (d : Idx m → ℂ) :=
  {Y : ComplexMat m // central (diagonal d) Y ∧ Y.rank=2 ∧ Four.FourRows Y}
theorem wide_equiv (a : AlgebraicIndependent ℚ d) :
    Nonempty (Wide d ≃ Four.Matrices d) := by
  refine ⟨Equiv.subtypeEquivRight fun X => and_congr_right fun c => ?_⟩
  exact ⟨fun ⟨r,h⟩ => ⟨automatic a c r h,h⟩,fun ⟨k,h⟩ => ⟨Four.rank k,h⟩⟩

/-- The count at an independent diagonal for all central matrices of
rank two meeting at least four pairs. There is no spectral hypothesis. -/
theorem wide_exact (a : AlgebraicIndependent ℚ d) :
    Nonempty (Wide d ≃ Fin (128*m.choose 4)) :=
  ⟨(wide_equiv a).some.trans (Four.exact_centres a).some⟩

theorem wide_unique (a : AlgebraicIndependent ℚ d) (z : Wide d) :
    UniqueAt (diagonal d) z.val :=
  four_unique a ⟨_,z.property.1,automatic a z.property.1 z.property.2.1 z.property.2.2,
    z.property.2.2⟩

end SP03.Series.Gauge.Plane
end

