module
public import SP03.PlanePivot

/-! The diagonal pivot conditions force the two recovered symmetric parameters to be off diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

theorem symmetric_factor {M : Frame m ℂ} (u : Eᵀ*A=1)
    (h : (M*Aᵀ)ᵀ=M*Aᵀ) : ∃ K : Sq 2 ℂ, Kᵀ=K ∧ M=A*K := by
  have t : A*(Mᵀ*E)=M := by
    rw [transpose_mul,transpose_transpose] at h
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,back_pair u,Matrix.mul_one]
  have k : Eᵀ*M=Mᵀ*E := by
    conv => lhs; rw [← t,← Matrix.mul_assoc,u,Matrix.one_mul]
  exact ⟨_,by rw [transpose_mul,transpose_transpose,k],t.symm⟩

theorem finite_left (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (t : Fits (diagonal d) Y) (p : Y=A*Bᵀ) (v : Eᵀ*A=1) (b : Hᵀ*B=1) :
    ∃ (K : Sq 2 ℂ) (s : ℂ), Kᵀ=K ∧ A*K+std m ℂ*A*(s • cross)=diagonal d*B := by
  obtain ⟨s,j⟩ := coefficient a g r t p b
  let M := diagonal d*B-std m ℂ*A*(s • cross)
  have u : M*Aᵀ=diagonal d*Yᵀ - s • (std m ℂ *minorForm A) := by
    simp only [M,Matrix.sub_mul,p,transpose_mul,transpose_transpose,
      Matrix.mul_smul,Matrix.smul_mul,minorForm,Matrix.mul_assoc]
  have k : (minorForm A)ᵀ= -minorForm A := by
    simp [minorForm,cross_t,Matrix.mul_assoc]
  have h : (M*Aᵀ)ᵀ=M*Aᵀ := by
    rw [u,transpose_sub,transpose_mul,transpose_transpose,transpose_smul,transpose_mul,
      k,std_transpose,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    rw [torsion,turn,smul_sub] at j
    rw [sub_eq_iff_eq_add.mp j]
    abel
  obtain ⟨K,l,z⟩ := symmetric_factor v h
  exact ⟨K,s,l,(sub_eq_iff_eq_add.mp z).symm⟩

theorem Jentry (A : Frame m ℂ) (i : Idx m) (j : Fin 2) :
    (std m ℂ*A) i j=sign i*A i.swap j := by
  cases i <;> simp [std_blocks,sign,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem hollow (g : Direction d Y) (p : Y=A*Bᵀ) (b : Anchors A)
    {K : Sq 2 ℂ} {s : ℂ} (h : A*K+std m ℂ*A*(s • cross)=diagonal d*B) :
    K 0 0=0 ∧ K 1 1=0 := by
  obtain ⟨i,k,u,v,w,e,f,t⟩ := b
  have q := congrArg (fun N : Frame m ℂ => N*Aᵀ) h
  change (A*K+std m ℂ*A*(s • cross))*Aᵀ=diagonal d*B*Aᵀ at q
  rw [Matrix.mul_assoc (diagonal d),show B*Aᵀ=Yᵀ by rw [p,transpose_mul,transpose_transpose]] at q
  have o (j : Idx m) := congrArg (fun N : ComplexMat m => N j j) q
  have a := o i
  have l := o k
  simp only [Matrix.diagonal_mul,transpose_apply,g.diag,mul_zero] at a l
  have mul₂ {ι κ : Type} (P : Matrix ι (Fin 2) ℂ) (Q : Matrix (Fin 2) κ ℂ) (u : ι) (v : κ) :
      (P*Q) u v=P u 0*Q 0 v+P u 1*Q 1 v := by rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp only [mul₂,Matrix.add_apply,transpose_apply,Jentry,cross,Matrix.smul_apply,smul_eq_mul] at a l
  constructor
  · simpa [v,w,u] using a
  · simpa [e,f,t] using l

end Pole

end SP03.Series.Gauge.Plane
end

