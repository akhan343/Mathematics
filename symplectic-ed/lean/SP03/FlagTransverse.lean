module
public import SP03.MergeDegree

/-! Simultaneous normal coordinates on the two symplectic quotients above every critical matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

theorem split_at (a : AlgebraicIndependent ℚ (flat U)) : Split U := by
  obtain ⟨u,b,_,R,d,⟨i,nz⟩,s,g⟩ := independent_on_open (generic_split m)
  obtain ⟨f,e⟩ := conjugate b a
  have j : f.mapMatrix (std m ℂ)=std m ℂ := by
    rw [std_blocks]
    ext k l
    rcases k with k|k <;> rcases l with l|l <;> simp [Matrix.one_apply,apply_ite f]
  have y : f.mapMatrix (matrixOf u)=U := Matrix.ext fun k l => e (k,l)
  have tr (A : ComplexMat m) : f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl
  refine ⟨f.mapMatrix R,f ∘ d,⟨f.injective.comp i,fun k => (map_ne_zero f).mpr (nz k)⟩,?_,?_⟩
  · simpa only [Sp,map_mul,tr,j] using congrArg f.mapMatrix (show Rᵀ*std m ℂ*R=std m ℂ from s)
  · have p : f.mapMatrix (paired d)=paired (f ∘ d) := by
      rw [paired_diag,paired_diag]
      ext k l
      by_cases t : k=l <;> simp [t]
    simpa only [gram,jd,map_mul,tr,j,p,y] using congrArg f.mapMatrix g

/-- The first two orthogonalities allow extending the column and row spaces.
The last equation is for the *ordinary* residual pairing. -/
structure Adapted (U Z : ComplexMat m) (L R : Rect m n ℂ) (d : Fin n → ℂ) : Prop where
  simple : good d
  left : Zᵀ*std m ℂ*L=0
  right : Z*std m ℂ*R=0
  lgram : Lᵀ*std m ℂ*L=jd d
  rgram : Rᵀ*std m ℂ*R=std n ℂ
  residual : Lᵀ*(U-Z)*R= -jd d

theorem symplectic_rect {P : ComplexMat m} {G : Rect m n ℂ} (g : Embeds P G) :
    Gᵀ * std m ℂ * G = std n ℂ := by
  have h := congrArg (std n ℂ * ·) g.small
  simpa only [dag, Matrix.mul_neg,← Matrix.mul_assoc,std_square,Matrix.neg_mul,
    Matrix.one_mul,neg_neg,Matrix.mul_one] using h

theorem adjoint_left (G : Rect m n ℂ) :
    (std m ℂ * G)ᵀ = -(std n ℂ * dag G) := by
  simp [dag, ← Matrix.mul_assoc]

theorem adapt {P Q : ComplexMat m} {G E : Rect m n ℂ}
    (q : Cut (sharp (flipJ Z)) Q) (p : Cut (flipJ Z) P) (g : Embeds Q G) (h : Embeds P E)
    (b : Split (smaller G E (U-Z))) :
    ∃ L R : Rect m n ℂ, ∃ d, Adapted U Z L R d := by
  let Y := smaller G E (U-Z)
  obtain ⟨T,d,a,s,x⟩ := b
  let C := std m ℂ * G
  have z : Zᵀ*G=0 := by
    have v := q.zero
    rw [sharp_flip,neg_mul,neg_eq_zero] at v
    rw [← g.apply,← Matrix.mul_assoc,v,Matrix.zero_mul]
  have u : Z*std m ℂ*E=0 := by
    have v := congrArg (std m ℂ * ·) p.zero
    simp only [flipJ,← Matrix.mul_assoc,std_square,neg_mul,one_mul,mul_zero,neg_eq_zero] at v
    rw [← h.apply,← Matrix.mul_assoc,v,Matrix.zero_mul]
  have c : Cᵀ * std m ℂ * C=std n ℂ := by
    rw [adjoint_left,show C=std m ℂ*G from rfl,Matrix.neg_mul,Matrix.neg_mul]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ) (std m ℂ),std_square,
      Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,neg_neg,g.small,mul_one]
  refine ⟨C*(Y*T),E*T,d,a,?_,?_,?_,?_,?_⟩
  · simp only [C,← Matrix.mul_assoc, Matrix.mul_assoc Zᵀ (std m ℂ) (std m ℂ),std_square,
      mul_neg,mul_one,Matrix.neg_mul,z,Matrix.zero_mul,neg_zero]
  · rw [← Matrix.mul_assoc,u,Matrix.zero_mul]
  · rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Cᵀ,
      ← Matrix.mul_assoc (Cᵀ * _),c,← Matrix.mul_assoc]
    exact x
  · rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Eᵀ,
      ← Matrix.mul_assoc (Eᵀ * _),symplectic_rect h,← Matrix.mul_assoc]
    exact s
  · rw [← x,gram,transpose_mul C,adjoint_left]
    simp only [Y,smaller,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]

end SP03.Series.Flags
end
