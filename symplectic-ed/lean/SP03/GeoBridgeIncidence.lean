module
public import SP03.GeoBridgeSigns

/-! Prescribing the first variation of the incidence at fixed tensor in the original frames. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

variable {E F P Q : Tall m r ℂ} {D : Sq r ℂ}

theorem normal_of_sides (l : Zᵀ*W=0) (t : W*Zᵀ=0) : Normal (flipJ Z) W := by
  have f := congrArg Matrix.transpose l
  have g := congrArg Matrix.transpose t
  rw [transpose_mul,transpose_transpose,transpose_zero] at f g
  constructor
  · rw [sharp_flip,neg_mul,l,sharp,flipJ]
    simp only [neg_mul,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ) (std m ℂ),
      std_square,neg_mul,one_mul,mul_neg,← Matrix.mul_assoc Wᵀ,f,zero_mul,mul_zero,neg_zero]
  rw [sharp_flip,mul_neg,t,sharp,flipJ]
  simp only [mul_neg,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ) (std m ℂ),
    std_square,neg_mul,one_mul,← Matrix.mul_assoc Z,g,zero_mul,mul_zero,neg_zero]

theorem annihilator_lift (e : Eᵀ*A=1) (f : Fᵀ*B=1) (l : Kᵀ*D=0) (t : D*Kᵀ=0) :
    ∃ H : ComplexMat m, Aᵀ*H*B = -D ∧ Normal (flipJ (matrix A B K)) H := by
  refine ⟨-(E*D*Fᵀ),?_,normal_of_sides ?_ ?_⟩
  · rw [Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      back_pair e,Matrix.one_mul,Matrix.mul_assoc,f,Matrix.mul_one]
  · rw [matrix,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_neg]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ E,back_pair e,Matrix.one_mul,
      ← Matrix.mul_assoc Kᵀ D,l,Matrix.zero_mul,Matrix.mul_zero,neg_zero]
  rw [matrix,transpose_mul,transpose_mul,transpose_transpose,Matrix.neg_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Fᵀ B,f,Matrix.one_mul,
    ← Matrix.mul_assoc D Kᵀ,t,Matrix.zero_mul,Matrix.mul_zero,neg_zero]

theorem incidence_onto (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (l : Kᵀ*D=0) (t : D*Kᵀ=0) :
    ∃ x : Dir m r, speed A B K x=0 ∧ incidenceSpeed (U-matrix A B K) A B x = D := by
  obtain ⟨E,e⟩ := p.left
  obtain ⟨F,f⟩ := p.right
  obtain ⟨H,h,N⟩ := annihilator_lift e f l t
  obtain ⟨d,w⟩ := independent_free a (flat H)
  have b : md d U=H := Matrix.ext fun i j => w (i,j)
  have z := central_constant a p.centre d (b.symm ▸ N)
  obtain ⟨x,j⟩ := along_point p d
  refine ⟨x,j.tensor.symm.trans z,?_⟩
  have s := congrArg (diff (deriv d)) p.core
  have w' : diff (deriv d) (U-matrix A B K) = H := by rw [← b]; exact (md_sub0 d _ _).trans (by rw [z,sub_zero])
  rw [dmul (deriv_rule d),dmul (deriv_rule d),dtr,dnil,w',j.left,j.right,Matrix.add_mul,h] at s
  rw [incidenceSpeed,← sub_eq_zero]
  simpa only [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using s

end SP03.Series.Flags.Bridge
end
