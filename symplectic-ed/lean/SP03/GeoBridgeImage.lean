module
public import SP03.GeoBridgeCompression

/-! Both inclusions for the image of the fixed-tensor incidence derivative. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

variable {h : ℕ} {V T G H : Box r h} {E F P Q : Tall m r ℂ}

def step (W : ComplexMat m) (A B P Q : Tall m r ℂ) :=
  Pᵀ*W*B+Aᵀ*W*Q

theorem step_horiz (c : Aᵀ*W*B=0) (E F P Q : Tall m r ℂ) :
    step W A B (horiz A E P) (horiz B F Q) = step W A B P Q := by
  rw [step,horiz,horiz,transpose_sub,transpose_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc (Eᵀ*P)ᵀ,Matrix.mul_assoc (Eᵀ*P)ᵀ,← Matrix.mul_assoc (Aᵀ*_),c,Matrix.mul_zero,
    Matrix.zero_mul,sub_zero,sub_zero,step]

theorem step_target (n : Normal (flipJ (matrix A B K)) W) (e : Eᵀ*A=1) (f : Fᵀ*B=1)
    (u : variation A P) (v : variation B Q) (j : P*K=0) (k : Q*Kᵀ=0) :
    Kᵀ*step W A B P Q=0 ∧ step W A B P Q*Kᵀ=0 := by
  have c : Pᵀ*std m ℂ*matrix A B K=0 := by
    rw [matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,eq_neg_of_add_eq_zero_left u,
      Matrix.neg_mul,Matrix.mul_assoc,j,Matrix.mul_zero,neg_zero,Matrix.zero_mul]
  have d : matrix A B K*std m ℂ*Q=0 := by
    have a : K*Qᵀ=0 := by simpa using congrArg Matrix.transpose k
    rw [matrix,Matrix.mul_assoc (A*K),Matrix.mul_assoc,eq_neg_of_add_eq_zero_right v,Matrix.mul_neg]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc K Qᵀ,a,Matrix.zero_mul,Matrix.mul_zero,neg_zero]
  have l := n.left
  have r := n.right
  rw [sharp_flip,neg_mul,flipJ] at l
  rw [sharp_flip,mul_neg,flipJ] at r
  have g : Pᵀ*W*(matrix A B K)ᵀ=0 := by
    rw [Matrix.mul_assoc,← neg_eq_zero,← Matrix.mul_neg,r]
    simp only [← Matrix.mul_assoc,c,Matrix.zero_mul]
  have y : (matrix A B K)ᵀ*W*Q=0 := by
    rw [← neg_eq_zero,← Matrix.neg_mul,l]
    simp only [Matrix.mul_assoc,d,Matrix.mul_zero]
  constructor
  · have b := congrArg (fun X => Fᵀ*X) y
    simp only [matrix,transpose_mul,transpose_transpose,← Matrix.mul_assoc,f,
      Matrix.one_mul,Matrix.mul_zero] at b
    rw [step,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,j,
      transpose_zero,Matrix.zero_mul,Matrix.zero_mul,zero_add]
    simpa only [Matrix.mul_assoc] using b
  have a := congrArg (fun X => X*E) g
  simp only [matrix,transpose_mul,transpose_transpose,Matrix.mul_assoc,
      back_pair e,Matrix.mul_one,Matrix.zero_mul] at a
  rw [step,Matrix.add_mul,Matrix.mul_assoc (Aᵀ*_),k,Matrix.mul_zero,add_zero]
  simpa only [Matrix.mul_assoc] using a

theorem step_range (p : Critical U A B K) {x : Dir m r} (z : speed A B K x=0) :
    Kᵀ*incidenceSpeed (U-matrix A B K) A B x=0 ∧
    incidenceSpeed (U-matrix A B K) A B x*Kᵀ=0 := by
  obtain ⟨E,e⟩ := p.left
  obtain ⟨F,f⟩ := p.right
  obtain ⟨j,k⟩ := speed_fixes e f z
  have t := step_target (central_normal p.centre) e f
    (horiz_motion p.leftIso _ (acts x.1.property _))
    (horiz_motion p.rightIso _ (acts x.2.1.property _)) j k
  rw [step_horiz p.core] at t
  exact t

theorem incidence_range (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (D : Sq r ℂ) :
    (∃ x : Dir m r, speed A B K x=0 ∧ incidenceSpeed (U-matrix A B K) A B x = D) ↔
      Kᵀ*D=0 ∧ D*Kᵀ=0 := by
  constructor
  · rintro ⟨x,t,rfl⟩; exact step_range p t
  rintro ⟨l,t⟩
  exact incidence_onto a p l t

theorem cut_zero (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H) {D : Sq r ℂ}
    (l : Kᵀ*D=0) (u : D*Kᵀ=0) : Gᵀ*D*H=0 ↔ D=0 := by
  constructor
  · intro g
    have z := congrArg (fun X => V*X*Tᵀ) g
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,v.recover l,t.expand u,Matrix.mul_zero,
      Matrix.zero_mul] at z
  intro w
  rw [w,Matrix.mul_zero,Matrix.zero_mul]

end SP03.Series.Flags.Bridge
end
