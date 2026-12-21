module
public import SP03.PlaneSound

/-! Homogeneous compatibility of the skew data term with every two-column minor. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

def torsion {K : Type} [Field K] (V Y : Mat m K) := V*Yᵀ-Y*Vᵀ
def turn {K : Type} [Field K] (Q : Mat m K) := std m K*Q-Q*std m K
def minorForm (A : Frame m ℂ) := A*cross*Aᵀ
def proportionalRows {K : Type} [Field K] (X Y : Mat m K) :=
  ∀ i j k l, X i j * Y k l=X k l * Y i j

theorem minor_factor (p : Y=A*Bᵀ) (r : Rᵀ= -R) :
    ∃ α : ℂ, Y*R*Yᵀ=α • minorForm A := by
  have w : (Bᵀ*R*B)ᵀ= -(Bᵀ*R*B) := by
    rw [transpose_mul,transpose_mul,r,transpose_transpose,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  refine ⟨(Bᵀ*R*B) 0 1,?_⟩
  calc
    _ = A*(Bᵀ*R*B)*Aᵀ := by rw [p,transpose_mul,transpose_transpose]; simp only [Matrix.mul_assoc]
    _ = _ := by
      conv => lhs; rw [proportional w,Matrix.mul_smul,Matrix.smul_mul]
      rfl

theorem turn_scale (α : ℂ) (G : ComplexMat m) : turn (α • G)=α • turn G := by
  rw [turn,turn,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem projected (h : central D Y) (p : Y=A*Bᵀ) (v : Eᵀ*A=1) :
    ∃ s : ℂ, torsion D Y=s • turn (minorForm A) := by
  have t := incident_iff.mp h
  have za : skew ((D-Y)*B*Aᵀ*std m ℂ) := by
    simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc] using t.2.2
  obtain ⟨x,y⟩ := recover v za
  obtain ⟨s,z⟩ : ∃ s : ℂ, (D-Y)*B=std m ℂ*A*(s • cross) := by
    rw [proportional x] at y
    exact ⟨_,y⟩
  have k : (D-Y)*Yᵀ=s • (std m ℂ*minorForm A) := by
    rw [show Yᵀ=B*Aᵀ by rw [p,transpose_mul,transpose_transpose],
      ← Matrix.mul_assoc,z,Matrix.mul_smul,Matrix.smul_mul]
    simp only [minorForm,Matrix.mul_assoc]
  have u : (minorForm A)ᵀ= -minorForm A := by
    simp [minorForm,cross_t,Matrix.mul_assoc]
  have w := congrArg Matrix.transpose k
  rw [transpose_mul,transpose_transpose,transpose_smul,transpose_mul,u,std_transpose,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg] at w
  refine ⟨s,?_⟩
  rw [turn,smul_sub,← k,← w,torsion,transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem compatible (h : central D Y) (t : Y.rank=2) (r : Rᵀ= -R) :
    proportionalRows (torsion D Y) (turn (Y*R*Yᵀ)) := by
  obtain ⟨A,B,E,H,p,v,_⟩ := thin_factor Y t
  obtain ⟨s,e⟩ := projected h p v
  obtain ⟨α,g⟩ := minor_factor p r
  rw [e,g,turn_scale]
  intro i j k l
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

theorem independent_minor (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (p : Y=A*Bᵀ) : turn (minorForm A)≠0 := by
  intro t
  apply not_silent a g r
  intro l u
  let R : ComplexMat m := Matrix.single l u 1 - Matrix.single u l 1
  have b : Rᵀ= -R := by simp [R]
  obtain ⟨α,k⟩ := minor_factor p b
  have v : blades Y l u=Y*R*Yᵀ := by
    ext x y
    have b (i j : Idx m) : (Y*Matrix.single i j (1:ℂ)*Yᵀ) x y=Y x i*Y y j := by
      rw [Matrix.mul_apply,Finset.sum_eq_single j]
      · simp [Matrix.mul_single_apply_same]
      · intro l _ n; rw [Matrix.mul_single_apply_of_ne (1:ℂ) i j x l n Y,zero_mul]
      simp
    simp only [R,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,b]
    rfl
  apply sub_eq_zero.mp
  change turn (blades Y l u)=0
  rw [v,k,turn_scale,t,smul_zero]

end Pole

end SP03.Series.Gauge.Plane
end

