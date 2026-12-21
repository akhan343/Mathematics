module
public import SP03.FourSplitTranspose

/-! One-sided sign changes preserve the defining equations over arbitrary complex algebras. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Series.JointBridge
theorem fixed_sign (f : ℂ →+* ℂ) (g : Masks) (i : I₄) : f (sg g i)=sg g i := by
  unfold sg Census.sign; split <;> simp
theorem sg_sq (g : Masks) (i : I₄) : sg g i * sg g i = 1 := sign_square _
theorem phase (g : Masks) : Phase (sg g) 1 := by
  refine ⟨Or.inl rfl,sg_sq g,fun i => ?_⟩
  cases i <;> exact sign_square _

def leftSign (R : Type) [CommRing R] [Algebra ℂ R] (g : Masks) : Mat 4 R :=
  diagonal (fun i => algebraMap ℂ R (sg g i))

theorem left_rigid (g : Masks) : Rigid (diagonal (sg g)) := by
  refine ⟨?_,?_,?_⟩
  · rw [diagonal_transpose,diagonal_mul_diagonal]
    simp [sg_sq]
  · rw [Sp,diagonal_transpose]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    exact (op (fun _ => 0) g).form i j
  intro δ
  ext i j
  by_cases e : i=j
  · subst j
    change δ (diagonal (sg g) i i) = 0
    rw [diagonal_apply_eq]
    unfold sg Census.sign; split <;> simp
  simp [md,diagonal_apply_ne _ e]

variable {R : Type} [CommRing R] [Algebra ℂ R]
theorem left_orth (g : Masks) :
    (leftSign R g)ᵀ * leftSign R g = 1 ∧
    (leftSign R g)ᵀ * (-Matrix.J (Fin 4) R) * leftSign R g = -Matrix.J (Fin 4) R := by
  let f := algebraMap ℂ R
  have a : f.mapMatrix (diagonal (sg g)) = leftSign R g := by
    ext i j; by_cases h : i=j <;> simp [leftSign,h,f]
  have b : f.mapMatrix (std 4 ℂ) = -Matrix.J (Fin 4) R := by
    rw [std,map_neg]; congr 1; exact Matrix.map_J _ f
  have l := left_rigid g
  have u := congrArg f.mapMatrix l.orth
  have v := congrArg f.mapMatrix l.sp
  rw [diagonal_transpose,map_mul,map_one,a] at u
  rw [diagonal_transpose,map_mul,map_mul,a,b] at v
  rw [show (leftSign R g)ᵀ=leftSign R g from diagonal_transpose _]
  exact ⟨u,v⟩

theorem left_eqs (g : Masks) (U X : Mat 4 R) :
    eqs (leftSign R g * U) (leftSign R g * X) = eqs U X := by
  obtain ⟨h,s⟩ := left_orth (R:=R) g
  have k (B : Mat 4 R) : (leftSign R g * B)ᵀ * (leftSign R g * X)=Bᵀ*X := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (leftSign R g)ᵀ,h,one_mul]
  unfold eqs
  rw [← Matrix.mul_sub,k]
  simp only [transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (-Matrix.J (Fin 4) R),← Matrix.mul_assoc (leftSign R g)ᵀ,
    ← Matrix.mul_assoc (leftSign R g)ᵀ,s]

end SP03.Triple.FourSplit
end
