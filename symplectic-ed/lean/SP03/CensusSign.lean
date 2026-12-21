module
public import SP03.CensusCard
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Paired sign changes on the complete diagonal critical locus. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

abbrev G := ZMod 2 × ZMod 2

def bitAt (g : G) (i : I) := (![0,g.1,g.2] : Fin 3 → ZMod 2) (Pencil.halfIdx i)
def sign (a : ZMod 2) : ℂ := if a=0 then 1 else -1
def signs (g : G) : I → ℂ := sign ∘ bitAt g
def S (g : G) : ComplexMat 3 := diagonal (signs g)

theorem sign_add (a b : ZMod 2) : sign (a+b)=sign a*sign b := by
  have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide +kernel
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;>
    simp only [show (1:ZMod 2)+1=0 by decide, zero_add, add_zero] <;> simp [sign]
theorem sign_square (a : ZMod 2) : sign a*sign a=1 := by unfold sign; split <;> simp
theorem signs_add (a b : G) (i : I) : signs (a+b) i=signs a i*signs b i := by
  have t (j : Fin 3) : (![0,(a+b).1,(a+b).2] : Fin 3 → ZMod 2) j =
      (![0,a.1,a.2] : Fin 3 → ZMod 2) j + (![0,b.1,b.2] : Fin 3 → ZMod 2) j := by
    fin_cases j <;> simp
  simp only [signs,Function.comp_apply,bitAt,t,sign_add]

theorem signs_zero (i : I) : signs 0 i=1 := by
  rcases i with i|i <;> fin_cases i <;> simp [signs,sign,bitAt,Pencil.halfIdx]
theorem S_sq (g : G) : S g*S g=1 := by
  rw [S,diagonal_mul_diagonal]
  simp [signs,sign_square]
theorem S_j (g : G) : S g * std 3 ℂ = std 3 ℂ * S g := by
  ext i j
  cases i <;> cases j <;> simp [S,std_blocks,signs,bitAt,Pencil.halfIdx,Matrix.one_apply] <;>
    split <;> simp_all

def turn (g : G) (X : ComplexMat 3) := S g*X*S g
variable {a : D}
theorem turn_apply (g : G) (X : ComplexMat 3) (i j) :
    turn g X i j=signs g i * X i j * signs g j := by simp [turn,S]

theorem turn_critical (g : G) {X : ComplexMat 3} (h : critical (diagonal a) X) :
    critical (diagonal a) (turn g X) := by
  have tr : (S g)ᵀ=S g := diagonal_transpose _
  have z : S g*(diagonal a)*S g = diagonal a := by
    rw [show S g * diagonal a = diagonal a * S g from by
      rw [S,diagonal_mul_diagonal,diagonal_mul_diagonal]; simp [mul_comm],
      Matrix.mul_assoc,S_sq,Matrix.mul_one]
  have w (A B : ComplexMat 3) :
      (turn g A)ᵀ * std 3 ℂ * turn g B = turn g (Aᵀ * std 3 ℂ * B) := by
    simp only [turn,transpose_mul,tr,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S g) (std 3 ℂ),S_j, Matrix.mul_assoc (std 3 ℂ),
      ← Matrix.mul_assoc (S g) (S g),S_sq,Matrix.one_mul]
  have p : diagonal a-turn g X=turn g (diagonal a-X) := by
    rw [turn,turn,Matrix.mul_sub,Matrix.sub_mul,z]
  obtain ⟨s,k⟩ := polynomial_system.mp h
  rw [polynomial_system,Sp,w,show Xᵀ * std 3 ℂ * X=_ from s]
  constructor
  · rw [turn,S_j,Matrix.mul_assoc,S_sq,Matrix.mul_one]
  · have q : residual (diagonal a) (turn g X)=turn g (residual (diagonal a) X) := by
      rw [residual,p]
      simp only [turn,transpose_mul,tr,Matrix.mul_assoc,← Matrix.mul_assoc (S g) (S g),
        S_sq,Matrix.one_mul,S_j,residual]
    rw [q,skew,turn,transpose_mul,tr,transpose_mul,
      show (residual (diagonal a) X)ᵀ=_ from k,Matrix.neg_mul,Matrix.mul_neg,
      ← Matrix.mul_assoc,tr]

instance : AddAction G (Fiber a) where
  vadd g X := ⟨turn g X.val,turn_critical g X.property⟩
  zero_vadd X := by
    apply Subtype.ext
    ext i j
    change turn 0 X.val i j=X.val i j
    rw [turn_apply,signs_zero,signs_zero,one_mul,mul_one]
  add_vadd g h X := by
    apply Subtype.ext
    ext i j
    change turn (g+h) X.val i j=turn g (turn h X.val) i j
    simp only [turn_apply,signs_add]
    ring

end SP03.Triple.Census
