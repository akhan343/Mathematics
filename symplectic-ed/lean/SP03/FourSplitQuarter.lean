module
public import SP03.FourSplitMirror
public import SP03.FanAction

/-! A single quarter-turn, also over the possibly nonreduced critical scheme. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Quarter
def b : Fan.Mask 3 := fun j => decide (j=0)
def u : Fan.Mask 3 := fun _ => false
abbrev p : I₄ → I₄ := Fan.perm b
abbrev a : I₄ → ℂ := Fan.coeff b u
abbrev P : ComplexMat 4 := Fan.rotation b u

theorem p2 (i : I₄) : p (p i)=i := Fan.perm_inv _ _
theorem a2 (i : I₄) : a i * a i=1 := Fan.coeff_sq _ _ _
theorem p_sg (g : Masks) (i : I₄) : sg g (p i)=sg g i := by
  rcases i with i|i <;> cases e : Fan.bit b i <;> simp [p,Fan.perm,e,sg,Pencil.halfIdx]
theorem bit_sign (i : Fin 4) : Fan.signAt b i = Census.sign (bits oneMask i) := by
  have w : Fan.bit b i = decide (bits oneMask i ≠ 0) := by revert i; decide +kernel
  simp [Fan.signAt,w,Census.sign]
theorem pa (i : I₄) : a i * a (p i)=sg oneMask i := by
  have h (j : Fin 4) : Fan.signAt u j = 1 := by
    rw [Fan.signAt,show Fan.bit u j = false by revert j; decide +kernel]; rfl
  rcases i with i|i <;> cases e : Fan.bit b i <;>
    simp only [p,Fan.perm,a,Fan.coeff,sg,Pencil.halfIdx,Sum.elim_inl,Sum.elim_inr,id_eq,
      ← bit_sign,h,e] <;> simp [Fan.signAt,e]
theorem peps (i : I₄) : eps (p i)=sg oneMask i * eps i := by
  rcases i with i|i <;> cases e : Fan.bit b i <;>
    simp [p,Fan.perm,sg,Pencil.halfIdx,eps,parity,← bit_sign,Fan.signAt,e]

def rotate (d : I₄ → ℂ) (X : Mat 4 (A d)) :=
  (alg d).mapMatrix P * X * ((alg d).mapMatrix P)ᵀ

theorem entry (X : Mat 4 (A d)) (i j : I₄) :
    rotate d X i j=alg d (a i) * X (p i) (p j) * alg d (a j) := by
  have h (k l : I₄) : (alg d).mapMatrix P k l = if p k=l then alg d (a k) else 0 := by
    change alg d (if p k=l then a k else 0)=_
    split <;> simp
  simp only [rotate,Matrix.mul_apply,transpose_apply,h,ite_mul,mul_ite,zero_mul,
    mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem mult (X Y : Mat 4 (A d)) : rotate d (X*Y) = rotate d X * rotate d Y := by
  have h : ((alg d).mapMatrix P)ᵀ * (alg d).mapMatrix P=1 := by
    rw [show ((alg d).mapMatrix P)ᵀ=(alg d).mapMatrix Pᵀ from rfl,← map_mul,
      (Fan.rot_rigid b u).orth,map_one]
  unfold rotate
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ ((alg d).mapMatrix P),h,Matrix.one_mul]

theorem form (d : I₄ → ℂ) : rotate d (-Matrix.J (Fin 4) (A d)) = -Matrix.J (Fin 4) (A d) := by
  have h : (alg d).mapMatrix (std 4 ℂ) = -Matrix.J (Fin 4) (A d) := by
    rw [std,map_neg]; congr 1; exact Matrix.map_J _ (alg d)
  have s := congrArg (alg d).mapMatrix (sp_reverse (Fan.rot_rigid b u).sp)
  rw [map_mul,map_mul,h] at s
  exact s

theorem solution (d : I₄ → ℂ) : eqs (rotate d (param d)) (rotate d (Z d))=0 := by
  have add (X Y : Mat 4 (A d)) : rotate d (X+Y) = rotate d X+rotate d Y := by
    simp [rotate,Matrix.mul_add,Matrix.add_mul]
  have sub (X Y : Mat 4 (A d)) : rotate d (X-Y) = rotate d X-rotate d Y := by
    simp [rotate,Matrix.mul_sub,Matrix.sub_mul]
  have tr (X : Mat 4 (A d)) : rotate d Xᵀ = (rotate d X)ᵀ := by
    simp [rotate,Matrix.mul_assoc]
  have z : rotate d 0=0 := by simp [rotate]
  have t := congrArg (rotate d) (point d)
  simpa only [eqs,add,sub,tr,mult,form,z] using t
end Quarter

end SP03.Triple.FourSplit
end
