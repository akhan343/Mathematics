module
public import SP03.FourSplitImaginary

/-! Untwisting the transpose times the mirror on the set with free sign action. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Imaginary
open Series.JointBridge
variable {f : ℂ ≃+* ℂ}
def shift (f : ℂ ≃+* ℂ) (X : M) := (S * X).map f

theorem entry (X : M) (i j : I₄) : shift f X i j=f (r i * X i j) := by
  rw [shift,Matrix.map_apply,S,diagonal_mul]
theorem inj : Function.Injective (shift f) := by
  intro X Y h
  ext i j
  have t := congrArg (fun U : M => U i j) h
  rw [entry,entry] at t
  exact mul_left_cancel₀ (phased.nonzero _) (f.injective t)

theorem sign (g : Masks) (X : M) : shift f (spin g X) = spin g (shift f X) := by
  have a (i) : f (sg g i)=sg g i := fixed_sign f.toRingHom _ _
  ext i j
  simp only [entry,spin_entry,map_mul,a]; ring

theorem mir (X : M) : shift f (mirror X) = mirror (shift f X) := by
  have z (i : I₄) : f (eps i)=eps i := by cases i <;> simp [eps,parity]
  have e (Y : M) (i j) : mirror Y i j=eps i * Y i j * eps j := by
    rw [mirror,mul_diagonal,diagonal_mul]
  ext i j
  simp only [entry,e,map_mul,z]; ring

theorem trans (X : M) : shift f Xᵀ = mirror (shift f X)ᵀ := by
  have z (i : I₄) : f (eps i)=eps i := by cases i <;> simp [eps,parity]
  ext i j
  rw [entry,transpose_apply,mirror,mul_diagonal,diagonal_mul,transpose_apply,entry]
  change f (r i * X j i)=eps i * f (r j * X j i) * eps j
  simp only [r,map_mul,z]
  linear_combination -(f Complex.I * eps i * f (X j i)) * eps2 j

def perm (k : ∀ i, f (rotate r d i)=d i) : FreeReg d ≃ FreeReg d := by
  let u (x : FreeReg d) : FreeReg d :=
    ⟨⟨_,Matching.transfer f k (scaled x.val.property)⟩,fun b w => x.property b
      (inj (f:=f) ((sign _ _).trans w))⟩
  have j : Function.Injective u := fun _ _ h => Subtype.ext (Subtype.ext
    (inj (f:=f) (congrArg (fun x : FreeReg d => x.val.val) h)))
  exact Equiv.ofBijective u ⟨j,Finite.surjective_of_injective j⟩

def independentSign (X : M) := ¬∃ g : Masks, mirror X = spin g X
theorem keeps (X : M) : independentSign X ↔ independentSign (shift f X) := by
  unfold independentSign
  simp only [← mir,← sign,inj.eq_iff]

theorem twist (X : M) : Xᵀ=X ↔ mirror (shift f X) = (shift f X)ᵀ := by
  rw [← (inj (f:=f)).eq_iff (a:=Xᵀ) (b:=X),trans]
  constructor
  · intro h; exact (congrArg mirror h.symm).trans (Asym.mirror_twice _)
  · intro h; exact (congrArg mirror h.symm).trans (Asym.mirror_twice _)

theorem restrict {Y : M} (h : mirror Y=Yᵀ) : independentSign Y ↔ ¬untwisted Y := by
  unfold independentSign untwisted fixedT
  rw [h]
  apply not_congr
  apply exists_congr
  intro g
  constructor
  · intro a
    rw [a,← spin_add,show g+g=0 from (show ∀ r : Masks, r+r=0 by decide +kernel) g,spin_zero]
  intro a
  simpa only [spin_trans,transpose_transpose,eq_comm] using congrArg Matrix.transpose a
end Imaginary

end SP03.Triple.FourSplit
end
