module
public import SP03.FourSplitReflect

/-! Quarter-turn transport on the regular locus realizes all eight mirror labels. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Rolls
variable {g : Masks} {f : ℂ ≃+* ℂ}
def shift (g : Masks) (f : ℂ ≃+* ℂ) (X : M) :=
  act (turnMat g) (turnMat g) (X.map f)

theorem entry (X : M) (i j : I₄) : shift g f X i j =
    turnSign g i * f (X (turnIndex g i) (turnIndex g j)) * turnSign g j :=
  Fan.rotated _ _ _ _ _ _

theorem inj : Function.Injective (shift g f) := by
  intro X Y h
  ext i j
  have t := congrArg (fun x : M => x (turnIndex g i) (turnIndex g j)) h
  have k (i) : turnIndex g (turnIndex g i)=i := Fan.perm_inv _ _
  have n (i) : turnSign g i≠0 := left_ne_zero_of_mul_eq_one (Fan.coeff_sq _ _ _)
  rw [entry,entry,k,k] at t
  exact f.injective (mul_left_cancel₀ (n _) (mul_right_cancel₀ (n _) t))

theorem sign (h : Masks) (X : M) : shift g f (spin h X)=spin h (shift g f X) := by
  have a (i) : f (sg h i)=sg h i := fixed_sign f.toRingHom _ _
  ext i j
  simp only [entry,spin_entry,map_mul,a,keeps_pair]; ring

theorem trans (X : M) : shift g f Xᵀ=(shift g f X)ᵀ := by
  ext i j
  simp only [entry,transpose_apply]; ring

theorem mir (X : M) : shift g f (mirror X)=spin g (mirror (shift g f X)) := by
  have z (i : I₄) : f (eps i)=eps i := by cases i <;> simp [eps,parity]
  have e (Y : M) (i j) : mirror Y i j=eps i * Y i j * eps j := by
    rw [mirror,mul_diagonal,diagonal_mul]
  have h (k : I₄) : f (sg g k)=sg g k := fixed_sign f.toRingHom _ _
  ext i j
  simp only [entry,spin_entry,e,map_mul,z,swaps_mirror,h]; ring

theorem good (k : ∀ i, f (d i) = d (turnIndex g i)) {X : M} (h : Good d X) :
    Good d (shift g f X) := by
  have e : act (turnMat g) (turnMat g) (diagonal (fun i => d (turnIndex g i)))=diagonal d := by
    rw [turnMat,Fan.changed]
    congr 1
    funext i
    rw [turnIndex,Fan.perm_inv,mul_right_comm,Fan.coeff_sq,one_mul]
  exact preserve (Fan.rot_rigid _ _) (Fan.rot_rigid _ _) e (Matching.transfer f k h)

def perm (k : ∀ i, f (d i)=d (turnIndex g i)) : FreeReg d ≃ FreeReg d := by
  let u (x : FreeReg d) : FreeReg d :=
    ⟨⟨_,good (g:=g) (f:=f) k x.val.property⟩,fun b w => x.property b
      (inj (g:=g) (f:=f) ((sign _ _).trans w))⟩
  have j : Function.Injective u := fun _ _ h => Subtype.ext (Subtype.ext
    (inj (g:=g) (f:=f) (congrArg (fun x : FreeReg d => x.val.val) h)))
  exact Equiv.ofBijective u ⟨j,Finite.surjective_of_injective j⟩

theorem symmetry (X : M) : Xᵀ=X ↔ (shift g f X)ᵀ=shift g f X := by rw [← trans,inj.eq_iff]

theorem untw (X : M) : untwisted X ↔ untwisted (shift g f X) := by
  unfold untwisted fixedT
  apply exists_congr
  intro h
  rw [← trans,← sign,inj.eq_iff]

theorem transport (v : AlgebraicIndependent ℚ d) (g : Masks) :
    ∃ f : ℂ ≃+* ℂ, ∀ i, f (d i)=d (turnIndex g i) :=
  Series.conjugate v (v.comp (turnIndex g) (show Function.LeftInverse (turnIndex g)
    (turnIndex g) from Fan.perm_inv _).injective)
end Rolls

end SP03.Triple.FourSplit
end
