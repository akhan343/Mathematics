module
public import SP03.FourSplitFree

/-! Galois transport identifies the eight twisted symmetry sectors on the nonsplit regular set. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

abbrev SymReg (d : I₄ → ℂ) := {x : FreeReg d // x.val.valᵀ=x.val.val}
abbrev TwReg (d : I₄ → ℂ) (g : Masks) :=
  {x : FreeReg d // spin g (x.val.valᵀ)=x.val.val}

namespace Change
def twist (g : Masks) (f : ℂ ≃+* ℂ) (X : M) := diagonal (sg g) * X.map f
variable {g : Masks} {f : ℂ ≃+* ℂ}

theorem at_entry (i j) (X : M) : twist g f X i j=sg g i * f (X i j) := by
  rw [twist,diagonal_mul,Matrix.map_apply]

theorem inj : Function.Injective (twist g f) := by
  intro X Y h
  ext i j
  have t := congrArg (fun x : M => x i j) h
  rw [at_entry,at_entry] at t
  exact f.injective (mul_left_cancel₀ ((phase g).nonzero i) t)

theorem comm (b : Masks) (X : M) : twist g f (spin b X) = spin b (twist g f X) := by
  have k (i) : f (sg b i)=sg b i := fixed_sign f.toRingHom _ _
  ext i j
  simp only [at_entry,spin_entry,map_mul,k]
  ring

theorem tr (X : M) : twist g f Xᵀ = spin g (twist g f X)ᵀ := by
  ext i j
  rw [at_entry,spin_entry,transpose_apply,transpose_apply,at_entry]
  calc
    _ = sg g i * f (X j i) * (sg g j * sg g j) := by rw [sg_sq,mul_one]
    _ = _ := by ring

theorem good (k : ∀ i, f (d i) = sg g i * d i) {X : M} (h : Good d X) :
    Good d (twist g f X) := by
  have e : act (diagonal (sg g)) 1 (diagonal (fun i => sg g i * d i)) = diagonal d := by
    rw [act,transpose_one,mul_one,diagonal_mul_diagonal]
    simp [← mul_assoc,sg_sq]
  simpa only [twist,act,transpose_one,mul_one] using
    preserve (left_rigid g) (rigid_one _) e (Matching.transfer f k h)

def perm (k : ∀ i, f (d i) = sg g i * d i) : FreeReg d ≃ FreeReg d := by
  let u (x : FreeReg d) : FreeReg d :=
    ⟨⟨_,good k x.val.property⟩,fun b w => x.property b
      (inj (g:=g) (f:=f) ((comm _ _).trans w))⟩
  have j : Function.Injective u := fun _ _ h => Subtype.ext (Subtype.ext
    (inj (g:=g) (f:=f) (congrArg (fun x : FreeReg d => x.val.val) h)))
  exact Equiv.ofBijective u ⟨j,Finite.surjective_of_injective j⟩

theorem equal (v : AlgebraicIndependent ℚ d) (g : Masks) :
    Nat.card (TwReg d g) = Nat.card (SymReg d) := by
  obtain ⟨u,k⟩ := Series.conjugate v ((phase g).indep v)
  symm
  refine Nat.card_congr ((perm (g:=g) k).subtypeEquiv fun x => ?_)
  change x.val.valᵀ=x.val.val ↔ spin g (twist g u x.val.val)ᵀ=twist g u x.val.val
  rw [← tr]
  exact (inj (g:=g) (f:=u)).eq_iff.symm

end Change

end SP03.Triple.FourSplit
end
