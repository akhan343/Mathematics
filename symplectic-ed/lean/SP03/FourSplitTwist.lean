module
public import SP03.FourSplitLeft

/-! A semilinear symmetry interchanging transpose parity in one sign character. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Series.JointBridge
abbrev oneMask : Masks := (1,0,0)
structure Twist (d : I₄ → ℂ) where
  f : ℂ ≃+* ℂ
  on_d : ∀ i, f (d i) = sg oneMask i * d i

theorem twist_exists (v : AlgebraicIndependent ℚ d) : Nonempty (Twist d) := by
  obtain ⟨f,k⟩ := Series.conjugate v ((phase oneMask).indep v)
  exact ⟨⟨f,k⟩⟩

namespace Twist
variable (t : Twist d)

def rev : Twist d where
  f := t.f.symm
  on_d i := by
    apply t.f.injective
    rw [RingEquiv.apply_symm_apply,map_mul,show t.f (sg oneMask i) = sg oneMask i from
      fixed_sign t.f.toRingHom _ _,t.on_d,← mul_assoc,sg_sq,one_mul]

theorem ok :
    eqs (((alg d).comp t.f.toRingHom).mapMatrix (diagonal d)) (leftSign (A d) oneMask * Z d)=0 := by
  have h : ((alg d).comp t.f.toRingHom).mapMatrix (diagonal d) =
      leftSign (A d) oneMask * param d := by
    ext i j
    rw [leftSign,diagonal_mul]
    change alg d (t.f (diagonal d i j)) = alg d _ * alg d (diagonal d i j)
    by_cases p : i=j
    · subst j; rw [diagonal_apply_eq,t.on_d,map_mul]
    rw [diagonal_apply_ne _ p,map_zero,map_zero,mul_zero]
  rw [h,left_eqs,point]

def changeOfSign : A d →+* A d := pull t.ok

theorem on_const (z : ℂ) : t.changeOfSign (alg d z) = alg d (t.f z) := pull_alg t.ok z
theorem on_sign (g : Masks) (i) : t.changeOfSign (alg d (sg g i)) = alg d (sg g i) := by
  rw [t.on_const,show t.f (sg g i) = sg g i from fixed_sign t.f.toRingHom _ _]
theorem on_coord (i j) : t.changeOfSign (coord d i j) = alg d (sg oneMask i) * coord d i j := by
  rw [changeOfSign,pull_coord,leftSign,diagonal_mul]; rfl

theorem undo (x : A d) : t.rev.changeOfSign (t.changeOfSign x)=x := by
  have e : t.rev.changeOfSign.comp t.changeOfSign=RingHom.id _ := by
    apply on_coords
    · intro z
      rw [RingHom.comp_apply,t.on_const,t.rev.on_const,RingHom.id_apply]
      exact congrArg (alg d) (t.f.symm_apply_apply z)
    intro i j
    rw [RingHom.comp_apply,t.on_coord,map_mul,t.rev.on_sign,t.rev.on_coord,RingHom.id_apply,
      ← mul_assoc,← map_mul,sg_sq,map_one,one_mul]
  exact DFunLike.congr_fun e x

theorem scalar (z : ℂ) (x : A d) :
    t.changeOfSign (z • x) = t.f z • t.changeOfSign x := by
  simp only [show ∀ (c : ℂ) (y : A d), c • y=alg d c * y from fun c y => Algebra.smul_def c y,
    map_mul,t.on_const]

end Twist

end SP03.Triple.FourSplit
end
