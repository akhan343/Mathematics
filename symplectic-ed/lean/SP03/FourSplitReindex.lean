module
public import SP03.FourSplitQuarter

/-! Field transport of a single turned coordinate pair and its square. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Quarter
structure Lift (d : I₄ → ℂ) where
  f : ℂ ≃+* ℂ
  on_d : ∀ i, f (d i)=d (p i)

theorem lift_exists (v : AlgebraicIndependent ℚ d) : Nonempty (Lift d) := by
  obtain ⟨f,k⟩ := Series.conjugate v (v.comp p (show Function.LeftInverse p p from p2).injective)
  exact ⟨⟨f,k⟩⟩

namespace Lift
variable (t : Lift d)

def rev : Lift d where
  f := t.f.symm
  on_d i := by apply t.f.injective; rw [RingEquiv.apply_symm_apply,t.on_d,p2]

theorem ok : eqs (((alg d).comp t.f.toRingHom).mapMatrix (diagonal d)) (rotate d (Z d))=0 := by
  have h : ((alg d).comp t.f.toRingHom).mapMatrix (diagonal d) = rotate d (param d) := by
    ext i j
    rw [entry]
    change alg d (t.f (diagonal d i j)) = alg d _ * alg d (diagonal d (p i) (p j)) * alg d _
    by_cases e : i=j
    · subst j; rw [diagonal_apply_eq,diagonal_apply_eq,t.on_d,mul_right_comm,
        ← map_mul,a2,map_one,one_mul]
    have n := (show Function.LeftInverse p p from p2).injective.ne e
    rw [diagonal_apply_ne _ e,diagonal_apply_ne _ n,map_zero,map_zero,mul_zero,zero_mul]
  rw [h,solution]

def shift : A d →+* A d := pull t.ok

theorem on_const (z : ℂ) : t.shift (alg d z) = alg d (t.f z) := pull_alg t.ok z
theorem on_coord (i j) :
    t.shift (coord d i j)=alg d (a i) * coord d (p i) (p j) * alg d (a j) :=
  (pull_coord t.ok i j).trans (entry _ i j)

theorem on_a (i : I₄) : t.shift (alg d (a i))=alg d (a i) := by
  have h (v : Fan.Mask 3) (k : Fin 4) : t.f (Fan.signAt v k)=Fan.signAt v k := by
    unfold Fan.signAt; split <;> simp
  rw [t.on_const]
  cases i <;> simp [a,Fan.coeff,h]

theorem square (x : A d) : t.rev.shift (t.shift x)=turnA d oneMask x := by
  have e : t.rev.shift.comp t.shift = (turnA d oneMask).toRingHom := by
    apply on_coords
    · intro z
      change t.rev.shift (t.shift (alg d z))=turnA d oneMask (alg d z)
      rw [t.on_const,t.rev.on_const,turn_alg]
      exact congrArg (alg d) (t.f.symm_apply_apply z)
    intro i j
    change t.rev.shift (t.shift (coord d i j))=turnA d oneMask (coord d i j)
    rw [t.on_coord,map_mul,map_mul,t.rev.on_a,t.rev.on_a,t.rev.on_coord,p2,p2,turn_coord,
      ← pa,← pa j,map_mul,map_mul]
    ring
  exact DFunLike.congr_fun e x

theorem injective : Function.Injective t.shift := by
  intro x y h
  have k := congrArg t.rev.shift h
  rw [t.square,t.square] at k
  have l := congrArg (turnA d oneMask) k
  rwa [SP03.Odd.Signs.invol,SP03.Odd.Signs.invol] at l

theorem scalar (z : ℂ) (x : A d) : t.shift (z • x) = t.f z • t.shift x := by
  simp only [show ∀ (c : ℂ) (y : A d), c • y=alg d c * y from fun c y => Algebra.smul_def c y,
    map_mul,t.on_const]
end Lift
end Quarter

end SP03.Triple.FourSplit
end
