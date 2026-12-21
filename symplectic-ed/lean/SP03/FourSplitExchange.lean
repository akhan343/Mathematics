module
public import SP03.FourSplitTwist

/-! Conjugation by the one-sided sign change reverses transposition on the selected isotypic subspace. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

theorem tau_sector {x : A d} (h : x ∈ sector d) : tau d x ∈ sector d := by
  rw [sector_iff] at h ⊢
  intro g
  change turnA d g (tau d x)=_
  rw [← tau_comm]
  exact (congrArg (tau d) (h g)).trans (map_smul _ _ _)

namespace Twist
variable (t : Twist d)
theorem comm (g : Masks) (x : A d) : t.changeOfSign (turnA d g x) = turnA d g (t.changeOfSign x) := by
  have e : t.changeOfSign.comp (turnA d g).toRingHom=(turnA d g).toRingHom.comp t.changeOfSign := by
    apply on_coords
    · intro z
      change t.changeOfSign (turnA d g (alg d z))=turnA d g (t.changeOfSign (alg d z))
      rw [turn_alg,t.on_const,turn_alg]
    intro i j
    change t.changeOfSign (turnA d g (coord d i j))=turnA d g (t.changeOfSign (coord d i j))
    simp only [turn_coord,map_mul,t.on_sign,t.on_coord,turn_alg]
    ring
  exact DFunLike.congr_fun e x

theorem twist_tau (x : A d) :
    tau d (t.changeOfSign x) = turnA d oneMask (t.changeOfSign (tau d x)) := by
  have e : (tau d).toRingHom.comp t.changeOfSign =
      (turnA d oneMask).toRingHom.comp (t.changeOfSign.comp (tau d).toRingHom) := by
    apply on_coords
    · intro z
      change tau d (t.changeOfSign (alg d z))=turnA d oneMask (t.changeOfSign (tau d (alg d z)))
      rw [tau_alg,t.on_const,turn_alg,tau_alg]
    intro i j
    change tau d (t.changeOfSign (coord d i j))=turnA d oneMask (t.changeOfSign (tau d (coord d i j)))
    rw [t.on_coord,map_mul,tau_alg,tau_coord,t.on_coord,map_mul,turn_alg,turn_coord,
      ← mul_assoc,← mul_assoc,← map_mul,sg_sq,map_one,one_mul,mul_comm]
  exact DFunLike.congr_fun e x

theorem keeps {x : A d} (h : x ∈ sector d) : t.changeOfSign x ∈ sector d := by
  rw [sector_iff] at h ⊢
  intro g
  change turnA d g _=_
  rw [← t.comm]
  have k : t.f (chi g)=chi g := by unfold chi Census.sign; split <;> simp
  exact (congrArg t.changeOfSign (h g)).trans ((t.scalar _ _).trans (by rw [k]))

theorem reverses {x : A d} (h : x ∈ sector d) :
    tau d (t.changeOfSign x) = - t.changeOfSign (tau d x) := by
  rw [t.twist_tau]
  have k := (sector_iff _).mp (t.keeps (tau_sector h)) oneMask
  rw [show chi oneMask = -1 by simp [chi,Census.sign],neg_one_smul] at k
  exact k
end Twist

end SP03.Triple.FourSplit
end
