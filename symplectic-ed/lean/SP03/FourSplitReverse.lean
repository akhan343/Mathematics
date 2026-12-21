module
public import SP03.FourSplitReindex

/-! The turn preserves the paired character and transpose parity, and exchanges the mirror eigenspaces. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Quarter.Lift
variable (t : Lift d)

theorem comm (g : Masks) (x : A d) : t.shift (turnA d g x)=turnA d g (t.shift x) := by
  have e : t.shift.comp (turnA d g).toRingHom = (turnA d g).toRingHom.comp t.shift := by
    apply on_coords
    · intro z
      change t.shift (turnA d g (alg d z))=turnA d g (t.shift (alg d z))
      rw [turn_alg,t.on_const,turn_alg]
    intro i j
    change t.shift (turnA d g (coord d i j))=turnA d g (t.shift (coord d i j))
    have h (k : I₄) : t.f (sg g k)=sg g k := fixed_sign t.f.toRingHom _ _
    simp only [turn_coord,map_mul,t.on_const,h,t.on_coord,turn_alg,p_sg]
    ring
  exact DFunLike.congr_fun e x

theorem transpose (x : A d) : tau d (t.shift x)=t.shift (tau d x) := by
  have e : (tau d).toRingHom.comp t.shift = t.shift.comp (tau d).toRingHom := by
    apply on_coords
    · intro z
      change tau d (t.shift (alg d z))=t.shift (tau d (alg d z))
      rw [tau_alg,t.on_const,tau_alg]
    intro i j
    change tau d (t.shift (coord d i j))=t.shift (tau d (coord d i j))
    simp only [t.on_coord,map_mul,tau_alg,tau_coord]
    ring
  exact DFunLike.congr_fun e x

theorem keeps {x : A d} (h : x ∈ minus d) : t.shift x ∈ minus d := by
  obtain ⟨p,q⟩ := mem_minus.mp h
  refine mem_minus.mpr ⟨?_,by rw [t.transpose,q,map_neg]⟩
  rw [sector_iff] at p ⊢
  intro g
  change turnA d g _=_
  rw [← t.comm]
  have k : t.f (chi g)=chi g := by unfold chi Census.sign; split <;> simp
  exact (congrArg t.shift (p g)).trans ((t.scalar _ _).trans (by rw [k]))

theorem reflect (x : A d) : mu d (t.shift x)=turnA d oneMask (t.shift (mu d x)) := by
  have e : (mu d).toRingHom.comp t.shift =
      (turnA d oneMask).toRingHom.comp (t.shift.comp (mu d).toRingHom) := by
    apply on_coords
    · intro z
      change mu d (t.shift (alg d z))=turnA d oneMask (t.shift (mu d (alg d z)))
      rw [mu_alg,t.on_const,mu_alg,turn_alg]
    intro i j
    change mu d (t.shift (coord d i j))=turnA d oneMask (t.shift (mu d (coord d i j)))
    have h (k : I₄) : t.f (eps k)=eps k := by cases k <;> simp [eps,parity]
    simp only [mu_coord,t.on_coord,map_mul,mu_alg,t.on_const,turn_alg,turn_coord,p_sg,peps,h]
    ring
  exact DFunLike.congr_fun e x

theorem reverses {x : A d} (h : x ∈ minus d) : mu d (t.shift x) = - t.shift (mu d x) := by
  rw [t.reflect]
  have k := (sector_iff _).mp (mem_minus.mp (t.keeps (mu_minus h))).1 oneMask
  rw [show chi oneMask = -1 by simp [chi,Census.sign],neg_one_smul] at k
  exact k
end Quarter.Lift

end SP03.Triple.FourSplit
end
