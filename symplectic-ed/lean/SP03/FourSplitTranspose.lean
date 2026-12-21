module
public import SP03.FourSplitUniversal

/-! Transposition is an involution of the entire critical scheme. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Series.Gauge.Plane.Pole
theorem transposed (d : I₄ → ℂ) : eqs ((alg d).mapMatrix (diagonal d)) (Z d)ᵀ=0 := by
  have u : IsUnit (2 : A d) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).map (alg d)
  have k := Compress.transpose_equations u (point d)
  have t : (param d)ᵀ = param d := congrArg (alg d).mapMatrix (diagonal_transpose d)
  rwa [t] at k

def tau (d : I₄ → ℂ) : A d →ₐ[ℂ] A d :=
  { pull (transposed d) with
    commutes' := pull_alg (transposed d) }

theorem tau_coord (i j) : tau d (coord d i j) = coord d j i := pull_coord (transposed d) i j
theorem tau_alg (z : ℂ) : tau d (alg d z)=alg d z := (tau d).commutes z
theorem tau2 (x : A d) : tau d (tau d x) = x := by
  have t : (tau d).toRingHom.comp (tau d).toRingHom=RingHom.id (A d) := by
    apply on_coords
    · intro z; exact (congrArg (tau d) (tau_alg z)).trans (tau_alg z)
    intro i j; exact (congrArg (tau d) (tau_coord i j)).trans (tau_coord j i)
  exact DFunLike.congr_fun t x

abbrev turnA (d : I₄ → ℂ) (g : Masks) := (op d g).flip

theorem turn_coord (g : Masks) (i j) :
    turnA d g (coord d i j) = alg d (sg g i) * coord d i j * alg d (sg g j) := by
  change SP03.Odd.Signs.cls _ ((op d g).subst (MvPolynomial.X (i,j)))=_
  rw [SP03.Odd.Signs.subst,MvPolynomial.aeval_X,PrimeFiber.entries,SP03.Odd.Signs.entry,
    map_mul,map_mul]
  rfl

theorem turn_alg (g : Masks) (z : ℂ) : turnA d g (alg d z)=alg d z := (turnA d g).commutes z

theorem tau_comm (g : Masks) (x : A d) :
    tau d (turnA d g x)=turnA d g (tau d x) := by
  have t : (tau d).toRingHom.comp (turnA d g).toRingHom =
      (turnA d g).toRingHom.comp (tau d).toRingHom := by
    apply on_coords
    · intro z
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,tau_alg,turn_alg]
    intro i j
    change tau d (turnA d g (coord d i j)) = turnA d g (tau d (coord d i j))
    rw [turn_coord,map_mul,map_mul,tau_alg,tau_alg,tau_coord,turn_coord]
    ring
  exact DFunLike.congr_fun t x

end SP03.Triple.FourSplit
end
