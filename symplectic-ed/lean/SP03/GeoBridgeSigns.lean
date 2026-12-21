module
public import SP03.GeoBridgeOrientation

/-! An expression for the signed count using real Jacobians of the Hermitian duals of the transverse vector fields at all their zeros. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

open Module
variable {n k : ℕ} {L R : Rect m n ℂ} {d : Fin n → ℂ} {P Q : Plane n}

def derivative (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    End ℂ (directionsAt U Z L R P Q) :=
  let u := (diag_iff _).mpr ((transverse_iff _).mp p).1
  let w := (diag_iff _).mpr ((transverse_iff _).mp p).2.1
  let a := invariant_three v
  (linField u w).restrict (restricts a.1 a.2.1 a.2.2 u w)

theorem derivative_inj (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    Function.Injective (derivative v p) := by
  let u := (diag_iff _).mpr ((transverse_iff _).mp p).1
  let w := (diag_iff _).mpr ((transverse_iff _).mp p).2.1
  let a := invariant_three v
  exact (simple a.1 a.2.1 a.2.2 u w).1

def coordinates (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    V ≃ₗ[ℂ] Coord (finrank ℂ V) := (finBasis ℂ V).equivFun

def signedJacobian (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :=
  LinearMap.det (hermitian (coordinates _) (derivative v p))

theorem signedJacobian_eq (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    signedJacobian v p = (-1:ℝ)^k * Complex.normSq (LinearMap.det (derivative v p)) := by
  have t := transverse_sign v p
  have g : (-1:ℝ)^finrank ℂ (directionsAt U Z L R P Q)=(-1:ℝ)^k := by
    exact_mod_cast t
  rw [signedJacobian,hermitian_det,g]

theorem signedJacobian_ne (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    signedJacobian v p ≠ 0 := by
  rw [signedJacobian_eq]
  exact mul_ne_zero (by simp) (positive _ (derivative_inj v p)).ne'

theorem signedJacobian_sign (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    orientation (signedJacobian v p)=residue v p := by
  rw [signedJacobian_eq,residue_eq]
  exact orientation_eq (positive _ (derivative_inj v p)) _

def realSigns {j : ℕ} (v : Frames U j) (k : ℕ) : ℂ :=
  ∑ᶠ p : Over v k, orientation (signedJacobian
    (v.valid p.1.val p.1.property.2 p.1.property.1) p.2.property)

def totalSigns (v : Choices U) (r : ℕ) : ℂ :=
  (-1:ℂ)^bundleDim m r * ∑ i ∈ Finset.range r, realSigns (v (i+1)) (r-(i+1))

theorem totalSigns_index (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) (r : ℕ) :
    totalSigns v r=(index v r:ℂ) := by
  have e {j : ℕ} (u : Frames U j) (k : ℕ) : realSigns u k=localSum u k := by
    unfold realSigns localSum contribution
    simp_rw [signedJacobian_sign]
  rw [← cotangent_index a v,totalSigns,cotangentSum]
  simp_rw [e]

theorem signs_odd {V : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat V))
    (v : Choices V) {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    (2:ℂ)*Odd.Recursion.remainder w=21008+4*totalSigns v 3-totalSigns v 4 := by
  rw [totalSigns_index a,totalSigns_index a,sub_eq_add_neg,add_assoc,← sub_eq_add_neg]
  exact_mod_cast measured_odd a v i

end SP03.Series.Flags.Bridge
end
