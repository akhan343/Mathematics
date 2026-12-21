module
public import SP03.GeoBridgeSection
public import SP03.FlagCotangent
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex

/-! Real determinant of a conjugated complex-linear derivative in any coordinate system. This is the operation of taking a tangent field to its Hermitian dual. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

open Module
abbrev Coord (k : ℕ) := Fin k → ℂ

def bar (k : ℕ) : End ℝ (Coord k) :=
  LinearMap.pi fun i => Complex.conjAe.toLinearEquiv.toLinearMap.comp (LinearMap.proj i)

theorem bar_det (k : ℕ) : LinearMap.det (bar k) = (-1:ℝ)^k := by
  rw [bar,LinearMap.det_pi (fun _ : Fin k => Complex.conjAe.toLinearEquiv.toLinearMap)]
  simp

def orientation (d : ℝ) : ℂ := ((d / |d| : ℝ) : ℂ)

theorem orientation_eq {r : ℝ} (p : 0<r) (k : ℕ) :
    orientation ((-1:ℝ)^k*r)=(-1:ℂ)^k := by
  rw [orientation,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos p,
    mul_div_cancel_right₀ _ p.ne']
  push_cast
  rfl

theorem complex_sign {k : ℕ} (f : End ℂ (Coord k)) (i : Function.Injective f) :
    0 < LinearMap.det (f.restrictScalars ℝ) := by
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  exact Complex.normSq_pos.mpr (by
    rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,not_not,LinearMap.ker_eq_bot]
    exact i)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {k l : ℕ}

def hermitian (e : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) : End ℝ (Coord k) :=
  (bar k).comp ((e.conj f).restrictScalars ℝ)

theorem hermitian_det (e : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) :
    LinearMap.det (hermitian e f) = (-1:ℝ)^k * Complex.normSq (LinearMap.det f) := by
  have eq : LinearMap.det (e.conj f)=LinearMap.det f := LinearMap.det_conj f e
  rw [hermitian,LinearMap.det_comp,bar_det,LinearMap.det_restrictScalars,eq,Algebra.norm_complex_eq]
  rfl

theorem positive [FiniteDimensional ℂ V] (f : End ℂ V) (i : Function.Injective f) :
    0 < Complex.normSq (LinearMap.det f) := by
  rw [Complex.normSq_pos,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,not_not,
    LinearMap.ker_eq_bot]
  exact i

theorem hermitian_sign [FiniteDimensional ℂ V] (e : V ≃ₗ[ℂ] Coord k)
    (f : End ℂ V) (i : Function.Injective f) :
    orientation (LinearMap.det (hermitian e f)) = (-1:ℂ)^k := by
  rw [hermitian_det]
  exact orientation_eq (positive f i) _

def block (n : End ℂ (Coord l)) (e : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) :=
  (n.restrictScalars ℝ).prodMap (hermitian e f)

theorem block_det (n : End ℂ (Coord l)) (e : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) :
    LinearMap.det (block n e f) = (-1:ℝ)^k *
      (Complex.normSq (LinearMap.det n) * Complex.normSq (LinearMap.det f)) := by
  rw [block,LinearMap.det_prodMap,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,hermitian_det,
    mul_left_comm]
  rfl

theorem block_sign [FiniteDimensional ℂ V] (n : End ℂ (Coord l)) (p : Function.Injective n)
    (e : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) (i : Function.Injective f) :
    orientation (LinearMap.det (block n e f)) = (-1:ℂ)^k := by
  rw [block_det]
  exact orientation_eq (mul_pos (positive n p) (positive f i)) _

end SP03.Series.Flags.Bridge
end
