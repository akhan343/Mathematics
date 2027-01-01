module

public import MF31.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

/-! A quadratic with nonnegative coefficients and at least one
positive coefficient cannot vanish in the open right half-plane. -/
@[expose] public section

namespace MF31
open Polynomial Matrix ComplexConjugate

private theorem quad_ne {z : ℂ} (hz : 0 < z.re) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c) :
    (a:ℂ) + (b:ℂ)*z + (c:ℂ)*(z*z) ≠ 0 := by
  intro he
  have h := congrArg (fun u : ℂ => (u * conj z).re) he
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.zero_re, Complex.zero_im] at h
  have eq : a*z.re + b*(z.re^2+z.im^2) + c*z.re*(z.re^2+z.im^2) = 0 := by
    linarith only [h]
  have one : 0 < a ∨ 0 < b ∨ 0 < c := by by_contra!; linarith
  apply ne_of_gt _ eq
  rcases one with h'|h'|h' <;> positivity

theorem quad_unit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hs : Stable B)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c) :
    IsUnit (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • B + c • (B*B)) := by
  rcases n with _|n
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]
    exact isUnit_one
  let M := B.map (algebraMap ℝ ℂ)
  let p : ℂ[X] := C (a:ℂ) + C (b:ℂ)*X + C (c:ℂ)*(X*X)
  have hu : IsUnit (aeval M p) := by
    rw [← spectrum.zero_notMem_iff (R := ℂ), spectrum.map_polynomial_aeval_of_nonempty M p
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ M)]
    rintro ⟨z,hz,he⟩
    exact quad_ne (hs z hz) a b c ha hb hc hp (by simpa [p] using he)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  have eval : aeval M p =
      Complex.ofRealHom.mapMatrix (a • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) +
        b • B + c • (B*B)) := by
    simp only [p, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp [M, Matrix.one_apply, Matrix.mul_apply, RingHom.mapMatrix_apply, apply_ite]
  rw [eval, ← RingHom.map_det] at hu
  exact fun h => hu (by rw [h, map_zero])

end MF31
