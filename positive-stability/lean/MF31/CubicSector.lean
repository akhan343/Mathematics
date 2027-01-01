module
public import MF31.Cubic
import all MF31.Symmetry
import all MF31.Cubic
@[expose] public section
namespace MF31
open Matrix
noncomputable section
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

private theorem cubic_eigen (A : M) {c : ℝ} (he : CubicLaw A c)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    z = 1 ∨ z^2 + (c+1)*z + 1 = 0 := by
  obtain ⟨x,hx,heig⟩ := (Symmetry.as_vector A z).mp hz
  let L : M →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  let B := L A
  change B *ᵥ x = z • x at heig
  have hs (D : M) : L (c • D) = (c:ℂ) • L D := by
    ext i j
    simp [L]
  unfold CubicLaw at he
  have eq := congrArg L he
  simp only [map_add,map_sub,map_pow,map_one,map_zero,hs] at eq
  change B^3 - 1 + (c:ℂ) • (B^2 - B) = 0 at eq
  have hv := congrArg (fun N => N *ᵥ x) eq
  simp only [pow_succ,pow_zero,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,← Matrix.mulVec_mulVec,heig,Matrix.mulVec_smul,Matrix.zero_mulVec] at hv
  have hz' : ((z-1)*(z^2+(c+1)*z+1)) • x = 0 := by
    rw [←hv]
    module
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hz').resolve_right hx)).imp_left sub_eq_zero.mp

private theorem real_pos (A : M) (h : IsP A) (z : ℂ)
    (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hr : z.im = 0) : 0 < z.re := by
  by_contra! he
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hz
  have hu := blend_unit A h zero_le_one (neg_nonneg.mpr he) (by linarith)
  rw [Matrix.isUnit_iff_isUnit_det,one_smul] at hu
  have eq : Complex.ofRealHom.mapMatrix (A + (-z.re) • (1:M)) =
      -(z • (1:Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)) := by
    have e : (z.re:ℂ) = z := Complex.ext rfl (by simp [hr])
    ext i j
    simp [Matrix.one_apply]
    split <;> push_cast <;> simp [e]; ring
  have ha := hu.map Complex.ofRealHom
  rw [RingHom.map_det,eq,det_neg,hz,mul_zero] at ha
  exact ha.ne_zero rfl

theorem cubic_sector (A : M) (h : IsP2 A) {c : ℝ} (he : CubicLaw A c)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    0 < z.re ∧ z.im^2 < 3*z.re^2 := by
  by_cases hi : z.im = 0
  · have hp := real_pos A h.1 z hz hi
    exact ⟨hp,by rw [hi];nlinarith⟩
  rcases cubic_eigen A he z hz with rfl|eq
  · simp
  have hre := congrArg Complex.re eq
  have him := congrArg Complex.im eq
  simp only [sq,Complex.mul_im,Complex.add_im,Complex.one_im,Complex.zero_im,
    Complex.mul_re,Complex.add_re,Complex.one_re,Complex.zero_re,Complex.ofReal_re,
    Complex.ofReal_im] at him hre
  have hs : 2*z.re+c+1 = 0 := by
    apply mul_right_cancel₀ hi
    linear_combination him
  have hr : z.re^2 + z.im^2 = 1 := by linear_combination z.re * hs - hre
  have lt : z.re > -1 := by nlinarith [sq_pos_of_ne_zero hi]
  have h₁ : 1/2 < z.re := by
    by_contra! hx
    have heq := cubic_rigidity_sq A h (by linarith) (by linarith) he
    obtain ⟨x,hx,heig⟩ := (Symmetry.as_vector A z).mp hz
    rw [heq,show (1:M).map (algebraMap ℝ ℂ) = 1 from map_one Complex.ofRealHom.mapMatrix,
      Matrix.one_mulVec] at heig
    have ez := (smul_eq_zero.mp (show (1-z) • x = 0 by rw [sub_smul,one_smul,←heig,sub_self])).resolve_right hx
    rw [←sub_eq_zero.mp ez] at hi
    simp at hi
  constructor <;> nlinarith

theorem stable_cubic (A : M) (h : IsP2 A) {c : ℝ} (he : CubicLaw A c) :
    Stable A := fun z hz => (cubic_sector A h he z hz).1
end
end MF31
#print axioms MF31.cubic_sector
#print axioms MF31.stable_cubic
