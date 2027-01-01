module

public import MF31.Examples
public import MF31.ThroughSix
import all MF31.Examples

/-!
# Increasing two row multipliers

Use the adjugate of the iterated-deletion example. Its entries and all
principal minors of both powers are checked directly. The fourth and
fifth rows can be increased to produce a purely imaginary eigenvalue.
-/
@[expose] public section
namespace MF31.Examples
open Matrix Spectral
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def adjFive : Matrix (Fin 5) (Fin 5) ℝ :=
  !![16202, 226560, 74, -2116, 81066;
    552, 14490, -138, -138, 5106;
    -684, -13794, 2142, 828, -4794;
    -6168, -87450, 228, 1104, -31212;
    1038, 14217, 726, 69, 5331]

def adjFiveSq : Matrix (Fin 5) (Fin 5) ℝ :=
  !![484713304, 8290118286, 28463644, -62229950, 2968099374;
    23187588, 421584894, 1421124, -3081954, 150923286;
    -30244860, -524953746, 3149460, 5707818, -187550406;
    -187569816, -3208003416, -10308156, 24373560, -1148477040;
    29276862, 500915943, 3555996, -3113211, 179523999]

theorem adjFive_square : adjFive * adjFive = adjFiveSq := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [adjFive, adjFiveSq, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem adjFive_cover (s : Finset (Fin 5)) : s = ∅ ∨
    s = {0} ∨
    s = {1} ∨
    s = {2} ∨
    s = {3} ∨
    s = {4} ∨
    s = {0,1} ∨
    s = {0,2} ∨
    s = {0,3} ∨
    s = {0,4} ∨
    s = {1,2} ∨
    s = {1,3} ∨
    s = {1,4} ∨
    s = {2,3} ∨
    s = {2,4} ∨
    s = {3,4} ∨
    s = {0,1,2} ∨
    s = {0,1,3} ∨
    s = {0,1,4} ∨
    s = {0,2,3} ∨
    s = {0,2,4} ∨
    s = {0,3,4} ∨
    s = {1,2,3} ∨
    s = {1,2,4} ∨
    s = {1,3,4} ∨
    s = {2,3,4} ∨
    s = {0,1,2,3} ∨
    s = {0,1,2,4} ∨
    s = {0,1,3,4} ∨
    s = {0,2,3,4} ∨
    s = {1,2,3,4} ∨
    s = {0,1,2,3,4} := by
  revert s
  decide +kernel

theorem adjFive_both : IsP2 adjFive := by
  unfold IsP2
  rw [adjFive_square]
  suffices ∀ s : Finset (Fin 5), s.Nonempty →
      0 < adjFive.principalMinor s ∧ 0 < adjFiveSq.principalMinor s from
    ⟨fun s hs => (this s hs).1, fun s hs => (this s hs).2⟩
  intro s hs
  rcases adjFive_cover s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hs
  · apply two (k := 1) (f := ![0]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 1) (f := ![1]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 1) (f := ![2]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 1) (f := ![3]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 1) (f := ![4]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![0,1]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![0,2]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![0,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![0,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![1,2]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![1,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![1,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![2,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 2) (f := ![3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![0,1,2]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![0,1,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![0,1,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![0,2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![0,2,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![0,3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![1,2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![1,2,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![1,3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 3) (f := ![2,3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 4) (f := ![0,1,2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three, det4]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 4) (f := ![0,1,2,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three, det4]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 4) (f := ![0,1,3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three, det4]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 4) (f := ![0,2,3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three, det4]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 4) (f := ![1,2,3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three, det4]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]
  · apply two (k := 5) (f := ![0,1,2,3,4]) (by decide) (by decide)
    simp only [Matrix.det_fin_three, det4, det5]
    simp only [Matrix.submatrix_apply]
    norm_num [adjFive, adjFiveSq]

theorem adjFive_mul : adjFive * five = (10074 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [adjFive, five, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

namespace Increasing

def weights (x y : ℝ) : Fin 5 → ℝ := ![1,1,1,x,y]

private def a (x : ℝ) := 221039522196480 + 65989924286976*x
private def b (x : ℝ) := 844632607297*x - 60602895482688
private def c (x : ℝ) := 28653165100080*x - 288752111788032
private def d (x : ℝ) := 211779456120*x - 10446759195696

private theorem solve :
    ∃ x y : ℝ, 1 < x ∧ 1 < y ∧ b x*y = a x ∧ d x*y = c x := by
  let f (x : ℝ) := b x*c x - d x*a x
  have lo : f 113 < 0 := by norm_num [f,a,b,c,d]
  have hi : 0 < f 114 := by norm_num [f,a,b,c,d]
  have hf : Continuous f := by unfold f a b c d; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc (by norm_num : (113:ℝ) ≤ 114) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 113) (f 114) from ⟨lo.le,hi.le⟩)
  have hb : 0 < b x := by unfold b; linarith [hx.1]
  have hab : b x < a x := by unfold a b; linarith [hx.1]
  refine ⟨x, a x/b x, by linarith [hx.1], (one_lt_div hb).mpr hab, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hb.ne']
  · rw [← mul_div_assoc, div_eq_iff hb.ne']
    unfold f at h
    linarith

private theorem evaluation (x y : ℝ) :
    (shift (diagonal (weights x y) * adjFive) (Complex.I * 1296)).det =
      1296 * ((b x*y-a x : ℝ) + Complex.I * (c x-d x*y : ℝ)) := by
  rw [det5]
  norm_num [det4,Matrix.det_fin_three, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    shift, adjFive, weights, diagonal_mul, Matrix.one_apply, a,b,c,d]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> norm_num <;> ring

theorem increasing_failure :
    IsP2 adjFive ∧ Stable adjFive ∧
    ∃ x y : ℝ, 1 < x ∧ 1 < y ∧
      -(Complex.I * 1296) ∈ spectrum ℂ
        ((diagonal (weights x y) * adjFive).map (algebraMap ℝ ℂ)) := by
  obtain ⟨x,y,hx,hy,hb,hd⟩ := solve
  refine ⟨adjFive_both, stability_five adjFive adjFive_both, x, y, hx, hy, ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  let A := diagonal (weights x y) * adjFive
  change (scalar (Fin 5) (-(Complex.I * 1296)) - Complex.ofRealHom.mapMatrix A).det = 0
  rw [scalar_apply, ← smul_one_eq_diagonal, neg_smul, ← neg_add', Matrix.det_neg]
  change _ * (shift A (Complex.I * 1296)).det = 0
  unfold A
  rw [evaluation,hb,hd]
  simp

private theorem decreasing_evaluation (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ((Complex.I * 1296)^5 * x * y) *
      (shift (diagonal (weights x⁻¹ y⁻¹) * five) (-(Complex.I * (1679/216)))).det =
      10074 * 1296 * ((b x*y-a x : ℝ) + Complex.I * (c x-d x*y : ℝ)) := by
  rw [det5, mul_pow, show Complex.I ^ 5 = Complex.I by rw [show 5 = 4+1 by rfl, pow_succ]; norm_num]
  norm_num [det4,Matrix.det_fin_three, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    shift, five, weights, diagonal_mul, Matrix.one_apply, a,b,c,d, ← Complex.ofReal_inv]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    norm_num <;> field_simp <;> ring

theorem decreasing_failure :
    IsP2 five ∧ Stable five ∧
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      Complex.I * (1679/216) ∈ spectrum ℂ
        ((diagonal (weights x y) * five).map (algebraMap ℝ ℂ)) := by
  obtain ⟨x,y,hx,hy,hb,hd⟩ := solve
  have hx' := zero_lt_one.trans hx
  have hy' := zero_lt_one.trans hy
  refine ⟨five_both,stability_five five five_both,x⁻¹,y⁻¹,by positivity,inv_lt_one_of_one_lt₀ hx,
    by positivity,inv_lt_one_of_one_lt₀ hy,?_⟩
  have he := decreasing_evaluation x y hx' hy'
  rw [hb,hd, sub_self, sub_self] at he
  simp only [Complex.ofReal_zero,mul_zero,zero_add] at he
  have hn : ((Complex.I * 1296)^5 * x * y) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero
      (by norm_num))) (Complex.ofReal_ne_zero.mpr hx'.ne')) (Complex.ofReal_ne_zero.mpr hy'.ne')
  have hh := (mul_eq_zero.mp he).resolve_left hn
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  let A := diagonal (weights x⁻¹ y⁻¹) * five
  change (scalar (Fin 5) (Complex.I * (1679/216)) - Complex.ofRealHom.mapMatrix A).det = 0
  rw [scalar_apply, ← smul_one_eq_diagonal]
  have e : (Complex.I * (1679/216)) • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
      Complex.ofRealHom.mapMatrix A = - shift A (-(Complex.I * (1679/216))) := by
    rw [shift, neg_smul, neg_add, neg_neg, sub_eq_add_neg]
  rw [e, Matrix.det_neg,hh,mul_zero]

end Increasing
end
end MF31.Examples
