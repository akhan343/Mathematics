module

public import MF31.ExtOps

@[expose] public section
namespace MF31.Cube
open Matrix
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Pair
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def rot (x y : ℝ) : Mat := !![-x,-y;y,-x]
def pol (x y a b c : ℝ) : Mat :=
  a • (1:Mat) + b • rot x y + c • (rot x y * rot x y)
def sgn (y : ℝ) := if y < 0 then (-1:ℝ) else 1
def change (t x x' : ℝ) := (1-t)*x + t*x'
def twist (y v : ℝ) : Mat := !![1,0;0,-sgn y*sgn v]

theorem pol_det (x y a b c : ℝ) (hx : 0 < x) (hy : y ≠ 0)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c)
    (_he : a = 0 ∨ b = 0 ∨ c = 0) : IsUnit (pol x y a b c).det := by
  have e : (pol x y a b c).det = (a-b*x+c*(x^2-y^2))^2 + (y*(b-2*c*x))^2 := by
    simp [Matrix.det_fin_two, pol, rot]
    ring
  rw [e,isUnit_iff_ne_zero]
  intro hn
  have h₁ : a-b*x+c*(x^2-y^2) = 0 := by
    by_contra h
    linarith [sq_pos_of_ne_zero h,sq_nonneg (y*(b-2*c*x))]
  have h₂ : b-2*c*x = 0 := by
    by_contra h
    linarith [sq_pos_of_ne_zero (mul_ne_zero hy h),sq_nonneg (a-b*x+c*(x^2-y^2))]
  have eq : a-c*(x^2+y^2) = 0 := by linear_combination h₁ + x*h₂
  have pc : c = 0 := by
    by_contra h
    have : 0 < x^2+y^2 := by positivity
    have hc' := lt_of_le_of_ne hc (Ne.symm h)
    rcases _he with he|he|he
    · linarith [mul_pos hc' this]
    · linarith [mul_pos hc' hx]
    · contradiction
  rw [pc] at h₂ eq hp
  linarith

theorem cut_unit (x y a b c t : ℝ) (hx : 0 < x) (hy : y ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < a+b+c)
    (he : a = 0 ∨ b = 0 ∨ c = 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsUnit (pol (change t x 1) (change t y (sgn y)) a b c).det := by
  have pos (r : ℝ) (hr : 0 < r) : 0 < change t r 1 := by
    unfold change
    rcases ht.eq_or_lt with e|e
    · rw [← e]; simpa using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hr.le) (by positivity)
  apply pol_det _ _ _ _ _ (pos x hx) _ ha hb hc hp he
  rcases hy.lt_or_gt with hl|hl
  · have hn := pos (-y) (by linarith)
    unfold change at *
    simp only [sgn,hl,ite_true]; linarith
  · simp only [sgn,not_lt.mpr hl.le,ite_false]
    exact (pos y hl).ne'

def four (y v a b c w : ℝ) :=
  fromBlocks (pol 1 (sgn y) a b c) (w • twist y v)
    (-(w • twist y v)) (pol 1 (sgn v) a b c)

set_option maxHeartbeats 1000000 in
theorem four_eq (y v a b c w : ℝ) : four y v a b c w * (four y v a b c w)ᵀ =
    ((a-b)^2+(b-2*c)^2+w^2) • 1 := by
  rw [four,fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one (l:=Fin 2) (m:=Fin 2),
    fromBlocks_smul]
  have hsq (r : ℝ) : sgn r ^ 2 = 1 := by unfold sgn; split <;> norm_num
  have h4 (r : ℝ) : sgn r ^ 4 = 1 := by rw [show 4=2*2 by rfl,pow_mul,hsq,one_pow]
  have h3 (r : ℝ) : sgn r ^ 3 = sgn r := by rw [pow_succ,hsq,one_mul]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul,pol,rot,twist,Matrix.one_apply] <;>
    norm_num <;>
    ring_nf <;> simp [hsq,h4,h3] <;> ring

theorem four_unit (y v a b c w : ℝ) (hw : 0 < w) : IsUnit (four y v a b c w).det := by
  have e := congrArg Matrix.det (four_eq y v a b c w)
  rw [det_mul,det_transpose,det_smul,det_one,mul_one] at e
  rw [isUnit_iff_ne_zero]
  intro he
  rw [he,zero_mul] at e
  exact (ne_of_gt (by positivity)) e.symm

end Pair
end
end MF31.Cube
