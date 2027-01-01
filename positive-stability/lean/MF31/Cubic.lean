module
public import MF31.CubeRoot
public import MF31.Symmetry
import all MF31.Median
@[expose] public section

namespace MF31
open Matrix
noncomputable section
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

private theorem blend_unit (A : M) (h : IsP A) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) :
    IsUnit (a • A + b • (1:M)) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact (blends h Finset.univ _ (fun _ _ => ⟨a,b,ha,hb,hp,rfl⟩) (by simp)).ne'

private theorem blend_pair (A : M) (h : IsP A) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : 0 < c+d) :
    IsP ((a • A + b • (1:M)) * (c • A + d • (1:M))⁻¹) := by
  let B := a • A + b • (1:M)
  let C := c • A + d • (1:M)
  have hu : IsUnit C := blend_unit A h hc hd hq
  have e := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  apply IsP.of_sign
  intro x hx
  let y := C⁻¹ *ᵥ x
  have ey : C *ᵥ y = x := by unfold y;rw [mulVec_mulVec,e,one_mulVec]
  have hy : y ≠ 0 := fun he => hx (by rw [←ey,he,mulVec_zero])
  obtain ⟨i,hi⟩ := h.sign _ hy
  refine ⟨i,?_⟩
  change 0 < x i * ((B*C⁻¹) *ᵥ x) i
  rw [←mulVec_mulVec]
  change 0 < x i * (B *ᵥ y) i
  rw [←ey]
  have ht {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b)
      (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with rfl|h'
    · simpa using mul_pos (show 0 < b by linarith) hv
    exact add_pos_of_pos_of_nonneg (mul_pos h' hu) (mul_nonneg hb hv.le)
  simp only [B,C,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases mul_pos_iff.mp hi with ⟨hy,ha'⟩|⟨hy,ha'⟩
  · exact mul_pos (ht hc hd hq ha' hy) (ht ha hb hp ha' hy)
  exact mul_pos_of_neg_of_neg (by linarith only [ht hc hd hq (neg_pos.mpr ha') (neg_pos.mpr hy)])
    (by linarith only [ht ha hb hp (neg_pos.mpr ha') (neg_pos.mpr hy)])

theorem blend_cube_injective (A : M) (h : IsP A) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : 0 < c+d)
    (he : (a • A + b • (1:M))^3 = (c • A + d • (1:M))^3) :
    a • A + b • (1:M) = c • A + d • (1:M) := by
  let B := a • A + b • (1:M)
  let C := c • A + d • (1:M)
  have hu : IsUnit C := blend_unit A h hc hd hq
  let R := B * C⁻¹
  have hr : R*C = B := by
    rw [show R = B*C⁻¹ from rfl, Matrix.mul_assoc,Matrix.nonsing_inv_mul _ 
      ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
  have comm : Commute R C := by
    change R*C = C*R
    apply hu.mul_right_cancel
    rw [Matrix.mul_assoc C R C,hr]
    simp only [B,C,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
    module
  have e : R^3 = 1 := by
    apply (hu.pow 3).mul_right_cancel
    rw [← comm.mul_pow,hr,Matrix.one_mul]
    exact he
  rw [cube_rigidity R (blend_pair A h ha hb hp hc hd hq) e,Matrix.one_mul] at hr
  exact hr.symm

def CubicLaw (A : M) (c : ℝ) := A^3 - 1 + c • (A^2 - A) = 0

private theorem coeff (c : ℝ) (hl : 0 ≤ c) (hr : c < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (1+t+t^2)*c = 3*t := by
  let f (t : ℝ) := 3*t - (1+t+t^2)*c
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (show Continuous f by unfold f;fun_prop).continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) by unfold f; constructor <;> linarith)
  unfold f at he
  exact ⟨t,ht.1,lt_of_le_of_ne ht.2 (fun h => by rw [h] at he;linarith),by linarith⟩

theorem cubic_rigidity (A : M) (h : IsP A) {c : ℝ} (hl : 0 ≤ c) (hr : c ≤ 1)
    (he : CubicLaw A c) : A = 1 := by
  unfold CubicLaw at he
  rcases hr.eq_or_lt with rfl|hr
  · have hu := (blend_unit A h zero_le_one zero_le_one (by norm_num)).pow 2
    simp only [one_smul] at hu he
    apply hu.mul_right_cancel
    have e : A*(A+1)^2 - 1*(A+1)^2 = A^3 - 1 + (A^2-A) := by noncomm_ring
    exact sub_eq_zero.mp (e.trans he)
  obtain ⟨t,ht,ht',htc⟩ := coeff c hl hr
  have hx : (1-t^3)*c = 3*t-3*t^2 := by linear_combination (1-t)*htc
  have hh : (A+t • (1:M))^3 - (t • A + (1:M))^3 =
      (1-t^3) • (A^3 - 1) + (3*t-3*t^2) • (A^2-A) := by
    simp only [pow_succ,pow_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  rw [←hx,←smul_smul,←smul_add,he,smul_zero] at hh
  have e := blend_cube_injective A h zero_le_one ht (by linarith) ht zero_le_one
    (by linarith) (by simpa only [one_smul] using sub_eq_zero.mp hh)
  simp only [one_smul] at e
  have g : (1-t) • (A - 1) = 0 := by
    rw [sub_smul,one_smul,smul_sub]
    rw [show A - 1 - (t • A - t • (1:M)) = (A+t • (1:M))-(t • A+1) by abel,e,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp g).resolve_left (sub_pos.mpr ht').ne')

private theorem cubic_square (A : M) {c : ℝ} (he : CubicLaw A c) :
    CubicLaw (A*A) (1-(c+1)^2) := by
  unfold CubicLaw at *
  have eq : (A*A)^3 - 1 + (1-(c+1)^2) • ((A*A)^2 - A*A) =
      (A^3 - 1 + c • (A^2-A)) * (A^3 + 1 - c • (A^2+A)) := by
    simp only [pow_succ,pow_zero,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    module
  rw [eq,he,zero_mul]

theorem cubic_rigidity_sq (A : M) (h : IsP2 A) {c : ℝ} (hl : -2 ≤ c) (hr : c ≤ 1)
    (he : CubicLaw A c) : A = 1 := by
  rcases le_total 0 c with hh|hh
  · exact cubic_rigidity A h.1 hh hr he
  have eq := cubic_rigidity _ h.2 (by nlinarith) (by nlinarith [sq_nonneg (c+1)])
    (cubic_square A he)
  have hu := blend_unit A h.1 zero_le_one zero_le_one (by norm_num)
  simp only [one_smul] at hu
  apply hu.mul_right_cancel
  simp only [Matrix.mul_add,eq,Matrix.mul_one,Matrix.one_mul,add_comm]

end
end MF31
#print axioms MF31.blend_cube_injective
#print axioms MF31.cubic_rigidity
#print axioms MF31.cubic_rigidity_sq
