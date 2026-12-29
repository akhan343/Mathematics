module
public import FR11.HopfBlocks

/-!
# Four Hopf blocks suffice

With the unit Hurwitz quaternion p = (1+i+j+k)/2, choose rows X, Y,
X+Y, X+pY and axes i, j, k, -i. A scalar quartic sum-of-squares
identity verifies the elimination step. Four exceptional rows are
treated directly, without dividing by a potentially zero quaternion.
-/

@[expose] public section
noncomputable section
open scoped Quaternion
namespace FR11.Hopf

theorem Axis.cross_iff {u x y : V} (hu : Axis u) (hx : x ≠ 0) :
    cross u x y = 0 ↔ ∃ a : ℝ, y = a • (u*x) := by
  constructor
  · intro hz
    have hs : star (star x*u*y) = star x*u*y := by
      rw [star_mul,star_mul,hu.imag,star_star,neg_mul,mul_neg,← mul_assoc]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    let r := (star x*u*y).re
    have he : star x*u*y = (r : V) := Quaternion.star_eq_self.mp hs
    have hn := Quaternion.normSq_ne_zero.mpr hx
    have he' := congrArg (fun z => x*z) he
    change x * (star x*u*y) = x*(r : V) at he'
    rw [← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, Quaternion.mul_coe_eq_smul] at he'
    have h := congrArg (fun z => u*z) he'
    change u * (Quaternion.normSq x • (u*y)) = u * (r • x) at h
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc,hu.sq,neg_one_mul,smul_neg] at h
    refine ⟨-r / Quaternion.normSq x, ?_⟩
    apply smul_right_injective V hn
    change Quaternion.normSq x • y = Quaternion.normSq x • ((-r / Quaternion.normSq x) • (u*x))
    rw [smul_smul,mul_div_cancel₀ _ hn,neg_smul,← h,neg_neg]
  · rintro ⟨a,rfl⟩
    exact hu.cross_zero _ _

namespace Four

def I : V := ⟨0,1,0,0⟩
def J : V := ⟨0,0,1,0⟩
def K : V := ⟨0,0,0,1⟩
def p : V := ⟨1/2,1/2,1/2,1/2⟩

theorem i_axis : Axis I := by constructor <;> ext <;> norm_num [I]
theorem j_axis : Axis J := by constructor <;> ext <;> norm_num [J]
theorem k_axis : Axis K := by constructor <;> ext <;> norm_num [K]
theorem neg_i_axis : Axis (-I) := by constructor <;> ext <;> norm_num [I]

theorem p_ne : p ≠ 0 := by intro h; have := congrArg QuaternionAlgebra.re h; norm_num [p] at this
theorem op_ne : 1-p ≠ 0 := by intro h; have := congrArg QuaternionAlgebra.re h; norm_num [p] at this

def L (a c : ℝ) := a • I - c • K
def R (b c : ℝ) := b • J - c • K
def M (a d : ℝ) := a • I + d • I
def N (b d : ℝ) := p*(b • J) + d • I * p

def determinant (a b c d : ℝ) :=
  2*((a*b)^2+(a*c)^2+(a*d)^2+(b*c)^2+(b*d)^2+(c*d)^2) +
  3*(a*b+a*c+a*d+b*c+b*d+c*d)^2 +
  (a*b-c*d)^2+(a*c-b*d)^2+(a*d-b*c)^2

set_option maxHeartbeats 800000 in
theorem certificate (a b c d : ℝ) :
    6 * Quaternion.normSq (M a d * star (L a c) * R b c -
      Quaternion.normSq (L a c) • N b d) = Quaternion.normSq (L a c) * determinant a b c d := by
  simp [Quaternion.normSq_def',M,L,R,N,determinant,I,J,K,p]
  ring

theorem no_rank_drop (a b c d : ℝ) (x y : V) (hy : y ≠ 0)
    (h₁ : L a c*x + R b c*y = 0) (h₂ : M a d*x + N b d*y = 0) :
    a*b = 0 ∧ a*c = 0 ∧ b*c = 0 := by
  by_cases h : L a c = 0
  · have ha := congrArg QuaternionAlgebra.imI h
    have hc := congrArg QuaternionAlgebra.imK h
    simp [L,I,K] at ha hc
    simp [ha,hc]
  have h₃ : M a d * star (L a c) * R b c - Quaternion.normSq (L a c) • N b d = 0 := by
    apply (mul_eq_zero.mp (show (M a d * star (L a c) * R b c -
      Quaternion.normSq (L a c) • N b d) * y = 0 from ?_)).resolve_right hy
    rw [sub_mul, mul_assoc, eq_neg_of_add_eq_zero_right h₁, mul_neg, ← mul_assoc,
      mul_assoc (M a d) (star (L a c)), Quaternion.star_mul_self, Quaternion.mul_coe_eq_smul,
      smul_mul_assoc, smul_mul_assoc, eq_neg_of_add_eq_zero_right h₂,smul_neg,sub_self]
  have hd : determinant a b c d = 0 := by
    apply (mul_eq_zero.mp (show Quaternion.normSq (L a c) * determinant a b c d = 0 from ?_)).resolve_left
      (Quaternion.normSq_ne_zero.mpr h)
    rw [← certificate,h₃,map_zero,mul_zero]
  have haux : 2*((a*b)^2+(a*c)^2+(b*c)^2) ≤ determinant a b c d := by
    unfold determinant
    linarith only [sq_nonneg (a*d),sq_nonneg (b*d),sq_nonneg (c*d),
      sq_nonneg (a*b+a*c+a*d+b*c+b*d+c*d),sq_nonneg (a*b-c*d),sq_nonneg (a*c-b*d),
      sq_nonneg (a*d-b*c)]
  have hz : (a*b)^2+(a*c)^2+(b*c)^2 = 0 := by
    linarith [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (b*c)]
  rw [add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at hz
  exact ⟨sq_eq_zero_iff.mp hz.1.1,sq_eq_zero_iff.mp hz.1.2,sq_eq_zero_iff.mp hz.2⟩

theorem first_special (b c d : ℝ) (he : c • K + (p-1)*(b • J) + d • I * p = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 := by
  simp [QuaternionAlgebra.ext_iff,I,J,K,p] at he
  exact ⟨by linarith, by linarith, by linarith⟩

theorem second_special (a c d : ℝ) (he : (1-p)*(a • I) + p*(c • K) + d • I = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  simp [QuaternionAlgebra.ext_iff,I,K,p] at he
  exact ⟨by linarith, by linarith, by linarith⟩

theorem third_special (a b d : ℝ) (he : a • I - p*(b • J) + d • I*(1-p) = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  simp [QuaternionAlgebra.ext_iff,I,J,p] at he
  exact ⟨by linarith, by linarith, by linarith⟩

theorem fourth_special (a b c : ℝ) (he : -(a • I * p) + b • J - c • K*(1-p) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  simp [QuaternionAlgebra.ext_iff,I,J,K,p] at he
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem first_zero {y s t : V} (hy : y ≠ 0)
    (h₂ : cross J y t = 0) (h₃ : cross K y (s+t) = 0)
    (h₄ : cross (-I) (p*y) (s+p*t) = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨b,hb⟩ := (j_axis.cross_iff hy).mp h₂
  obtain ⟨c,hc⟩ := (k_axis.cross_iff hy).mp h₃
  obtain ⟨d,hd⟩ := (neg_i_axis.cross_iff (mul_ne_zero p_ne hy)).mp h₄
  have he : c • K + (p-1)*(b • J) + d • I * p = 0 := by
    apply (mul_eq_zero.mp (show (c • K + (p-1)*(b • J) + d • I * p)*y = 0 from ?_)).resolve_right hy
    rw [add_mul,add_mul,mul_assoc,mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      ← hb,← hc,sub_mul,one_mul]
    rw [neg_mul,smul_neg] at hd
    rw [← neg_eq_iff_eq_neg.mpr hd]
    abel
  obtain ⟨hb',hc',_⟩ := first_special b c d he
  simp [hb'] at hb
  simp [hc',hb] at hc
  exact ⟨hc,hb⟩

private theorem second_zero {x s t : V} (hx : x ≠ 0)
    (h₁ : cross I x s = 0) (h₃ : cross K x (s+t) = 0)
    (h₄ : cross (-I) x (s+p*t) = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨a,ha⟩ := (i_axis.cross_iff hx).mp h₁
  obtain ⟨c,hc⟩ := (k_axis.cross_iff hx).mp h₃
  obtain ⟨d,hd⟩ := (neg_i_axis.cross_iff hx).mp h₄
  have he : (1-p)*(a • I) + p*(c • K) + d • I = 0 := by
    apply (mul_eq_zero.mp (show ((1-p)*(a • I) + p*(c • K) + d • I)*x = 0 from ?_)).resolve_right hx
    rw [add_mul,add_mul,mul_assoc,mul_assoc p,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      ← ha,← hc,sub_mul,one_mul,mul_add]
    rw [neg_mul,smul_neg] at hd
    rw [← neg_eq_iff_eq_neg.mpr hd]
    abel
  obtain ⟨ha',hc',_⟩ := second_special a c d he
  simp [ha'] at ha
  simp [hc',ha] at hc
  exact ⟨ha,hc⟩

private theorem third_zero {x s t : V} (hx : x ≠ 0)
    (h₁ : cross I x s = 0) (h₂ : cross J (-x) t = 0)
    (h₄ : cross (-I) (x+p*(-x)) (s+p*t) = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨a,ha⟩ := (i_axis.cross_iff hx).mp h₁
  obtain ⟨b,hb⟩ := (j_axis.cross_iff (neg_ne_zero.mpr hx)).mp h₂
  rw [show x+p*(-x) = (1-p)*x from by rw [sub_mul,one_mul,mul_neg,sub_eq_add_neg]] at h₄
  obtain ⟨d,hd⟩ := (neg_i_axis.cross_iff (mul_ne_zero op_ne hx)).mp h₄
  have he : a • I - p*(b • J) + d • I*(1-p) = 0 := by
    apply (mul_eq_zero.mp (show (a • I - p*(b • J) + d • I*(1-p))*x = 0 from ?_)).resolve_right hx
    rw [add_mul,sub_mul,mul_assoc p,mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,← ha]
    rw [neg_mul,smul_neg] at hd
    rw [mul_neg,smul_neg] at hb
    rw [← neg_eq_iff_eq_neg.mpr hb, mul_neg, ← neg_eq_iff_eq_neg.mpr hd]
    abel
  obtain ⟨ha',hb',_⟩ := third_special a b d he
  exact ⟨by simpa [ha'] using ha, by simpa [hb'] using hb⟩

private theorem fourth_zero {y s t : V} (hy : y ≠ 0)
    (h₁ : cross I (-(p*y)) s = 0) (h₂ : cross J y t = 0)
    (h₃ : cross K (-(p*y)+y) (s+t) = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨a,ha⟩ := (i_axis.cross_iff (neg_ne_zero.mpr (mul_ne_zero p_ne hy))).mp h₁
  obtain ⟨b,hb⟩ := (j_axis.cross_iff hy).mp h₂
  rw [show -(p*y)+y = (1-p)*y from by rw [sub_mul,one_mul]; abel] at h₃
  obtain ⟨c,hc⟩ := (k_axis.cross_iff (mul_ne_zero op_ne hy)).mp h₃
  have he : -(a • I * p) + b • J - c • K*(1-p) = 0 := by
    apply (mul_eq_zero.mp (show (-(a • I * p) + b • J - c • K*(1-p))*y = 0 from ?_)).resolve_right hy
    rw [sub_mul,add_mul,neg_mul,mul_assoc,mul_assoc (c • K),smul_mul_assoc,smul_mul_assoc,
      smul_mul_assoc,← hb,← hc]
    rw [mul_neg,smul_neg] at ha
    rw [← ha,sub_self]
  obtain ⟨ha',hb',_⟩ := fourth_special a b c he
  exact ⟨by simpa [ha'] using ha, by simpa [hb'] using hb⟩

private theorem ordinary {x y s t : V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : x + y ≠ 0)
    (hw : x + p*y ≠ 0)
    (h₁ : cross I x s = 0) (h₂ : cross J y t = 0)
    (h₃ : cross K (x+y) (s+t) = 0) (h₄ : cross (-I) (x+p*y) (s+p*t) = 0) :
    s = 0 ∧ t = 0 := by
  obtain ⟨a,ha⟩ := (i_axis.cross_iff hx).mp h₁
  obtain ⟨b,hb⟩ := (j_axis.cross_iff hy).mp h₂
  obtain ⟨c,hc⟩ := (k_axis.cross_iff hz).mp h₃
  obtain ⟨d,hd⟩ := (neg_i_axis.cross_iff hw).mp h₄
  have he : L a c*x + R b c*y = 0 := by
    rw [mul_add,smul_add] at hc
    simp only [L,R,sub_mul,smul_mul_assoc,← ha,← hb]
    rw [sub_add_sub_comm,hc,sub_self]
  have he' : M a d*x + N b d*y = 0 := by
    rw [neg_mul,smul_neg,mul_add,smul_add] at hd
    simp only [M,N,add_mul,mul_assoc,smul_mul_assoc,← ha,← hb]
    rw [add_add_add_comm,hd,neg_add_cancel]
  obtain ⟨hab,hac,hbc⟩ := no_rank_drop a b c d x y hy he he'
  by_cases hc' : c = 0
  · have hst : s + t = 0 := by simpa [hc'] using hc
    rcases mul_eq_zero.mp hab with ha'|hb'
    · have hs : s = 0 := by simpa [ha'] using ha
      exact ⟨hs,by simpa [hs] using hst⟩
    · have ht : t = 0 := by simpa [hb'] using hb
      exact ⟨by simpa [ht] using hst,ht⟩
  exact ⟨by simpa [(mul_eq_zero.mp hac).resolve_right hc'] using ha,
    by simpa [(mul_eq_zero.mp hbc).resolve_right hc'] using hb⟩

theorem nonsingular (x y s t : V) (h₁ : cross I x s = 0) (h₂ : cross J y t = 0)
    (h₃ : cross K (x+y) (s+t) = 0) (h₄ : cross (-I) (x+p*y) (s+p*t) = 0) :
    (x = 0 ∧ y = 0) ∨ (s = 0 ∧ t = 0) := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact Or.inl ⟨hx,hy⟩
    simp only [hx,zero_add] at h₃ h₄
    exact Or.inr (first_zero hy h₂ h₃ h₄)
  right
  by_cases hy : y = 0
  · simp only [hy,mul_zero,add_zero] at h₃ h₄
    exact second_zero hx h₁ h₃ h₄
  by_cases hz : x+y = 0
  · have he := eq_neg_of_add_eq_zero_right hz
    rw [he] at h₂ h₄
    exact third_zero hx h₁ h₂ h₄
  by_cases hw : x+p*y = 0
  · have he := eq_neg_of_add_eq_zero_left hw
    rw [he] at h₁ h₃
    exact fourth_zero hy h₁ h₂ h₃
  exact ordinary hx hy hz hw h₁ h₂ h₃ h₄

#print axioms certificate
#print axioms nonsingular

end Four
end FR11.Hopf
