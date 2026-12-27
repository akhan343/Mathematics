module
public import RA18.SphereBox
public import RA18.SpherePatch
@[expose] public section

/-! From the 27 metric controls to dual lower and joint upper bounds. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

variable {x y z a b c R : ℝ} {B : Box} {L M : Mat} {v l m : Vec}

theorem inverse_H (h : Domain x y z) : H x y z = (D x y z)⁻¹ • adj (pt x) (pt y) (pt z) := by
  have he : G x y z * adj (pt x) (pt y) (pt z) = D x y z • (1:Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G,D,pt,adj] <;> ring
  apply inv_eq_right_inv
  rw [Matrix.mul_smul,he,smul_smul,inv_mul_cancel₀ h.pos.ne',one_smul]

def AtControls (B : Box) (P : Mat → Prop) : Prop :=
  Controls B (fun d N => 0 < d ∧ P (d⁻¹ • N))

lemma lerp_mono {t a b c a' b' c' : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : lerp t a b c ≤ lerp t a' b' c' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs)) ht)))
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

lemma lerp_product (t a b c u : ℝ) : u*lerp t a b c = lerp t (u*a) (u*b) (u*c) := by
  unfold lerp
  ring

lemma stable_trace (L : Mat) (u : ℝ) : Stable (fun d A => u*d ≤ (L*A).trace) := by
  intro a b c t A B C ht hs h1 h2 h3
  rw [lerp_product]
  simp only [meld,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  exact lerp_mono ht hs h1 h2 h3

lemma stable_quad (v : Vec) (u : ℝ) : Stable (fun d A => quad A v ≤ u*d) := by
  intro a b c t A B C ht hs h1 h2 h3
  rw [lerp_product]
  simp only [quad,meld,form_add,form_smul]
  exact lerp_mono ht hs h1 h2 h3

lemma trace_ratio (L M : Mat) (a : ℝ) : (L * (a⁻¹ • M)).trace = (L*M).trace/a := by
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,div_eq_inv_mul]

lemma quad_ratio (M : Mat) (v : Vec) (a : ℝ) : quad (a⁻¹ • M) v = quad M v/a := by
  rw [quad,form_smul,div_eq_inv_mul]; rfl

theorem AtControls.trace_bound (h : AtControls B (fun M => a ≤ (L*M).trace))
    (hb : B.has x y z) (hd : Domain x y z) : a ≤ (L*H x y z).trace := by
  rw [inverse_H hd,trace_ratio,le_div_iff₀ hd.pos]
  refine Stable.transfer (P:=fun d A => a*d ≤ (L*A).trace) (stable_trace L a) hb ?_
  intro i j k
  have he := (h i j k).2
  dsimp only at he
  rw [trace_ratio] at he
  exact (le_div_iff₀ (h i j k).1).mp he

theorem AtControls.quad_bound (h : AtControls B (fun M => quad M v ≤ a))
    (hb : B.has x y z) (hd : Domain x y z) : quad (H x y z) v ≤ a := by
  rw [inverse_H hd,quad_ratio,div_le_iff₀ hd.pos]
  refine Stable.transfer (P:=fun d A => quad A v ≤ a*d) (stable_quad v a) hb ?_
  intro i j k
  have he := (h i j k).2
  dsimp only at he
  rw [quad_ratio] at he
  exact (div_le_iff₀ (h i j k).1).mp he

def eig (x y z : ℝ) := (x+y+Real.sqrt ((x-y)^2+4*z^2))/2

lemma eig_bound (x y z a b : ℝ) :
    x*a^2+2*z*a*b+y*b^2 ≤ eig x y z*(a^2+b^2) := by
  let t := a^2+b^2
  let u := (x-y)*(a^2-b^2)+4*z*a*b
  let v := (x-y)*(2*a*b)-2*z*(a^2-b^2)
  let d := (x-y)^2+4*z^2
  have he : u^2+v^2=d*t^2 := by unfold t u v d; ring
  have hd : 0 ≤ d := by unfold d; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : u ≤ Real.sqrt d*t := by
    have h2 : (Real.sqrt d*t)^2 = d*t^2 := by rw [mul_pow,Real.sq_sqrt hd]
    nlinarith only [he,h2,sq_nonneg v,mul_nonneg (Real.sqrt_nonneg d) ht]
  unfold eig
  unfold u t d at hu
  linarith only [hu]

def jointEig (M : Mat) (l m : Vec) := eig (quad M l) (quad M m) (form M l m)

lemma pair_quad (hs : Mᵀ=M) (l m : Vec) (a b : ℝ) :
    quad M (a • l+b • m) =
      quad M l*a^2 + 2*form M l m*a*b + quad M m*b^2 := by
  have hs' : form M m l = form M l m := by
    rw [form,form,dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  unfold quad
  simp only [form,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  unfold form at hs'
  rw [hs']
  ring

lemma adj_symm (p q r : Site) : (adj p q r)ᵀ=adj p q r := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem AtControls.joint_bound (h : AtControls B (fun M => jointEig M l m ≤ R))
    (hb : B.has x y z) (hd : Domain x y z) (a b : ℝ) :
    quad (H x y z) (a • l+b • m) ≤ R*(a^2+b^2) := by
  refine AtControls.quad_bound (B:=B) ?_ hb hd
  intro i j k
  refine ⟨(h i j k).1,?_⟩
  dsimp only
  rw [pair_quad (by rw [transpose_smul,adj_symm])]
  exact (eig_bound _ _ _ a b).trans (mul_le_mul_of_nonneg_right (h i j k).2 (by positivity))

#print axioms inverse_H
#print axioms AtControls.trace_bound
#print axioms AtControls.joint_bound
end RA18.Sphere
