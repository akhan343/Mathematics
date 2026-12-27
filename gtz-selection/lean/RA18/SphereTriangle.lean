module
public import RA18.SphereCut
@[expose] public section

/-! The four projective triangles, midpoint subdivision, and polar tests. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

abbrev Triangle := Idx → Vec

def sign (i : Bool) : ℝ := if i then 1 else -1
def root (i j : Bool) : Triangle := ![e 0,sign i • e 1,sign j • e 2]

def Inside (T : Triangle) (v : Vec) := ∃ a b c : ℝ,
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=1 ∧ v=a • T 0 + b • T 1 + c • T 2

def Ray (T : Triangle) (v : Vec) := ∃ (k : ℝ) (w : Vec), k ≠ 0 ∧ Inside T w ∧ v=k • w

def midPt (x y : Vec) : Vec := (2:ℝ)⁻¹ • (x+y)
def subtri (T : Triangle) : Fin 4 → Triangle :=
  let u := midPt (T 1) (T 2)
  let v := midPt (T 0) (T 2)
  let w := midPt (T 0) (T 1)
  ![![T 0,w,v],![w,T 1,u],![v,u,T 2],![u,v,w]]

variable {T : Triangle} {u v w : Vec} {L G₀ : Mat} {l m : Vec} {a b c : ℝ}

lemma sign_abs (t : ℝ) : ∃ i, |t| * sign i=t := by
  rcases le_total 0 t with ht|ht
  · exact ⟨true,by simp [sign,abs_of_nonneg ht]⟩
  · exact ⟨false,by simp [sign,abs_of_nonpos ht]⟩

lemma positive_ray (hv : v ≠ 0) (h0 : 0 ≤ v 0) : ∃ i j, Ray (root i j) v := by
  obtain ⟨i,hi⟩ := sign_abs (v 1)
  obtain ⟨j,hj⟩ := sign_abs (v 2)
  let S := v 0 + |v 1| + |v 2|
  have hs : 0 < S := by
    by_contra! h
    apply hv
    unfold S at h
    have h1 := abs_nonneg (v 1)
    have h2 := abs_nonneg (v 2)
    ext k
    fin_cases k
    · exact show v 0 = 0 by linarith
    · exact abs_eq_zero.mp (show |v 1| = 0 by linarith)
    · exact abs_eq_zero.mp (show |v 2| = 0 by linarith)
  refine ⟨i,j,S,_,hs.ne',⟨v 0/S,|v 1|/S,|v 2|/S,by positivity,by positivity,by positivity,?_,rfl⟩,?_⟩
  · rw [← add_div,← add_div,div_self hs.ne']
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,
    mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne']
  ext k
  fin_cases k <;> simp [root,e,hi,hj]

theorem roots (hv : v ≠ 0) : ∃ i j, Ray (root i j) v := by
  rcases le_total 0 (v 0) with h|h
  · exact positive_ray hv h
  obtain ⟨i,j,k,w,hk,hw,he⟩ := positive_ray (neg_ne_zero.mpr hv) (show 0 ≤ (-v) 0 from neg_nonneg.mpr h)
  exact ⟨i,j,-k,w,neg_ne_zero.mpr hk,hw,by rw [neg_smul,← he,neg_neg]⟩

theorem Inside.subdivide (h : Inside T v) : ∃ i, Inside (subtri T i) v := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := h
  by_cases h1 : 1 ≤ 2*a
  · refine ⟨0,2*a-1,2*b,2*c,by linarith,by linarith,by linarith,by linarith,?_⟩
    ext k
    simp [subtri,midPt]
    linear_combination -(T 0 k)*hs
  by_cases h2 : 1 ≤ 2*b
  · refine ⟨1,2*a,2*b-1,2*c,by linarith,by linarith,by linarith,by linarith,?_⟩
    ext k
    simp [subtri,midPt]
    linear_combination -(T 1 k)*hs
  by_cases h3 : 1 ≤ 2*c
  · refine ⟨2,2*a,2*b,2*c-1,by linarith,by linarith,by linarith,by linarith,?_⟩
    ext k
    simp [subtri,midPt]
    linear_combination -(T 2 k)*hs
  refine ⟨3,1-2*a,1-2*b,1-2*c,by linarith,by linarith,by linarith,by linarith,?_⟩
  ext k
  simp [subtri,midPt]
  linear_combination ((T 0 k)+(T 1 k)+(T 2 k))*hs

theorem Ray.subdivide (h : Ray T v) : ∃ i, Ray (subtri T i) v := by
  obtain ⟨k,u,hk,hi,rfl⟩ := h
  obtain ⟨i,hv⟩ := hi.subdivide
  exact ⟨i,k,u,hk,hv,rfl⟩

lemma form_scale (M : Mat) (a b : ℝ) (v w : Vec) :
    form M (a • v) (b • w) = a*b*form M v w := by
  simp only [form,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma quad_scale (M : Mat) (a : ℝ) (v : Vec) : quad M (a • v) = a^2*quad M v := by
  rw [quad,form_scale,pow_two,quad]

lemma form_left (M : Mat) (a b c : ℝ) (u v w x : Vec) :
    form M (a • u + b • v + c • w) x =
       a*form M u x+b*form M v x+c*form M w x := by
  simp only [form,add_dotProduct,smul_dotProduct,smul_eq_mul]

lemma form_right (M : Mat) (a b c : ℝ) (u v w x : Vec) :
    form M x (a • u + b • v + c • w) =
       a*form M x u+b*form M x v+c*form M x w := by
  simp only [form,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]

lemma blend_le {r s t L₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (hr : r ≤ L₀) (ht : s ≤ L₀) (hu : t ≤ L₀) : a*r+b*s+c*t ≤ L₀ := by
  linarith only [mul_le_mul_of_nonneg_left hr ha,mul_le_mul_of_nonneg_left ht hb,
    mul_le_mul_of_nonneg_left hu hc,congrArg (fun z : ℝ => z*L₀) hs]

lemma blend_lt {r s t L₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (hr : r < L₀) (ht : s < L₀) (hu : t < L₀) : a*r+b*s+c*t < L₀ := by
  apply lt_of_le_of_lt (blend_le (L₀:=max r (max s t)) ha hb hc hs
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
  exact max_lt hr (max_lt ht hu)

theorem Inside.polar_le (h : Inside T v) (g : Inside T u)
    (hp : ∀ i j, form L (T i) (T j) ≤ b) : form L v u ≤ b := by
  obtain ⟨x,y,z,hx,hy,hz,hs,rfl⟩ := h
  have aux (i : Idx) : form L (T i) u ≤ b := by
    obtain ⟨p,q,r,hp',hq,hr,ht,rfl⟩ := g
    rw [form_right]
    exact blend_le hp' hq hr ht (hp _ _) (hp _ _) (hp _ _)
  rw [form_left]
  exact blend_le hx hy hz hs (aux _) (aux _) (aux _)

theorem Inside.polar_lt (h : Inside T v) (g : Inside T u)
    (hp : ∀ i j, form L (T i) (T j) < b) : form L v u < b := by
  obtain ⟨x,y,z,hx,hy,hz,hs,rfl⟩ := h
  have aux (i : Idx) : form L (T i) u < b := by
    obtain ⟨p,q,r,hp',hq,hr,ht,rfl⟩ := g
    rw [form_right]
    exact blend_lt hp' hq hr ht (hp _ _) (hp _ _) (hp _ _)
  rw [form_left]
  exact blend_lt hx hy hz hs (aux _) (aux _) (aux _)

theorem Ray.negative (h : Ray T v)
    (hp : ∀ i j, form L (T i) (T j) < 0) : quad L v < 0 := by
  obtain ⟨k,u,hk,hi,rfl⟩ := h
  rw [quad_scale]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hk) (hi.polar_lt hi hp)

#print axioms roots
#print axioms Ray.subdivide
#print axioms Ray.negative
end RA18.Sphere
