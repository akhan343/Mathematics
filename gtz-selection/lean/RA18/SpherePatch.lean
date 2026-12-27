module
public import RA18.SphereTriangle
@[expose] public section

/-! Exact interpolation and clipping for the normalized fourth direction. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

variable {T : Triangle} {v u w l m : Vec} {L K : Mat} {x y z a b c : ℝ}

def outer (l m : Vec) : Mat := (2:ℝ)⁻¹ • (vecMulVec l m + vecMulVec m l)

lemma form_add (L K : Mat) (v u : Vec) : form (L+K) v u = form L v u + form K v u := by
  rw [form,add_mulVec,dotProduct_add]; rfl

lemma form_sub (L K : Mat) (v u : Vec) : form (L-K) v u = form L v u - form K v u := by
  rw [form,sub_mulVec,dotProduct_sub]; rfl

lemma form_smul (L : Mat) (a : ℝ) (v u : Vec) : form (a • L) v u = a*form L v u := by
  rw [form,smul_mulVec,dotProduct_smul]; rfl

lemma form_pair (l m v u : Vec) :
    form (vecMulVec l m) v u = (l ⬝ᵥ v)*(m ⬝ᵥ u) := by
  rw [form,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm v l]
  rfl

lemma form_outer (l m v u : Vec) :
    form (outer l m) v u = ((l ⬝ᵥ v)*(m ⬝ᵥ u)+(m ⬝ᵥ v)*(l ⬝ᵥ u))/2 := by
  rw [outer,form_smul,form_add,form_pair,form_pair]
  ring

lemma quad_outer (l m v : Vec) : quad (outer l m) v = (l ⬝ᵥ v)*(m ⬝ᵥ v) := by
  rw [quad,form_outer]
  ring

lemma quad_coord (i : Idx) (v : Vec) : quad (outer (e i) (e i)) v = v i ^ 2 := by
  rw [quad_outer,e,single_one_dotProduct,pow_two]

lemma quad_score (v : Vec) : quad (outer 1 1) v = score v := by
  rw [quad_outer,score,pow_two]

lemma Ray.nonpos (h : Ray T v) (hp : ∀ i j, form L (T i) (T j) ≤ 0) : quad L v ≤ 0 := by
  obtain ⟨k,u,_,hi,rfl⟩ := h
  rw [quad_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hi.polar_le hi hp)

theorem Ray.upper (h : Ray T v) (hn : quad K v=1)
    (hp : ∀ i j, form L (T i) (T j) ≤ b*form K (T i) (T j)) : quad L v ≤ b := by
  have h0 := h.nonpos (L:=L-b • K) (fun i j => by rw [form_sub,form_smul]; exact sub_nonpos.mpr (hp i j))
  rw [quad,form_sub,form_smul,show form K v v=1 from hn,mul_one] at h0
  exact sub_nonpos.mp h0

theorem Ray.lower (h : Ray T v) (hn : quad K v=1)
    (hp : ∀ i j, a*form K (T i) (T j) ≤ form L (T i) (T j)) : a ≤ quad L v := by
  have h0 := h.nonpos (L:=a • K-L) (fun i j => by rw [form_sub,form_smul]; exact sub_nonpos.mpr (hp i j))
  rw [quad,form_sub,form_smul,show form K v v=1 from hn,mul_one] at h0
  exact sub_nonpos.mp h0

/-- With positive cross denominators every linear test of the normalized
outer product lies between the smallest and largest coefficient ratios.
Tests include entry, score, and fixed-row dual enclosures. -/
theorem Ray.ratio (h : Ray T v) (hn : quad K v=1)
    (hd : ∀ i j, 0 < form K (T i) (T j))
    (hp : ∀ i j, form L (T i) (T j)/form K (T i) (T j) ∈ Set.Icc a b) :
    quad L v ∈ Set.Icc a b :=
  ⟨h.lower hn (fun i j => (le_div_iff₀ (hd i j)).mp (hp i j).1),
   h.upper hn (fun i j => (div_le_iff₀ (hd i j)).mp (hp i j).2)⟩

lemma Ray.entry (h : Ray T v) (hn : quad K v=1) (p q : Idx)
    (hd : ∀ i j, 0 < form K (T i) (T j))
    (hp : ∀ i j, (T i p*T j q+T i q*T j p)/2/form K (T i) (T j) ∈ Set.Icc a b) :
    v p*v q ∈ Set.Icc a b := by
  have hh := h.ratio (L:=outer (e p) (e q)) hn hd (a:=a) (b:=b)
    (fun i j => by rw [form_outer,e,e,single_one_dotProduct,single_one_dotProduct,
      single_one_dotProduct,single_one_dotProduct]; exact hp i j)
  rwa [quad_outer,e,e,single_one_dotProduct,single_one_dotProduct] at hh

lemma Fourth.nonzero (h : Fourth x y z v) : v ≠ 0 := by
  intro hv
  have hn := h.1
  simp [quad,form,hv] at hn

lemma Fourth.clip (h : Fourth x y z v) (i : Idx) : |v i| ≤ 1 := by
  have hh := h.2.1.1 i
  rw [h.1] at hh
  nlinarith only [hh,sq_abs (v i)]

lemma Fourth.entries (h : Fourth x y z v) (i j : Idx) :
    |v i*v j| ≤ 1 ∧ (i=j → 0 ≤ v i*v j) := by
  constructor
  · rw [abs_mul]
    exact (mul_le_mul (h.clip i) (h.clip j) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · rintro rfl
    exact mul_self_nonneg _

lemma Fourth.scores (h : Fourth x y z v) : 0 ≤ score v ∧ score v ≤ 9 := by
  refine ⟨sq_nonneg _,?_⟩
  have h0 := abs_le.mp (h.clip 0)
  have h1 := abs_le.mp (h.clip 1)
  have h2 := abs_le.mp (h.clip 2)
  have hb : |(1:Vec) ⬝ᵥ v| ≤ 3 := by
    simp only [dotProduct,Fin.sum_univ_three,Pi.one_apply,one_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold score
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by norm_num)

theorem Ray.joint (h : Ray T v) (hn : quad K v=1) (ha : 0 < a) (hb : 0 ≤ b)
    (hd : ∀ i j, a ≤ form K (T i) (T j))
    (hp : ∀ i, (l ⬝ᵥ T i)^2+(m ⬝ᵥ T i)^2 ≤ b) :
    (l ⬝ᵥ v)^2+(m ⬝ᵥ v)^2 ≤ b/a := by
  have hh : quad (vecMulVec l l + vecMulVec m m) v ≤ b/a := by
    apply h.upper hn
    intro i j
    rw [form_add,form_pair,form_pair]
    apply le_trans (b:=b)
    · nlinarith only [hp i,hp j,sq_nonneg ((l ⬝ᵥ T i)-(l ⬝ᵥ T j)),
        sq_nonneg ((m ⬝ᵥ T i)-(m ⬝ᵥ T j))]
    · exact (div_mul_cancel₀ b ha.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (hd i j) (div_nonneg hb ha.le))
  simpa only [quad,form_add,form_pair,pow_two] using hh

#print axioms Ray.ratio
#print axioms Ray.entry
#print axioms Fourth.entries
#print axioms Fourth.scores
#print axioms Ray.joint
end RA18.Sphere
