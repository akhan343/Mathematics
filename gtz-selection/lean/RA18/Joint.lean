module
public import RA18.Spectral
@[expose] public section
/-! Two rows constrained by a common volume bound.  The statement does
not require the two rows to be distinct. -/

open Matrix Finset
noncomputable section
namespace RA18.Joint

private lemma cross {r a b d x y : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : x^2 ≤ r*a) (hy : y^2 ≤ r*b) (h : a*b ≤ d^2) :
    (x+y)^2 ≤ r*(a+b+2*d) := by
  have h1 := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg hr ha)
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have h3 : x*y ≤ r*d := by
    have hh : (x*y)^2 ≤ (r*d)^2 := by linarith only [h1,h2]
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr hd)).mp
      (by rwa [sq_abs]))
  linarith only [hx,hy,h3]

private lemma combine {r s a b x y : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x^2 ≤ r*a) (hy : y^2 ≤ s*b) : (x+y)^2 ≤ (r+s)*(a+b) := by
  have h1 := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg hr ha)
  have ht : (2*x*y)^2 ≤ (s*a+r*b)^2 := by linarith only [h1,sq_nonneg (s*a-r*b)]
  have h := (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg (2*x*y)) (by positivity :
    0 ≤ s*a+r*b)).mp (by rwa [sq_abs]))
  linarith only [hx,hy,h]

variable {ι : Type} [Fintype ι]
local notation "V" => (ι → ℝ)

def Bound (l m : V) (r : ℝ) :=
  ∀ t u : ℝ, (t • l + u • m) ⬝ᵥ (t • l + u • m) ≤ r*(t^2+u^2)

lemma Bound.point {l m : V} {r : ℝ} (h : Bound l m r)
    (v : V) (t u : ℝ) :
    ((t • l + u • m) ⬝ᵥ v)^2 ≤ r*(t^2+u^2)*(v ⬝ᵥ v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h t u) (self_nn v))
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (t • l + u • m) v

private lemma rotate (p q : V) :
    ∃ t : ℝ, (p + t • q) ⬝ᵥ ((-t) • p + q) = 0 := by
  let f : ℝ → ℝ := fun t => (p ⬝ᵥ q)*(1-t^2) + t*((q ⬝ᵥ q)-(p ⬝ᵥ p))
  have hc : ContinuousOn f (Set.Icc (-1) 1) := by unfold f;fun_prop
  have he : f (-1)+f 1 = 0 := by unfold f;ring
  have hm : (0:ℝ) ∈ f '' Set.Icc (-1) 1 := by
    rcases le_total (f (-1)) 0 with h|h
    · exact intermediate_value_Icc (by norm_num) hc ⟨h,by linarith⟩
    exact intermediate_value_Icc' (by norm_num) hc ⟨by linarith,h⟩
  obtain ⟨t,_,ht⟩ := hm
  refine ⟨t,?_⟩
  unfold f at ht
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm q p]
  linarith


theorem trace2 {l m : V} {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h : Bound l m r) (p q : V)
    (hv : (p ⬝ᵥ p)*(q ⬝ᵥ q)-(p ⬝ᵥ q)^2 ≤ d^2) :
    (l ⬝ᵥ p + m ⬝ᵥ q)^2 ≤ r*(p ⬝ᵥ p + q ⬝ᵥ q + 2*d) := by
  obtain ⟨t,ht⟩ := rotate p q
  let a := p + t • q
  let b := (-t) • p + q
  let u := 1+t^2
  have hu : 0 < u := by unfold u; positivity
  have hat : a ⬝ᵥ a + b ⬝ᵥ b = u*(p ⬝ᵥ p + q ⬝ᵥ q) := by
    simp only [a,b,u,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have hvol : (a ⬝ᵥ a)*(b ⬝ᵥ b) ≤ (u*d)^2 := by
    have he : (a ⬝ᵥ a)*(b ⬝ᵥ b)-(a ⬝ᵥ b)^2 =
        u^2*((p ⬝ᵥ p)*(q ⬝ᵥ q)-(p ⬝ᵥ q)^2) := by
      simp only [a,b,u,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        dotProduct_comm q p]
      ring
    change a ⬝ᵥ b = 0 at ht
    rw [ht,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
    rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  have h1 := h.point a 1 t
  have h2 := h.point b (-t) 1
  rw [one_pow] at h1
  rw [one_pow,neg_sq,add_comm (t^2)] at h2
  have hx := cross (mul_nonneg hr hu.le) (self_nn a) (mul_nonneg hu.le hd) h1 h2 hvol
  rw [hat] at hx
  have he : (1 • l + t • m) ⬝ᵥ a + ((-t) • l + 1 • m) ⬝ᵥ b =
      u*(l ⬝ᵥ p + m ⬝ᵥ q) := by
    simp only [a,b,u,one_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  simp only [one_smul] at he hx
  rw [he] at hx
  apply le_of_mul_le_mul_left _ (pow_pos hu 2)
  linarith only [hx]


def det3sq (a y z : V) :=
  1+2*(a ⬝ᵥ y)*(a ⬝ᵥ z)*(y ⬝ᵥ z)-(a ⬝ᵥ y)^2-(a ⬝ᵥ z)^2-(y ⬝ᵥ z)^2

private lemma projected (a y z : V) (h : a ⬝ᵥ a = 1) :
    (y-(a ⬝ᵥ y) • a) ⬝ᵥ (z-(a ⬝ᵥ z) • a) = y ⬝ᵥ z-(a ⬝ᵥ y)*(a ⬝ᵥ z) := by
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,h,
    dotProduct_comm y a]
  ring

theorem volume_cut (a y z l m : V) {r d : ℝ}
    (ha : a ⬝ᵥ a = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (h : Bound l m r)
    (hv : det3sq a y z ≤ d^2) :
    (l ⬝ᵥ y + m ⬝ᵥ z)^2 ≤ (r+((l ⬝ᵥ a)^2+(m ⬝ᵥ a)^2))*(2+2*d) := by
  let p := y-(a ⬝ᵥ y) • a
  let q := z-(a ⬝ᵥ z) • a
  have hp : p ⬝ᵥ p = 1-(a ⬝ᵥ y)^2 := by simpa only [hy,sq] using projected a y y ha
  have hq : q ⬝ᵥ q = 1-(a ⬝ᵥ z)^2 := by simpa only [hz,sq] using projected a z z ha
  have hpq : p ⬝ᵥ q = y ⬝ᵥ z - (a ⬝ᵥ y)*(a ⬝ᵥ z) := projected a y z ha
  have h1 := trace2 hr hd h p q (by
    rw [hp,hq,hpq]
    unfold det3sq at hv
    linarith only [hv])
  have h2 : ((l ⬝ᵥ a)*(a ⬝ᵥ y)+(m ⬝ᵥ a)*(a ⬝ᵥ z))^2 ≤
      ((l ⬝ᵥ a)^2+(m ⬝ᵥ a)^2)*((a ⬝ᵥ y)^2+(a ⬝ᵥ z)^2) := by
    linarith only [sq_nonneg ((l ⬝ᵥ a)*(a ⬝ᵥ z)-(m ⬝ᵥ a)*(a ⬝ᵥ y))]
  have h3 := combine hr (by positivity)
    (add_nonneg (add_nonneg (self_nn p) (self_nn q)) (by positivity)) (by positivity) h1 h2
  rw [hp,hq] at h3
  simp only [p,q,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h3
  linarith only [h3]

#print axioms volume_cut
end RA18.Joint
