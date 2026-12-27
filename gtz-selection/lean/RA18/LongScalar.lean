module
public import Mathlib
@[expose] public section
/-!
Scalar part of the long derivative transfer. The first root contributes
r/3 in the reciprocal normalization, S is the mean of the remaining
reciprocals, D measures variance and K the moment of z(z-S)².
-/
noncomputable section
namespace RA18.Volume.Long

def E1 (r S : ℝ) := 1 + 3*(1-r⁻¹)*S

def E2 (r S D : ℝ) := 2*S + 3*(1-2*r⁻¹)*S^2 - 3*(r-2)*D

def E3 (r S D K : ℝ) := S^2 + (1-3*r⁻¹)*S^3 - (r+(3*r-7)*S)*D + 2*K

def cubic (r S D K t : ℝ) := 1 - E1 r S*t + E2 r S D*t^2 - E3 r S D K*t^3

lemma cubic_le (r S D K t : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hx : t*(r+(3*r-7)*S) ≤ 3*(r-2)) :
    cubic r S D K t ≤ (1-S*t)^2*(1-(1+(1-3*r⁻¹)*S)*t) := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg t) hD) (sub_nonneg.mpr hx)
  have g := mul_nonneg hK (pow_nonneg ht 3)
  unfold cubic E1 E2 E3
  linarith only [h,g]

private lemma variance_interval (r S D K : ℝ) (hr : 8 ≤ r) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hs : 0 < 1 - (12/13)*(E1 r S / 3))
    (hf : ∀ t : ℝ, 0 ≤ t → t ≤ 12/13 → 0 < cubic r S D K t) :
    S ≤ 1 / (12*(1-3*r⁻¹)) := by
  have hp : 0 < r := by linarith
  have hu' : 1/r ≤ 1/8 := (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<8)).2 (by linarith)
  rw [one_div] at hu'
  have h1 : S ≤ 1 := by
    unfold E1 at hs
    linarith only [hs,hS,mul_le_mul_of_nonneg_right hu' hS]
  have hv : 5/8 ≤ 1-3*r⁻¹ := by linarith only [hu']
  have hvp : 0 < 1-3*r⁻¹ := by linarith
  let L := 1 + (1-3*r⁻¹)*S
  have hL : 0 < L := by unfold L; positivity
  by_contra! h
  rw [div_lt_iff₀ (by positivity)] at h
  have ht : 1/L ≤ 12/13 := by
    rw [div_le_iff₀ hL]
    unfold L
    linarith only [h]
  have hx : 1/L*(r+(3*r-7)*S) ≤ 3*(r-2) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    have h' := mul_le_mul_of_nonneg_right hv hS
    have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 3*(r-2) by linarith)
    unfold L
    linarith only [h'',hr,hS,mul_le_mul_of_nonneg_left h1 hp.le]
  have h0 := (hf _ (by positivity) ht).trans_le (cubic_le r S D K _ hD hK (by positivity) hx)
  rw [show 1+(1-3*r⁻¹)*S = L from rfl,show L*(1/L) = 1 by field_simp] at h0
  simp at h0


def bound (u A S : ℝ) :=
  -1+2*A+3*u + (2+3*A-6*u*(1+A))*S - (1-3*u)*S^2

private lemma bound_nonpos (u A S : ℝ) (hu : u ≤ 1/8)
    (ha : 0 ≤ A) (hs : S ≤ 1/(12*(1-3*u)))
    (ha' : A = 1/5) : bound u A S ≤ 0 := by
  let v := 1-3*u
  have hv : 0 < v := by unfold v; linarith
  let Z := 1/(12*v)
  have he : (12*v)*Z = 1 := by unfold Z; field_simp
  change S ≤ Z at hs
  have hc : 0 ≤ (2+3*A-6*u*(1+A)) - v*(S+Z) := by
    have hh := mul_le_mul_of_nonneg_left hs hv.le
    linarith only [hu,he,hh,ha,mul_le_mul_of_nonneg_right hu ha]
  have hb : bound u A S ≤ bound u A Z := by
    have h := mul_nonneg (sub_nonneg.mpr hs) hc
    unfold bound
    unfold v at h
    linarith only [h]
  apply hb.trans
  apply nonpos_of_mul_nonpos_right _ (show 0 < 144*v by positivity)
  have hid : (144*v)*bound u A Z = (312*v+12)*A - (12*v-1)^2 := by
    unfold bound Z
    field_simp
    unfold v
    ring
  rw [hid]
  rw [ha']
  have hvl : 5/8 ≤ v := by unfold v; linarith
  linarith only [hvl,sq_nonneg (v-5/8)]

theorem exclusion (r S D K A : ℝ) (hr : 8 ≤ r) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (ha : 0 ≤ A) (ha' : A = 1/5)
    (hs : 0 < 1 - (12/13)*(E1 r S / 3))
    (hf : ∀ t : ℝ, 0 ≤ t → t ≤ 12/13 → 0 < cubic r S D K t) :
    cubic r S D K 1 + A*E2 r S D ≤ 0 := by
  have hp : 0 < r := by linarith
  have hu : r⁻¹ ≤ 1/8 := by rw [← one_div]; exact
    (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<8)).2 (by linarith)
  have h := variance_interval r S D K hr hS hD hK hs hf
  have h1 : S ≤ 1/4 := h.trans ((div_le_iff₀ (by linarith : 0 < 12*(1-3*r⁻¹))).2 (by linarith))
  have hx : 1*(r+(3*r-7)*S) ≤ 3*(r-2) := by
    linarith only [hr,hS,mul_le_mul_of_nonneg_left h1 hp.le]
  have h2 : E2 r S D ≤ 2*S + 3*(1-2*r⁻¹)*S^2 := by
    unfold E2
    linarith only [mul_nonneg (show 0 ≤ r-2 by linarith) hD]
  have h3 := bound_nonpos _ _ _ hu ha h ha'
  have hh := mul_nonpos_of_nonneg_of_nonpos hS h3
  unfold bound at hh
  linarith only [hh,cubic_le r S D K 1 hD hK zero_le_one hx,mul_le_mul_of_nonneg_left h2 ha]

end RA18.Volume.Long
