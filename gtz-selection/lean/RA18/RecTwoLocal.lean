module
public import RA18.RecTwo
@[expose] public section

/-! The complex scalar Schur complement used for the ternary two-level estimates. -/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace RA18.RecTwo
set_option maxHeartbeats 1200000

def axial (d p : ℂ) := (normSq p + (d * p^2).re)/2

lemma axial_nonneg {d : ℂ} (hd : ‖d‖ = 1) (p : ℂ) : 0 ≤ axial d p := by
  have h := abs_re_le_norm (d * p^2)
  rw [norm_mul,hd,one_mul,norm_pow,Complex.sq_norm] at h
  unfold axial
  linarith [(abs_le.mp h).1]

def priv (a : ℝ) (w q : ℂ) := a * normSq q + (w * q^2).re

lemma priv_nonneg {a : ℝ} {w : ℂ} (h : ‖w‖ ≤ a) (q : ℂ) :
    0 ≤ priv a w q := by
  have hh := abs_re_le_norm (w * q^2)
  rw [norm_mul,norm_pow,Complex.sq_norm] at hh
  unfold priv
  linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_right h (normSq_nonneg q)]

lemma completed {a : ℝ} {w : ℂ} (h : ‖w‖ < a) (q b : ℂ) :
    ((conj w * b^2).re - a * normSq b)/(a^2 - normSq w) ≤
      priv a w q + 2*(b*q).re := by
  have hp : 0 < a^2 - normSq w := by
    rw [← Complex.sq_norm]
    nlinarith only [h,norm_nonneg w]
  let t := ((a : ℂ) * conj b - conj w * b) / ((a^2 - normSq w : ℝ) : ℂ)
  have he : priv a w q + 2*(b*q).re - ((conj w * b^2).re - a * normSq b) /
      (a^2 - normSq w) = priv a w (q+t) := by
    unfold priv t
    simp only [normSq_apply, pow_two, add_re,add_im,mul_re,mul_im,sub_re,sub_im,
      div_ofReal_re,div_ofReal_im,ofReal_re,ofReal_im,conj_re,conj_im]
    simp only [normSq_apply,pow_two] at hp
    generalize hd : a*a - (w.re*w.re + w.im*w.im) = d at hp ⊢
    field_simp [hp.ne']
    rw [← hd]
    ring
  exact sub_nonneg.mp (he.symm ▸ priv_nonneg h.le (q+t))

def scale (a : ℝ) (v w : ℂ) := a - a * normSq v / (a^2-normSq w)
def tilt (a : ℝ) (u v w : ℂ) :=
  u + conj w * v^2 / ((a^2-normSq w : ℝ) : ℂ)

lemma minimize {a : ℝ} {w : ℂ} (h : ‖w‖ < a) (u v p q : ℂ) :
    scale a v w * normSq p + (tilt a u v w * p^2).re ≤
      a * (normSq p + normSq q) + (u*p^2 + 2*(v*p*q) + w*q^2).re := by
  have hq := completed h q (v*p)
  rw [normSq_mul,mul_pow,← mul_assoc] at hq
  unfold priv at hq
  unfold scale tilt
  rw [add_mul,div_mul_eq_mul_div,add_re,div_ofReal_re,add_re,add_re]
  have htwo : (2*(v*p*q)).re = 2*(v*p*q).re := by simp
  rw [htwo]
  simp only [div_eq_mul_inv] at hq ⊢
  linarith only [hq]

lemma crossterm {u v w : ℂ} (h : conj u * v + conj v * w = -(conj w * u)) :
    2 * (conj u * conj w * v^2).re =
      normSq w * normSq u - normSq u * normSq v - normSq v * normSq w := by
  have t := congrArg normSq h
  rw [normSq_add] at t
  have eq : conj u * v * conj (conj v * w) = conj u * conj w * v^2 := by
    rw [map_mul,starRingEnd_self_apply]
    ring
  rw [eq] at t
  simp only [normSq_mul,normSq_conj,normSq_neg] at t
  linarith

lemma tilt_norm {u v w : ℂ} (h : conj u * v + conj v * w = -(conj w * u))
    (a : ℝ) :
    ‖tilt a u v w‖^2 = normSq u + normSq w * normSq v^2 / (a^2-normSq w)^2 +
      (normSq w * normSq u - normSq u * normSq v - normSq v * normSq w) / (a^2-normSq w) := by
  rw [Complex.sq_norm,tilt,add_comm u,normSq_add,normSq_div,normSq_mul,normSq_conj,map_pow,
    normSq_ofReal,div_mul_eq_mul_div,div_ofReal_re,← crossterm h]
  have eq : conj w * v^2 * conj u = conj u * conj w * v^2 := by ring
  rw [eq]
  ring

lemma fact {δ x y z l m : ℝ} (hs : x+y+z=1) (hd : 0 < (1-2*δ)^2-z)
    (hl : l = 1-2*δ - (1-2*δ)*y/((1-2*δ)^2-z))
    (hm : m^2 = x + z*y^2 / ((1-2*δ)^2-z)^2 + (z*x-x*y-y*z)/((1-2*δ)^2-z))
    (t : ℝ) :
    poly δ x y z t = ((1-2*δ)^2-z) * (t-(l+m)/2) * (t-(l-m)/2) := by
  rw [show ((1-2*δ)^2-z) * (t-(l+m)/2) * (t-(l-m)/2) =
    ((1-2*δ)^2-z) * ((t-l/2)^2-m^2/4) by ring,hm,hl]
  unfold poly
  rw [show x=1-y-z by linarith only [hs]]
  field_simp
  ring

/-- The transfer inequality in Fourier coordinates. The phase relation
and the sum-of-squares condition are the two identities needed from the
signed triple. The angular choice is outside this statement. -/
theorem local_energy {h K : ℝ} {u v w : ℂ}
    (hh : 1 < h) (hk : 1 ≤ K) (hu : 0 < normSq u)
    (hp : ‖w‖ < 1-2*(1/(1+h))) (hs : normSq u + normSq v + normSq w = 1)
    (hr : conj u * v + conj v * w = -(conj w * u))
    (hc : 1 + max (normSq v) (normSq w) / normSq u ≤ phi h K) :
    let δ := 1/(1+h)
    let a := 1-2*δ
    ∃ e : ℂ, ‖e‖ = 1 ∧ tilt a u v w = (‖tilt a u v w‖ : ℂ) * e ∧
      ∀ p q : ℂ, ((1-δ)/K)*axial e p - (δ*K)*axial (-e) p ≤
        (a*(normSq p + normSq q) + (u*p^2 + 2*(v*p*q) + w*q^2).re)/2 := by
  intro δ a
  let J := scale a v w
  let g := tilt a u v w
  have hd : 0 < a^2 - normSq w := by
    change ‖w‖ < a at hp
    rw [← Complex.sq_norm]
    nlinarith only [hp,norm_nonneg w]
  have fac := fact (δ := δ) (l := J) (m := ‖g‖) hs hd rfl (tilt_norm hr a)
  obtain ⟨plus,minus⟩ := schur_transfer hh hk hu (normSq_nonneg v) (normSq_nonneg w)
    hc hd (by linarith [norm_nonneg g]) fac
  obtain ⟨e,he,hg⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ g = (‖g‖ : ℂ)*e := by
    by_cases hz : g = 0
    · exact ⟨1,by simp, by simp [hz]⟩
    have hx : 0 < ‖g‖ := norm_pos_iff.mpr hz
    refine ⟨g / (‖g‖ : ℂ),?_,?_⟩
    · simp [hx.ne']
    · field_simp [show (‖g‖ : ℂ) ≠ 0 by exact_mod_cast hx.ne']
  refine ⟨e,he,hg,fun p q => ?_⟩
  have i := mul_le_mul_of_nonneg_right plus (axial_nonneg he p)
  have j := mul_le_mul_of_nonneg_right minus (axial_nonneg (d := -e) (by simpa) p)
  have eq : (J * normSq p + (g * p^2).re)/2 =
      ((J+‖g‖)/2) * axial e p + ((J-‖g‖)/2) * axial (-e) p := by
    rw [show (g * p^2).re = ‖g‖ * (e*p^2).re by
      conv => lhs; rw [hg,mul_assoc,re_ofReal_mul]]
    unfold axial
    rw [neg_mul,neg_re]
    ring
  have low := div_le_div_of_nonneg_right (minimize hp u v p q) (by norm_num : (0:ℝ) ≤ 2)
  change (J * normSq p + (g * p^2).re)/2 ≤ _ at low
  rw [eq] at low
  linarith only [i,j,low]

#print axioms local_energy

end RA18.RecTwo
