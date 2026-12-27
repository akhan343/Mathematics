module
public import RA18.RecTwoLocal
@[expose] public section

/-! Fourier normalization, axis formula and the actual selected energies
of a ternary node. The choice of the signs of the three phases is external. -/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace RA18.RecTwo
set_option maxHeartbeats 1600000

structure Cube (ω : ℂ) : Prop where
  rel : 1 + ω + ω^2 = 0
  adj : conj ω = ω^2

def f0 (d e f : ℂ) := (d+e+f)/3
def f1 (ω d e f : ℂ) := (d+ω*e+ω^2*f)/3
def f2 (ω d e f : ℂ) := (d+ω^2*e+ω*f)/3

variable {ω d e f : ℂ}

lemma Cube.cubic (hw : Cube ω) : ω^3 = 1 := by
  linear_combination (ω-1)*hw.rel

lemma Cube.quartic (hw : Cube ω) : ω^4 = ω := by
  linear_combination ω*hw.cubic

lemma Cube.adj2 (hw : Cube ω) : conj (ω^2) = ω := by
  rw [← hw.adj,starRingEnd_self_apply]

lemma conj_f1 (hw : Cube ω) (d e f : ℂ) :
    conj (f1 ω d e f) = (conj d + ω^2*conj e + ω*conj f)/3 := by
  unfold f1
  rw [map_div₀,map_add,map_add,map_mul,map_mul,hw.adj2,hw.adj,map_ofNat]

lemma conj_f2 (hw : Cube ω) (d e f : ℂ) :
    conj (f2 ω d e f) = (conj d + ω*conj e + ω^2*conj f)/3 := by
  unfold f2
  rw [map_div₀,map_add,map_add,map_mul,map_mul,hw.adj2,hw.adj,map_ofNat]

lemma conj_f0 (d e f : ℂ) :
    conj (f0 d e f) = (conj d + conj e + conj f)/3 := by
  unfold f0
  rw [map_div₀,map_add,map_add,map_ofNat]

lemma triple_norm (hw : Cube ω) (hd : normSq d = 1) (he : normSq e = 1)
    (hf : normSq f = 1) :
    normSq (f0 d e f) + normSq (f1 ω d e f) + normSq (f2 ω d e f) = 1 := by
  have eqD : conj d * d = 1 := by rw [← normSq_eq_conj_mul_self,hd,ofReal_one]
  have eqE : conj e * e = 1 := by rw [← normSq_eq_conj_mul_self,he,ofReal_one]
  have eqF : conj f * f = 1 := by rw [← normSq_eq_conj_mul_self,hf,ofReal_one]
  apply Complex.ofReal_injective
  simp only [ofReal_add,ofReal_one,normSq_eq_conj_mul_self,conj_f0,conj_f1 hw,conj_f2 hw]
  unfold f0 f1 f2
  linear_combination eqD/3 + eqE/3 + eqF/3 +
    ((conj d*e + conj d*f + conj e*d + conj f*d) / 9) * hw.rel +
    (2*(conj e*e + conj f*f)/9) * hw.cubic +
    ((ω^2-ω+1)*(conj e*f + conj f*e)/9)*hw.rel

lemma triple_orth (hw : Cube ω) (hd : normSq d = 1) (he : normSq e = 1)
    (hf : normSq f = 1) :
    conj (f0 d e f) * f1 ω d e f + conj (f1 ω d e f) * f2 ω d e f =
      -(conj (f2 ω d e f) * f0 d e f) := by
  have eqD : conj d * d = 1 := by rw [← normSq_eq_conj_mul_self,hd,ofReal_one]
  have eqE : conj e * e = 1 := by rw [← normSq_eq_conj_mul_self,he,ofReal_one]
  have eqF : conj f * f = 1 := by rw [← normSq_eq_conj_mul_self,hf,ofReal_one]
  rw [conj_f0,conj_f1 hw,conj_f2 hw]
  unfold f0 f1 f2
  linear_combination eqD/3 + (ω/3)*eqE + (ω^2/3)*eqF +
    ((3 + conj d*e + conj d*f + conj e*d + conj f*d + ω*(conj e*f+conj f*e))/9)*
      hw.rel + (conj e*e/9)*hw.quartic

lemma cofactor_pair (hw : Cube ω) (hd : normSq d = 1) (he : normSq e = 1)
    (hf : normSq f = 1) :
    (f0 d e f)^2 - f1 ω d e f * f2 ω d e f = d*e*f*conj (f0 d e f) ∧
    (f1 ω d e f)^2 - f0 d e f * f2 ω d e f = d*e*f*conj (f1 ω d e f) := by
  have eqD : conj d * d = 1 := by rw [← normSq_eq_conj_mul_self,hd,ofReal_one]
  have eqE : conj e * e = 1 := by rw [← normSq_eq_conj_mul_self,he,ofReal_one]
  have eqF : conj f * f = 1 := by rw [← normSq_eq_conj_mul_self,hf,ofReal_one]
  rw [conj_f0,conj_f1 hw]
  unfold f0 f1 f2
  constructor
  · linear_combination -(e*f/3)*eqD - (d*f/3)*eqE - (d*e/3)*eqF -
      ((e^2+f^2)/9)*hw.cubic - ((d*e + d*f + (ω^2-ω+1)*e*f)/9)*hw.rel
  · linear_combination -(e*f/3)*eqD - (ω^2*d*f/3)*eqE - (ω*d*e/3)*eqF +
      (f^2/9)*hw.quartic - ((d*e + d*f + e*f)/9)*hw.rel + (2*e*f/9)*hw.cubic

lemma axis_formula (hw : Cube ω) (hd : normSq d = 1) (he : normSq e = 1)
    (hf : normSq f = 1) (a : ℝ) (ha : 0 < a^2 - normSq (f2 ω d e f)) :
    let u := f0 d e f
    let v := f1 ω d e f
    let w := f2 ω d e f
    ((a^2 - normSq w : ℝ) : ℂ)*tilt a u v w =
      d*e*f*(conj u)^2 - ((1-a^2 : ℝ) : ℂ)*u := by
  intro u v w
  obtain ⟨hc,hb⟩ := cofactor_pair hw hd he hf
  change u^2 - v*w = d*e*f*conj u at hc
  change v^2 - u*w = d*e*f*conj v at hb
  have hdc : d*e*f*conj (d*e*f) = 1 := by
    rw [mul_conj,normSq_mul,normSq_mul,hd,he,hf]
    norm_num
  have hca := congrArg (conj : ℂ → ℂ) hc
  rw [map_sub,map_pow,map_mul,map_mul,starRingEnd_self_apply] at hca
  have ha' : ((a^2 - normSq w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold tilt
  rw [mul_add,mul_div_cancel₀ _ ha', ofReal_sub, ofReal_sub,ofReal_one,
    normSq_eq_conj_mul_self]
  linear_combination conj w * hb - d*e*f*hca - u*hdc

def obs (p q t : ℂ) := (p+t*q)/(Real.sqrt 3 : ℝ)
def gain (δ : ℝ) (d p : ℂ) := axial d p - δ*normSq p

lemma gain_obs (δ : ℝ) (d p q t : ℂ) :
    gain δ d (obs p q t) = ((1-2*δ)*normSq (p+t*q)+(d*(p+t*q)^2).re)/6 := by
  have sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [gain,axial,obs,normSq_div,normSq_ofReal,← pow_two,sq,div_pow,
    ← ofReal_pow,sq,← mul_div_assoc,div_ofReal_re]
  ring

lemma observed_energy (hw : Cube ω) (δ : ℝ) (d e f p q : ℂ) :
    gain δ d (obs p q 1) + gain δ e (obs p q ω) + gain δ f (obs p q (ω^2)) =
    ((1-2*δ)*(normSq p + normSq q) +
      (f0 d e f * p^2 + 2*(f1 ω d e f * p * q) + f2 ω d e f * q^2).re)/2 := by
  have en : normSq (p+1*q) + normSq (p+ω*q) + normSq (p+ω^2*q) =
      3*(normSq p + normSq q) := by
    apply Complex.ofReal_injective
    simp only [ofReal_add,ofReal_mul,ofReal_ofNat,normSq_eq_conj_mul_self,
      map_add,map_mul, map_one]
    rw [hw.adj,hw.adj2]
    linear_combination (p*conj q + conj p*q)*hw.rel + (2*conj q*q)*hw.cubic
  have cf : d*(p+1*q)^2+e*(p+ω*q)^2+f*(p+ω^2*q)^2 =
      3*(f0 d e f*p^2 + 2*(f1 ω d e f*p*q) + f2 ω d e f*q^2) := by
    unfold f0 f1 f2
    linear_combination (f*q^2)*hw.quartic
  have cr := congrArg Complex.re cf
  rw [add_re,add_re] at cr
  rw [show ∀ z : ℂ, ((3:ℂ)*z).re = 3*z.re from fun z => by simp] at cr
  rw [gain_obs,gain_obs,gain_obs]
  linear_combination (1-2*δ)/6 * en + cr/6

theorem ternary_node (hw : Cube ω) (hd : normSq d = 1) (he : normSq e = 1)
    (hf : normSq f = 1) {h K : ℝ} (hh : 1 < h) (hk : 1 ≤ K) (hu : 0 < normSq (f0 d e f))
    (hp : ‖f2 ω d e f‖ < 1-2*(1/(1+h)))
    (hc : 1 + max (normSq (f1 ω d e f)) (normSq (f2 ω d e f)) / normSq (f0 d e f) ≤
      phi h K) :
    let δ := 1/(1+h)
    let g := tilt (1-2*δ) (f0 d e f) (f1 ω d e f) (f2 ω d e f)
    ∃ b : ℂ, ‖b‖ = 1 ∧ g = (‖g‖ : ℂ) * b ∧ ∀ p q : ℂ,
      ((1-δ)/K)*axial b p - (δ*K)*axial (-b) p ≤
        gain δ d (obs p q 1) + gain δ e (obs p q ω) + gain δ f (obs p q (ω^2)) := by
  obtain ⟨b,hb,eq,h⟩ := local_energy hh hk hu hp (triple_norm hw hd he hf)
    (triple_orth hw hd he hf) hc
  refine ⟨b,hb,eq,fun p q => ?_⟩
  rw [observed_energy hw]
  exact h p q

#print axioms ternary_node
#print axioms axis_formula
end RA18.RecTwo
