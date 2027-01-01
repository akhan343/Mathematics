module
public import MF31.RouthStep
import all MF31.OddCoeff

/-! Three Routh steps for a septic with four roots in the open right half-plane. -/
@[expose] public section
namespace MF31.Conditional
open Polynomial FOWTCert Deletion
noncomputable section
set_option maxHeartbeats 1500000


private def p4 (d e f g : ℝ) : ℝ[X] :=
  X^4 + C d * X^3 + C e * X^2 + C f * X + C g

private theorem mono4 (d e f g : ℝ) :
    (p4 d e f g).Monic ∧ (p4 d e f g).natDegree = 4 := by
  have ht : (p4 d e f g).coeff 4 = 1 := by simp [p4, coeff_X_pow]
  have hd : (p4 d e f g).natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (ht ▸ one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [p4,coeff_C,coeff_X,coeff_X_pow,show 1 ≠ i by omega,show i ≠ 0 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega]
  exact ⟨by rw [Monic,leadingCoeff,hd,ht],hd⟩

private def p5 (c d e f g : ℝ) : ℝ[X] :=
  X^5 + C c * X^4 + C d * X^3 + C e * X^2 + C f * X + C g

private theorem mono5 (c d e f g : ℝ) :
    (p5 c d e f g).Monic ∧ (p5 c d e f g).natDegree = 5 := by
  have ht : (p5 c d e f g).coeff 5 = 1 := by simp [p5, coeff_X_pow]
  have hd : (p5 c d e f g).natDegree = 5 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (ht ▸ one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [p5,coeff_C,coeff_X,coeff_X_pow,show 1 ≠ i by omega,show i ≠ 0 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega]
  exact ⟨by rw [Monic,leadingCoeff,hd,ht],hd⟩

private def p6 (b c d e f g : ℝ) : ℝ[X] :=
  X^6 + C b * X^5 + C c * X^4 + C d * X^3 + C e * X^2 + C f * X + C g

private theorem mono6 (b c d e f g : ℝ) :
    (p6 b c d e f g).Monic ∧ (p6 b c d e f g).natDegree = 6 := by
  have ht : (p6 b c d e f g).coeff 6 = 1 := by simp [p6, coeff_X_pow]
  have hd : (p6 b c d e f g).natDegree = 6 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (ht ▸ one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [p6,coeff_C,coeff_X,coeff_X_pow,show 1 ≠ i by omega,show i ≠ 0 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega]
  exact ⟨by rw [Monic,leadingCoeff,hd,ht],hd⟩

private def p7 (a b c d e f g : ℝ) : ℝ[X] :=
  X^7 + C a * X^6 + C b * X^5 + C c * X^4 + C d * X^3 + C e * X^2 + C f * X + C g

private theorem mono7 (a b c d e f g : ℝ) :
    (p7 a b c d e f g).Monic ∧ (p7 a b c d e f g).natDegree = 7 := by
  have ht : (p7 a b c d e f g).coeff 7 = 1 := by simp [p7, coeff_X_pow]
  have hd : (p7 a b c d e f g).natDegree = 7 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (ht ▸ one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [p7,coeff_C,coeff_X,coeff_X_pow,show 1 ≠ i by omega,show i ≠ 0 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega]
  exact ⟨by rw [Monic,leadingCoeff,hd,ht],hd⟩

private theorem step7 (a b c d e f g : ℝ) (ha : 0 < a)
    (hy : ∀ y : ℝ, aeval (Complex.I*y) (p7 a b c d e f g) ≠ 0) :
    countRight (p7 a b c d e f g) = countRight (p6 ((b-c/a)/a) (c/a) ((d-e/a)/a) (e/a) ((f-g/a)/a) (g/a)) ∧
      ∀ y : ℝ, aeval (Complex.I*y) (p6 ((b-c/a)/a) (c/a) ((d-e/a)/a) (e/a) ((f-g/a)/a) (g/a)) ≠ 0 := by
  obtain ⟨hp,dp⟩ := mono7 a b c d e f g
  obtain ⟨hq,dq⟩ := mono6 ((b-c/a)/a) (c/a) ((d-e/a)/a) (e/a) ((f-g/a)/a) (g/a)
  apply routh_step hp hq (by rw [dp,dq]) (show 0 < a by positivity) _ hy
  intro y
  let z := Complex.I*y
  refine ⟨z^6 + ((↑(c/a : ℝ)):ℂ)*z^4 + ((↑(e/a : ℝ)):ℂ)*z^2 + ((↑(g/a : ℝ)):ℂ),
    ((↑((b-c/a)/a : ℝ)):ℂ)*z^5 + ((↑((d-e/a)/a : ℝ)):ℂ)*z^3 + ((↑((f-g/a)/a : ℝ)):ℂ)*z^1, ?_, ?_, ?_⟩
  · simp only [p7,map_add,map_mul,map_pow,aeval_C,aeval_X,Complex.coe_algebraMap,z]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    ring
  · simp only [p6,map_add,map_mul,map_pow,aeval_C,aeval_X,Complex.coe_algebraMap,z]
    ring
  · right
    simp [z,pow_succ]

private theorem step6 (a b c d e f g : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hy : ∀ y : ℝ, aeval (Complex.I*y) (p6 (b/a) (c/a) (d/a) (e/a) (f/a) (g/a)) ≠ 0) :
    countRight (p6 (b/a) (c/a) (d/a) (e/a) (f/a) (g/a)) = countRight (p5 ((c-a*d/b)/b) (d/b) ((e-a*f/b)/b) (f/b) (g/b)) ∧
      ∀ y : ℝ, aeval (Complex.I*y) (p5 ((c-a*d/b)/b) (d/b) ((e-a*f/b)/b) (f/b) (g/b)) ≠ 0 := by
  obtain ⟨hp,dp⟩ := mono6 (b/a) (c/a) (d/a) (e/a) (f/a) (g/a)
  obtain ⟨hq,dq⟩ := mono5 ((c-a*d/b)/b) (d/b) ((e-a*f/b)/b) (f/b) (g/b)
  apply routh_step hp hq (by rw [dp,dq]) (show 0 < (b/a) by positivity) _ hy
  intro y
  let z := Complex.I*y
  refine ⟨z^5 + ((↑(d/b : ℝ)):ℂ)*z^3 + ((↑(f/b : ℝ)):ℂ)*z^1,
    ((↑((c-a*d/b)/b : ℝ)):ℂ)*z^4 + ((↑((e-a*f/b)/b : ℝ)):ℂ)*z^2 + ((↑(g/b : ℝ)):ℂ), ?_, ?_, ?_⟩
  · simp only [p6,map_add,map_mul,map_pow,aeval_C,aeval_X,Complex.coe_algebraMap,z]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hb.ne']
    ring
  · simp only [p5,map_add,map_mul,map_pow,aeval_C,aeval_X,Complex.coe_algebraMap,z]
    ring
  · left
    simp [z,pow_succ]

private theorem step5 (b c d e f g : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hy : ∀ y : ℝ, aeval (Complex.I*y) (p5 (c/b) (d/b) (e/b) (f/b) (g/b)) ≠ 0) :
    countRight (p5 (c/b) (d/b) (e/b) (f/b) (g/b)) = countRight (p4 ((d-b*e/c)/c) (e/c) ((f-b*g/c)/c) (g/c)) ∧
      ∀ y : ℝ, aeval (Complex.I*y) (p4 ((d-b*e/c)/c) (e/c) ((f-b*g/c)/c) (g/c)) ≠ 0 := by
  obtain ⟨hp,dp⟩ := mono5 (c/b) (d/b) (e/b) (f/b) (g/b)
  obtain ⟨hq,dq⟩ := mono4 ((d-b*e/c)/c) (e/c) ((f-b*g/c)/c) (g/c)
  apply routh_step hp hq (by rw [dp,dq]) (show 0 < (c/b) by positivity) _ hy
  intro y
  let z := Complex.I*y
  refine ⟨z^4 + ((↑(e/c : ℝ)):ℂ)*z^2 + ((↑(g/c : ℝ)):ℂ),
    ((↑((d-b*e/c)/c : ℝ)):ℂ)*z^3 + ((↑((f-b*g/c)/c : ℝ)):ℂ)*z^1, ?_, ?_, ?_⟩
  · simp only [p5,map_add,map_mul,map_pow,aeval_C,aeval_X,Complex.coe_algebraMap,z]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hb.ne', Complex.ofReal_ne_zero.mpr hc.ne']
    ring
  · simp only [p4,map_add,map_mul,map_pow,aeval_C,aeval_X,Complex.coe_algebraMap,z]
    ring
  · right
    simp [z,pow_succ]


private theorem negative4 (d e f g : ℝ)
    (hy : ∀ y : ℝ, aeval (Complex.I*y) (p4 d e f g) ≠ 0)
    (hc : countRight (p4 d e f g) = 4) : f < 0 := by
  have hr := (mono4 d e f g)
  obtain ⟨hm,hd⟩ := mono4 (-d) e (-f) g
  have hh : IsHurwitz (p4 (-d) e (-f) g) := by
    refine ⟨hm.ne_zero,?_⟩
    intro z hz
    have he : aeval (-z) (p4 d e f g) = aeval z (p4 (-d) e (-f) g) := by
      simp only [p4,map_add,map_mul,map_pow,aeval_C,aeval_X,Complex.coe_algebraMap]
      push_cast
      ring
    have ht := all_right hr.1 (hc.trans hr.2.symm) hy (-z) (he.trans hz)
    simpa using ht
  have ht := (good_hurwitz _ hm hh).pos 3 (by omega)
  rw [coeff_reverse,hd,revAt_le (by decide : 3 ≤ 4)] at ht
  simpa [p4,coeff_X,coeff_X_pow] using ht

private theorem necessary7 (a b c d e f g : ℝ) (ha : 0 < a)
    (hy : ∀ y : ℝ, aeval (Complex.I*y) (p7 a b c d e f g) ≠ 0)
    (hc : countRight (p7 a b c d e f g) = 4)
    (hB : 0 < b-c/a) (hC : 0 < c-a*(d-e/a)/(b-c/a)) :
    (c-a*(d-e/a)/(b-c/a))*(f-g/a) < (b-c/a)*g := by
  obtain ⟨s7,z6⟩ := step7 a b c d e f g ha hy
  obtain ⟨s6,z5⟩ := step6 a (b-c/a) c (d-e/a) e (f-g/a) g ha hB z6
  obtain ⟨s5,z4⟩ := step5 (b-c/a) (c-a*(d-e/a)/(b-c/a)) (d-e/a)
    (e-a*(f-g/a)/(b-c/a)) (f-g/a) g hB hC z5
  rw [s7,s6,s5] at hc
  have hh := negative4 _ _ _ _ z4 hc
  rw [div_lt_iff₀ hC, zero_mul,sub_neg,lt_div_iff₀ hC] at hh
  rwa [mul_comm]

theorem septic (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = 7)
    (hy : ∀ y : ℝ, aeval (Complex.I*y) p ≠ 0)
    (ha : 0 < p.coeff 6) (hb : 0 < p.coeff 5)
    (hc : 0 < p.coeff 4) (he : 0 < p.coeff 2) (hf : 0 < p.coeff 1) (hg : 0 < p.coeff 0)
    (h3 : 3 * p.coeff 4 ≤ p.coeff 6 * p.coeff 5)
    (h4 : 2 * p.coeff 6 * p.coeff 3 ≤ p.coeff 5 * p.coeff 4)
    (h7 : 7 * p.coeff 0 ≤ p.coeff 6 * p.coeff 1)
    (h5 : 5 * p.coeff 5 * p.coeff 0 ≤ p.coeff 4 * p.coeff 1) :
    countRight p ≠ 4 := by
  intro hcnt
  let a := p.coeff 6
  let b := p.coeff 5
  let c := p.coeff 4
  let d := p.coeff 3
  let e := p.coeff 2
  let f := p.coeff 1
  let g := p.coeff 0
  have hp : p = p7 a b c d e f g := by
    have ht := hm.coeff_natDegree
    rw [hd] at ht
    conv => lhs; rw [p.as_sum_range_C_mul_X_pow,hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,ht,p7,a,b,c,d,e,f,g]
    norm_num
    ring
  rw [hp] at hcnt hy
  let B := b-c/a
  let H := c-a*(d-e/a)/B
  have hB' : 2*b/3 ≤ B := by
    rw [show B=b-c/a by rfl,le_sub_comm,div_le_iff₀ ha]
    unfold b c
    linarith
  have hB : 0 < B := lt_of_lt_of_le (by unfold b;positivity) hB'
  have hB'' : B < b := sub_lt_self _ (div_pos hc ha)
  have hH' : c/4 < H := by
    rw [show H=c-a*(d-e/a)/B by rfl,lt_sub_comm,div_lt_iff₀ hB]
    have h₀ := mul_le_mul_of_nonneg_right hB' hc.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne']
    change 2*a*d ≤ b*c at h4
    change 0 < e at he
    linarith only [h4,he,h₀]
  have hH : 0 < H := lt_trans (by unfold c;positivity) hH'
  have hF : 6*f/7 ≤ f-g/a := by
    rw [le_sub_comm,div_le_iff₀ ha]
    unfold f g
    linarith
  have hn : H * (f-g/a) < B*g := necessary7 a b c d e f g ha hy hcnt hB hH
  have h₁ := mul_le_mul hH'.le hF (by unfold f; positivity) hH.le
  have h₂ := mul_lt_mul_of_pos_right hB'' hg
  change 5*b*g ≤ c*f at h5
  have h₃ : 0 < b*g := mul_pos hb hg
  linarith only [hn,h₁,h₂,h₃,h5]

end
end MF31.Conditional

#print axioms MF31.Conditional.septic
