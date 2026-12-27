module
public import RA18.Derivative
@[expose] public section
/-! A sharper derivative transfer at rank four, using an additional
inequality for the terms of index at least two. -/
open Polynomial Finset
noncomputable section
namespace RA18.Volume
set_option maxHeartbeats 600000

private lemma pad_roots (m : Multiset ℝ) (hm : m.card ≤ 3)
    (h : ∀ u ∈ m, 0 ≤ u) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ x : ℝ,
      (m.map fun u => 1 + x * u).prod = (1 + x*a) * (1 + x*b) * (1 + x*c) := by
  let m' := m + Multiset.replicate (3-m.card) (0:ℝ)
  have hcard : m'.card = 3 := by
    rw [show m' = _ from rfl,Multiset.card_add,Multiset.card_replicate]
    omega
  have hn : ∀ u ∈ m', 0 ≤ u := by
    intro u hu
    rcases Multiset.mem_add.mp hu with h1|h1
    · exact h u h1
    · exact (Multiset.eq_of_mem_replicate h1).symm.le
  obtain ⟨a,b,c,habc⟩ := Multiset.card_eq_three.mp hcard
  rw [habc] at hn
  refine ⟨a,b,c,hn _ (by simp),hn _ (by simp),hn _ (by simp),fun x => ?_⟩
  have hh := congrArg (fun s : Multiset ℝ => (s.map fun u => 1 + x * u).prod) habc
  simpa [m',mul_assoc] using hh

private lemma cubic_factor (q : ℝ[X]) (hq : q.Splits) (hd : q.natDegree ≤ 3)
    (s t : ℝ) (ht : 0 < t) (hn : ∀ x : ℝ, x ≤ t*s → q.eval x ≠ 0) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ x : ℝ,
      q.eval (t*x) = q.eval (t*s) * ((1+(s-x)*a)*(1+(s-x)*b)*(1+(s-x)*c)) := by
  have hlt (u : ℝ) (hu : u ∈ q.roots) : t*s < u :=
    lt_of_not_ge fun e => hn u e (isRoot_of_mem_roots hu)
  let m := q.roots.map (fun u => t/(u-t*s))
  have hm : m.card ≤ 3 := by
    simpa only [m,Multiset.card_map] using (card_roots' q).trans hd
  have hp (u : ℝ) (hu : u ∈ m) : 0 ≤ u := by
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hu
    exact (div_pos ht (sub_pos.mpr (hlt z hz))).le
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := pad_roots m hm hp
  refine ⟨a,b,c,ha,hb,hc,fun x => ?_⟩
  rw [← he, hq.eval_eq_prod_roots, hq.eval_eq_prod_roots,mul_assoc]
  congr 1
  unfold m
  rw [Multiset.map_map, ← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have hz' := (sub_pos.mpr (hlt z hz)).ne'
  simp only [Function.comp_apply]
  field_simp
  ring


private lemma cubic_inequalities {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b+b*c+c*a ≤ (a+b+c)^2/3 ∧ a*b*c ≤ (a+b+c)^3/27 := by
  constructor
  · linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  · linarith only [mul_nonneg (sq_nonneg (a+b-2*c))
      (show 0 ≤ 4*(a+b)+c by positivity), mul_nonneg hc (sq_nonneg (a-b))]

private lemma match_four (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ)
    (h : ∀ x : ℝ, a0 - x*a1 + x^2*a2 - x^3*a3 + x^4*a4 =
      b0 - x*b1 + x^2*b2 - x^3*b3 + x^4*b4) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  split_ands <;> linarith only [h 0,h 1,h (-1),h 2,h (-2)]

private def test4 (M : ℕ → ℝ) (u : ℝ) :=
  ∑ j ∈ range (4+1), (j : ℝ) * (-u)^(4-j) * M j

private lemma test_expansion (M : ℕ → ℝ) (t x : ℝ) :
    test4 M (t*x) = 4*M 4 - 3*x*(t*M 3) + 2*x^2*(t^2*M 2) - x^3*(t^3*M 1) := by
  norm_num [test4,sum_range_succ]
  ring

private def testModel (d B D E x : ℝ) : ℝ :=
  let s := (7/8 : ℝ)
  let u := 1+s*B+s^2*D+s^3*E
  let v := B+2*s*D+3*s^2*E
  let w := D+3*s*E
  4*(d*u) - 3*x*(u+d*v) + 2*x^2*(v+d*w) - x^3*(w+d*E)

private lemma test_model (M : ℕ → ℝ) (t d z a b c : ℝ)
    (h : ∀ x : ℝ, (coeffPoly 4 M).eval (t*x) =
      z*(d-x)*((1+(7/8-x)*a)*(1+(7/8-x)*b)*(1+(7/8-x)*c))) :
    (∀ x : ℝ, test4 M (t*x) = z*testModel d (a+b+c) (a*b+b*c+c*a) (a*b*c) x) ∧
    t^3*M 1 = z*(a*b+b*c+c*a+3*(7/8)*(a*b*c)+d*(a*b*c)) := by
  let B := a+b+c
  let D := a*b+b*c+c*a
  let E := a*b*c
  let s := (7/8 : ℝ)
  let u := 1+s*B+s^2*D+s^3*E
  let v := B+2*s*D+3*s^2*E
  let w := D+3*s*E
  have hid (x : ℝ) :
      M 4 - x*(t*M 3) + x^2*(t^2*M 2) - x^3*(t^3*M 1) + x^4*(t^4*M 0) =
      z*(d*u) - x*(z*(u+d*v)) + x^2*(z*(v+d*w)) - x^3*(z*(w+d*E)) + x^4*(z*E) := by
    have h' := h x
    norm_num [coeff_eval,sum_range_succ] at h'
    unfold u v w s B D E
    linarith only [h']
  obtain ⟨h0,h1,h2,h3⟩ := match_four _ _ _ _ _ _ _ _ _ _ hid
  refine ⟨fun x => ?_,h3⟩
  rw [test_expansion,h0,h1,h2,h3]
  change _ = z*(4*(d*u) - 3*x*(u+d*v) + 2*x^2*(v+d*w) - x^3*(w+d*E))
  ring


private lemma scalar_four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d ≤ 11/16)
    (hs : 0 < testModel d (a+b+c) (a*b+b*c+c*a) (a*b*c) (7/8)) :
    testModel d (a+b+c) (a*b+b*c+c*a) (a*b*c) (4*d/3) +
      (3/4)*(4*d/3)^3*(a*b+b*c+c*a+3*(7/8)*(a*b*c)+d*(a*b*c)) ≤ 0 := by
  let B := a+b+c
  let D := a*b+b*c+c*a
  let E := a*b*c
  have hb0 : 0 ≤ B := by unfold B; positivity
  have hd0 : 0 ≤ D := by unfold D; positivity
  have he0 : 0 ≤ E := by unfold E; positivity
  change 0 < testModel d B D E _ at hs
  have he : testModel d B D E (7/8) = 4*d - 3*(7/8) - 7/8*(7/8-d)*B := by
    unfold testModel
    ring
  rw [he] at hs
  have hb1 : B ≤ 4/5 := by
    linarith only [hs,hd,mul_nonneg (sub_nonneg.mpr hd) hb0]
  have hs1 : B^2 ≤ (4/5)*B := by
    linarith only [mul_le_mul_of_nonneg_right hb1 hb0]
  have hs2 : B^3 ≤ (16/25)*B := by
    linarith only [hs1,mul_le_mul_of_nonneg_right hb1 (sq_nonneg B)]
  have hD : D ≤ 4/15*B := by
    have h : D ≤ B^2/3 := (cubic_inequalities ha hb hc).1
    linarith only [h,hs1]
  have hE : E ≤ 16/675*B := by
    have h : E ≤ B^3/27 := (cubic_inequalities ha hb hc).2
    linarith only [h,hs2]
  let x := 4*d/3
  have hx : x ≤ 11/12 := by unfold x; linarith
  have hineq : -B + (5*x-2*(7/8))*D +
      (15*x*(7/8)-3*(7/8)^2-d*x)*E ≤ 0 := by
    have hdx : 0 ≤ d*x := by unfold x; linarith only [sq_nonneg d]
    linarith only [hb0,hD,hE,mul_le_mul_of_nonneg_right hx hd0,
      mul_le_mul_of_nonneg_right hx he0,mul_nonneg hdx he0]
  change testModel d B D E x + 3/4*x^3*(D+3*(7/8)*E+d*E) ≤ 0
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x^2/4 by positivity) hineq)
  unfold testModel x
  exact le_of_eq (by ring)

private lemma coeff_degree (r : ℕ) (M : ℕ → ℝ) : (coeffPoly r M).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  simp

private lemma coeff_split (r : ℕ) (M : ℕ → ℝ)
    (hreal : ∀ z : ℂ, z.im ≠ 0 →
      (∑ j ∈ range (r+1), (-z)^(r-j) * (M j : ℂ)) ≠ 0) :
    (coeffPoly r M).Splits := by
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have hrz : ((coeffPoly r M).map Complex.ofRealHom).eval z = 0 := isRoot_of_mem_roots hz
  rw [coeff_map] at hrz
  have hi : z.im = 0 := by_contra fun hz' => hreal z hz' hrz
  exact ⟨z.re,Complex.ext rfl hi.symm⟩


theorem four_transfer (M : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (hreal : ∀ z : ℂ, z.im ≠ 0 →
      (∑ j ∈ range (4+1), (-z)^(4-j) * (M j : ℂ)) ≠ 0)
    (hp : ∀ x : ℝ, x ≤ 0 → 0 < ∑ j ∈ range (4+1), (-x)^(4-j) * M j)
    (hd : ∀ x : ℝ, 0 ≤ x → x ≤ 7/(8*b) →
      0 < ∑ j ∈ range (4+1), (j : ℝ)*(-x)^(4-j)*M j)
    (hr : ∀ x : ℝ, 0 ≤ x → x ≤ 11/(12*b) →
      0 < (∑ j ∈ range (4+1), (j : ℝ)*(-x)^(4-j)*M j) + (3/4)*x^3*M 1) :
    ∀ x : ℝ, x ≤ 11/(16*b) → 0 < ∑ j ∈ range (4+1), (-x)^(4-j)*M j := by
  intro x hx
  rcases le_or_gt x 0 with hx0|hx0
  · exact hp x hx0
  by_contra! h
  let t := b⁻¹
  have ht : 0 < t := inv_pos.mpr hb
  rw [show 11/(16*b) = t*(11/16) by unfold t; ring] at hx
  have xs : x < t*(7/8) := hx.trans_lt (mul_lt_mul_of_pos_left (by norm_num) ht)
  rw [show 7/(8*b) = t*(7/8) by unfold t; ring] at hd
  rw [show 11/(12*b) = t*(11/12) by unfold t; ring] at hr
  have hp' (z : ℝ) (hz : z ≤ 0) : 0 < (coeffPoly 4 M).eval z := (coeff_eval _ _ _).symm ▸ hp z hz
  have hd' (z : ℝ) (hz : 0 ≤ z) (hs : z ≤ t*(7/8)) :
      0 < (↑(4:ℕ) : ℝ)*(coeffPoly 4 M).eval z - z*(coeffPoly 4 M).derivative.eval z := by
    rw [coeff_diff]
    exact hd z hz hs
  rw [← coeff_eval] at h
  obtain ⟨α,q,hα,hαx,he,hq,hn,hz⟩ :=
    early_root 4 (by norm_num) _ _ (coeff_split 4 M hreal) hp' hd' x hx0 xs h
  have hdeg : q.natDegree ≤ 3 := by
    have h0 : q ≠ 0 := by intro e; simp [e] at hn
    have h4 := coeff_degree 4 M
    rw [he,natDegree_mul (X_sub_C_ne_zero _) h0,natDegree_X_sub_C] at h4
    omega
  obtain ⟨a₁,a₂,a₃,h₁,h₂,h₃,hf⟩ := cubic_factor q hq hdeg (7/8) t ht hz
  let d := α/t
  have hd0 : 0 < d := div_pos hα ht
  have hd1 : d ≤ 11/16 := by
    rw [show d = α/t from rfl,div_le_iff₀ ht,mul_comm]
    exact hαx.trans hx
  let z := -(q.eval (t*(7/8))) * t
  have hpz : 0 < z := mul_pos (neg_pos.mpr hn) ht
  have htd : d * t = α := div_mul_cancel₀ _ ht.ne'
  have hf' (y : ℝ) : (coeffPoly 4 M).eval (t*y) =
      z*(d-y)*((1+(7/8-y)*a₁)*(1+(7/8-y)*a₂)*(1+(7/8-y)*a₃)) := by
    rw [he,eval_mul,eval_sub,eval_X,eval_C,hf]
    unfold z
    rw [← htd]
    ring
  obtain ⟨htest,h1⟩ := test_model M t d z a₁ a₂ a₃ hf'
  have hpos : 0 < test4 M (t*(7/8)) := hd _ (by positivity) le_rfl
  rw [htest] at hpos
  have hbad := scalar_four a₁ a₂ a₃ d h₁ h₂ h₃ hd1 (pos_of_mul_pos_right hpos hpz.le)
  have hout : 0 < test4 M (t*(4*d/3)) + (3/4)*(t*(4*d/3))^3*M 1 :=
    hr _ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) ht.le)
  rw [htest, show (3/4)*(t*(4*d/3))^3*M 1 = (3/4)*(4*d/3)^3*(t^3*M 1) by ring,h1] at hout
  linarith only [hout,mul_nonpos_of_nonneg_of_nonpos hpz.le hbad]

#print axioms four_transfer
end RA18.Volume
