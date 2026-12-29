module
public import FR09.Rescale
public import FR09.Regular
import Mathlib.Tactic

/-! Exact change of variables and the unbounded-weight case for the quartic equations. -/
@[expose] public section
noncomputable section
namespace FR09.Rescale
variable {e ε D n m K l P c : ℝ}

/-- Original residuals in the order (4) twice, then (1). The input coordinates
are (z,s,r,b,Z,S,R,B₀). The first four equations impose the unit conditions. -/
def original (L e ε D p δ : ℝ) (y : Oct) : Oct :=
  let z := y.1.1.1
  let s := y.1.1.2
  let r := y.1.2.1
  let b := y.1.2.2
  let Z := y.2.1.1
  let S := y.2.1.2
  let R := y.2.2.1
  let B := y.2.2.2
  let h := p * δ
  (((z^2+h^2*s^2+δ*(r^2+p^2*b^2)-1, z*s-(D*r*b+e*(r^2-p^2*b^2))),
    (Z^2+h^2*S^2+δ*(R^2+p^2*B^2)-1, Z*S-(D*R*B+e*(R^2-p^2*B^2)))),
   (((1-h^2)*(L*s^2+S^2)-(L+1), L*(z*r-ε*p^3*δ^2*s*b)+(Z*R-ε*p^3*δ^2*S*B)),
    (L*(z*b-ε*p*δ^2*s*r)+(Z*B-ε*p*δ^2*S*R),
      L*(r*b-ε*p*δ*z*s)+(R*B-ε*p*δ*Z*S))))

/-- Substitution (6), where u² = T, v² = n, w² = K. -/
def recover (u v w P : ℝ) (x : Oct) : Oct :=
  let z := x.1.1.1
  let F := x.1.1.2
  let W := x.1.2.1
  let c := x.1.2.2
  let a := x.2.1.1
  let d := x.2.1.2
  let b := x.2.2.1
  let f := x.2.2.2
  (((z,(u^2)^3*v^2*w^2*f), (u^3*v^3*w*a, u^5*P*w*b/v)),
   ((v^2*w^2*W,F/u^2), (v*w*c/u, u*v*P*w*d)))

set_option maxHeartbeats 2500000 in
/-- Exact Laurent identities. The third equation uses the fifth residual and
the polynomial parameter relation (5). -/
theorem residual_identities (u v w e ε D m P : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (x : Oct) :
    let T := u^2
    let n := v^2
    let K := w^2
    let l := m*P
    let L := 1/T^2
    let r := original L e ε D (n*P) (T*m/n) (recover u v w P x)
    let s := system T e ε D n m K l P x
    r.1.1.1 = s.1.1.1 ∧
    r.1.1.2 = T^3*n*K*s.2.2.2 ∧
    (1-T^2*l^2)*(r.1.2.1-K*s.1.2.2) = l^2*s.1.1.2 -
      ((1-K)*(1-T^2*l^2)-l^2*(1+T^2)) ∧
    r.1.2.2 = n*K/T*s.1.2.1 ∧
    r.2.1.1 = L*s.1.1.2 ∧
    r.2.1.2 = v^3*w/u*s.2.1.1 ∧
    r.2.2.1 = u*P*w/v*s.2.2.1 ∧
    r.2.2.2 = n*P*K*s.2.1.2 := by
  simp only [original, recover, system]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem recover_solution {u v w : ℝ} {x : Oct} (hu : u ≠ 0) (hv : v ≠ 0)
    (hden : 1-(u^2)^2*(m*P)^2 ≠ 0)
    (hpar : (1-w^2)*(1-(u^2)^2*(m*P)^2) = (m*P)^2*(1+(u^2)^2))
    (hsys : system (u^2) e ε D (v^2) m (w^2) (m*P) P x = 0) :
    original (1/(u^2)^2) e ε D (v^2*P) (u^2*m/v^2) (recover u v w P x) = 0 := by
  have h := residual_identities u v w e ε D m P hu hv x
  simp only [hsys, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, hpar, sub_self] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  exact Prod.ext (Prod.ext (Prod.ext h₁ h₂) (Prod.ext ((mul_eq_zero.mp h₃).resolve_left hden) h₄))
    (Prod.ext (Prod.ext h₅ h₆) (Prod.ext h₇ h₈))

theorem sol_of_original {L p δ : ℝ} {x : Oct}
    (hx : original L e 1 D p δ x = 0) : Reg.Sol L (p*δ) p D e δ := by
  obtain ⟨⟨⟨z,s⟩,⟨r,b⟩⟩,⟨⟨Z,S⟩,⟨R,B⟩⟩⟩ := x
  refine ⟨z,s,r,b,Z,S,R,B,?_⟩
  simp only [original, Prod.mk_eq_zero, one_mul, sub_eq_zero] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2.1.1, hx.2.1.2, hx.2.2.1, hx.2.2.2⟩


theorem sol_of_system {T : ℝ} {x : Oct} (ht : 0 < T) (hn : 0 < n) (hK : 0 ≤ K)
    (hden : 1-T^2*l^2 ≠ 0) (hl : l = m*P)
    (hpar : (1-K)*(1-T^2*l^2) = l^2*(1+T^2))
    (hsys : system T e 1 D n m K l P x = 0) :
    Reg.Sol (1/T^2) (n*P*(T*m/n)) (n*P) D e (T*m/n) := by
  subst l
  have ht' := Real.sq_sqrt ht.le
  have hn' := Real.sq_sqrt hn.le
  have hK' := Real.sq_sqrt hK
  have hy := recover_solution (u := √T) (v := √n) (w := √K)
    (m := m) (P := P) (x := x) (e := e) (ε := 1) (D := D)
    (by positivity) (by positivity)
    (by rw [ht']; exact hden) (by rw [ht',hK']; exact hpar)
    (by rw [ht',hn',hK']; exact hsys)
  rw [ht',hn'] at hy
  exact sol_of_original hy

private theorem params_bound (he : e^2 = 1) (hD : |D| ≤ 1)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hs : n+m = 1)
    (hK : 0 ≤ K) (hK' : K ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hP : 0 ≤ P) (hP' : P ≤ 2) : ‖params e 1 D n m K l P‖ ≤ 2 := by
  have he' : |e| ≤ 2 := by nlinarith [sq_abs e]
  simp only [params, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_of_nonneg hn,
    abs_of_nonneg hm, abs_of_nonneg hK, abs_of_nonneg hl, abs_of_nonneg hP, abs_one]
  exact ⟨⟨⟨he',by norm_num⟩,⟨by linarith,by linarith⟩⟩,
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,hP'⟩⟩⟩

private theorem choose_K {T : ℝ} (hl : l^2 + 2*(T^2*l^2) < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1 ∧ (1-K)*(1-T^2*l^2) = l^2*(1+T^2) := by
  have hh : 0 ≤ T^2*l^2 := by positivity
  have hd : 0 < 1-T^2*l^2 := by nlinarith
  refine ⟨1-l^2*(1+T^2)/(1-T^2*l^2), sub_nonneg.mpr ?_, sub_le_self _ (by positivity), ?_⟩
  · apply (div_le_iff₀ hd).mpr
    linarith
  · rw [sub_sub_cancel, div_mul_cancel₀ _ hd.ne']

private theorem small_weight_parameter :
    ∃ η : ℝ, 0 < η ∧ ∀ T l p D e : ℝ, 0 < T → T < η → 0 < l →
      l^2 + 2*(T^2*l^2) < 1 → 0 < p → p ≤ 1 → |D| ≤ 1 → e^2 = 1 →
      Reg.Sol (1/T^2) (T*l) p D e (T*l/p) := by
  obtain ⟨η,hη,h⟩ := uniform_small 2
  refine ⟨η,hη,?_⟩
  intro T l p D e ht ht' hl hlim hp hp' hD he
  have hl' : l ≤ 1 := by nlinarith [show 0 ≤ T^2*l^2 by positivity]
  have hd : 0 < 1-T^2*l^2 := by nlinarith [show 0 ≤ T^2*l^2 by positivity]
  obtain ⟨K,hK,hK',hpar⟩ := choose_K hlim
  let P := p+l
  let n := p/P
  let m := l/P
  have hP : 0 < P := by unfold P; positivity
  have hn : 0 < n := by unfold n; positivity
  have hm : 0 < m := by unfold m; positivity
  have hnm : n+m = 1 := by
    unfold n m
    rw [← add_div]
    exact div_self hP.ne'
  have hnp : n*P = p := div_mul_cancel₀ _ hP.ne'
  have hlm : l = m*P := (div_mul_cancel₀ _ hP.ne').symm
  have hb := params_bound he hD hn.le hm.le hnm hK hK' hl.le hl' hP.le
    (by unfold P; linarith)
  obtain ⟨x,hx⟩ := h T e 1 D n m K l P (by rwa [abs_of_pos ht]) hb he hm.le
    hK hnm hlm hpar
  have hsol := sol_of_system ht hn hK hd.ne' hlm hpar hx
  have hδ : T*m/n = T*l/p := by unfold m n; field_simp
  rw [hnp,hδ,mul_div_cancel₀ _ hp.ne'] at hsol
  exact hsol

end FR09.Rescale

namespace FR09.Reg

/-- The regularized system admits solutions for all sufficiently large weights.
The bound is independent of the remaining parameters on the stated domain. -/
theorem large : ∃ C : ℝ, ∀ L h p D e δ : ℝ, C ≤ L → 0 < h → (L+2)*h^2 < 1 →
    0 < p → p ≤ 1 → |D| ≤ 1 → e^2 = 1 → h=p*δ → Sol L h p D e δ := by
  obtain ⟨η,hη,hsol⟩ := Rescale.small_weight_parameter
  refine ⟨1+1/η^2,?_⟩
  intro L h p D e δ hL hh hlim hp hp' hD he hδ
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  let T := √(1/L)
  have ht : 0 < T := by unfold T; positivity
  have ht2 : T^2 = 1/L := Real.sq_sqrt (by positivity)
  have hsmall : T < η := by
    have h1 : 1 < L*η^2 := (div_lt_iff₀ (by positivity : 0 < η^2)).mp (by linarith)
    have h2 : 1/L < η^2 := (div_lt_iff₀ hL').mpr (by linarith)
    nlinarith
  let l := h/T
  have hl : 0 < l := by unfold l; positivity
  have htl : T*l = h := mul_div_cancel₀ _ ht.ne'
  have hl2 : l^2 = L*h^2 := by
    unfold l
    rw [div_pow, ht2]
    field_simp
  have hlim' : l^2 + 2*(T^2*l^2) < 1 := by
    rw [← mul_pow,htl,hl2]
    linarith
  have hs := hsol T l p D e ht hsmall hl hlim' hp hp' hD he
  rw [ht2, one_div_one_div, htl, show h/p = δ by rw [hδ,mul_div_cancel_left₀ _ hp.ne']] at hs
  exact hs

end FR09.Reg
