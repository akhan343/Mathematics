module
public import FR09.Regular
public import FR09.Radius
import Mathlib.Tactic

/-!
Uniform solvability for bounded weights. We use all eight real equations.
Writing h for pδ in the three cross terms keeps the parameter dependence
polynomial even on the boundary h = 0.
-/
@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff

namespace FR09.Reg
namespace Bounded

abbrev Pair := ℝ × ℝ
abbrev Four := Pair × Pair
abbrev Oct := Four × Four
abbrev Params := ℝ × Four
abbrev Param := ℝ × Params

def pack (L p D e δ : ℝ) : Params := (L, ((p,D),(e,δ)))

def vec (z s r b Z S R B : ℝ) : Oct := (((z,s),(r,b)),((Z,S),(R,B)))

def system (L h p D e δ : ℝ) (x : Oct) : Oct :=
  let z := x.1.1.1
  let s := x.1.1.2
  let r := x.1.2.1
  let b := x.1.2.2
  let Z := x.2.1.1
  let S := x.2.1.2
  let R := x.2.2.1
  let B := x.2.2.2
  (((z^2 + h^2*s^2 + δ*(r^2+p^2*b^2) - 1, z*s - (D*r*b + e*(r^2-p^2*b^2))),
    (Z^2 + h^2*S^2 + δ*(R^2+p^2*B^2) - 1, Z*S - (D*R*B + e*(R^2-p^2*B^2)))),
   (((1-h^2)*(L*s^2+S^2) - (L+1), L*(z*r-p*h^2*s*b)+(Z*R-p*h^2*S*B)),
    (L*(z*b-h*δ*s*r)+(Z*B-h*δ*S*R), L*(r*b-h*z*s)+(R*B-h*Z*S))))

def equations (v : Param × Oct) : Oct :=
  let u := v.1.2
  system u.1 v.1.1 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2 v.2

variable {L h p D e δ z s r Z S R : ℝ}

theorem solves (hh : h = p*δ) {x : Oct}
    (hx : equations ((h,pack L p D e δ),x) = 0) : Sol L h p D e δ := by
  obtain ⟨⟨⟨z,s⟩,⟨r,b⟩⟩,⟨⟨Z,S⟩,⟨R,B⟩⟩⟩ := x
  have h₁ : p*h^2 = p^3*δ^2 := by rw [hh]; ring
  have h₂ : h*δ = p*δ^2 := by rw [hh]; ring
  simp [equations, system, pack, sub_eq_zero, h₁, h₂] at hx
  refine ⟨z,s,r,b,Z,S,R,B,?_⟩
  unfold good one
  rw [← hh]
  exact ⟨hx.1.1, hx.1.2, hx.2.1.1, hx.2.1.2, hx.2.2⟩

set_option maxHeartbeats 2200000 in
theorem smooth (v : Param × Oct) : ContDiffAt ℝ ∞ equations v := by
  unfold equations system
  fun_prop

private theorem left {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V × V} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (f t).1) 0 0 :=
  (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt 0 h

private theorem right {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V × V} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (f t).2) 0 0 :=
  (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt 0 h

private theorem line (r x : ℝ) :
    HasDerivAt (fun t : ℝ => r+t*x) x 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add r)

/-- The two derivatives after eliminating z and s. -/
private theorem row_formula {u v w : ℝ}
    (he : e^2 = 1) (hz : z^2+δ*r^2 = 1) (hs : z*s = e*r^2)
    (hu : z*u + δ*r*w = 0) (hv : u*s+z*v = 2*e*r*w) :
    z^4*(s*v) = r^3*(1+z^2)*w ∧ z*(u*r+z*w) = (2*z^2-1)*w := by
  have h : z^3*v = e*r*(1+z^2)*w := by
    linear_combination z^2*hv - z*u*hs - e*r^2*hu + e*r*w*hz
  constructor
  · linear_combination z*s*h + e*r*(1+z^2)*w*hs + r^3*(1+z^2)*w*he
  · linear_combination r*hu - w*hz

private theorem regular_kernel {u v w b U V W B : ℝ} (hL : 3 ≤ L)
    (hz : 0 < z) (hZ : 0 < Z) (hr : 0 < r) (hR : R < 0)
    (he : e^2 = 1) (hzr : z^2+δ*r^2 = 1) (hZR : Z^2+δ*R^2 = 1)
    (hs : z*s = e*r^2) (hS : Z*S = e*R^2)
    (hdet : 0 < r^3*(1+z^2)*Z^3*(2*Z^2-1) - R^3*(1+Z^2)*z^3*(2*z^2-1))
    (h₁ : z*u + δ*r*w = 0) (h₂ : u*s+z*v = D*r*b + 2*e*r*w)
    (h₃ : Z*U + δ*R*W = 0) (h₄ : U*S+Z*V = D*R*B + 2*e*R*W)
    (h₅ : L*(s*v) + S*V = 0) (h₆ : L*(u*r+z*w) + (U*R+Z*W) = 0)
    (h₇ : L*(z*b)+Z*B = 0) (h₈ : L*(r*b)+R*B = 0) :
    vec u v w b U V W B = 0 := by
  have hl : 0 < L := by linarith
  have hb : b = 0 := by
    have hd : 0 < Z*r-z*R := sub_pos.mpr
      ((mul_neg_of_pos_of_neg hz hR).trans (mul_pos hZ hr))
    apply (mul_eq_zero.mp (show L*(Z*r-z*R)*b = 0 by linear_combination Z*h₈ - R*h₇)).resolve_left
    positivity
  subst b
  simp [hZ.ne'] at h₇
  subst B
  simp only [mul_zero, zero_add] at h₂ h₄
  obtain ⟨ha,hc⟩ := row_formula he hzr hs h₁ h₂
  obtain ⟨hA,hC⟩ := row_formula he hZR hS h₃ h₄
  have hf : L*Z^4*(r^3*(1+z^2))*w + z^4*(R^3*(1+Z^2))*W = 0 := by
    linear_combination z^4*Z^4*h₅ - L*Z^4*ha - z^4*hA
  have hg : L*Z*(2*z^2-1)*w + z*(2*Z^2-1)*W = 0 := by
    linear_combination z*Z*h₆ - L*Z*hc - z*hC
  let Δ := r^3*(1+z^2)*Z^3*(2*Z^2-1) - R^3*(1+Z^2)*z^3*(2*z^2-1)
  have hΔ : 0 < Δ := hdet
  have hw : L*Z*Δ*w = 0 := by
    unfold Δ
    linear_combination (2*Z^2-1)*hf - R^3*(1+Z^2)*z^3*hg
  have hW : z*Δ*W = 0 := by
    unfold Δ
    linear_combination r^3*(1+z^2)*Z^3*hg - (2*z^2-1)*hf
  have hw0 := (mul_eq_zero.mp hw).resolve_left (by positivity)
  have hW0 := (mul_eq_zero.mp hW).resolve_left (by positivity)
  subst w W
  simp [hz.ne',hZ.ne'] at h₁ h₃
  subst u U
  simp [hz.ne',hZ.ne'] at h₂ h₄
  subst v V
  rfl

set_option maxHeartbeats 1800000 in
private theorem zero_kernel_aux (hL : 3 ≤ L)
    (hz : 0 < z) (hZ : 0 < Z) (hr : 0 < r) (hR : R < 0)
    (he : e^2 = 1) (hzr : z^2+δ*r^2 = 1) (hZR : Z^2+δ*R^2 = 1)
    (hs : z*s = e*r^2) (hS : Z*S = e*R^2)
    (hdet : 0 < r^3*(1+z^2)*Z^3*(2*Z^2-1) - R^3*(1+Z^2)*z^3*(2*z^2-1))
    (x : Oct)
    (h : HasDerivAt (fun t : ℝ => equations ((0,pack L p D e δ),
      vec z s r 0 Z S R 0 + t • x)) 0 0) : x = 0 := by
  obtain ⟨⟨⟨u,v⟩,⟨w,b⟩⟩,⟨⟨U,V⟩,⟨W,B⟩⟩⟩ := x
  have lu := line z u
  have lv := line s v
  have lw := line r w
  have lb := (hasDerivAt_id' (0 : ℝ)).mul_const b
  have lU := line Z U
  have lV := line S V
  have lW := line R W
  have lB := (hasDerivAt_id' (0 : ℝ)).mul_const B
  simp [equations, system, pack, vec] at h
  have h₁ := (((lu.fun_pow 2).fun_add (((lw.fun_pow 2).fun_add
    ((lb.fun_pow 2).const_mul (p^2))).const_mul δ)).sub_const 1).unique
    (left (left (left h)))
  have h₂ := ((lu.fun_mul lv).fun_sub (((lw.const_mul D).fun_mul lb).fun_add
    (((lw.fun_pow 2).fun_sub ((lb.fun_pow 2).const_mul (p^2))).const_mul e))).unique
    (right (left (left h)))
  have h₃ := (((lU.fun_pow 2).fun_add (((lW.fun_pow 2).fun_add
    ((lB.fun_pow 2).const_mul (p^2))).const_mul δ)).sub_const 1).unique
    (left (right (left h)))
  have h₄ := ((lU.fun_mul lV).fun_sub (((lW.const_mul D).fun_mul lB).fun_add
    (((lW.fun_pow 2).fun_sub ((lB.fun_pow 2).const_mul (p^2))).const_mul e))).unique
    (right (right (left h)))
  have h₅ := ((((lv.fun_pow 2).const_mul L).fun_add (lV.fun_pow 2)).sub_const (L+1)).unique
    (left (left (right h)))
  have h₆ := (((lu.fun_mul lw).const_mul L).fun_add (lU.fun_mul lW)).unique
    (right (left (right h)))
  have h₇ := (((lu.fun_mul lb).const_mul L).fun_add (lU.fun_mul lB)).unique
    (left (right (right h)))
  have h₈ := (((lw.fun_mul lb).const_mul L).fun_add (lW.fun_mul lB)).unique
    (right (right (right h)))
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact regular_kernel hL hz hZ hr hR he hzr hZR hs hS hdet
    (D := D) (u := u) (v := v) (w := w) (b := b) (U := U) (V := V) (W := W) (B := B)
    (by linear_combination h₁/2) (by linear_combination h₂)
    (by linear_combination h₃/2) (by linear_combination h₄)
    (by linear_combination h₅/2) h₆ h₇ h₈

def jac (u : Param) (x : Oct) : Oct →L[ℝ] Oct :=
  fderiv ℝ equations (u,x) ∘L ContinuousLinearMap.inr ℝ Param Oct

theorem jacobian (p D : ℝ) (hL : 3 ≤ L)
    (hz : 0 < z) (hZ : 0 < Z) (hr : 0 < r) (hR : R < 0)
    (he : e^2 = 1) (hzr : z^2+δ*r^2 = 1) (hZR : Z^2+δ*R^2 = 1)
    (hs : z*s = e*r^2) (hS : Z*S = e*R^2)
    (hdet : 0 < r^3*(1+z^2)*Z^3*(2*Z^2-1) - R^3*(1+Z^2)*z^3*(2*z^2-1)) :
    (jac (0,pack L p D e δ) (vec z s r 0 Z S R 0)).IsInvertible := by
  let u : Param := (0,pack L p D e δ)
  let y := vec z s r 0 Z S R 0
  have hinj : Function.Injective (jac u y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hd := ((smooth (u,y)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (u, y + t • x) : ℝ → Param × Oct)
        (0,x) 0 := by
      apply HasDerivAt.prodMk (hasDerivAt_const _ _)
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add y)
    have h := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
    change fderiv ℝ equations (u,y) (0,x) = 0 at hx
    rw [hx] at h
    exact zero_kernel_aux hL hz hZ hr hR he hzr hZR hs hS hdet x h
  have hsurj : Function.Surjective (jac u y) :=
    (LinearMap.injective_iff_surjective (f := (jac u y).toLinearMap)).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (jac u y) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj),rfl⟩

def admissible (u : Params) : Prop :=
  3 ≤ u.1 ∧ 0 ≤ u.2.2.2 ∧ u.2.2.1^2 = 1

theorem closed_parameters : IsClosed {u | admissible u} := by
  simp only [admissible, Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals first | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop

/-- Local implicit function at each admissible point of the h = 0 slice. -/
theorem local_solution (u : Params) (ha : admissible u) :
    ∃ x : Param → Oct, ContDiffAt ℝ ∞ x (0,u) ∧
      ∀ᶠ v in 𝓝 ((0,u) : Param), equations (v,x v) = 0 := by
  obtain ⟨L,⟨p,D⟩,⟨e,δ⟩⟩ := u
  simp only [admissible] at ha
  obtain ⟨hL,hd,he⟩ := ha
  obtain ⟨z,r,Z,R,hz,hZ,hr,hR,hzr,hZR,hcross,hsq,hdet⟩ := regular_radius hL hd
  let s := e*(r^2/z)
  let S := e*(R^2/Z)
  have hs : z*s = e*r^2 := by unfold s; field_simp
  have hS : Z*S = e*R^2 := by unfold S; field_simp
  have hsum : L*s^2+S^2 = L+1 := by
    simpa only [s,S,mul_pow,he,one_mul] using hsq
  have hzero : equations ((0,pack L p D e δ),vec z s r 0 Z S R 0) = 0 := by
    simp [equations, system, pack, vec, hzr, hZR, hs, hS, hsum, ← mul_assoc L z r, hcross]
  have hi := jacobian p D hL hz hZ hr hR he hzr hZR hs hS hdet
  have h := smooth ((0,pack L p D e δ),vec z s r 0 Z S R 0)
  let x := h.implicitFunction (by simp) hi
  refine ⟨x,h.contDiffAt_implicitFunction (by simp) hi,?_⟩
  filter_upwards [h.eventually_apply_implicitFunction (by simp) hi] with q hq
  exact hq.trans hzero

theorem uniform_eventual (C : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u ∈ Metric.closedBall (0 : Params) C ∩ {u | admissible u},
      ∃ x : Oct, equations ((h,u),x) = 0 := by
  have hc := (isCompact_closedBall (0 : Params) C).inter_right closed_parameters
  apply hc.eventually_forall_of_forall_eventually
  intro u hu
  obtain ⟨x,_,hx⟩ := local_solution u hu.2
  filter_upwards [hx] with v hv
  exact ⟨x v,hv⟩

end Bounded

open Bounded in
/-- Uniform solution of the regularized quartic equations for each bounded
range of weights. No lower bound on p is needed beyond positivity. -/
theorem bounded (C : ℝ) : ∃ a : ℝ, 0 < a ∧ ∀ L h p D e δ : ℝ,
    3 ≤ L → L ≤ C → 0 < h → h < a → 0 < p → p ≤ 1 → |D| ≤ 1 →
    e^2 = 1 → h = p*δ → δ ≤ 2 → Sol L h p D e δ := by
  obtain ⟨a,ha,H⟩ := Metric.eventually_nhds_iff.mp (uniform_eventual C)
  refine ⟨a,ha,?_⟩
  intro L h p D e δ hL hC hh hl hp hp1 hD he hpd hd
  have hd0 : 0 < δ := pos_of_mul_pos_right (hpd ▸ hh) hp.le
  have he1 : |e| = 1 := by
    have h : |e|^2 = 1 := by rwa [sq_abs]
    nlinarith [abs_nonneg e]
  have hm : pack L p D e δ ∈ Metric.closedBall (0 : Params) C := by
    simp only [Metric.mem_closedBall, dist_zero_right, pack, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, abs_of_pos (show 0 < L by linarith), abs_of_pos hp, he1, abs_of_pos hd0]
    exact ⟨hC,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨x,hx⟩ := H (y := h) (by simpa [abs_of_pos hh] using hl)
    (pack L p D e δ) ⟨hm,hL,hd0.le,he⟩
  exact solves hpd hx

end FR09.Reg
