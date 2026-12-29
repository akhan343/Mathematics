module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The eight rescaled quartic equations

This module gives a uniform local existence theorem for the polynomial system
in equation (7) of `computation/degenerate.md`. The number-theoretic source of
the parameters and the transformation back to the matrix equations are separate.
-/
@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff

namespace FR09.Rescale

abbrev Pair := ℝ × ℝ
abbrev Four := Pair × Pair
abbrev Oct := Four × Four
abbrev Param := ℝ × Oct

/-- Parameters are packed in the order (e, ε, D, n, m, K, λ, P). -/
def params (e ε D n m K l P : ℝ) : Oct := (((e, ε), (D, n)), ((m, K), (l, P)))

/-- The input is ordered (z, F, W, c, a, d, b′, f).
The output rows are (1, 5, 4, 3, 6, 8, 7, 2) from equation (7). -/
def system (T e ε D n m K l P : ℝ) (x : Oct) : Oct :=
  let z := x.1.1.1
  let F := x.1.1.2
  let W := x.1.2.1
  let c := x.1.2.2
  let a := x.2.1.1
  let d := x.2.1.2
  let b := x.2.2.1
  let f := x.2.2.2
  (((z^2 + T^8*l^2*n^2*K^2*f^2 + T^4*m*K*(n^2*a^2+T^2*P^4*b^2) - 1,
    (1-T^2*l^2)*(T^6*n^2*K^2*f^2+F^2) - (1+T^2)),
    (W*F - (D*T*P*c*d+e*(c^2-T^2*P^4*n^2*d^2)),
     n^2*K*W^2-l^2*T^6*n^2*K*f^2+m*(c^2+T^2*P^4*n^2*d^2)-1)),
   ((z*a+K*W*c - ε*P^2*l^2*(T^6*K*f*b+T^2*F*d),
     T^2*a*b+c*d - ε*m*(T^2*z*f+W*F)),
    (z*b+n^2*K*W*d - ε*m^2*(T^4*n^2*K*f*a+F*c),
     z*f - (D*T*P*a*b+e*(n^2*a^2-T^2*P^4*b^2)))))

def equations (v : Param × Oct) : Oct :=
  let p := v.1.2
  system v.1.1 p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 v.2

def base (e ε n m K c : ℝ) : Oct :=
  let W := c^2
  let a := -(K*W*c)
  let d := ε*m*e*c
  let b := ε*m^2*(e*c)-n^2*K*W*d
  let f := e*(n^2*a^2)
  (((1,e),(W,c)),((a,d),(b,f)))

variable {e ε D n m K l P c : ℝ}

theorem positive_root (hm : 0 ≤ m) (hK : 0 ≤ K) (hn : n+m = 1)
    (hl : l = m*P) (hKl : 1-K = l^2) :
    ∃ c : ℝ, 0 < c ∧ n^2*K*c^4 + m*c^2 = 1 := by
  have h : 0 < m^2+4*n^2*K := by
    rcases hm.eq_or_lt with h|h
    · rw [← h] at hn hl ⊢
      simp at hn hl
      simp [hl] at hKl
      rw [hn]
      linarith
    · positivity
  let w := √(m^2+4*n^2*K)
  have hw : 0 < w := Real.sqrt_pos.mpr h
  have hw2 : w^2 = m^2+4*n^2*K := Real.sq_sqrt h.le
  refine ⟨√(2/(m+w)), by positivity, ?_⟩
  rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

theorem base_zero (he : e^2 = 1) (hc : n^2*K*c^4 + m*c^2 = 1) :
    equations ((0,params e ε D n m K l P),base e ε n m K c) = 0 := by
  simp [equations, params, system, base, he, ← pow_mul, hc]
  ring_nf
  grind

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

set_option maxHeartbeats 1500000 in
private theorem zero_kernel_aux {a b d f : ℝ} (he : e^2 = 1) (hc : 0 < c)
    (hroot : n^2*K*c^4 + m*c^2 = 1) (hK : 0 ≤ K)
    (x : Oct)
    (h : HasDerivAt (fun t : ℝ => equations ((0,params e ε D n m K l P),
      (((1,e),(c^2,c)),((a,d),(b,f))) + t • x)) 0 0) : x = 0 := by
  obtain ⟨⟨⟨z',F'⟩,⟨W',c'⟩⟩,⟨⟨a',d'⟩,⟨b',f'⟩⟩⟩ := x
  have hz := line 1 z'
  have hF := line e F'
  have hW := line (c^2) W'
  have hc' := line c c'
  have ha := line a a'
  have hd := line d d'
  have hb := line b b'
  have hf := line f f'
  simp [equations, system, params] at h
  have h₁ := ((hz.fun_pow 2).sub_const 1).unique (left (left (left h)))
  have h₂ := ((hF.fun_pow 2).sub_const 1).unique (right (left (left h)))
  have h₃ := ((hW.fun_mul hF).fun_sub ((hc'.fun_pow 2).const_mul e)).unique
    (left (right (left h)))
  have h₄ := ((((hW.fun_pow 2).const_mul (n^2*K)).fun_add
    ((hc'.fun_pow 2).const_mul m)).sub_const 1).unique (right (right (left h)))
  have h₅ := ((hz.fun_mul ha).fun_add ((hW.const_mul K).fun_mul hc')).unique
    (left (left (right h)))
  have h₆ := ((hc'.fun_mul hd).fun_sub ((hW.fun_mul hF).const_mul (ε*m))).unique
    (right (left (right h)))
  have h₇ := (((hz.fun_mul hb).fun_add ((hW.const_mul (n^2*K)).fun_mul hd)).fun_sub
    ((hF.fun_mul hc').const_mul (ε*m^2))).unique (left (right (right h)))
  have h₈ := ((hz.fun_mul hf).fun_sub (((ha.fun_pow 2).const_mul (n^2)).const_mul e)).unique
    (right (right (right h)))
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  subst z'
  have hen : e ≠ 0 := by rintro rfl; norm_num at he
  have hF0 : F' = 0 := by grind
  subst F'
  have hw : W' = 2*c*c' := by
    apply mul_left_cancel₀ hen
    linear_combination h₃
  have hdet : 0 < 2*n^2*K*c^2 + m := by
    apply pos_of_mul_pos_left _ (sq_nonneg c)
    have hnn : 0 ≤ n^2*K*c^4 := by positivity
    nlinarith
  have hc0 : c' = 0 := by
    have hcc : 2*c*(2*n^2*K*c^2+m)*c' = 0 := by
      linear_combination h₄ - 2*n^2*K*c^2 * hw
    exact (mul_eq_zero.mp hcc).resolve_left (by positivity)
  subst c'
  simp at hw
  subst W'
  simp at h₅
  subst a'
  simp [hc.ne'] at h₆
  subst d'
  simp at h₇ h₈
  subst b' f'
  rfl

def jac (p : Param) (x : Oct) : Oct →L[ℝ] Oct :=
  fderiv ℝ equations (p,x) ∘L ContinuousLinearMap.inr ℝ Param Oct

theorem jacobian (he : e^2 = 1) (hc : 0 < c)
    (hroot : n^2*K*c^4 + m*c^2 = 1) (hK : 0 ≤ K) :
    (jac (0,params e ε D n m K l P) (base e ε n m K c)).IsInvertible := by
  let p : Param := (0,params e ε D n m K l P)
  let y := base e ε n m K c
  have hinj : Function.Injective (jac p y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hd := ((smooth (p,y)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (p, y + t • x) : ℝ → Param × Oct)
        (0,x) 0 := by
      apply HasDerivAt.prodMk (hasDerivAt_const _ _)
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add y)
    have h := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
    change fderiv ℝ equations (p,y) (0,x) = 0 at hx
    rw [hx] at h
    unfold p y base at h
    exact zero_kernel_aux he hc hroot hK x h
  have hsurj : Function.Surjective (jac p y) :=
    (LinearMap.injective_iff_surjective (f := (jac p y).toLinearMap)).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (jac p y) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj),rfl⟩

/-- Closed conditions needed at the limiting parameter. The entries ε and D need
only stay bounded. Even the endpoints K=0 or n=0 are allowed. -/
def admissible (v : Param) : Prop :=
  let T := v.1
  let p := v.2
  let e := p.1.1.1
  let n := p.1.2.2
  let m := p.2.1.1
  let K := p.2.1.2
  let l := p.2.2.1
  let P := p.2.2.2
  e^2 = 1 ∧ 0 ≤ m ∧ 0 ≤ K ∧ n+m = 1 ∧ l = m*P ∧
    (1-K)*(1-T^2*l^2) = l^2*(1+T^2)

theorem closed_parameters : IsClosed {v | admissible v} := by
  simp only [admissible, Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals first | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop

/-- Smooth local solutions in all nine parameters at each admissible T=0 point. -/
theorem local_solution (p : Oct) (hp : admissible (0,p)) :
    ∃ x : Param → Oct, ContDiffAt ℝ ∞ x (0,p) ∧
      ∀ᶠ v in 𝓝 ((0,p) : Param), equations (v,x v) = 0 := by
  obtain ⟨⟨⟨e,ε⟩,⟨D,n⟩⟩,⟨⟨m,K⟩,⟨l,P⟩⟩⟩ := p
  simp only [admissible, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, add_zero, mul_one] at hp
  obtain ⟨he,hm,hK,hn,hl,hKl⟩ := hp
  obtain ⟨c,hc,hroot⟩ := positive_root hm hK hn hl hKl
  have hi := jacobian (ε := ε) (D := D) (l := l) (P := P) he hc hroot hK
  have h := smooth ((0,params e ε D n m K l P),base e ε n m K c)
  let x := h.implicitFunction (by simp) hi
  refine ⟨x,h.contDiffAt_implicitFunction (by simp) hi,?_⟩
  filter_upwards [h.eventually_apply_implicitFunction (by simp) hi] with q hq
  exact hq.trans (base_zero he hroot)

/-- Uniformity follows by compactness of the bounded parameter set.
Admissibility depends on T, so use the open complement of its graph. -/
theorem uniform_eventual (R : ℝ) :
    ∀ᶠ T in 𝓝 (0 : ℝ), ∀ p ∈ Metric.closedBall (0 : Oct) R,
      admissible (T,p) → ∃ x : Oct, equations ((T,p),x) = 0 := by
  apply (isCompact_closedBall (0 : Oct) R).eventually_forall_of_forall_eventually
  intro p _
  by_cases hp : admissible (0,p)
  · obtain ⟨x,_,hx⟩ := local_solution p hp
    filter_upwards [hx] with v hv
    exact fun _ => ⟨x v,hv⟩
  · have hu : {v | admissible v}ᶜ ∈ 𝓝 ((0,p) : Param) :=
      closed_parameters.isOpen_compl.mem_nhds hp
    filter_upwards [hu] with v hv
    exact fun hadm => False.elim (hv hadm)

/-- Uniform solvability of (7) for all sufficiently small T, including limits
where λ tends to one. The parameter norm is the maximum of the eight absolute values. -/
theorem uniform_small (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ T e ε D n m K l P : ℝ, |T| < δ → ‖params e ε D n m K l P‖ ≤ R →
      e^2 = 1 → 0 ≤ m → 0 ≤ K → n+m = 1 → l = m*P →
      (1-K)*(1-T^2*l^2) = l^2*(1+T^2) →
      ∃ x : Oct, system T e ε D n m K l P x = 0 := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (uniform_eventual R)
  refine ⟨δ,hδ,?_⟩
  intro T e ε D n m K l P ht hp he hm hK hn hl hKl
  exact h (y := T) (by simpa using ht) (params e ε D n m K l P)
    (by simpa [Metric.mem_closedBall] using hp) ⟨he,hm,hK,hn,hl,hKl⟩

end FR09.Rescale
