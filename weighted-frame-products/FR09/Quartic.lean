module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The four real equations for the exploratory quartic multiplier.
Here g = (α,β) and p = (τ,g). No finite-field input is needed for local solvability. -/

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff

namespace FR09.Quartic

abbrev V := ℝ × ℝ
abbrev Space := V × V
abbrev Param := ℝ × V

def U (g x : V) : V :=
  (-g.2*x.1 + g.1*x.2, g.1*x.1 + g.2*x.2)

def root (t x : ℝ) := Real.sqrt (1 - t^2*x^2)

def z (t : ℝ) (u : V) := (root t u.1 + root t u.2)/2

def s (t : ℝ) (u : V) := (u.2^2 - u.1^2)/(2*(root t u.1 + root t u.2))

def D (t : ℝ) (u : V) : V := (z t u - t^4*s t u, -z t u - t^4*s t u)

def diff (p : Param) (u : V) :=
  (U p.2 u).1^2 - (U p.2 u).2^2 - 4*p.1^2*z p.1 u*s p.1 u

/-- The two odd equations, then the difference and the zero-frequency equation. -/
def system (L : ℝ) (p : Param) (x : Space) : Space :=
  ((L*((D p.1 x.1).1 * (U p.2 x.1).1) + (D p.1 x.2).1 * (U p.2 x.2).1,
    L*((D p.1 x.1).2 * (U p.2 x.1).2) + (D p.1 x.2).2 * (U p.2 x.2).2),
   (L*diff p x.1 + diff p x.2,
    (1-p.1^4)*(L*(s p.1 x.1)^2 + (s p.1 x.2)^2) - (L+1)))

def regularDomain (t : ℝ) (x : Space) : Prop :=
  |t*x.1.1| < 1 ∧ |t*x.1.2| < 1 ∧ |t*x.2.1| < 1 ∧ |t*x.2.2| < 1

/-- Coordinates (w,k) chosen so that at τ=0 the odd equations are k₁=0 and k₂=0. -/
def adapt (L : ℝ) (g : V) (y : Space) : Space :=
  (U g y.1, U g (y.2 - L • y.1))

def F (L : ℝ) (g : V) (P : Param × Space) : Space :=
  system L P.1 (adapt L g P.2)

def center (r : ℝ) : Space := ((r,r), 0)

def coeff (L : ℝ) (g : V) := (L + L^4)*(g.1*g.2)^2

variable {L r : ℝ} {g : V}

theorem invol (hg : g.1^2+g.2^2=1) (x : V) : U g (U g x) = x := by
  ext <;> simp only [U]
  · linear_combination x.1 * hg
  · linear_combination x.2 * hg

theorem zero_odd (hg : g.1^2+g.2^2=1) (L : ℝ) (y : Space) :
    (F L g ((0,g),y)).1 = (y.2.1, -y.2.2) := by
  simp [F, system, adapt, D, z, root, invol hg]
  ring

theorem zero_diff (hg : g.1^2+g.2^2=1) (L : ℝ) (w : V) :
    (F L g ((0,g),(w,0))).2.1 = (L + L^2)*(w.1^2-w.2^2) := by
  simp [F, system, adapt, diff, invol hg]
  ring

theorem zero_radius (L : ℝ) (g : V) (r : ℝ) :
    (F L g ((0,g),center r)).2.2 = coeff L g * r^4 - (L+1) := by
  simp [F, system, adapt, center, s, root, U, coeff]
  ring

theorem center_zero (hg : g.1^2+g.2^2=1) (hr : coeff L g * r^4 = L+1) :
    F L g ((0,g),center r) = 0 := by
  apply Prod.ext
  · simp [zero_odd hg, center]
  · apply Prod.ext
    · change (F L g ((0,g),((r,r),0))).2.1 = 0
      rw [zero_diff hg]
      ring
    · rw [zero_radius, hr]
      simp

set_option maxHeartbeats 800000 in
theorem smooth (L : ℝ) (g : V) (r : ℝ) : ContDiffAt ℝ ∞ (F L g) ((0,g),center r) := by
  unfold F system adapt D diff s z root U
  fun_prop (disch := norm_num)

private theorem coord₁ {f : ℝ → Space} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (f t).1) 0 0 :=
  (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt 0 h

private theorem coord₂ {f : ℝ → Space} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (f t).2.1) 0 0 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt 0 h)

private theorem coord₃ {f : ℝ → Space} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => (f t).2.2) 0 0 :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt 0 h)

private theorem scalar_line (r x : ℝ) :
    HasDerivAt (fun t : ℝ => r + t * x) x 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add r)

/-- The kernel calculation is triangular in the adapted coordinates. First k′=0,
then w₁′=w₂′, then the radial equation forces both to vanish. -/
theorem kernel_line (hL : 0 < L) (hg : g.1^2+g.2^2=1) (hab : g.1*g.2 ≠ 0)
    (hr : 0 < r) {x : Space}
    (h : HasDerivAt (fun t : ℝ => F L g ((0,g),center r + t • x)) 0 0) :
    x = 0 := by
  obtain ⟨⟨x,y⟩,⟨a,b⟩⟩ := x
  have hk : (a,-b) = (0 : V) := by
    have hp := coord₁ h
    simp only [zero_odd hg, center, Prod.snd_add, zero_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp
    have hd := (scalar_line 0 a).prodMk (scalar_line 0 b).neg
    simp only [zero_add] at hd
    exact hd.unique hp
  have ha : a = 0 := congrArg Prod.fst hk
  have hb : b = 0 := neg_eq_zero.mp (congrArg Prod.snd hk)
  subst a b
  have hw : x = y := by
    have hp := coord₂ h
    change HasDerivAt (fun t : ℝ => (F L g ((0,g), ((r,r),0) +
      t • ((x,y), (0 : V)))).2.1) 0 0 at hp
    simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, zero_add, zero_diff hg, smul_eq_mul] at hp
    have hd := (((scalar_line r x).fun_pow 2).sub
      ((scalar_line r y).fun_pow 2)).const_mul (L+L^2)
    have he := hd.unique hp
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, zero_mul, add_zero, pow_one] at he
    have hh : (L+L^2) * (2*r*(x-y)) = 0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
      (by positivity))).resolve_left (by positivity))
  subst y
  have hx : x = 0 := by
    have hp := coord₃ h
    have he (t : ℝ) : center r + t • ((x,x), ((0,0) : V)) = center (r + t*x) := by
      ext <;> simp [center]
    simp only [he,zero_radius] at hp
    have hd := (((scalar_line r x).fun_pow 4).const_mul (coeff L g)).sub_const (L+1)
    have eq := hd.unique hp
    have hc : 0 < coeff L g := mul_pos (by positivity) (sq_pos_of_ne_zero hab)
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, zero_mul, add_zero] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hc.ne')).resolve_left
      (by positivity)
  subst x
  rfl

def jac (L : ℝ) (g : V) (r : ℝ) : Space →L[ℝ] Space :=
  fderiv ℝ (F L g) ((0,g),center r) ∘L ContinuousLinearMap.inr ℝ Param Space

theorem jacobian (hL : 0 < L) (hg : g.1^2+g.2^2=1) (hab : g.1*g.2 ≠ 0) (hr : 0 < r) :
    (jac L g r).IsInvertible := by
  have hinj : Function.Injective (jac L g r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hd := ((smooth L g r).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => ((0,g), center r + t • x) : ℝ → Param × Space)
        (0,x) 0 := by
      apply HasDerivAt.prodMk (hasDerivAt_const _ _)
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add (center r))
    have h := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
    change fderiv ℝ (F L g) ((0,g),center r) (0,x) = 0 at hx
    rw [hx] at h
    exact kernel_line hL hg hab hr h
  have hsurj : Function.Surjective (jac L g r) :=
    (LinearMap.injective_iff_surjective (f := (jac L g r).toLinearMap)).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (jac L g r) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj),rfl⟩

theorem radius (hL : 0 < L) (hab : g.1*g.2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ coeff L g * r^4 = L+1 := by
  have hc : 0 < coeff L g := mul_pos (by positivity) (sq_pos_of_ne_zero hab)
  have hp : 0 < (L+1)/coeff L g := by positivity
  refine ⟨√(√((L+1)/coeff L g)), by positivity, ?_⟩
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hp.le, mul_div_cancel₀ _ hc.ne']

private theorem near_zero {f : Param → ℝ} (hf : ContinuousAt f (0,g)) :
    ∀ᶠ p in 𝓝 ((0,g) : Param), |p.1 * f p| < 1 := by
  exact (continuousAt_fst.mul hf).abs.eventually_lt continuousAt_const (by simp)

/-- A smooth branch of solutions near any unit Gauss ratio with both components nonzero.
The coordinates are valid on this branch because the four radicands remain positive. -/
theorem local_solution (hL : 0 < L) (hg : g.1^2+g.2^2=1) (hab : g.1*g.2 ≠ 0) :
    ∃ x : Param → Space, ContDiffAt ℝ ∞ x (0,g) ∧
      ∀ᶠ p in 𝓝 ((0,g) : Param), regularDomain p.1 (x p) ∧ system L p (x p) = 0 := by
  obtain ⟨r,hr,he⟩ := radius hL hab
  have hi := jacobian hL hg hab hr
  have h := smooth L g r
  let y := h.implicitFunction (by simp) hi
  have hy : ContDiffAt ℝ ∞ y ((0,g) : Param) := h.contDiffAt_implicitFunction (by simp) hi
  let x : Param → Space := fun p => adapt L g (y p)
  have hx : ContDiffAt ℝ ∞ x (0,g) := by
    unfold x adapt U
    fun_prop
  refine ⟨x,hx,?_⟩
  have h₁ := hx.continuousAt
  filter_upwards [h.eventually_apply_implicitFunction (by simp) hi,
    near_zero h₁.fst.fst, near_zero h₁.fst.snd, near_zero h₁.snd.fst, near_zero h₁.snd.snd]
    with p hsol h₁₁ h₁₂ h₂₁ h₂₂
  exact ⟨⟨h₁₁,h₁₂,h₂₁,h₂₂⟩, hsol.trans (center_zero hg he)⟩

section Spectrum

variable {t : ℝ} {u : V}

theorem root_sq {x : ℝ} (h : |t*x| < 1) : root t x ^ 2 = 1 - t^2*x^2 := by
  have ha : 1 - t^2*x^2 > 0 := by
    rw [←mul_pow]
    nlinarith [sq_abs (t*x), abs_nonneg (t*x)]
  exact Real.sq_sqrt ha.le

theorem root_positive {x : ℝ} (h : |t*x| < 1) : 0 < root t x := by
  apply Real.sqrt_pos.mpr
  rw [←mul_pow]
  nlinarith [sq_abs (t*x), abs_nonneg (t*x)]

theorem rationalize (h₁ : |t*u.1| < 1) (h₂ : |t*u.2| < 1) :
    t^2 * s t u = (root t u.1 - root t u.2)/2 := by
  have hp := root_positive h₁
  have hp' := root_positive h₂
  unfold s
  rw [← mul_div_assoc]
  apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
  linear_combination 2*root_sq h₂ - 2*root_sq h₁

/-- Squared moduli of the two nonconjugate entries, with the signs of the two classes. -/
theorem phase_squares (h₁ : |t*u.1| < 1) (h₂ : |t*u.2| < 1) :
    (t^2*s t u + z t u)^2 + (t*u.1)^2 = 1 ∧
    (t^2*s t u - z t u)^2 + (t*u.2)^2 = 1 := by
  rw [rationalize h₁ h₂]
  unfold z
  constructor
  · linear_combination root_sq h₁
  · linear_combination root_sq h₂

def band (p : Param) (u : V) : V :=
  ((D p.1 u).1^2 + p.1^2*(U p.2 u).1^2,
   (D p.1 u).2^2 + p.1^2*(U p.2 u).2^2)

theorem band_sum (hg : g.1^2+g.2^2=1) (h₁ : |t*u.1| < 1) (h₂ : |t*u.2| < 1) :
    (band (t,g) u).1 + (band (t,g) u).2 =
      2*(1 - t^4*(1-t^4)*(s t u)^2) := by
  obtain ⟨h,h'⟩ := phase_squares h₁ h₂
  simp only [band, D, U]
  linear_combination h + h' + t^2*(u.1^2 + u.2^2) * hg

theorem band_sub (t : ℝ) (g u : V) :
    (band (t,g) u).1 - (band (t,g) u).2 = t^2 * diff (t,g) u := by
  simp only [band,D,diff]
  ring

def dc (t : ℝ) (u : V) := (1-t^4)*s t u

def level (p : Param) (u : V) (e : ℝ) : V :=
  ((D p.1 u).1 + e*p.1*(U p.2 u).1, (D p.1 u).2 + e*p.1*(U p.2 u).2)

/-- The weighted squares of the zero and four nonzero normalized Fourier levels.
Taking e=1,-1 enumerates the four classes. -/
theorem spectrum_balance {x : Space} (hg : g.1^2+g.2^2=1)
    (hd : regularDomain t x) (hs : system L (t,g) x = 0) :
    L * dc t x.1 ^ 2 + dc t x.2 ^ 2 = (L+1)*(1-t^4) ∧
    ∀ e : ℝ, e^2 = 1 →
      L * (level (t,g) x.1 e).1 ^ 2 + (level (t,g) x.2 e).1 ^ 2 = (L+1)*(1-t^4) ∧
      L * (level (t,g) x.1 e).2 ^ 2 + (level (t,g) x.2 e).2 ^ 2 = (L+1)*(1-t^4) := by
  obtain ⟨hu,hv,hw,hz⟩ := hd
  simp only [system, Prod.mk_eq_zero] at hs
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hs
  have hsum : L*((band (t,g) x.1).1+(band (t,g) x.1).2) +
      ((band (t,g) x.2).1+(band (t,g) x.2).2) = 2*(L+1)*(1-t^4) := by
    rw [band_sum hg hu hv, band_sum hg hw hz]
    linear_combination -2*t^4*h₄
  have hsub : L*((band (t,g) x.1).1-(band (t,g) x.1).2) +
      ((band (t,g) x.2).1-(band (t,g) x.2).2) = 0 := by
    rw [band_sub,band_sub]
    linear_combination t^2*h₃
  constructor
  · unfold dc
    linear_combination (1-t^4)*h₄
  intro e he
  simp only [level]
  simp only [band] at hsum hsub
  constructor
  · linear_combination hsum/2 + hsub/2 + 2*t*e*h₁ +
      t^2*(L*(U g x.1).1^2+(U g x.2).1^2)*he
  · linear_combination hsum/2 - hsub/2 + 2*t*e*h₂ +
      t^2*(L*(U g x.1).2^2+(U g x.2).2^2)*he

end Spectrum
end FR09.Quartic
