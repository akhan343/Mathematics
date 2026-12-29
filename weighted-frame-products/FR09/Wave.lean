module
public import FR09.Fourier
public import FR09.Quartic

/-! Application of the four scalar equations to fourth-root Fourier data. -/
@[expose] public section
noncomputable section
open Matrix FR09.Quartic
namespace FR09.QS

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {K : G → G → ℂ} {f h : G → ℂ} {g : ℂ} {r t : ℝ}

def coord (g : ℂ) : V := (g.re,g.im)

def plus (u : V) : ℂ := (Complex.I * u.1 + u.2)/2
def minus (u : V) : ℂ := (Complex.I * u.1 - u.2)/2

def wave (f : G → ℂ) (t : ℝ) (u : V) (j : G) : ℂ :=
  (↑(t^2*s t u) : ℂ)*(1-impulse G j) + (z t u : ℂ)*f j ^ 2 +
    t * (plus u * f j + minus u * star (f j))

theorem four_star {w : ℂ} (hw : fourth w) : star w ^ 2 = w ^ 2 := by
  rcases hw with rfl|rfl|rfl|rfl <;> simp

theorem Model.wave_herm (m : Model K f h g r) (t : ℝ) (u : V) (j : G) :
    wave f t u (-j) = star (wave f t u j) := by
  have he : star (f j) ^ 2 = f j ^ 2 := by
    by_cases hj : j = 0
    · simp [hj,m.fz]
    exact four_star (m.ff j hj)
  have h1 : star (plus u) = -minus u := by
    simp [plus,minus]
    ring
  have h2 : star (minus u) = -plus u := by
    simp [plus,minus]
    ring
  have hi : star (impulse G j) = impulse G j := by simp [impulse,apply_ite star]
  rw [wave,wave,m.odd, show impulse G (-j) = impulse G j by simp [impulse]]
  simp only [star_add, star_mul', star_sub, star_one, star_pow, star_neg, star_star, hi, he,h1,h2]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

theorem Model.wave_ft (m : Model K f h g r) (t : ℝ) (u : V) (k : G) :
    ft K (wave f t u) k =
    (↑(t^2*s t u) : ℂ)*((r : ℂ)^2*impulse G k-1) + (z t u : ℂ)*(r*h k ^ 2) +
      t*(plus u * (r*g*h k) + minus u * (-(r : ℂ)*star g*star (h k))) := by
  rw [← m.spec, ← m.specStar, ← m.specSq, ← m.row]
  have hi : ∑ j, impulse G j * K k j = 1 := by simp [impulse,m.zero]
  simp only [ft, wave, add_mul, mul_assoc, sub_mul, one_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hi]

theorem Model.wave_freq_zero (m : Model K f h g r) (ht : r*t^2 = 1) (u : V) :
    ft K (wave f t u) 0 = Complex.ofReal (r*((1-t^4)*s t u)) := by
  rw [m.wave_ft]
  simp [impulse,m.hz]
  have he := congrArg Complex.ofReal ht
  push_cast at he
  linear_combination (r + (t : ℂ)^2) * (s t u : ℂ) * he

theorem Model.wave_freq (m : Model K f h g r) (ht : r*t^2 = 1) (u : V)
    {k : G} (hk : k ≠ 0) :
    ft K (wave f t u) k = (r : ℂ) *
      ((z t u : ℂ) * h k ^ 2 - (↑(t^4*s t u) : ℂ) +
        t * (plus u * g * h k - minus u * star g * star (h k))) := by
  rw [m.wave_ft, impulse, ite_eq_right hk]
  have he := congrArg Complex.ofReal ht
  push_cast at he ⊢
  linear_combination (t : ℂ)^2 * (s t u : ℂ) * he

private theorem norm_ri (a b : ℝ) (h : a^2+b^2=1) :
    ‖(a : ℂ) + b*Complex.I‖ = 1 := by
  simp [Complex.norm_def,Complex.normSq_apply, ← sq, h]

theorem Model.wave_flat (m : Model K f h g r) {u : V}
    (h₁ : |t*u.1| < 1) (h₂ : |t*u.2| < 1) : flatHerm (wave f t u) := by
  obtain ⟨ha,hb⟩ := phase_squares h₁ h₂
  refine ⟨by simp [wave,impulse,m.fz], ?_, m.wave_herm t u⟩
  intro j hj
  rcases m.ff j hj with e|e|e|e
  · rw [← norm_ri _ _ ha]
    congr 1
    simp [wave,e,impulse,hj,plus,minus]
    ring
  · rw [← norm_ri _ (-(t*u.1)) (by rw [neg_sq]; exact ha : (t^2*s t u+z t u)^2+(-(t*u.1))^2 = 1)]
    congr 1
    simp [wave,e,impulse,hj,plus,minus]
    ring
  · rw [← norm_ri _ _ hb]
    congr 1
    simp [wave,e,impulse,hj,plus,minus,Complex.I_sq]
    ring
  · rw [← norm_ri _ (-(t*u.2)) (by rw [neg_sq]; exact hb : (t^2*s t u-z t u)^2+(-(t*u.2))^2 = 1)]
    congr 1
    simp [wave,e,impulse,hj,plus,minus,Complex.I_sq]
    ring

theorem coord_norm (hg : ‖g‖ = 1) : (coord g).1^2+(coord g).2^2=1 := by
  simpa [coord, Complex.normSq_apply, sq] using
    (show Complex.normSq g = 1 by rw [Complex.normSq_eq_norm_sq,hg,one_pow])

theorem Model.level_re (m : Model K f h g r) (ht : r*t^2 = 1) (u : V)
    {k : G} (hk : k ≠ 0) {e : ℝ} (he : e^2 = 1) (eh : h k = (e : ℂ)) :
    ft K (wave f t u) k = Complex.ofReal (r*(level (t,coord g) u e).1) := by
  rw [m.wave_freq ht u hk,eh, ← Complex.ofReal_pow, he]
  simp only [level,D,coord,U,plus,minus]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, m.pos.ne'] <;>
    ring

theorem Model.level_im (m : Model K f h g r) (ht : r*t^2 = 1) (u : V)
    {k : G} (hk : k ≠ 0) {e : ℝ} (he : e^2 = 1) (eh : h k = -(e : ℂ) * Complex.I) :
    ft K (wave f t u) k = Complex.ofReal (r*(level (t,coord g) u e).2) := by
  rw [m.wave_freq ht u hk,eh, mul_pow, neg_sq, ← Complex.ofReal_pow, he, Complex.I_sq]
  simp only [level,D,coord,U,plus,minus]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, m.pos.ne'] <;>
    ring

theorem Model.make_pair (m : Model K f h g r) (ht : r*t^2 = 1) {x : Space} {N : ℕ}
    (hd : regularDomain t x) (hs : system ((N : ℝ)-1) (t,coord g) x = 0) :
    PhasePair (circulant (wave f t x.1)) (circulant (wave f t x.2)) N := by
  obtain ⟨hzero,hlevel⟩ := spectrum_balance (coord_norm m.unit) hd hs
  obtain ⟨h1,h2,h3,h4⟩ := hd
  apply m.pair (m.wave_flat h1 h2) (m.wave_flat h3 h4)
  intro k
  have scalar (y w : ℝ) (ha : ft K (wave f t x.1) k = Complex.ofReal (r*y))
      (hb : ft K (wave f t x.2) k = Complex.ofReal (r*w))
      (he : (N-1 : ℝ)*y^2 + w^2 = (N-1+1 : ℝ)*(1-t^4)) :
      (N - 1 : ℂ) * ft K (wave f t x.1) k ^ 2 + ft K (wave f t x.2) k ^ 2 =
        (N : ℂ) * (Fintype.card G - 1 : ℂ) := by
    rw [ha,hb]
    have e : (N-1 : ℝ)*(r*y)^2 + (r*w)^2 = (N : ℝ)*(Fintype.card G-1 : ℝ) := by
      rw [← m.size]
      have et : r^2*t^4 = 1 := by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, ← mul_pow, ht, one_pow]
      linear_combination r^2*he - (N : ℝ)*et
    simpa using congrArg Complex.ofReal e
  by_cases hk : k = 0
  · subst k
    exact scalar _ _ (m.wave_freq_zero ht _) (m.wave_freq_zero ht _) hzero
  have hr (e : ℝ) (he : e^2 = 1) (eh : h k = (e : ℂ)) :=
    scalar _ _ (m.level_re ht _ hk he eh) (m.level_re ht _ hk he eh) (hlevel e he).1
  have hi (e : ℝ) (he : e^2 = 1) (eh : h k = -(e : ℂ) * Complex.I) :=
    scalar _ _ (m.level_im ht _ hk he eh) (m.level_im ht _ hk he eh) (hlevel e he).2
  rcases m.hf k hk with e|e|e|e
  · exact hr 1 (by norm_num) (by simp [e])
  · exact hr (-1) (by norm_num) (by simp [e])
  · exact hi (-1) (by norm_num) (by simp [e])
  · exact hi 1 (by norm_num) (by simp [e])

end FR09.QS
