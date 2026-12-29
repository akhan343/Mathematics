module
public import FR09.Wave
public import FR09.Regular

/-!
# Spectral bridge for the regularized system
The real parts are independent signed variables. No strict bound on
imaginary parts, or sign assumption on real parts, is needed.
-/
@[expose] public section
noncomputable section
open Matrix FR09.Quartic
namespace FR09.QS

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {K : G → G → ℂ} {f d : G → ℂ} {g : ℂ} {r t h z s : ℝ}

def tone (f : G → ℂ) (h z s t : ℝ) (u : V) (j : G) : ℂ :=
  (↑(h*s) : ℂ)*(1-impulse G j) + (z : ℂ)*f j ^ 2 +
    t * (plus u * f j + minus u * star (f j))

theorem Model.tone_herm (m : Model K f d g r) (h z s t : ℝ) (u : V) (j : G) :
    tone f h z s t u (-j) = star (tone f h z s t u j) := by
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
  rw [tone,tone,m.odd, show impulse G (-j) = impulse G j by simp [impulse]]
  simp only [star_add, star_mul', star_sub, star_one, star_pow, star_neg, star_star, hi, he,h1,h2]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

theorem Model.tone_ft (m : Model K f d g r) (h z s t : ℝ) (u : V) (k : G) :
    ft K (tone f h z s t u) k =
    (↑(h*s) : ℂ)*((r : ℂ)^2*impulse G k-1) + (z : ℂ)*(r*d k ^ 2) +
      t*(plus u * (r*g*d k) + minus u * (-(r : ℂ)*star g*star (d k))) := by
  rw [← m.spec, ← m.specStar, ← m.specSq, ← m.row]
  have hi : ∑ j, impulse G j * K k j = 1 := by simp [impulse,m.zero]
  simp only [ft, tone, add_mul, mul_assoc, sub_mul, one_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hi]

theorem Model.tone_freq_zero (m : Model K f d g r) (ht : r*h = 1) (u : V) :
    ft K (tone f h z s t u) 0 = Complex.ofReal (r*((1-h^2)*s)) := by
  rw [m.tone_ft]
  simp [impulse,m.hz]
  have he := congrArg Complex.ofReal ht
  push_cast at he
  linear_combination (r + (h : ℂ)) * (s : ℂ) * he

theorem Model.tone_freq (m : Model K f d g r) (ht : r*h = 1) (u : V)
    {k : G} (hk : k ≠ 0) :
    ft K (tone f h z s t u) k = (r : ℂ) *
      ((z : ℂ) * d k ^ 2 - (↑(h^2*s) : ℂ) +
        t * (plus u * g * d k - minus u * star g * star (d k))) := by
  rw [m.tone_ft, impulse, ite_eq_right hk]
  have he := congrArg Complex.ofReal ht
  push_cast at he ⊢
  linear_combination (h : ℂ) * (s : ℂ) * he

private theorem norm_ri (a b : ℝ) (d : a^2+b^2=1) :
    ‖(a : ℂ) + b*Complex.I‖ = 1 := by
  simp [Complex.norm_def,Complex.normSq_apply, ← sq, d]

theorem Model.tone_flat (m : Model K f d g r) {u : V}
    (ha : (h*s+z)^2 + (t*u.1)^2 = 1) (hb : (h*s-z)^2 + (t*u.2)^2 = 1) : flatHerm (tone f h z s t u) := by
  refine ⟨by simp [tone,impulse,m.fz], ?_, m.tone_herm h z s t u⟩
  intro j hj
  rcases m.ff j hj with e|e|e|e
  · rw [← norm_ri _ _ ha]
    congr 1
    simp [tone,e,impulse,hj,plus,minus]
    ring
  · rw [← norm_ri _ (-(t*u.1)) (by rw [neg_sq]; exact ha : (h*s+z)^2+(-(t*u.1))^2 = 1)]
    congr 1
    simp [tone,e,impulse,hj,plus,minus]
    ring
  · rw [← norm_ri _ _ hb]
    congr 1
    simp [tone,e,impulse,hj,plus,minus,Complex.I_sq]
    ring
  · rw [← norm_ri _ (-(t*u.2)) (by rw [neg_sq]; exact hb : (h*s-z)^2+(-(t*u.2))^2 = 1)]
    congr 1
    simp [tone,e,impulse,hj,plus,minus,Complex.I_sq]
    ring

theorem Model.tone_re (m : Model K f d g r) (ht : r*h = 1) (u : V)
    {k : G} (hk : k ≠ 0) {e : ℝ} (he : e^2 = 1) (eh : d k = (e : ℂ)) :
    ft K (tone f h z s t u) k = Complex.ofReal (r*(z - h^2*s + e*t*(U (coord g) u).1)) := by
  rw [m.tone_freq ht u hk,eh, ← Complex.ofReal_pow, he]
  simp only [coord,U,plus,minus]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, m.pos.ne'] <;>
    ring

theorem Model.tone_im (m : Model K f d g r) (ht : r*h = 1) (u : V)
    {k : G} (hk : k ≠ 0) {e : ℝ} (he : e^2 = 1) (eh : d k = -(e : ℂ) * Complex.I) :
    ft K (tone f h z s t u) k = Complex.ofReal (r*(-z - h^2*s + e*t*(U (coord g) u).2)) := by
  rw [m.tone_freq ht u hk,eh, mul_pow, neg_sq, ← Complex.ofReal_pow, he, Complex.I_sq]
  simp only [coord,U,plus,minus]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, m.pos.ne'] <;>
    ring

variable {L p D e δ a b Z S A B : ℝ}

def coeffs (g : ℂ) (p a b : ℝ) : V := U (coord g) (a+p*b,a-p*b)

/-- The two signed phase identities, with arbitrary real signs of z and s. -/
theorem signed_squares (hu : ‖g‖ = 1) (ht : t^2 = δ) (hd : h = p*δ)
    (he : g.re*g.im = e*p) (hD : D = g.re^2 - g.im^2)
    (hs : Reg.one h p D e δ z s a b) :
    (h*s+z)^2 + (t*(coeffs g p a b).1)^2 = 1 ∧
    (h*s-z)^2 + (t*(coeffs g p a b).2)^2 = 1 := by
  have hg : g.re^2 + g.im^2 = 1 := coord_norm hu
  obtain ⟨h₁,h₂⟩ := hs
  subst h D
  simp only [coeffs,U,coord,mul_pow t,ht]
  constructor
  · linear_combination h₁ + 2*p*δ*h₂ + δ*(a^2+p^2*b^2)*hg - 2*δ*(a^2-p^2*b^2)*he
  · linear_combination h₁ - 2*p*δ*h₂ + δ*(a^2+p^2*b^2)*hg + 2*δ*(a^2-p^2*b^2)*he

set_option maxHeartbeats 1200000 in
/-- Substitute the real equations in the squares of the five normalized levels. -/
theorem signed_balance (ht : t^2 = δ) (hd : h = p*δ)
    (hs : Reg.good L h p D e δ z s a b Z S A B) :
    L*((1-h^2)*s)^2 + ((1-h^2)*S)^2 = (L+1)*(1-h^2) ∧
    ∀ j : ℝ, j^2 = 1 →
      L*(z-h^2*s+j*t*(a+p*b))^2 + (Z-h^2*S+j*t*(A+p*B))^2 = (L+1)*(1-h^2) ∧
      L*(-z-h^2*s+j*t*(a-p*b))^2 + (-Z-h^2*S+j*t*(A-p*B))^2 = (L+1)*(1-h^2) := by
  obtain ⟨⟨ha,_⟩,⟨hb,_⟩,hz,h₁,h₂,h₃⟩ := hs
  refine ⟨?_,?_⟩
  · linear_combination (1-h^2)*hz
  intro j hj
  have hc : (j*t)^2 = δ := by rw [mul_pow,hj,one_mul,ht]
  subst h
  constructor
  · linear_combination L*ha + hb - (p*δ)^2*hz + 2*p*δ*h₃ + 2*j*t*(h₁+p*h₂) +
      (L*(a+p*b)^2+(A+p*B)^2)*hc
  · linear_combination L*ha + hb - (p*δ)^2*hz - 2*p*δ*h₃ + 2*j*t*(-h₁+p*h₂) +
      (L*(a-p*b)^2+(A-p*B)^2)*hc


theorem Model.signed_pair (m : Model K f d g r) {N : ℕ} (hh : r*h = 1)
    (ht : t^2 = δ) (hd : h = p*δ) (he : g.re*g.im = e*p) (hD : D = g.re^2 - g.im^2)
    (hs : Reg.good ((N:ℝ)-1) h p D e δ z s a b Z S A B) :
    PhasePair (circulant (tone f h z s t (coeffs g p a b)))
      (circulant (tone f h Z S t (coeffs g p A B))) N := by
  obtain ⟨hzero,hlevel⟩ := signed_balance ht hd hs
  obtain ⟨ha,hb⟩ := signed_squares m.unit ht hd he hD hs.1
  obtain ⟨hA,hB⟩ := signed_squares m.unit ht hd he hD hs.2.1
  apply m.pair (m.tone_flat ha hb) (m.tone_flat hA hB)
  intro k
  have scalar (y w : ℝ)
      (hx : ft K (tone f h z s t (coeffs g p a b)) k = Complex.ofReal (r*y))
      (hy : ft K (tone f h Z S t (coeffs g p A B)) k = Complex.ofReal (r*w))
      (eq : (N-1 : ℝ)*y^2 + w^2 = (N-1+1 : ℝ)*(1-h^2)) :
      (N - 1 : ℂ) * ft K (tone f h z s t (coeffs g p a b)) k ^ 2 +
        ft K (tone f h Z S t (coeffs g p A B)) k ^ 2 = (N : ℂ) * (Fintype.card G - 1 : ℂ) := by
    rw [hx,hy]
    have eq' : (N-1 : ℝ)*(r*y)^2 + (r*w)^2 = (N : ℝ)*(Fintype.card G-1 : ℝ) := by
      rw [← m.size]
      have et : r^2*h^2 = 1 := by rw [← mul_pow, hh, one_pow]
      linear_combination r^2*eq - (N : ℝ)*et
    simpa using congrArg Complex.ofReal eq'
  by_cases hk : k = 0
  · subst k
    exact scalar _ _ (m.tone_freq_zero hh _) (m.tone_freq_zero hh _) hzero
  have hr (j : ℝ) (hj : j^2 = 1) (eh : d k = (j : ℂ)) :=
    scalar _ _ (m.tone_re hh _ hk hj eh) (m.tone_re hh _ hk hj eh)
      (by simpa only [coeffs,invol (coord_norm m.unit)] using (hlevel j hj).1)
  have hi (j : ℝ) (hj : j^2 = 1) (eh : d k = -(j : ℂ) * Complex.I) :=
    scalar _ _ (m.tone_im hh _ hk hj eh) (m.tone_im hh _ hk hj eh)
      (by simpa only [coeffs,invol (coord_norm m.unit)] using (hlevel j hj).2)
  rcases m.hf k hk with q|q|q|q
  · exact hr 1 (by norm_num) (by simp [q])
  · exact hr (-1) (by norm_num) (by simp [q])
  · exact hi (-1) (by norm_num) (by simp [q])
  · exact hi 1 (by norm_num) (by simp [q])

/-- The signed regularized equations suffice for a weighted phase pair. -/
theorem Available.signed {n N : ℕ} {g : ℂ} (ha : Available n g) {h p D e δ : ℝ}
    (hh : Real.sqrt (n:ℝ)*h = 1) (hp : 0 < p) (hd : h = p*δ) (he : g.re*g.im = e*p)
    (hD : D = g.re^2 - g.im^2) (hs : Reg.Sol ((N:ℝ)-1) h p D e δ) :
    ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (A B : Matrix G G ℂ),
      Fintype.card G = n ∧ PhasePair A B N := by
  obtain ⟨G,ag,fg,de,K,f,d,r,hcard,m⟩ := ha
  obtain ⟨z,s,a,b,Z,S,A,B,hs⟩ := hs
  have hr : Real.sqrt (n:ℝ) = r := by rw [← hcard,← m.size,Real.sqrt_sq m.pos.le]
  rw [hr] at hh
  have hh' : 0 < h := pos_of_mul_pos_right (hh.symm ▸ zero_lt_one) m.pos.le
  have hδ : 0 < δ := pos_of_mul_pos_right (hd ▸ hh') hp.le
  exact ⟨G,fg,de,_,_,hcard,m.signed_pair hh (Real.sq_sqrt hδ.le) hd he hD hs⟩

#print axioms Available.signed

end FR09.QS

