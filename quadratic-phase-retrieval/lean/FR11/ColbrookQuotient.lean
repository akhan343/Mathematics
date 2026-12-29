module

public import FR11.ColbrookMargin
public import FR11.Obstruction

/-!
# Colbrook's cubic hyperplane and quotient

The quotient is written as six complex outputs and flattened, in real then
imaginary order, to twelve real outputs. The monic margin lower bound covers
every nonzero pair in the kernel of the unflattened quotient.
-/
@[expose] public section
noncomputable section
namespace FR11.Colbrook
open Complex Polynomial Finset
open scoped ComplexConjugate

def L : ℂ[X] →ₗ[ℂ] ℂ where
  toFun f := c * (f.coeff 2 + f.coeff 1 / 12 + f.coeff 0 / 5)
  map_add' f g := by simp only [coeff_add]; ring
  map_smul' a f := by simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem L_apply (f : ℂ[X]) :
    L f = c * (f.coeff 2 + f.coeff 1 / 12 + f.coeff 0 / 5) := rfl

def complexOut (p : ℂ[X]) : Fin 6 → ℂ :=
  ![p.coeff 0, p.coeff 1 + b * conj (p.coeff 6), p.coeff 2 - conj (p.coeff 6),
    p.coeff 3, p.coeff 4, p.coeff 5 + b * p.coeff 6]

def Q : ℂ[X] →ₗ[ℝ] Fin 6 → ℂ where
  toFun := complexOut
  map_add' f g := by
    funext i
    fin_cases i <;> simp [complexOut] <;> ring
  map_smul' a f := by
    funext i
    fin_cases i <;> simp [complexOut, Complex.real_smul] <;> ring

def flatten : (Fin 6 → ℂ) →ₗ[ℝ] Fin 12 → ℝ where
  toFun q j :=
    let k : Fin 6 × Fin 2 := finProdFinEquiv.symm j
    if k.2 = 0 then (q k.1).re else (q k.1).im
  map_add' q q' := by
    funext j
    dsimp
    split_ifs <;> simp
  map_smul' a q := by
    funext j
    dsimp
    split_ifs <;> simp

def R : ℂ[X] →ₗ[ℝ] Fin 12 → ℝ := flatten.comp Q

theorem Q_zero {p : ℂ[X]} (h : R p = 0) : ∀ i, complexOut p i = 0 := by
  intro i
  have e (k : Fin 2) :
      (if k = 0 then (complexOut p i).re else (complexOut p i).im) = 0 := by
    have z := congrFun h (finProdFinEquiv (i,k))
    simpa [R, flatten, Q] using z
  exact Complex.ext (by simpa using e 0) (by simpa using e 1)

theorem top_ne {p : ℂ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 6) (h : R p = 0) :
    p.coeff 6 ≠ 0 := by
  intro e
  have h₀ : p.coeff 0 = 0 := Q_zero h 0
  have h₁ : p.coeff 1 + b * conj (p.coeff 6) = 0 := Q_zero h 1
  have h₂ : p.coeff 2 - conj (p.coeff 6) = 0 := Q_zero h 2
  have h₃ : p.coeff 3 = 0 := Q_zero h 3
  have h₄ : p.coeff 4 = 0 := Q_zero h 4
  have h₅ : p.coeff 5 + b * p.coeff 6 = 0 := Q_zero h 5
  simp [e] at h₁ h₂ h₅
  apply hp
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [coeff_zero]
  by_cases hi : i ≤ 6
  · interval_cases i <;> assumption
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem conv_coeff (f g : ℂ[X]) (i : ℕ) :
    (f*g).coeff i = ∑ k ∈ range (i+1), f.coeff k * g.coeff (i-k) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => f.coeff a * g.coeff b) i

private theorem product_coeffs (f g : ℂ[X]) (df : f.natDegree ≤ 3) (dg : g.natDegree ≤ 3)
    (hf : f.coeff 0 = 0) :
    (f*g).coeff 6 = f.coeff 3 * g.coeff 3 ∧
    (f*g).coeff 5 = f.coeff 2 * g.coeff 3 + f.coeff 3 * g.coeff 2 ∧
    (f*g).coeff 4 = f.coeff 1 * g.coeff 3 + f.coeff 2 * g.coeff 2 + f.coeff 3 * g.coeff 1 ∧
    (f*g).coeff 3 = f.coeff 1 * g.coeff 2 + f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 ∧
    (f*g).coeff 2 = f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 ∧
    (f*g).coeff 1 = f.coeff 1 * g.coeff 0 := by
  have hf4 : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf5 : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf6 : f.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg4 : g.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg5 : g.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [conv_coeff, sum_range_succ, hf, hf4, hf5, hf6, hg4, hg5]

private theorem normalized_margin (t a d x y u v w : ℂ)
    (ht : t ≠ 0) (had : a*d = t)
    (e₅ : (a*x)*d + a*(d*u) + b*t = 0)
    (e₄ : (a*y)*d + (a*x)*(d*u) + a*(d*v) = 0)
    (e₃ : (a*y)*(d*u) + (a*x)*(d*v) + a*(d*w) = 0)
    (e₂ : (a*y)*(d*v) + (a*x)*(d*w) - conj t = 0)
    (e₁ : (a*y)*(d*w) + b*conj t = 0) :
    385/144 * ‖t‖ ≤ |(c^2 * t * ((x+y/12)*(u+v/12+w/5))).im| := by
  let h := conj t / t
  have hk : t*h = conj t := mul_div_cancel₀ _ ht
  apply margin t _ _ _ _ _ h ht hk
  · apply mul_left_cancel₀ ht
    linear_combination e₅ - (x+u)*had
  · apply mul_left_cancel₀ ht
    linear_combination e₄ - (y+x*u+v)*had
  · apply mul_left_cancel₀ ht
    linear_combination e₃ - (w+x*v+y*u)*had
  · apply mul_left_cancel₀ ht
    linear_combination e₂ - (y*v+x*w)*had - hk
  · apply mul_left_cancel₀ ht
    linear_combination e₁ - y*w*had + b*hk

private theorem margin_zero_first (f g : ℂ[X]) (df : f.natDegree ≤ 3) (dg : g.natDegree ≤ 3)
    (hf : f.coeff 0 = 0) (hr : R (f*g) = 0) (ht : (f*g).coeff 6 ≠ 0) :
    385/144 * ‖(f*g).coeff 6‖ ≤ |(L f * L g).im| := by
  obtain ⟨h6,h5,h4,h3,h2,h1⟩ := product_coeffs f g df dg hf
  have e₁ : (f*g).coeff 1 + b * conj ((f*g).coeff 6) = 0 := Q_zero hr 1
  have e₂ : (f*g).coeff 2 - conj ((f*g).coeff 6) = 0 := Q_zero hr 2
  have e₃ : (f*g).coeff 3 = 0 := Q_zero hr 3
  have e₄ : (f*g).coeff 4 = 0 := Q_zero hr 4
  have e₅ : (f*g).coeff 5 + b * (f*g).coeff 6 = 0 := Q_zero hr 5
  have hn := mul_ne_zero_iff.mp (h6 ▸ ht : f.coeff 3 * g.coeff 3 ≠ 0)
  let x := f.coeff 2 / f.coeff 3
  let y := f.coeff 1 / f.coeff 3
  let u := g.coeff 2 / g.coeff 3
  let v := g.coeff 1 / g.coeff 3
  let w := g.coeff 0 / g.coeff 3
  have hx : f.coeff 3 * x = f.coeff 2 := mul_div_cancel₀ _ hn.1
  have hy : f.coeff 3 * y = f.coeff 1 := mul_div_cancel₀ _ hn.1
  have hu : g.coeff 3 * u = g.coeff 2 := mul_div_cancel₀ _ hn.2
  have hv : g.coeff 3 * v = g.coeff 1 := mul_div_cancel₀ _ hn.2
  have hw : g.coeff 3 * w = g.coeff 0 := mul_div_cancel₀ _ hn.2
  have el : L f * L g = c^2 * (f*g).coeff 6 * ((x+y/12)*(u+v/12+w/5)) := by
    rw [L_apply, L_apply, hf, h6, ← hx, ← hy, ← hu, ← hv, ← hw]
    ring
  rw [el]
  apply normalized_margin _ _ _ _ _ _ _ _ ht h6.symm
  · rw [hx,hu,← h5]; exact e₅
  · rw [hy,hx,hu,hv,← h4]; exact e₄
  · rw [hy,hu,hx,hv,hw,← h3]; exact e₃
  · rw [hy,hv,hx,hw,← h2]; exact e₂
  · rw [hy,hw,← h1]; exact e₁

theorem quotient_margin {f g : ℂ[X]} (df : f.natDegree ≤ 3) (dg : g.natDegree ≤ 3)
    (hf : f ≠ 0) (hg : g ≠ 0) (hr : R (f*g) = 0) :
    385/144 * ‖(f*g).coeff 6‖ ≤ |(L f * L g).im| := by
  have ht := top_ne (mul_ne_zero hf hg) (natDegree_mul_le.trans (by omega)) hr
  have h₀ : (f*g).coeff 0 = 0 := Q_zero hr 0
  simp only [conv_coeff, zero_add, sum_range_one, Nat.sub_zero] at h₀
  rcases mul_eq_zero.mp h₀ with h | h
  · exact margin_zero_first f g df dg h hr ht
  · rw [mul_comm f g] at hr ht ⊢
    rw [mul_comm (L f)]
    exact margin_zero_first g f dg df h hr ht

theorem nonsingular (f g : ℂ[X]) (df : f.natDegree ≤ 3) (dg : g.natDegree ≤ 3)
    (hr : R (f*g) = 0) (he : (L f * L g).im = 0) : f = 0 ∨ g = 0 := by
  by_contra! h
  have hm := quotient_margin df dg h.1 h.2 hr
  have ht := top_ne (mul_ne_zero h.1 h.2) (natDegree_mul_le.trans (by omega)) hr
  rw [he, abs_zero] at hm
  exact (not_le_of_gt (mul_pos (by norm_num) (norm_pos_iff.mpr ht))) hm

theorem restricted (f g : ℂ[X]) (df : f.natDegree ≤ 3) (dg : g.natDegree ≤ 3)
    (hf : (L f).im = 0) (hg : (L g).im = 0) (hr : R (f*g) = 0) : f = 0 ∨ g = 0 :=
  nonsingular f g df dg hr (by simp [Complex.mul_im, hf, hg])

#print axioms quotient_margin
#print axioms nonsingular
#print axioms restricted

end FR11.Colbrook
