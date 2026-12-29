module

public import FR11.ColbrookQuotient
public import FR11.Basic

/-!
# Matrix realization and the two restricted minima

The first seven coordinates are Colbrook's parametrization. Adding an eighth
real coordinate frees the hyperplane constraint. The extra measurement in
eight dimensions is twice the product of the last two real coordinates.
-/
@[expose] public section
noncomputable section

namespace FR11.Colbrook
open Complex Polynomial
abbrev Vec (d : ℕ) := Fin d → ℝ

def coords : Vec 8 →ₗ[ℝ] Fin 4 → ℂ where
  toFun x :=
    ![5*(x 0 + I*x 1), 12*(x 2 + I*x 3),
      (9-2*I)*(x 6+I*x 7) - (x 0+I*x 1) - (x 2+I*x 3), 12*(x 4 + I*x 5)]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp [Complex.real_smul] <;> ring

def cubic : Vec 8 →ₗ[ℝ] ℂ[X] :=
  ((((degreeLT ℂ 4).subtype).comp (degreeLTEquiv ℂ 4).symm.toLinearMap).restrictScalars ℝ).comp
    coords

theorem cubic_degree (x : Vec 8) : (cubic x).natDegree ≤ 3 := by
  have h : (cubic x).degree < (4 : ℕ) :=
    mem_degreeLT.mp ((degreeLTEquiv ℂ 4).symm (coords x)).property
  by_cases hz : cubic x = 0
  · simp [hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr h)

theorem coeff_cubic (x : Vec 8) (k : Fin 4) : (cubic x).coeff k.val = coords x k :=
  congrFun ((degreeLTEquiv ℂ 4).apply_symm_apply (coords x)) k

theorem L_cubic (x : Vec 8) : L (cubic x) = 85*(x 6 + I*x 7) := by
  have h₀ : (cubic x).coeff 0 = coords x 0 := coeff_cubic x 0
  have h₁ : (cubic x).coeff 1 = coords x 1 := coeff_cubic x 1
  have h₂ : (cubic x).coeff 2 = coords x 2 := coeff_cubic x 2
  rw [L_apply,h₀,h₁,h₂]
  simp [coords,c]
  have he : (9+2*I) * (9-2*I) = 85 := by rw [← sq_sub_sq, mul_pow, I_sq]; ring
  linear_combination (x 6 + I*x 7)*he

theorem cubic_zero (x : Vec 8) (h : cubic x = 0) : x = 0 := by
  have h0 := coeff_cubic x 0
  have h1 := coeff_cubic x 1
  have h3 := coeff_cubic x 3
  have h4 := L_cubic x
  norm_num [coords,h,Complex.ext_iff] at h0 h1 h3 h4
  funext i
  change x i = 0
  fin_cases i <;> simp_all

def include7 : Vec 7 →ₗ[ℝ] Vec 8 where
  toFun x := Fin.snoc x 0
  map_add' x y := by funext i; cases i using Fin.lastCases <;> simp only [Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_last, zero_add]
  map_smul' a x := by funext i; cases i using Fin.lastCases <;> simp only [Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_zero, RingHom.id_apply]

def encode : Vec 7 →ₗ[ℝ] ℂ[X] := cubic.comp include7

theorem encode_degree (x : Vec 7) : (encode x).natDegree ≤ 3 := cubic_degree _

theorem encode_im (x : Vec 7) : (L (encode x)).im = 0 := by
  change (L (cubic (include7 x))).im = 0
  have hz : include7 x 7 = 0 := Fin.snoc_last (α := fun _ => ℝ) 0 x
  rw [L_cubic,hz]
  simp

theorem encode_zero (x : Vec 7) (h : encode x = 0) : x = 0 := by
  have he := cubic_zero (include7 x) h
  funext i
  simpa [include7] using congrFun he i.castSucc

def bilinear (x y : Vec 7) : Vec 12 := R (encode x * encode y)
def family : Family ℝ 7 12 := matrices bilinear

theorem symmetric (u v : Vec 7) : bilinear u v = bilinear v u := by
  rw [bilinear, bilinear, mul_comm]

theorem hermitian : ∀ j, (family j).IsHermitian := matrices_hermitian symmetric

theorem retrieves : Retrieves family := by
  apply matrices_retrieves symmetric
  · intro x y z; simp [bilinear, add_mul]
  · intro r x y; simp [bilinear]
  · intro x y h
    exact (restricted _ _ (encode_degree x) (encode_degree y) (encode_im x) (encode_im y) h).imp
      (encode_zero x) (encode_zero y)

theorem feasible : Feasible ℝ 7 12 := ⟨family,hermitian,retrieves⟩

theorem upper : minimum ℝ 7 ≤ 12 := minimum_le feasible

def extended (x y : Vec 8) : Vec 13 :=
  Fin.snoc (R (cubic x * cubic y)) (x 6 * y 7 + x 7 * y 6)

def family8 : Family ℝ 8 13 := matrices extended

theorem symmetric8 (u v : Vec 8) : extended u v = extended v u := by
  unfold extended
  rw [mul_comm (cubic u)]
  congr 1
  ring

theorem hermitian8 : ∀ j, (family8 j).IsHermitian := matrices_hermitian symmetric8

theorem retrieves8 : Retrieves family8 := by
  apply matrices_retrieves symmetric8
  · intro x y z; funext i
    cases i using Fin.lastCases <;> simp only [extended,Pi.add_apply,Fin.snoc_last,Fin.snoc_castSucc] <;> simp [add_mul]; ring
  · intro r x y; funext i
    cases i using Fin.lastCases <;> simp only [extended,Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc] <;> simp; ring
  · intro x y h
    have hr : R (cubic x * cubic y) = 0 := by
      funext i
      simpa [extended] using congrFun h i.castSucc
    have he : x 6 * y 7 + x 7 * y 6 = 0 := by
      simpa only [extended, Fin.snoc_last, Pi.zero_apply] using congrFun h (Fin.last 12)
    have hl : (L (cubic x) * L (cubic y)).im = 0 := by
      rw [L_cubic,L_cubic]
      norm_num [Complex.mul_im, Complex.mul_re]
      linear_combination 7225*he
    exact (nonsingular _ _ (cubic_degree x) (cubic_degree y) hr hl).imp
      (cubic_zero x) (cubic_zero y)

theorem feasible8 : Feasible ℝ 8 13 := ⟨family8,hermitian8,retrieves8⟩

/-- Existence on some real hyperplane of complex cubics, using only quotient outputs. -/
def onHyperplane (m : ℕ) : Prop :=
  ∃ (Q : ℂ[X] →ₗ[ℝ] Vec m) (l : ℂ[X] →ₗ[ℂ] ℂ),
    (∃ p : ℂ[X], p.natDegree ≤ 3 ∧ (l p).im ≠ 0) ∧
    ∀ f g : ℂ[X], f.natDegree ≤ 3 → g.natDegree ≤ 3 →
      (l f).im = 0 → (l g).im = 0 → Q (f*g) = 0 → f = 0 ∨ g = 0

/-- Number of quotient outputs plus one arbitrary real symmetric bilinear form. -/
def withExtra (n : ℕ) : Prop :=
  ∃ (m : ℕ) (Q : ℂ[X] →ₗ[ℝ] Vec m) (B : Sextic.Extra), n = m + 1 ∧
    (∀ f g, B f g = B g f) ∧
    ∀ f g : ℂ[X], f.natDegree ≤ 3 → g.natDegree ≤ 3 →
      Q (f*g) = 0 → B f g = 0 → f = 0 ∨ g = 0

theorem hyperplane_exact : IsLeast {m | onHyperplane m} 12 := by
  constructor
  · refine ⟨R, L, ⟨C 1, by simp, ?_⟩, restricted⟩
    simp only [L_apply, coeff_C]; norm_num [c, Complex.mul_im, Complex.mul_re, Complex.div_re, Complex.div_im]
  · rintro n ⟨Q',l,_,h⟩
    by_contra! hn
    obtain ⟨f,g,hf,hg,df,dg,lf,lg,hq⟩ := Sextic.hyperplane_obstruction (by omega : n ≤ 11) Q' l
    exact (h _ _ df dg lf lg hq).elim hf hg

def extraForm : Sextic.Extra :=
  LinearMap.mk₂ ℝ (fun f g => (L f * L g).im)
    (by intros; simp [add_mul]) (by intros; simp; ring)
    (by intros; simp [mul_add]) (by intros; simp; ring)

theorem extra_exact : IsLeast {n | withExtra n} 13 := by
  constructor
  · refine ⟨12,R,extraForm,rfl,?_,nonsingular⟩
    intro f g
    change (L f * L g).im = (L g * L f).im
    rw [mul_comm]
  · rintro n ⟨m,Q',B,rfl,hB,h⟩
    by_contra! hn
    obtain ⟨f,g,hf,hg,df,dg,hq,hb⟩ := Sextic.extra_obstruction (by omega : m ≤ 11) Q' B hB
    exact (h _ _ df dg hq hb).elim hf hg

#print axioms hermitian
#print axioms retrieves
#print axioms feasible
#print axioms upper
#print axioms hermitian8
#print axioms retrieves8
#print axioms feasible8
#print axioms hyperplane_exact
#print axioms extra_exact

end FR11.Colbrook
