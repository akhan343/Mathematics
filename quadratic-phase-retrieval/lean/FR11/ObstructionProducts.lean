module
public import FR11.Obstruction
public import FR11.ObstructionGeneral

/-!
# Real-linear quotients of multiplication of complex polynomials

In degree n, at least 4n product outputs are necessary on every real
hyperplane. The same obstruction applies on the full space with one
arbitrary additional real symmetric bilinear measurement.
-/
@[expose] public section
noncomputable section
namespace FR11.Products
open Finset Polynomial Complex
open scoped ComplexConjugate
open FR11.Sextic (Extra reciprocal rotate)
variable {n : ℕ}

theorem continuous_linear_poly {T : Type} [TopologicalSpace T] {f : T → ℂ[X]}
    (L : ℂ[X] →ₗ[ℂ] ℂ) (hf : PolyFamily n f) : Continuous (fun x => L (f x)) := by
  have h (x : T) : L (f x) =
      ∑ i ∈ range (n+1), (f x).coeff i * L (X^i) := by
    conv_lhs => rw [(f x).as_sum_range' (n+1) (Nat.lt_succ_of_le (hf.1 x))]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ => (hf.2 i).mul_const _

def hyperTest (L : ℂ[X] →ₗ[ℂ] ℂ) : SplitTest n where
  val f g := (L f * L g).im
  symm f g := by rw [mul_comm]
  move c f g := by
    rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm c (L f), mul_assoc]
  odd f g := by rw [map_neg, neg_mul, neg_im]
  cont hf hg := Complex.continuous_im.comp ((continuous_linear_poly L hf).mul
    (continuous_linear_poly L hg))

theorem shift_polys {f g : ℂ[X]} (L : ℂ[X] →ₗ[ℂ] ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (df : f.natDegree ≤ n) (dg : g.natDegree ≤ n)
    (h : (L f * L g).im = 0) :
    ∃ a b : ℂ[X], a ≠ 0 ∧ b ≠ 0 ∧ a.natDegree ≤ n ∧ b.natDegree ≤ n ∧
      (L a).im = 0 ∧ (L b).im = 0 ∧ a * b = f * g := by
  obtain ⟨u,v,he,hu,hv⟩ := reciprocal h
  have hmul : C u * f * (C v * g) = f * g := by
    rw [mul_mul_mul_comm, ← map_mul, he, map_one, one_mul]
  have hn := mul_ne_zero_iff.mp (hmul.symm ▸ (mul_ne_zero hf hg) :
    C u * f * (C v * g) ≠ 0)
  refine ⟨C u * f,C v * g,hn.1,hn.2,(natDegree_C_mul_le _ _).trans df,
    (natDegree_C_mul_le _ _).trans dg,?_,?_,hmul⟩
  · rw [← smul_eq_C_mul, map_smul, smul_eq_mul]; exact hu
  · rw [← smul_eq_C_mul, map_smul, smul_eq_mul]; exact hv

/-- No product quotient to fewer than 4n real outputs works on a real hyperplane of
complex polynomials. The case of the zero functional is included. -/
theorem hyperplane_obstruction {m : ℕ} (hm : m < 4*n) (R : ℂ[X] →ₗ[ℝ] Fin m → ℝ)
    (L : ℂ[X] →ₗ[ℂ] ℂ) :
    ∃ f g : ℂ[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
      (L f).im = 0 ∧ (L g).im = 0 ∧ R (f*g) = 0 := by
  obtain ⟨f,g,hf,hg,df,dg,hr,he⟩ := split_obstruction hm R (hyperTest L)
  obtain ⟨a,b,ha,hb,da,db,la,lb,hab⟩ := shift_polys L hf hg df dg he
  exact ⟨a,b,ha,hb,da,db,la,lb,by rw [hab,hr]⟩

/-- One extra scalar extends any successful hyperplane quotient to all polynomials. -/
theorem hyperplane_transfer {m : ℕ} (R : ℂ[X] →ₗ[ℝ] Fin m → ℝ)
    (L : ℂ[X] →ₗ[ℂ] ℂ)
    (valid : ∀ a b : ℂ[X], a.natDegree ≤ n → b.natDegree ≤ n →
      (L a).im = 0 → (L b).im = 0 → R (a*b) = 0 → a = 0 ∨ b = 0)
    (f g : ℂ[X]) (df : f.natDegree ≤ n) (dg : g.natDegree ≤ n)
    (hr : R (f*g) = 0) (he : (L f * L g).im = 0) : f = 0 ∨ g = 0 := by
  by_contra! h
  obtain ⟨a,b,ha,hb,da,db,la,lb,hab⟩ := shift_polys L h.1 h.2 df dg he
  exact (valid a b da db la lb (by rw [hab,hr])).elim ha hb

private theorem expand_complex (z : ℂ) (f : ℂ[X]) :
    C z * f = z.re • f + z.im • (C I * f) := by
  have scal (x : ℝ) (g : ℂ[X]) : x • g = C (x : ℂ) * g := by
    rw [← smul_eq_C_mul, Complex.coe_smul]
  rw [scal, scal, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, Complex.re_add_im]

private theorem continuous_scalars {T : Type} [TopologicalSpace T] (B : Extra)
    {a b : T → ℂ} (ha : Continuous a) (hb : Continuous b) (f g : ℂ[X]) :
    Continuous fun x => B (C (a x) * f) (C (b x) * g) := by
  simp_rw [expand_complex (a _) f, expand_complex (b _) g, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  fun_prop

theorem continuous_extra {T : Type} [TopologicalSpace T] (B : Extra)
    {f g : T → ℂ[X]} (hf : PolyFamily n f) (hg : PolyFamily n g) :
    Continuous (fun x => B (f x) (g x)) := by
  have h (x : T) : B (f x) (g x) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), B (C ((f x).coeff i) * X^i) (C ((g x).coeff j) * X^j) := by
    conv_lhs => rw [(f x).as_sum_range' (n+1) (Nat.lt_succ_of_le (hf.1 x)),
      (g x).as_sum_range' (n+1) (Nat.lt_succ_of_le (hg.1 x))]
    simp only [map_sum, LinearMap.sum_apply, C_mul_X_pow_eq_monomial]
    rw [sum_comm]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_scalars B (hf.2 i) (hg.2 j) _ _

theorem poly_scaled {T : Type} [TopologicalSpace T] {f : T → ℂ[X]}
    (z : ℂ) (hf : PolyFamily n f) : PolyFamily n (fun x => C z * f x) := by
  refine ⟨fun x => (natDegree_C_mul_le _ _).trans (hf.1 x),?_⟩
  intro i
  simp only [coeff_C_mul]
  exact (hf.2 i).const_mul _

/-- Complex-balanced part of a real bilinear form. -/
def balanced (B : Extra) (hs : ∀ f g, B f g = B g f) : SplitTest n where
  val f g := B f g - B (C I * f) (C I * g)
  symm f g := by rw [hs f g, hs (C I * f) (C I * g)]
  move c f g := by
    have h (p : ℂ[X]) : C I * (C c * p) = c.re • (C I * p) - c.im • p := by
      have hc : C I * (C I * p) = -p := by
        rw [← mul_assoc, ← map_mul, I_mul_I, map_neg, map_one, neg_mul, one_mul]
      rw [mul_left_comm, expand_complex c (C I * p), hc, smul_neg, sub_eq_add_neg]
    rw [h, h, expand_complex c f, expand_complex c g]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  odd f g := by simp [mul_neg]; ring
  cont hf hg := (continuous_extra B hf hg).sub
    (continuous_extra B (poly_scaled I hf) (poly_scaled I hg))

/-- Even an arbitrary extra real symmetric bilinear coordinate cannot rescue
a quotient to fewer than 4n outputs on the full realification of the polynomials. -/
theorem extra_obstruction {m : ℕ} (hm : m < 4*n) (R : ℂ[X] →ₗ[ℝ] Fin m → ℝ)
    (B : Extra) (hs : ∀ f g, B f g = B g f) :
    ∃ f g : ℂ[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
      R (f*g) = 0 ∧ B f g = 0 := by
  obtain ⟨f,g,hf,hg,df,dg,hr,he⟩ := split_obstruction hm R (balanced B hs)
  obtain ⟨z,hz,h⟩ := rotate B f g (sub_eq_zero.mp he)
  refine ⟨C z * f,C (conj z) * g,mul_ne_zero (C_ne_zero.mpr hz) hf,
    mul_ne_zero (C_ne_zero.mpr (by simpa using hz)) hg,
    (natDegree_C_mul_le _ _).trans df,(natDegree_C_mul_le _ _).trans dg,?_,h⟩
  rw [mul_mul_mul_comm, ← map_mul, Complex.mul_conj, ← smul_eq_C_mul, Complex.coe_smul,
    map_smul, hr, smul_zero]


/-- Every real hyperplane is given by the vanishing of the imaginary
part of a complex functional. -/
def realize (l : ℂ[X] →ₗ[ℝ] ℝ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun f := ⟨l (C I * f), l f⟩
  map_add' f g := by simp [mul_add,Complex.ext_iff]
  map_smul' c f := by
    have h : C I * (C c * f) = c.re • (C I * f) - c.im • f := by
      have hc : C I * (C I * f) = -f := by
        rw [← mul_assoc, ← map_mul, I_mul_I, map_neg, map_one, neg_mul, one_mul]
      rw [mul_left_comm, expand_complex c (C I * f), hc, smul_neg, sub_eq_add_neg]
    rw [smul_eq_C_mul, h, expand_complex c f]
    simp [Complex.ext_iff, smul_eq_mul]

theorem real_hyperplane_obstruction {m : ℕ} (hm : m < 4*n) (R : ℂ[X] →ₗ[ℝ] Fin m → ℝ)
    (l : ℂ[X] →ₗ[ℝ] ℝ) :
    ∃ f g : ℂ[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
      l f = 0 ∧ l g = 0 ∧ R (f*g) = 0 :=
  hyperplane_obstruction hm R (realize l)

#print axioms hyperplane_obstruction
#print axioms real_hyperplane_obstruction
#print axioms hyperplane_transfer
#print axioms extra_obstruction

end FR11.Products
