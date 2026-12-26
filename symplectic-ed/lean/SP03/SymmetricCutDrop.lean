module
public import SP03.SymmetricCutRows

/-! Reducing one variable by a monic annihilator and selecting the last coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.QuadSpan
open Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {ι R : Type} [CommRing R]
open scoped Polynomial
variable [DecidableEq ι]

def along (i : ι) : Polynomial R →+* S ι R := Polynomial.eval₂RingHom C (X i)
def separated (p : ι → Polynomial R) (i : ι) := along i (p i)

theorem lift_along (i : ι) (p : Polynomial R) :
    liftVar i (along i p) = p.map C := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => rw [map_add,map_add,h,k,Polynomial.map_add]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,along,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,map_mul,map_pow,
      liftC,liftX,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
    simp

theorem lift_other (p : ι → Polynomial R) (i j : ι) (h : j≠i) :
    liftVar i (separated p j) = Polynomial.C (separated p j) := by
  unfold separated
  induction p j using Polynomial.induction_on' with
  | add _ _ u v => rw [map_add,map_add,u,v,map_add]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,along,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,map_mul,map_pow,
      liftC,liftX,map_mul,map_pow]
    simp [h]

def take (i : ι) (p : Polynomial R) (f : S ι R) : S ι R :=
  (liftVar i f %ₘ p.map C).coeff (p.natDegree-1)

theorem take_add (i : ι) (p : Polynomial R) (f g : S ι R) :
    take i p (f+g)=take i p f + take i p g := by
  simp only [take,map_add,Polynomial.add_modByMonic,Polynomial.coeff_add]

theorem take_mul {f : S ι R} {i : ι} (p : Polynomial R)
    (h : liftVar i f=Polynomial.C f) (g : S ι R) : take i p (f*g)=f*take i p g := by
  rw [take,map_mul,h,← Polynomial.smul_eq_C_mul,Polynomial.smul_modByMonic,
    AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  rfl

theorem take_same {p : Polynomial R} (b : p.Monic) (i : ι) (f : S ι R) :
    take i p (along i p * f) = 0 := by
  rw [take,map_mul,lift_along,(Polynomial.modByMonic_eq_zero_iff_dvd (b.map C)).mpr
    (dvd_mul_right _ _),Polynomial.coeff_zero]

theorem take_ideal [Fintype ι] {p : ι → Polynomial R} (b : ∀ i, (p i).Monic) (i : ι) {f : S ι R}
    (h : f ∈ J (separated p)) : take i (p i) f ∈ J (separated p) := by
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have e (s : Finset ι) : take i (p i) (∑ j ∈ s, a j * separated p j) =
      ∑ j ∈ s, take i (p i) (a j * separated p j) := by
    induction s using Finset.induction_on with
    | empty => simp [take]
    | @insert j s g u => rw [Finset.sum_insert g,Finset.sum_insert g,take_add,u]
  rw [e]
  apply Ideal.sum_mem
  intro j _
  rw [mul_comm]
  by_cases k : j=i
  · subst j
    rw [separated,take_same (b i)]
    exact Ideal.zero_mem _
  rw [take_mul _ (lift_other p i j k)]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j,rfl⟩)

end SP03.QuadSpan
end
