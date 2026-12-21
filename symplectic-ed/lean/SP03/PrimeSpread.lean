module
public import SP03.PrimeSymbolic

/-! Clearing the coordinate and Jacobian identities over the integers.
The resulting ideal memberships are uniform in every data coordinate. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


open scoped nonZeroDivisors
variable {n : ℕ}
theorem integral_row (i : Entry m) :
    ∃ d : Base m, d ≠ 0 ∧ ∃ n, ∃ a : Fin n → Base m,
      powerRow i d a ∈ ideal (universal m) := by
  let := (includeBase m).toAlgebra
  have : IsFractionRing (Base m) (DataField m) := base_fract m
  obtain ⟨n,a,h⟩ := entry_relation i
  obtain ⟨d,g⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Base m)) a
  choose b t using g
  let f := algebraMap (Base m) (DataField m)
  have t₀ (j) : f (b j) = f d * a j := by rw [show f (b j) = _ from t j,Algebra.smul_def]
  have l : MvPolynomial.map f (powerRow i d.val b) = C (f d) * powerRow i 1 a := by
    simp only [powerRow,map_add,map_mul,map_sum,map_C,map_pow,map_X,map_one,one_mul,
      mul_add,Finset.mul_sum,t₀,mul_assoc]
  obtain ⟨c,z,s⟩ := clear_ideal (K:=DataField m) (U:=universal m) (q:=powerRow i d.val b)
    (l.symm ▸ Ideal.mul_mem_left (ideal (dataOver m)) _ h)
  refine ⟨c*d.val,mul_ne_zero z (nonZeroDivisors.ne_zero d.property),n,fun j => c*b j,?_⟩
  simpa only [powerRow,map_mul,mul_add,Finset.mul_sum,mul_assoc] using s

theorem integral_inverse (m : ℕ) :
    ∃ d : Base m, d ≠ 0 ∧ ∃ b : Pol m (Base m),
      determinant (universal m) * b - C d ∈ ideal (universal m) := by
  let := (includeBase m).toAlgebra
  have : IsFractionRing (Base m) (DataField m) := base_fract m
  obtain ⟨z,t⟩ := isUnit_iff_exists_inv.mp (generic_det m)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  have s : determinant (dataOver m) * a - 1 ∈ ideal (dataOver m) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_mul,map_one,t,sub_self])
  obtain ⟨d,nd,b,w⟩ := clear_coeff (R:=Base m) a
  let f := algebraMap (Base m) (DataField m)
  have e : MvPolynomial.map f (determinant (universal m))=determinant (dataOver m) := by
    rw [determinant,RingHom.map_det,jac_map,(change_data f (universal m)).1,
      (change_data f (universal m)).2]
    rfl
  have q : MvPolynomial.map f (determinant (universal m)*b-C d) ∈ ideal (dataOver m) := by
    rw [map_sub,map_mul,e,map_C,show MvPolynomial.map f b=C (f d)*a from w,mul_left_comm]
    simpa only [mul_sub,mul_one] using Ideal.mul_mem_left _ (C (f d)) s
  obtain ⟨c,nc,h⟩ := clear_ideal (K:=DataField m) (U:=universal m) q
  refine ⟨c*d,mul_ne_zero nc nd,C c*b,?_⟩
  rw [mul_sub,mul_left_comm] at h
  rwa [map_mul]

theorem specialized_inverse {d : Base m} {b : Pol m (Base m)}
    (h : determinant (universal m) * b - C d ∈ ideal (universal m))
    (φ : Base m →+* K) (n : φ d ≠ 0) : UnitJac (φ.mapMatrix (universal m)) := by
  have e := Ideal.mem_map_of_mem (MvPolynomial.map φ) h
  rw [map_ideal,map_sub,map_mul,map_C,determinant,RingHom.map_det,jac_map,
    (change_data φ (universal m)).1,(change_data φ (universal m)).2] at e
  have z := Ideal.Quotient.eq_zero_iff_mem.mpr e
  rw [map_sub,map_mul,sub_eq_zero] at z
  exact isUnit_of_mul_isUnit_left (z.symm ▸ (((isUnit_iff_ne_zero.mpr n).map C).map
    (Ideal.Quotient.mk (ideal (φ.mapMatrix (universal m))))))

end SP03.PrimeFiber
