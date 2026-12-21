module
public import SP03.RayEven

/-! The leading terms of the scalar pencil are determined by the central eliminants. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {i : ℕ} {P : Polynomial ℂ}

theorem at_infinity (P : Polynomial ℂ) {n : ℕ} (x : integral)
    (h : x.val=aeval parameter⁻¹ P * parameter^n) :
    P.natDegree≤n ∧ reduction x=P.coeff n := by
  let t : integral := ⟨parameter,order_laws.monotone (zero_le_one : (0:ℤ)≤1) p_mem⟩
  have u : reduction t=0 := by
    change (HahnSeries.single (1:ℚ) (1:ℂ)).coeff 0=0
    simp
  obtain ⟨y,f,g⟩ := eval_over P.reverse
  rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse] at g
  have e : y.val=aeval parameter⁻¹ P * parameter^P.natDegree := by
    let := invertibleOfNonzero (inv_ne_zero nonzero)
    have q := eval₂_reverse_mul_pow (algebraMap ℂ F) parameter⁻¹ P
    rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ nonzero)] at q
    rw [f,aeval_def,aeval_def]
    exact q
  have bound : P.natDegree ≤ n := by
    by_contra! l
    have r : y=x*t^(P.natDegree-n) := by
      apply Subtype.ext
      rw [e,Subring.coe_mul,Subring.coe_pow,h,mul_assoc,show t.val=parameter from rfl,
        ← pow_add,Nat.add_sub_of_le l.le]
    have z : P.leadingCoeff=0 := by
      rw [← g,r,map_mul,map_pow,u,zero_pow (by omega),mul_zero]
    rw [leadingCoeff_eq_zero.mp z,natDegree_zero] at l
    omega
  refine ⟨bound,?_⟩
  have r : x=y*t^(n-P.natDegree) := by
    apply Subtype.ext
    rw [h,Subring.coe_mul,Subring.coe_pow,e,mul_assoc,show t.val=parameter from rfl,
      ← pow_add,Nat.add_sub_of_le bound]
  rw [r,map_mul,map_pow,g,u]
  rcases bound.eq_or_lt with l|l
  · rw [← l,tsub_self,pow_zero,mul_one,coeff_natDegree]
  rw [zero_pow (by omega),mul_zero,coeff_eq_zero_of_natDegree_lt l]

theorem degree_top (a : AlgebraicIndependent ℚ (flat D)) (ψ : DataField m →+* ℂ)
    (k : ∀ i, ψ (dataVar m i)=flat D i)
    (h : Represents D ((distanceEliminant m).coeff i) (expand ℂ 2 P)) :
    P.natDegree ≤ edDegree m-i ∧ P.coeff (edDegree m-i) = ψ ((initialProduct m).coeff i) := by
  obtain ⟨φ,g⟩ := blowup_embedding a
  obtain ⟨R,e,z⟩ := initial_factorization a φ g ψ k
  have t : Transcendental ℂ parameter⁻¹ := fun n => parameter_trans (IsAlgebraic.inv_iff.mp n)
  have w : (R.coeff i).val = aeval parameter⁻¹ (expand ℂ 2 P)*parameter^((edDegree m-i)*2) := by
    change integral.subtype (R.coeff i)=_
    rw [← Polynomial.coeff_map,e,blowup,coeff_scaleRoots,natDegree_map,eliminant_degree,
      Polynomial.coeff_map,h t g,← pow_mul,mul_comm 2]
  obtain ⟨b,l⟩ := at_infinity _ (R.coeff i) w
  rw [natDegree_expand] at b
  rw [← Polynomial.coeff_map,z,Polynomial.coeff_map,coeff_expand_mul (by decide : 0<2)] at l
  exact ⟨by omega,l.symm⟩


theorem centre_price (a : AlgebraicIndependent ℚ (flat D)) (hm : 0<m)
    {Z : ComplexMat m} (c : central D Z) : Transcendental ℚ (value D Z) := by
  intro h
  have r : D=Z := by
    ext i j
    obtain ⟨d,w⟩ := independent_free a (flat (Matrix.single i j 1))
    have f : md d D=Matrix.single i j 1 := Matrix.ext fun k l => w (k,l)
    have v := constant_iff.mp h d
    rw [central_envelope c,f,pairing,trace_mul_comm,trace_single_mul,one_smul,
      transpose_apply,Matrix.sub_apply] at v
    exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (by norm_num))
  subst Z
  have t := (simple_independent a).1
  have g : IsUnit Dᵀ.det := by rw [det_transpose]; exact t
  have u := congrArg (fun A => Dᵀ⁻¹ * A * D⁻¹) c.1.1
  simp only [Matrix.mul_assoc,mul_nonsing_inv _ t,mul_one,mul_zero,zero_mul] at u
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ g,one_mul] at u
  have j : std m ℂ * std m ℂ= -1 := std_square
  rw [u,zero_mul,eq_comm,neg_eq_zero] at j
  let i : Idx m := Sum.inl ⟨0,hm⟩
  exact one_ne_zero (by simpa using congrArg (fun A : ComplexMat m => A i i) j : (1:ℂ)=0)

theorem top_nonzero (a : AlgebraicIndependent ℚ (flat D)) (hm : 0<m)
    (ψ : DataField m →+* ℂ) (k : ∀ i, ψ (dataVar m i)=flat D i) :
    ψ ((initialProduct m).coeff 0) ≠ 0 := by
  let := ψ.toAlgebra
  let b : Indexing D := fun r => (centre_spec a r.val).some.symm
  have w : (initialProduct m).map ψ =
      valueProduct (fun i : Tree m => value D (centreOf b i)) := initial_split a k b
  rw [← Polynomial.coeff_map,w,coeff_zero_eq_eval_zero,valueProduct,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero]
  exact (centre_price a hm (b i.1 i.2.1).property.1).ne_zero

theorem exact_degree (a : AlgebraicIndependent ℚ (flat D)) (hm : 0<m)
    (h : Represents D ((distanceEliminant m).coeff 0) (expand ℂ 2 P)) :
    P.natDegree=edDegree m := by
  obtain ⟨ψ,k⟩ := embed_data a
  have v := degree_top a ψ k h
  rw [tsub_zero] at v
  exact le_antisymm v.1 (le_natDegree_of_ne_zero (v.2.symm ▸ top_nonzero a hm ψ k))

end SP03.Series.Ray
end
