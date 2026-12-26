module
public import SP03.SymPlaceProject

/-! Boundedness of one symmetric lift suffices. Powers of the products of the
linear factors on its geometric support kill the full, possibly nonreduced algebra. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module Series.Gauge.Plane.Pole
set_option maxHeartbeats 1500000

variable {n : ℕ} {R k : Type} [CommRing R] [Field k] {x : Params}
abbrev coords (x : Params) (i : Entry 4) := coord x i.1 i.2
def Bounded (j : R →+* ℂ) (x : Params) : Prop :=
  ∀ Y, critical (data x) Y → ∀ i l, ∃ z, j z = Y i l

section
variable [Algebra R ℂ]

theorem bounded_integral (a : AlgebraicIndependent ℚ x)
    (h : Bounded (algebraMap R ℂ) x) (i : Entry 4) :
    IsIntegral R (coords x i) := by
  classical
  let Z := {Y // critical (data x) Y}
  let : Finite Z := finite_fiber a
  let := Fintype.ofFinite Z
  choose u t using fun y : Z => h y.val y.property i.1 i.2
  let g : Polynomial R := ∏ y, (Polynomial.X - Polynomial.C (u y))
  have m : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  let q : polys ℂ := ∏ y : Z, (X i - C (flat y.val i))
  have v : q ∈ (ideal (data x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ),mem_vanishingIdeal_iff]
    intro y b
    have c : critical (data x) (matrixOf y) := by
      apply (complex_equations _ _).mpr
      ext j k
      have l := mem_zeroLocus_iff.mp b (PrimeFiber.equations (data x) (j,k))
        (Ideal.subset_span ⟨(j,k),rfl⟩)
      rw [aeval_eq_eval] at l
      exact (poly_eq (matrixOf y) (data x) (j,k)).symm.trans l
    let z : Z := ⟨matrixOf y,c⟩
    unfold q
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ z)
    rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply]
    exact sub_self _
  obtain ⟨d,r⟩ := v
  refine ⟨g ^ d,m.pow d,?_⟩
  have e : Polynomial.aeval (coords x i) g = Q x q := by
    unfold g q
    rw [map_prod,map_prod]
    refine Finset.prod_congr rfl (fun y _ => ?_)
    rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,map_sub,
      IsScalarTower.algebraMap_apply R ℂ (A x),t]
    rfl
  change Polynomial.aeval (coords x i) (g^d) = 0
  rw [map_pow,e,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr r

theorem ev_map (q : polys R) :
    ev (coords x) q = Q x (MvPolynomial.map (algebraMap R ℂ) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [ev,aeval_C,MvPolynomial.map_C,IsScalarTower.algebraMap_apply R ℂ (A x)]
    rfl
  | add _ _ a b => rw [map_add,a,b,map_add,map_add]
  | mul_X q i h =>
    rw [map_mul,h,map_mul,MvPolynomial.map_X,map_mul,ev,aeval_X]
    rfl

theorem dense (S : Submodule ℂ (A x)) (h : ∀ q : polys R, ev (coords x) q ∈ S) : S = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (ideal (data x)) y
  change Q x q ∈ S
  rw [q.as_sum,map_sum]
  refine S.sum_mem fun s _ => ?_
  rw [monomial_eq,← MvPolynomial.smul_eq_C_mul,map_smul]
  apply S.smul_mem
  have v := h (∏ i ∈ s.support, X i ^ s i)
  rw [ev_map] at v
  simpa only [Finsupp.prod,map_prod,map_pow,MvPolynomial.map_X] using v
end

theorem specialize (j : R →+* ℂ) (f : R →+* k) (s : Function.Surjective f)
    (r : RingHom.ker f ≤ Ring.jacobson R) (u : IsUnit (8 : R))
    {y : Label → R} (a : AlgebraicIndependent ℚ (j ∘ y))
    (h : Bounded j (j ∘ y)) (c : RankAtMost (data (f ∘ y)) n) :
    finrank ℂ (joint (j ∘ y)) ≤ n := by
  let : Algebra R ℂ := j.toAlgebra
  let x := j ∘ y
  rw [← map_data] at c
  obtain ⟨b,l⟩ := c
  choose p t using fun i => MvPolynomial.map_surjective f s (b i)
  have z : ideal (data y) ≤ RingHom.ker (ev (R:=R) (coords x)) := by
    intro q v
    rw [RingHom.mem_ker,ev_map]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have w := Ideal.mem_map_of_mem (MvPolynomial.map j) v
    rw [map_ideal,map_data] at w
    exact w
  refine rank_lift s r u z (bounded_integral (R:=R) a h) (dense (R:=R))
    (projector x) (joint x) (in_joint x) (fun _ hy => anti_mul hy) (cut R) ?_ p ?_
  · intro q
    rw [ev_map,map_cut,projected,ev_map]
    rfl
  intro q
  simp only [map_cut,t]
  exact l _

theorem finish (j : R →+* ℂ) (f : R →+* k) (s : Function.Surjective f)
    (r : RingHom.ker f ≤ Ring.jacobson R) (u : IsUnit (8 : R))
    {y : Label → R} (a : AlgebraicIndependent ℚ (j ∘ y))
    (h : Bounded j (j ∘ y)) (c : RankAtMost (data (f ∘ y)) 3652) :
    GenericCount 4 31392 := (exact_iff_joint a).mpr (specialize j f s r u a h c)

#print axioms specialize
#print axioms finish

end SP03.SymmetricCut.Place
end
