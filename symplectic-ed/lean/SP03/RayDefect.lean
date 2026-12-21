module
public import SP03.RayDrop
public import SP03.Parity

/-! A parity argument determines the exact loss for every central value, including the maximal rank stratum. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D Z : ComplexMat m} {h : ℂ} {P : ℂ[X][Y]}

theorem scale_even (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (h : ℂ) : Even (levelPoly P h).natDegree := by
  let A := {s : F // (levelPoly P h).IsRoot s}
  have minus (s : A) : (levelPoly P h).IsRoot (-s.val) := by
    have t := root_trans a b s.property
    have n : Transcendental ℂ (-s.val) := fun g => t (by simpa using g.neg)
    obtain ⟨φ,k⟩ := specialize_line a t
    obtain ⟨ψ,w⟩ := specialize_line a n
    rw [IsRoot.def,level_at,b n w,← line_even a t k w,← b t k,show (-s.val)^2=s.val^2 by ring,← level_at]
    exact s.property
  let f (x : A) : A := ⟨_,minus x⟩
  obtain ⟨e⟩ := scale_roots a b h
  apply even_involution (fun i => e (f (e.symm i)))
  · intro i
    dsimp only
    rw [e.symm_apply_apply,show f (f (e.symm i))=e.symm i from Subtype.ext (neg_neg _),
      e.apply_symm_apply]
  intro i w
  have k : f (e.symm i)=e.symm i := e.injective (w.trans (e.apply_symm_apply i).symm)
  have n : -(e.symm i).val=(e.symm i).val := congrArg Subtype.val k
  exact (root_trans a b (e.symm i).property).ne_zero (neg_eq_self.mp n)

open Classical in
theorem contact_bounds (a : AlgebraicIndependent ℚ (flat D)) (c : central D Z)
    (e : Fin (edDegree m) ≃ Branches D) :
    let l := ∑ i, lost (value D Z) (e i)
    2^(m-Z.rank) ≤ l ∧ l ≤ 2^(m-Z.rank)+1 := by
  let H := Finset.univ.filter (fun i => limit (e i).val=Z)
  let K := H.filter (fun i => (scaledValue (e i)).coeff 1=0)
  have v : H.card=2^(m-Z.rank) := by
    let f : {i // limit (e i).val=Z} ≃ {x : Branches D // limit x.val=Z} :=
      Equiv.subtypeEquiv e fun i => Iff.rfl
    let g : {x : Branches D // limit x.val=Z} ≃ Above D Z :=
      { toFun := fun x => ⟨_,x.val.property,x.property⟩
        invFun := fun x => ⟨⟨_,x.property.1⟩,x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    obtain ⟨p⟩ := lifts_exact a c
    have w := Fintype.card_congr ((f.trans g).trans p)
    rwa [Fintype.card_subtype,Fintype.card_fin] at w
  have j : K.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i u k t
    obtain ⟨s,y⟩ := Finset.mem_filter.mp u
    obtain ⟨r,z⟩ := Finset.mem_filter.mp t
    by_contra n
    apply price_first a (e.injective.ne n)
      ((Finset.mem_filter.mp s).2.trans (Finset.mem_filter.mp r).2.symm)
    rw [HahnSeries.coeff_sub,y,z,sub_self]
  have w : ∑ i, lost (value D Z) (e i) = H.card + K.card := by
    have u : ∑ i, lost (value D Z) (e i) = (∑ i ∈ H, (1:ℕ)) + ∑ _i ∈ K, 1 := by
      conv_rhs => rhs; unfold K; rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      unfold H
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have q : value D (limit (e i).val) = value D Z ↔ limit (e i).val=Z :=
        ⟨centre_value_injective a (central_at a (e i).property) c,fun h => by rw [h]⟩
      rw [lost,if_congr q rfl rfl]
      split_ifs <;> rfl
    simpa using u
  dsimp only
  omega


def dropAt (m r : ℕ) := if r=m then 2 else 2^(m-r)

theorem defect_at (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (c : central D Z) :
    (levelPoly P (value D Z)).natDegree+dropAt m Z.rank=2*edDegree m := by
  obtain ⟨e,g⟩ := loss_formula a b (value D Z)
  obtain ⟨l,k⟩ := contact_bounds a c e
  obtain ⟨n,r⟩ := scale_even a b (value D Z)
  rw [dropAt]
  split
  next h =>
    rw [h,tsub_self,pow_zero] at l k
    omega
  next h =>
    obtain ⟨d,o⟩ := Nat.exists_eq_succ_of_ne_zero (show m-Z.rank≠0 by
      have := rank_bound c; omega)
    rw [o,pow_succ] at l k ⊢
    omega

theorem outside (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (u : ∀ Z, central D Z → value D Z ≠ h) : (levelPoly P h).natDegree=2*edDegree m := by
  obtain ⟨e,g⟩ := loss_formula a b h
  have z (i) : lost h (e i)=0 := by
    rw [lost,ite_eq_right (u _ (central_at a (e i).property))]
  simpa only [z,Finset.sum_const_zero,add_zero] using g

theorem defective_iff (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P) (h : ℂ) :
    (levelPoly P h).natDegree<2*edDegree m ↔ ∃ Z, central D Z ∧ value D Z=h := by
  constructor
  · intro n
    by_contra w
    push Not at w
    exact n.ne (outside a b w)
  rintro ⟨Z,c,rfl⟩
  have d := defect_at a b c
  have y : 0<dropAt m Z.rank := by unfold dropAt; split <;> positivity
  omega

end SP03.Series.Ray
end
