module
public import SP03.SmallValue

/-! Count with multiplicity after specializing the bivariate eliminant.
The reduction takes place only after the generic factorization in Hahn series. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Ray Gauge.Plane.Pole Polynomial
open scoped Polynomial.Bivariate
set_option maxHeartbeats 850000
attribute [local instance 2000] HahnSeries.instAlgebra

variable {m : ℕ} {U : ComplexMat m} {P : ℂ[X][Y]} {e : ℂ}

theorem specialize (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P) (c : ℂ) :
    ∃ v : Fin (edDegree m) ≃ {Z // critical ((parameter + HahnSeries.C c) • datum U) Z},
    P.map (evalRingHom c) =
      valueProduct (fun i => (value ((parameter + HahnSeries.C c) • datum U) (v i).val).coeff 0) := by
  obtain ⟨φ,k⟩ := specialize_line a (translated_trans c)
  obtain ⟨v,h⟩ := line_split a (translated_trans c) k
  refine ⟨v,?_⟩
  let w (j : Fin (edDegree m)) : integral :=
    ⟨value ((parameter+HahnSeries.C c) • datum U) (v j).val,finite_price a c (v j).property⟩
  let R := ∏ j, (X-C (w j))
  have u : R.map integral.subtype = sectionAt (parameter + HahnSeries.C c) P := by
    unfold R
    rw [b (translated_trans c) k,h,valueProduct,Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.map_sub,map_X,map_C]
    rfl
  have g : P.map (evalRingHom c) = R.map reduction := by
    ext i
    obtain ⟨z,y,d⟩ := translated_eval c (P.coeff i)
    have j : R.coeff i=z := Subtype.ext (by
      change integral.subtype (R.coeff i)=_
      rw [← Polynomial.coeff_map,u,section_coeff,y])
    rw [Polynomial.coeff_map,Polynomial.coeff_map,j,d]
    rfl
  rw [g,valueProduct,show R = _ from rfl,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub,map_X,map_C]
  rfl

theorem mult_product {ι : Type} [Fintype ι] (v : ι → ℂ) (z : ℂ) :
    rootMultiplicity z (valueProduct v) = Nat.card {i // v i=z} := by
  classical
  have k : (valueProduct v).roots = Finset.univ.val.map v := by
    rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map v),Multiset.map_map]
    rfl
  rw [← count_roots,k,Multiset.count_map,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [eq_comm (a:=z)]; rfl

theorem at_zero (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P) :
    ∃ v : Fin (edDegree m) ≃ {Z // critical (scale (datum U)) Z},
    P.map (evalRingHom 0) =
      valueProduct (fun i => (value (scale (datum U)) (v i).val).coeff 0) := by
  have h := specialize a b 0
  rw [map_zero,add_zero] at h
  exact h

theorem extreme_multiplicity (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P)
    (s : e*e=1) : rootMultiplicity (extreme m e) (P.map (evalRingHom 0)) = 2^m := by
  obtain ⟨v,h⟩ := at_zero a b
  rw [h,mult_product]
  let T := {i // (value (scale (datum U)) (v i).val).coeff 0 = extreme m e}
  let f : T → Sector U e := fun i =>
    ⟨(v i.val).val,(v i.val).property,(extreme_iff s a (v i.val).property).mp i.property⟩
  have g : Function.Bijective f := by
    constructor
    · intro i j w
      have t := congrArg Subtype.val w
      exact Subtype.ext (v.injective (Subtype.ext t))
    rintro ⟨Z,c,l,r⟩
    obtain ⟨i,w⟩ := v.surjective ⟨Z,c⟩
    have t := congrArg Subtype.val w
    exact ⟨⟨i,by rw [w]; exact (extreme_iff s a c).mpr ⟨l,r⟩⟩,
      Subtype.ext t⟩
  obtain ⟨j⟩ := sector_count a s
  exact (Nat.card_congr ((Equiv.ofBijective f g).trans j)).trans (Nat.card_fin _)

theorem rank_four (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P) (k : m=4) :
    rootMultiplicity 8 (P.map (evalRingHom 0)) = 16 ∧
    rootMultiplicity (-8) (P.map (evalRingHom 0)) = 16 := by
  subst m
  constructor
  · rw [← show extreme 4 1=8 by norm_num [extreme]]
    exact extreme_multiplicity a b (by norm_num)
  · rw [← show extreme 4 (-1)= -8 by norm_num [extreme]]
    exact extreme_multiplicity a b (by norm_num)

end SP03.Series.Small
end
