module
public import SP03.InitialValues

/-! The complete initial polynomial, before removing any repeated
roots. The natural powers come from actual distinct Hahn lifts. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m : ℕ} {U : ComplexMat m}

abbrev Tree (m : ℕ) :=
  Σ r : Fin (m+1), Fin (centreCount m r.val) × Fin (2^(m-r.val))

theorem tree_card (m : ℕ) : Fintype.card (Tree m)=edDegree m := by
  rw [degree_centre,Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,mul_comm]

abbrev Indexing (U : ComplexMat m) :=
  ∀ r : Fin (m+1), Fin (centreCount m r.val) ≃ Centre U r.val

def centreOf (b : Indexing U) (i : Tree m) : ComplexMat m :=
  (b i.1 i.2.1).val

theorem enumerate_tree (a : AlgebraicIndependent ℚ (flat U)) (b : Indexing U) :
    ∃ f : Tree m ≃ Branches U, ∀ i, limit (f i).val=centreOf b i := by
  have l (r : Fin (m+1)) (j : Fin (centreCount m r.val)) :
      Nonempty (Fin (2^(m-r.val)) ≃ Above U (b r j).val) := by
    have t := lifts_exact a (b r j).property.1
    rw [(b r j).property.2] at t
    exact ⟨t.some.symm⟩
  let e (r j) := (l r j).some
  let f (i : Tree m) : Branches U :=
    ⟨(e i.1 i.2.1 i.2.2).val,(e i.1 i.2.1 i.2.2).property.1⟩
  have v (i) : limit (f i).val=centreOf b i := (e i.1 i.2.1 i.2.2).property.2
  have inj : Function.Injective f := by
    rintro ⟨r,j,k⟩ ⟨s,l,w⟩ u
    have y : (b r j).val=(b s l).val := (v ⟨r,j,k⟩).symm.trans
      ((congrArg (fun x : Branches U => limit x.val) u).trans (v ⟨s,l,w⟩))
    have t : r=s := Fin.ext ((b r j).property.2.symm.trans
      ((congrArg Matrix.rank y).trans (b s l).property.2))
    subst s
    have q : j=l := (b r).injective (Subtype.ext y)
    subst l
    have q : k=w := (e r j).injective (Subtype.ext (congrArg (fun x : Branches U => x.val) u))
    subst w
    rfl
  obtain ⟨g⟩ := (show Nonempty (Branches U ≃ Fin (edDegree m)) from count a)
  let := Fintype.ofEquiv (Fin (edDegree m)) g.symm
  have card := (tree_card m).trans ((Fintype.card_congr g).trans (Fintype.card_fin _)).symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩),v⟩

theorem integral_price (a : AlgebraicIndependent ℚ (flat U)) (x : Branches U) :
    ∃ t : integral, t.val=value (datum U) (scale x.val) ∧
      reduction t=value U (limit x.val) := by
  obtain ⟨A,e,k⟩ := integral_represent ((integral_scale a x.property).sub (datum_low U))
  have h (f : integral →+* F) : f (Aᵀ*A).trace=((A.map f)ᵀ*A.map f).trace := by
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Matrix.map_apply,map_sum,map_mul]
  refine ⟨(Aᵀ*A).trace,?_,?_⟩
  · exact (h integral.subtype).trans (by rw [e]; rfl)
  · have z : reduction (Aᵀ*A).trace=((A.map reduction)ᵀ*A.map reduction).trace := by
      simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Matrix.map_apply,map_sum,map_mul]
    rw [z,k,part_sub,part_data]
    rfl

def initialProduct (m : ℕ) : Polynomial (DataField m) :=
  ∏ r : Fin (m+1), (factor (Nat.le_of_lt_succ r.isLt))^(2^(m-r.val))

theorem initial_split [Algebra (DataField m) ℂ] (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i) (b : Indexing U) :
    (initialProduct m).map (algebraMap (DataField m) ℂ)=
      valueProduct (fun i : Tree m => value U (centreOf b i)) := by
  rw [initialProduct,Polynomial.map_prod,valueProduct,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Polynomial.map_pow,factor_product a g _ (b r),valueProduct,Fintype.prod_prod_type,
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by
    let z := X - C (value U (b r i).val)
    change z ^ (2^(m-r.val)) = ∏ _ : Fin (2^(m-r.val)), z
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem initial_factorization (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2)
    (ψ : DataField m →+* ℂ) (k : ∀ i, ψ (dataVar m i)=flat U i) :
    ∃ P : Polynomial integral, P.map integral.subtype=blowup φ ∧
      P.map reduction=(initialProduct m).map ψ := by
  let := ψ.toAlgebra
  let b : Indexing U := fun r => (centre_spec a r.val).some.symm
  obtain ⟨f,u⟩ := enumerate_tree a b
  choose t v w using fun i => integral_price a (f i)
  refine ⟨∏ i, (Polynomial.X - Polynomial.C (t i)),?_,?_⟩
  · have e := split_values (blowup_monic φ) (fun i => value (datum U) (scale (f i).val))
      ((price_inj a).comp f.injective) ((blowup_degree φ).trans (tree_card m).symm)
      (fun i => blowup_root φ g (f i).property)
    rw [e,valueProduct,Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub,map_X,map_C]; simp [v]
  · have e : (initialProduct m).map ψ=valueProduct (fun i : Tree m => value U (centreOf b i)) :=
      initial_split a k b
    rw [e,valueProduct,Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub,map_X,map_C,w,u]

end SP03.Series
end
