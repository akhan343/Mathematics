module
public import SP03.CentreField

/-! Descent of the monic product of the distinct central distances. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r d : ℕ} {U : ComplexMat m}
    {K L : Type} [Field K] [Field L]

def valueProduct {ι : Type} [Fintype ι] (v : ι → L) : Polynomial L :=
  ∏ i, (X-C (v i))

theorem product_change {ι : Type} [Fintype ι] (v : ι → L) (f : L →+* K) :
    (valueProduct v).map f=valueProduct (fun i => f (v i)) := by
  simp only [valueProduct,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]

theorem descend_values [Algebra K L] [IsGalois K L] {ι : Type} [Fintype ι]
    (v : ι → L) (h : Function.Injective v)
    (s : ∀ f : L ≃ₐ[K] L, ∀ i, ∃ j, f (v i)=v j) :
    ∃ p : Polynomial K, p.map (algebraMap K L) = valueProduct v := by
  classical
  apply (lifts_iff_set_range _).mp
  rw [lifts_iff_coeff_lifts]
  intro n
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro f
  choose t b using s f
  have it : Function.Injective t := fun i j e =>
    h (f.injective (by rw [b,b,e]))
  let e := Equiv.ofBijective t ⟨it,Finite.surjective_of_injective it⟩
  have a : (valueProduct v).map f.toRingEquiv.toRingHom = valueProduct v := by
    rw [product_change]
    apply Fintype.prod_equiv e
    intro i
    change X-C (f (v i))=X-C (v (t i))
    rw [b]
  exact (Polynomial.coeff_map f.toRingEquiv.toRingHom n).symm.trans
    (congrArg (fun p => p.coeff n) a)

theorem centre_product [CharZero K] [Algebra K ℂ]
    (a : AlgebraicIndependent ℚ (flat U)) (U₀ : Mat m K)
    (k : (algebraMap K ℂ).mapMatrix U₀=U)
    (e : Fin d ≃ Centre U r) :
    ∃ p : Polynomial K, p.map (algebraMap K ℂ) =
      valueProduct (fun i => value U (e i).val) := by
  let L := ↥(algebraicClosure K ℂ)
  let f := algebraMap L ℂ
  have g : ∀ i, flat U i ∈ Set.range (algebraMap K ℂ) := by
    intro i
    exact ⟨U₀ i.1 i.2,congrArg (fun M => M i.1 i.2) k⟩
  let B : Mat m L := (algebraMap K L).mapMatrix U₀
  let Z (i : Fin d) : Mat m L := of fun j l =>
    ⟨(e i).val j l,mem_algebraicClosure_iff.mpr (central_algebraic a (e i).property.1 g j l)⟩
  have fb : f.mapMatrix B=U := by
    rw [← k]
    ext i j
    exact (IsScalarTower.algebraMap_apply K L ℂ (U₀ i j)).symm
  have fz (i : Fin d) : f.mapMatrix (Z i)=(e i).val := rfl
  let v := fun i => value B (Z i)
  have fv (i) : f (v i)=value U (e i).val := by rw [show v i = _ from rfl,value_change,fb,fz]
  have inj : Function.Injective v := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    apply centre_value_injective a (e i).property.1 (e j).property.1
    rw [← fv,← fv,h]
  have st (w : L ≃ₐ[K] L) (i : Fin d) : ∃ j, w (v i)=v j := by
    let t := f.comp w.toRingEquiv.toRingHom
    have tb : t.mapMatrix B=U := by
      rw [← fb]
      ext j l
      change f (w (algebraMap K L (U₀ j l)))=f (algebraMap K L (U₀ j l))
      rw [w.commutes]
    have ct : central U (t.mapMatrix (Z i)) := by
      have k := change_centre B (Z i) f t (by rw [fb,fz]; exact (e i).property.1)
      rwa [tb] at k
    have rt : (t.mapMatrix (Z i)).rank=r := by
      rw [RingHom.mapMatrix_apply,Matrix.rank_map,← (Z i).rank_map f]
      exact (e i).property.2
    obtain ⟨j,p⟩ := e.surjective ⟨_,ct,rt⟩
    refine ⟨j,f.injective ?_⟩
    rw [fv,p]
    change t (value B (Z i))=value U (t.mapMatrix (Z i))
    rw [value_change,tb]
  obtain ⟨p,h⟩ := descend_values v inj st
  refine ⟨p,?_⟩
  have q := congrArg (Polynomial.map f) h
  rw [Polynomial.map_map,product_change,show f.comp (algebraMap K L)=algebraMap K ℂ from
    RingHom.ext fun z => (IsScalarTower.algebraMap_apply K L ℂ z).symm] at q
  simpa only [fv] using q
end SP03.Series
end
